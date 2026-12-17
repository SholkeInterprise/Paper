import requests
from flask import Flask, jsonify, render_template_string, request
import os, time, threading
from urllib.parse import unquote_plus
try:
    from cryptography.hazmat.primitives.asymmetric import ed25519   # CoinSwitch Ed25519 signing
except Exception:
    ed25519 = None

VERSION = "v15 CoinSwitch USDT Futures | lev 1-150x"   # top bar me dikhta hai: isse pata chalta hai naya code load hua ya nahi
from collections import deque

BOT = {"thread": None, "loops": 0, "last_loop": 0, "err": "", "ok": 0, "fail": 0, "wide": 0, "glitch": 0}   # bot thread ki sehat (heartbeat)
BOT_LOCK = threading.Lock()
TICK_GATE = threading.Lock()   # page/ping se ek hi tick ek waqt par
LOCK = threading.RLock()      # bot thread aur web requests ek saath STATE na badlein
QUOTES = deque(maxlen=60)       # (time, last, bid, ask) - debugging ke liye /api/quotes
TICKS = deque()               # (time, price) - pichhle ~45 sec ke live price readings
TICKER_CACHE = {}               # coin -> (time, ticker dict): CoinSwitch 24hr ticker (last, ch24) 15s cache
DEPTH_CACHE = {}                # coin -> (time, (bid, ask)): order-book top 0.8s cache
CS_THROTTLE = {"until": 0}       # 429 aaye to kuch sec ruko
CS_SIGNER = {"secret": None, "key": None}
PRICE_SRC = {"v": ""}                   # price source: sirf CoinSwitch
CANDLE_CACHE = {}             # candle API ko har second hit na karna (rate-limit se bachne ke liye)

app = Flask(__name__)

STATE = {
    "balance_usdt": 1000.0,      # wallet USDT me (trading sirf USDT)
    "locked_usdt": 0.0,
    "pos": None,
    "history": [],      # activity log (strings)
    "trades": [],       # pichhle 50 closed trades (dict)
    "usdt_inr": {"rate": float(os.environ.get("USDT_INR_FALLBACK", "88")), "t": 0, "ok": False, "ok_t": 0},
    "settings": {"auto": True, "leverage": 20, "amount": 100, "tp": 1.0, "sl": 0.5, "trail": 0.5, "auto_pct": 0.5, "auto_coin": "BTC", "close_pct": 0.1, "min_range_pct": 0.25, "win_sec": 10, "tol_pct": 0.02, "max_spread": 0.15},
    "last_price": 0, "last_time": 0, "last_close_time": 0, "last_coin": "BTC", "last_ch24": 0, "tick_time": 0, "tick_coin": "", "tick_src": "", "quote": None, "prev_tick": None, "cand_tick": None, "diag": "", "win_info": None,
    "streak": [], "plan": [],   # streak: pichhle jeete hue auto trades ki side | plan: aage ki zabardasti sides
}

CS_BASE = "https://coinswitch.co"
CS_EXCHANGE = os.environ.get("COINSWITCH_EXCHANGE", "coinswitchx")   # INR pairs = coinswitchx
CS_INTERVAL = {"1m": 1, "5m": 5, "15m": 15, "1h": 60, "4h": 240, "1d": 1440}   # candles API minutes me leti hai

def _cs_signer():
    api_key = os.environ.get("COINSWITCH_API_KEY", "").strip()
    secret = os.environ.get("COINSWITCH_SECRET_KEY", "").strip()
    if not api_key or not secret:
        raise RuntimeError("COINSWITCH_API_KEY / COINSWITCH_SECRET_KEY environment variable set nahi hain")
    if ed25519 is None:
        raise RuntimeError("cryptography package install karo (pip install cryptography)")
    if CS_SIGNER["secret"] != secret:
        try:
            CS_SIGNER["key"] = ed25519.Ed25519PrivateKey.from_private_bytes(bytes.fromhex(secret))
        except Exception:
            raise RuntimeError("COINSWITCH_SECRET_KEY ka format galat hai (hex string honi chahiye)")
        CS_SIGNER["secret"] = secret
    return api_key, CS_SIGNER["key"]

def cs_get(path, params, timeout=5):
    """CoinSwitch PRO signed GET. Signature = Ed25519(METHOD + decoded path?query + epoch_ms)."""
    if time.time() < CS_THROTTLE["until"]:
        raise RuntimeError("CoinSwitch rate-limit (429) - kuch sec ruk kar retry hoga")
    api_key, priv = _cs_signer()
    qs = "&".join(f"{k}={v}" for k, v in params.items())
    full = unquote_plus(path + ("?" + qs if qs else ""))
    epoch = str(int(time.time() * 1000))
    sig = priv.sign(("GET" + full + epoch).encode()).hex()
    headers = {"Content-Type": "application/json", "X-AUTH-APIKEY": api_key,
               "X-AUTH-SIGNATURE": sig, "X-AUTH-EPOCH": epoch}
    r = requests.get(CS_BASE + full, headers=headers, timeout=timeout)
    if r.status_code == 429:
        CS_THROTTLE["until"] = time.time() + 5
        raise RuntimeError("CoinSwitch 429 rate-limit - 5 sec backoff")
    try:
        js = r.json()
    except Exception:
        raise RuntimeError(f"CoinSwitch HTTP {r.status_code}: JSON response nahi aaya")
    if r.status_code != 200:
        msg = js.get("message") if isinstance(js, dict) else js
        raise RuntimeError(f"CoinSwitch {r.status_code}: {msg}")
    return js

def _num(x):
    try: return float(x)
    except Exception: return 0.0

def _find_ticker(data, symbol):
    """Ticker response symbol ya exchange ke key ke andar ho sakta hai - dono handle."""
    if not isinstance(data, dict): return None
    if "lastPrice" in data: return data
    v = data.get(symbol)
    if isinstance(v, dict) and "lastPrice" in v: return v
    for v in data.values():
        hit = _find_ticker(v, symbol) if isinstance(v, dict) else None
        if hit: return hit
    return None

def cs_ticker(coin, max_age=15):
    hit = TICKER_CACHE.get(coin)
    if hit and time.time() - hit[0] < max_age: return hit[1]
    sym = f"{coin}/INR"
    js = cs_get("/trade/api/v2/24hr/ticker", {"exchange": CS_EXCHANGE, "symbol": sym})
    tk = _find_ticker(js.get("data", {}) if isinstance(js, dict) else {}, sym)
    if tk is None: raise RuntimeError(f"{sym} ka ticker nahi mila (pair {CS_EXCHANGE} par hai?)")
    TICKER_CACHE[coin] = (time.time(), tk)
    return tk

def cs_depth(coin):
    """Order book ka best bid / best ask."""
    hit = DEPTH_CACHE.get(coin)
    if hit and time.time() - hit[0] < 0.8: return hit[1]
    sym = f"{coin}/INR"
    js = cs_get("/trade/api/v2/depth", {"exchange": CS_EXCHANGE, "symbol": sym})
    d = (js.get("data") if isinstance(js, dict) else None) or {}
    bids = [_num(x[0]) for x in (d.get("bids") or []) if x]
    asks = [_num(x[0]) for x in (d.get("asks") or []) if x]
    bid = max(bids) if bids else 0.0
    ask = min([a for a in asks if a > 0]) if any(a > 0 for a in asks) else 0.0
    DEPTH_CACHE[coin] = (time.time(), (bid, ask))
    return bid, ask

FX_EXCHANGE = "EXCHANGE_2"      # CoinSwitch PRO USDT-margined perpetual futures
FX_CACHE = {}                   # coin -> (time, ticker dict)
CANDLE_ERR = {"v": ""}          # candles fail hone ka karan (chart khali ho to dikhane ke liye)

def fx_symbol(coin):
    return f"{coin}USDT"        # futures symbol me separator nahi: BTCUSDT

def _find_fx(data):
    if not isinstance(data, dict): return None
    if "last_price" in data: return data
    for v in data.values():
        hit = _find_fx(v)
        if hit: return hit
    return None

def cs_fticker(coin, max_age=0.9):
    """Futures ticker (limit 100 req/60s, isliye ~1s cache). Isme last, best bid/ask, mark price sab hai."""
    hit = FX_CACHE.get(coin)
    if hit and time.time() - hit[0] < max_age: return hit[1]
    js = cs_get("/trade/api/v2/futures/ticker", {"exchange": FX_EXCHANGE, "symbol": fx_symbol(coin)})
    tk = _find_fx(js.get("data", {}) if isinstance(js, dict) else {})
    if tk is None: raise RuntimeError(f"{fx_symbol(coin)} futures ticker nahi mila (symbol CoinSwitch futures par hai?)")
    FX_CACHE[coin] = (time.time(), tk)
    return tk

def get_quote(coin):
    """CoinSwitch USDT futures se last, bid, ask (USDT me). Kuch na mile to None."""
    tk = cs_fticker(coin)
    last = _num(tk.get("last_price"))
    bid = _num(tk.get("best_bid_price")); ask = _num(tk.get("best_ask_price"))
    ch24 = _num(tk.get("price_24h_pcnt"))            # percent me (jaise -1.2973)
    mark = _num(tk.get("mark_price"))
    if last <= 0 and bid > 0 and ask >= bid: last = (bid + ask) / 2
    if last <= 0: return None
    return {"last": last, "bid": bid, "ask": ask, "ch24": ch24, "mark": mark, "n": 1}

LEV_MIN, LEV_MAX = 1, 150      # leverage range
FEE_RATE = 0.001               # size ka 0.1%

def usdt_rate():
    return STATE["usdt_inr"]["rate"]

def refresh_usdt_rate(max_age=30):
    """USDT/INR rate CoinSwitch ticker se (30s cache). Fail ho to purana rate chalta rahega."""
    u = STATE["usdt_inr"]
    if time.time() - u["t"] < max_age: return
    u["t"] = time.time()
    try:
        tk = cs_ticker("USDT", max_age=max_age)
        last = _num(tk.get("lastPrice")) if tk else 0.0
        if 50 < last < 200:
            u["rate"] = last; u["ok"] = True; u["ok_t"] = time.time()
    except Exception:
        pass

def _dec(p):
    p = abs(p)
    return 2 if p >= 100 else 4 if p >= 1 else 6

def px(p):
    """Price dono me: $USDT (futures price) (₹ = USDT x USDT/INR rate)"""
    i = p * usdt_rate()
    return f"${p:,.{_dec(p)}f} (₹{i:,.{_dec(i)}f})"

def liq_price(pos):
    """Isolated margin liquidation: entry se 1/leverage ulta move (maintenance margin ignore)."""
    d = 1.0 / max(1, pos["lev"])
    return pos["entry_px"] * (1 - d) if pos["side"] == "LONG" else pos["entry_px"] * (1 + d)

def quote_ok(q):
    return bool(q) and q["bid"] > 0 and q["ask"] >= q["bid"] and q["ask"] < q["bid"] * 1.05

def current_spread(coin):
    q = STATE.get("quote")
    if q and q["coin"] == coin and time.time() - q["t"] < 5: return q["spread"]
    return None

def fill_price(coin, action, mid):
    """Asli order jaisa fill: BUY = ask, SELL = bid (taaza bid/ask ho to). Nahi to mid."""
    q = STATE.get("quote")
    if q and q["coin"] == coin and time.time() - q["t"] < 5 and q["bid"] > 0 and q["ask"] >= q["bid"] and q["ask"] < q["bid"] * 1.05:
        return q["ask"] if action == "BUY" else q["bid"]
    return mid

def get_live_price(coin, allow_fallback=True):
    """CoinSwitch INR price (mid = (bid+ask)/2, na mile to last). allow_fallback purane code se aaya hai - ab koi fallback nahi, sirf CoinSwitch."""
    try:
        q = get_quote(coin)
        if q and q["last"] > 0:
            PRICE_SRC["v"] = "CoinSwitch Futures"
            pr = (q["bid"] + q["ask"]) / 2 if quote_ok(q) else q["last"]
            return pr, q["ch24"]
    except Exception:
        pass
    return 0, 0

def get_data_coin(coin, interval="1m"):
    """Chart ke liye candles (CoinSwitch). Candles fail ho to chart khali, bot par koi asar nahi."""
    price_px, ch24 = get_live_price(coin)
    candles_px = []
    try:
        mins = CS_INTERVAL.get(interval, 1)
        ck = (coin, mins); hit = CANDLE_CACHE.get(ck)
        if hit and time.time() - hit[0] < 4:      # klines limit 30 req/60s
            raw = hit[1]
        else:
            end = int(time.time() * 1000); start = end - mins * 60 * 1000 * 60
            js = cs_get("/trade/api/v2/futures/klines", {"exchange": FX_EXCHANGE, "symbol": fx_symbol(coin), "interval": mins,
                                                  "start_time": start, "end_time": end, "limit": 60}, timeout=8)
            raw = (js.get("data") if isinstance(js, dict) else js) or []
            CANDLE_CACHE[ck] = (time.time(), raw)
        for k in raw:
            ts = int(float(k.get("start_time", 0))); ts = int(ts / 1000) if ts > 10000000000 else ts
            candles_px.append({"time": ts, "open": float(k["o"]), "high": float(k["h"]), "low": float(k["l"]), "close": float(k["c"])})
        uniq = {}
        for c in candles_px: uniq[c["time"]] = c              # ek time ki ek hi candle
        candles_px = [uniq[t] for t in sorted(uniq)][-60:]
        if not candles_px: raise Exception("no candles")
        if price_px == 0: price_px = candles_px[-1]["close"]
        stp = mins * 60; lt = candles_px[-1]["time"]
        if time.time() >= lt + stp:                            # nayi candle shuru ho chuki hai, API me abhi nahi aayi
            nt = lt + stp * int((time.time() - lt) // stp); pc = candles_px[-1]["close"]
            candles_px.append({"time": nt, "open": pc, "high": max(pc, price_px), "low": min(pc, price_px), "close": price_px})
            candles_px = candles_px[-60:]
        last = candles_px[-1]
        last["close"] = price_px
        if price_px > last["high"]: last["high"] = price_px
        if price_px < last["low"]: last["low"] = price_px
        CANDLE_ERR["v"] = ""
        return price_px, ch24, candles_px
    except Exception as e:
        CANDLE_ERR["v"] = str(e)[:120]
        return price_px, ch24, []

def calc_pnl(pos, curr_px):
    if not pos: return 0, 0, 0
    pct = ((curr_px - pos["entry_px"]) / pos["entry_px"] * 100) if pos["side"]=="LONG" else ((pos["entry_px"] - curr_px) / pos["entry_px"] * 100)
    gross = pos["amount"] * (pos["lev"] * pct / 100)
    fee = pos["amount"] * pos["lev"] * 0.001
    net = gross - fee
    return round(pct,3), round(gross,2), round(net,2)

def flip(side):
    return "SHORT" if side == "LONG" else "LONG"

def update_streak(pos, net):
    """Lagatar 2 auto trade ek hi side me jeete to agla (3rd) ulta aur 4th wapas usi side."""
    if not pos.get("auto") or pos.get("forced"):   # manual aur 3rd/4th trade streak me nahi ginte
        return
    if net <= 0:
        STATE["streak"] = []; return
    STATE["streak"] = (STATE["streak"] + [pos["side"]])[-2:]
    if len(STATE["streak"]) == 2 and STATE["streak"][0] == STATE["streak"][1]:
        side = STATE["streak"][0]
        STATE["plan"] = [flip(side), side]
        STATE["streak"] = []

def streak_text():
    if STATE["pos"] and STATE["pos"].get("forced"):
        rest = f" | uske baad {STATE['plan'][0]}" if STATE["plan"] else " | uske baad normal strategy"
        return f"🔁 Streak rule wala {STATE['pos']['side']} trade chal raha hai{rest}"
    if STATE["plan"]:
        return "🔁 Streak rule active: agle auto trade " + " → ".join(STATE["plan"])
    if STATE["streak"]:
        return f"Streak: 1 {STATE['streak'][0]} win (ek aur {STATE['streak'][0]} win par rule lagega)"
    return "Streak: abhi koi nahi"

def _tag(reason):
    r = reason.upper()
    for k, t in (("LIQ", "LIQ"), ("TARGET", "TARGET"), ("TP HIT", "TP"), ("SL HIT", "SL"), ("TRAIL", "TRAIL"), ("MANUAL", "MANUAL")):
        if k in r: return t
    return "CLOSE"

def close_pos(reason, curr_px):
    pos = STATE["pos"]
    if not pos: return
    tag = _tag(reason)
    if tag == "LIQ":                       # liquidation: liq price par band, poora margin gaya
        curr_px = liq_price(pos)
        pct = round(-100.0 / pos["lev"], 3); gross = -pos["amount"]; fee = 0.0; net = -pos["amount"]
    else:
        curr_px = fill_price(pos["coin"], "SELL" if pos["side"] == "LONG" else "BUY", curr_px)   # LONG bid par band, SHORT ask par
        pct, gross, net = calc_pnl(pos, curr_px)
        fee = pos["amount"] * pos["lev"] * FEE_RATE
        if net < -pos["amount"]: net = -pos["amount"]                                              # margin se zyada nuksaan nahi
    now = time.time(); rate = usdt_rate(); er = pos.get("rate") or rate
    STATE["locked_usdt"] -= pos["amount"]
    STATE["balance_usdt"] += pos["amount"] + net
    STATE["history"].insert(0, f"{pos['coin']} {pos['side']} {reason} @ {px(curr_px)} | Gross ${gross:.2f} - Fee ${fee:.2f} | Net {net:+.2f} USDT ({pct}%) | Lev {pos['lev']}x | Window High {px(pos.get('c_high',0))} Low {px(pos.get('c_low',0))}")
    STATE["history"] = STATE["history"][:60]
    STATE["trades"].insert(0, {"id": int(now * 1000), "coin": pos["coin"], "side": pos["side"], "auto": bool(pos.get("auto")),
        "tag": tag, "reason": reason, "lev": pos["lev"], "amount": pos["amount"],
        "entry_usdt": round(pos["entry_px"], 6), "exit_usdt": round(curr_px, 6),
        "entry_inr": round(pos["entry_px"] * er, 4), "exit_inr": round(curr_px * rate, 4),
        "pct": pct, "gross": round(gross, 2), "fee": round(fee, 2), "net": round(net, 2),
        "open_t": pos["time"], "close_t": now, "c_high": pos.get("c_high", 0), "c_low": pos.get("c_low", 0)})
    STATE["trades"] = STATE["trades"][:50]                # sirf pichhle 50 closed trades
    update_streak(pos, net)
    STATE["pos"] = None
    STATE["last_close_time"] = time.time()

def open_pos(coin, side, entry_px, auto=False, c_low=0, c_high=0):
    s = STATE["settings"]
    if STATE["pos"]: return False
    if s["amount"] <= 0 or STATE["balance_usdt"] < s["amount"]: return False
    if time.time() - STATE["last_close_time"] < 2: return False
    sp = current_spread(coin)
    forced = bool(auto and STATE["plan"])
    if forced:                      # signal ki timing wahi, side streak rule wali
        side = STATE["plan"][0]
    entry_px = fill_price(coin, "BUY" if side == "LONG" else "SELL", entry_px)   # LONG ask par, SHORT bid par
    STATE["balance_usdt"] -= s["amount"]
    STATE["locked_usdt"] += s["amount"]
    STATE["pos"] = {"coin":coin,"side":side,"entry_px":entry_px,"amount":s["amount"],"lev":max(LEV_MIN,min(LEV_MAX,int(s["leverage"]))),"time":time.time(),"auto":auto,"peak":entry_px,"trough":entry_px,"c_low":c_low,"c_high":c_high,"candle_time":0,"forced":forced,"rate":usdt_rate()}
    if forced:
        STATE["plan"].pop(0)
    STATE["history"].insert(0, f"{coin} {side} {'STREAK-RULE' if forced else 'HIGH-LOW' if auto else 'MANUAL'} Open @ {px(entry_px)} | Margin ${s['amount']} Lev {STATE['pos']['lev']}x" + (f" | Spread {sp:.4f}%" if sp is not None else ""))
    return True

def check_trade_logic(coin, price_px, candles=None):
    with LOCK:
        _check_trade_logic(coin, price_px, candles)

WIN_MIN, WIN_MAX = 10, 3600     # time window: 10 sec se 60 min
TICK_KEEP = WIN_MAX + 5         # itne sec tak ke live ticks yaad rakhte hain

def fmt_dur(sec):
    sec = int(round(sec))
    if sec < 60: return f"{sec}s"
    m, s = divmod(sec, 60)
    if m < 60: return f"{m}m" + (f"{s}s" if s else "")
    h, m = divmod(m, 60)
    return f"{h}h" + (f"{m}m" if m else "")

def _check_trade_logic(coin, price_px, candles=None):
    s = STATE["settings"]
    now = time.time()
    # Live readings: coin badle to purane ticks hata do
    if STATE.get("tick_coin") != coin:
        TICKS.clear(); STATE["tick_coin"] = coin
    TICKS.append((now, price_px))
    while TICKS and now - TICKS[0][0] > TICK_KEEP: TICKS.popleft()
    # Time Window: pichhle win_sec seconds (10s - 60m) ka live High/Low
    win_sec = max(WIN_MIN, min(WIN_MAX, float(s.get("win_sec", 10))))
    win_t = [(t, pr) for (t, pr) in TICKS if now - t <= win_sec]
    win = [pr for (_, pr) in win_t]
    c_low = min(win); c_high = max(win)
    have = now - win_t[0][0]            # window me kitne sec ka data jama hai
    warm = have >= win_sec - 3          # window poora bhara hai? (bot abhi start hua ho to nahi)
    # Entry Tolerance = Price ka tol_pct % (default 0.02%)
    tol = price_px * (s.get("tol_pct", 0.02) / 100)
    close_off = price_px * (s.get("close_pct", 0.25) / 100)
    # --- Diagnostic: dashboard par dikhane ke liye ki trade kyon nahi khula
    candle_range = c_high - c_low
    min_range = price_px * (s.get("min_range_pct", 0.40) / 100)
    try:
        eff_pct = max(s.get("min_range_pct", 0.40), s.get("close_pct", 0.25) * 1.5)
        rng_pct = candle_range / price_px * 100
        d_hi = (c_high - price_px) / price_px * 100
        d_lo = (price_px - c_low) / price_px * 100
        tp_ = s.get("tol_pct", 0.02)
        wl = fmt_dur(win_sec)
        STATE["win_info"] = {"move": round(rng_pct, 3), "need": round(eff_pct, 3), "sec": win_sec, "n": len(win),
                             "d_hi": round(d_hi, 3), "d_lo": round(d_lo, 3), "have": round(have), "warm": warm, "hi": c_high, "lo": c_low}
        if STATE["pos"]:
            STATE["diag"] = "🔒 Trade khula hai - band hone ka intezaar"
        elif not s.get("auto", True):
            STATE["diag"] = "⛔ AUTO OFF hai - nayi entry nahi lagegi (manual LONG/SHORT chalega)"
        elif (current_spread(coin) is not None) and current_spread(coin) > s.get("max_spread", 0.15):
            STATE["diag"] = f"⛔ Spread {current_spread(coin):.4f}% hai, Max {s.get('max_spread', 0.15):.4f}% se zyada - entry skip (asli order me ye nuksaan hota)"
        elif not warm:
            STATE["diag"] = f"🔥 Warm-up: {wl} ke window me abhi sirf {fmt_dur(have)} ka data jama hai - poora hone par entry lagegi"
        elif rng_pct < eff_pct:
            STATE["diag"] = f"⏳ Pichhle {wl} me move {rng_pct:.3f}% hua, chahiye {eff_pct:.3f}% ({len(win)} readings) - X% pura hone ka intezaar"
        elif d_hi <= tp_ or d_lo <= tp_:
            edge = "High" if d_hi <= tp_ else "Low"
            nxt = STATE["plan"][0] if STATE["plan"] else ("LONG" if d_hi <= tp_ else "SHORT")
            STATE["diag"] = f"✅ {wl} me {rng_pct:.3f}% move pura aur price {edge} ke paas hai - {nxt} entry lagni chahiye"
        else:
            STATE["diag"] = f"⏳ {wl} me {rng_pct:.3f}% move hua, par price High se {d_hi:.3f}% aur Low se {d_lo:.3f}% door hai - entry tab jab {tp_}% ke andar aaye"
    except Exception:
        pass
    if not STATE["pos"]:
        def _skip():
            STATE["last_price"] = price_px; STATE["last_time"] = time.time()
        if not s.get("auto", True): return _skip()
        _sp = current_spread(coin)
        if _sp is not None and _sp > s.get("max_spread", 0.15): return _skip()
        # Window poora bhara nahi (bot abhi start hua) - 60m ka window 2 min ke data par nahi chalna chahiye
        if not warm: return _skip()
        # Range chhota hai to skip - nahi to turant fee me band hoga
        if candle_range < min_range: return _skip()
        # Target tak jagah chahiye: Range - close_off, kam se kam close_off ka aadha
        if (c_high - c_low - close_off) < close_off * 0.5: return _skip()
        if price_px >= (c_high - tol):
            # HIGH pe LONG (breakout upar)
            open_pos(coin, "LONG", price_px, auto=True, c_low=c_low, c_high=c_high)
            return _skip()
        if price_px <= (c_low + tol):
            # LOW pe SHORT (breakdown neeche)
            open_pos(coin, "SHORT", price_px, auto=True, c_low=c_low, c_high=c_high)
            return _skip()
    STATE["last_price"] = price_px; STATE["last_time"] = time.time()
    _check_exit(price_px)

def _check_exit(price_px):
    """Khule trade ke exit checks: liquidation, target, TP, SL, trail. Spread chauda ho tab bhi chalte hain."""
    s = STATE["settings"]
    if STATE["pos"]:
        pos = STATE["pos"]
        curr = price_px
        if pos["side"]=="LONG":
            if curr > pos["peak"]: pos["peak"]=curr
        else:
            if curr < pos["trough"]: pos["trough"]=curr
        # Liquidation sabse pehle: price liq level par pahunche to poora margin gaya
        _lp = liq_price(pos)
        if (pos["side"] == "LONG" and curr <= _lp) or (pos["side"] == "SHORT" and curr >= _lp):
            close_pos(f"LIQUIDATED 💥 {pos['lev']}x @ {px(_lp)}", curr); return
        live_pct, gross, net = calc_pnl(pos, curr)
        # Close Offset ko Entry wale Price se lock karo - baad me Price badle to Target na badle
        off = pos["entry_px"] * (s.get("close_pct", 0.25) / 100)
        if pos.get("auto"):
            # Target = Entry se (Window Range - close%) utna move, trade ki disha me
            dist = (pos["c_high"] - pos["c_low"]) - off
            if pos["side"]=="LONG":
                target = pos["entry_px"] + dist
                if curr >= target and (curr - pos["entry_px"]) >= off * 0.5:
                    close_pos(f"CLOSE ✅ Target {px(target)} (Entry + Range - {s.get('close_pct',0.25)}%) pe aaya", curr); return
            else:
                target = pos["entry_px"] - dist
                if curr <= target and (pos["entry_px"] - curr) >= off * 0.5:
                    close_pos(f"CLOSE ✅ Target {px(target)} (Entry - Range + {s.get('close_pct',0.25)}%) pe aaya", curr); return
        if live_pct >= s["tp"]: close_pos("TP HIT ✅", curr)
        elif live_pct <= -s["sl"]: close_pos("SL HIT ❌", curr)
        elif pos["side"]=="LONG" and curr <= pos["peak"] * (1 - s["trail"]/100) and net > 0: close_pos(f"TRAIL HIT 📈", curr)
        elif pos["side"]=="SHORT" and curr >= pos["trough"] * (1 + s["trail"]/100) and net > 0: close_pos(f"TRAIL HIT 📉", curr)

def accept_tick(coin, mid, now):
    """Glitch filter: ek hi tick me achanak bada jump (>0.12%) tabhi maano jab agla tick bhi wahi confirm kare."""
    prev = STATE.get("prev_tick"); cand = STATE.get("cand_tick")
    if prev and prev[0] == coin and now - prev[1] <= 5 and abs(mid - prev[2]) / prev[2] * 100 > 0.12:
        if cand and cand[0] == coin and now - cand[1] <= 5 and abs(mid - cand[2]) / cand[2] * 100 <= 0.06:
            STATE["prev_tick"] = (coin, now, mid); STATE["cand_tick"] = None
            return True
        STATE["cand_tick"] = (coin, now, mid)
        return False
    STATE["prev_tick"] = (coin, now, mid); STATE["cand_tick"] = None
    return True

def tick_once(src="thread"):
    """Ek baar live quote lo aur bot logic chalao. Price = mid (bid+ask)/2, taaki last-trade ka bid/ask ke beech uchhalna na dikhe."""
    s = STATE["settings"]
    refresh_usdt_rate()
    coin = STATE["pos"]["coin"] if STATE["pos"] else s.get("auto_coin", "BTC")
    q = None; qerr = ""
    try:
        q = get_quote(coin)
    except Exception as e:
        q = None; qerr = str(e)[:90]; BOT["err"] = qerr
    if q and q["last"] > 0:
        valid = quote_ok(q)
        mid = (q["bid"] + q["ask"]) / 2 if valid else q["last"]
        spread = (q["ask"] - q["bid"]) / mid * 100 if valid else None
        now = time.time()
        STATE["quote"] = {"coin": coin, "t": now, "last": q["last"], "bid": q["bid"], "ask": q["ask"], "mid": mid, "spread": spread, "n": q["n"]}
        QUOTES.append((now, q["last"], q["bid"], q["ask"]))
        BOT["ok"] += 1
        STATE["last_coin"] = coin; STATE["last_ch24"] = q["ch24"]; STATE["tick_time"] = now; STATE["tick_src"] = src
        max_sp = s.get("max_spread", 0.15)
        if spread is not None and spread > max_sp:
            # Chauda spread wala tick: nayi entry aur window update band, par khule trade ke exit checks chalte rahein
            BOT["wide"] += 1
            with LOCK:
                pos = STATE["pos"]
                if pos and pos["coin"] == coin:
                    STATE["last_price"] = mid; STATE["last_time"] = now
                    _check_exit(mid)
                    STATE["diag"] = f"⛔ Spread {spread:.4f}% > Max {max_sp:.4f}% - window update aur nayi entry ruki, SL/TP/Liquidation check chalu"
                else:
                    STATE["diag"] = f"⛔ Spread {spread:.4f}% > Max {max_sp:.4f}% - window update aur nayi entry ruki"
            return True
        if not accept_tick(coin, mid, now):
            BOT["glitch"] += 1
            STATE["diag"] = "⚡ Ek tick me achanak bada jump - agla tick confirm kare tabhi maanunga"
            return True
        check_trade_logic(coin, mid)
        return True
    BOT["fail"] += 1
    STATE["diag"] = f"⚠️ CoinSwitch se price nahi mila ({qerr or 'khali response'}) - retry ho raha hai"
    return False

def maybe_tick(src="page"):
    """Background thread atka/band ho to page (ya ping) ki request se tick chalao."""
    if time.time() - STATE.get("tick_time", 0) < 1.2: return
    if not TICK_GATE.acquire(blocking=False): return
    try:
        if time.time() - STATE.get("tick_time", 0) >= 1.2:
            tick_once(src)
    except Exception as e:
        BOT["err"] = str(e)[:80]; STATE["diag"] = f"⚠️ Bot error: {e}"
    finally:
        TICK_GATE.release()

def background_bot():
    print("🤖 HIGH-LOW BREAKOUT BOT START (CoinSwitch)")
    time.sleep(3)   # worker poori tarah ready ho jaye, uske baad network calls shuru
    while True:
        BOT["loops"] += 1; BOT["last_loop"] = time.time()
        try:
            tick_once("thread")
        except Exception as e:
            print("BG Error:", e)
            BOT["err"] = str(e)[:80]
            STATE["diag"] = f"⚠️ Bot error: {e}"
        time.sleep(1.0)

def ensure_bot():
    """Bot thread band/mara ho (jaise gunicorn --preload ya worker fork ke baad) to dobara chalu karo."""
    t = BOT["thread"]
    if t is not None and t.is_alive(): return
    with BOT_LOCK:
        t = BOT["thread"]
        if t is not None and t.is_alive(): return
        BOT["thread"] = threading.Thread(target=background_bot, daemon=True, name="bot")
        BOT["thread"].start()

ensure_bot()

HTML = r"""<!doctype html>
<html lang="hi">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<meta name="color-scheme" content="dark">
<meta name="theme-color" content="#0a0f1e">
<title>Future Bot - CoinSwitch Breakout</title>
<style>
:root{
  --bg:#0a0f1e;--bg2:#101733;--card:rgba(255,255,255,.045);--card2:rgba(255,255,255,.08);
  --line:rgba(255,255,255,.1);--ink:#e8edf8;--mute:#8d9ab8;
  --up:#22c55e;--down:#f43f5e;--accent:#6366f1;--accent2:#22d3ee;--amber:#fbbf24;--violet:#a78bfa;
  --grid:rgba(255,255,255,.06);--axis:#8d9ab8;--field:rgba(255,255,255,.06);--topbg:rgba(10,15,30,.78);
  --shadow:0 10px 30px rgba(0,0,0,.35);--r:16px;color-scheme:dark;
}
*{box-sizing:border-box}
html,body{max-width:100%;overflow-x:clip}
body{margin:0;color:var(--ink);font:15px/1.5 ui-sans-serif,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;
  font-variant-numeric:tabular-nums;min-height:100vh;
  background:radial-gradient(1100px 600px at 8% -10%,rgba(99,102,241,.28),transparent 60%),
             radial-gradient(900px 500px at 100% 0,rgba(34,211,238,.16),transparent 55%),var(--bg);
  background-attachment:fixed}
h1,h2,h3{margin:0}
small{color:var(--mute)}
.wrap{max-width:1120px;margin:0 auto;padding:14px 14px 60px;display:flex;flex-direction:column;gap:14px}

/* ---------- top bar ---------- */
#topbar{position:sticky;top:0;z-index:50;background:var(--topbg);backdrop-filter:blur(16px);-webkit-backdrop-filter:blur(16px);
  border-bottom:1px solid var(--line);padding:10px 14px calc(8px);}
.tb-main{max-width:1120px;margin:0 auto;display:flex;flex-wrap:wrap;align-items:center;gap:8px 18px}
.brand{display:flex;align-items:center;gap:10px}
.logo{width:34px;height:34px;border-radius:10px;display:grid;place-items:center;font-size:18px;
  background:linear-gradient(135deg,var(--accent),var(--accent2));box-shadow:0 4px 14px rgba(99,102,241,.45)}
.brand b{display:block;font-size:15px;line-height:1.1}
.brand small{font-size:11px}
.tb-price{display:flex;flex-direction:column;line-height:1.15}
#tb_price{font-size:22px;font-weight:800;letter-spacing:-.02em}
#tb_price_inr{font-size:13px;color:var(--mute)}
.chips{display:flex;flex-wrap:wrap;gap:6px;margin-left:auto}
.chip{font-size:12px;font-weight:600;padding:4px 10px;border-radius:999px;background:var(--card2);border:1px solid var(--line);white-space:nowrap}
.chip:empty{display:none}
.chip.dim{color:var(--mute);font-weight:500}
.chip.warn{color:var(--amber);border-color:rgba(251,191,36,.4)}
.meter{max-width:1120px;margin:8px auto 0}
#tb_win{font-size:12px;color:var(--amber)}
.track{height:5px;background:var(--grid);border-radius:6px;margin:5px 0;overflow:hidden}
#tb_fill{height:100%;width:0;background:linear-gradient(90deg,var(--amber),var(--accent2));transition:width .4s;border-radius:6px}
#tb_quote{font-size:11.5px;color:var(--accent2)}
#tb_diag{font-size:11.5px;color:var(--mute);word-break:break-word}

/* ---------- cards ---------- */
.card{background:var(--card);border:1px solid var(--line);border-radius:var(--r);padding:16px;box-shadow:var(--shadow);
  backdrop-filter:blur(10px);-webkit-backdrop-filter:blur(10px)}
.card-h{display:flex;align-items:center;justify-content:space-between;gap:10px;margin-bottom:12px;flex-wrap:wrap}
.card-h h3{font-size:16px;letter-spacing:-.01em}
.badge{font-size:12px;font-weight:700;padding:4px 10px;border-radius:999px;background:var(--card2);border:1px solid var(--line)}
.badge.long{color:var(--up);border-color:rgba(34,197,94,.45);background:rgba(34,197,94,.12)}
.badge.short{color:var(--down);border-color:rgba(244,63,94,.45);background:rgba(244,63,94,.12)}
.hero{display:flex;flex-direction:column;gap:10px}
.coins{display:flex;flex-wrap:wrap;gap:8px}
.coin{padding:7px 14px;border-radius:999px;background:var(--card2);border:1px solid var(--line);font-weight:700;font-size:13px}
.coin.active{background:linear-gradient(135deg,var(--accent),var(--accent2));color:#fff;border-color:transparent;box-shadow:0 4px 14px rgba(99,102,241,.4)}
#p{font-size:clamp(28px,6vw,44px);font-weight:800;letter-spacing:-.03em;line-height:1.1}
#pInr{font-size:clamp(15px,3vw,19px);color:var(--mute);font-weight:600}
#pCh{font-size:13px;font-weight:700}
.live{color:var(--down);font-weight:800;font-size:11px;animation:blink 1.4s infinite;margin-right:8px}
@keyframes blink{50%{opacity:.35}}
#liveInfo{font-size:12px;color:var(--mute)}
.up{color:var(--up)}.dn{color:var(--down)}

.stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(200px,1fr));gap:12px}
.stat{background:var(--card);border:1px solid var(--line);border-radius:var(--r);padding:14px 16px;display:flex;flex-direction:column;gap:2px;box-shadow:var(--shadow)}
.stat .k{font-size:11.5px;text-transform:uppercase;letter-spacing:.06em;color:var(--mute);font-weight:700}
.stat b{font-size:24px;letter-spacing:-.02em}
.stat small{font-size:12px}

/* ---------- buttons / fields ---------- */
button{font:600 14px ui-sans-serif,system-ui,sans-serif;color:var(--ink);cursor:pointer;border:1px solid var(--line);
  background:var(--card2);padding:9px 14px;border-radius:11px;transition:transform .08s,filter .15s,background .15s}
button:hover{filter:brightness(1.12)}
button:active{transform:translateY(1px) scale(.99)}
:focus-visible{outline:2px solid var(--accent2);outline-offset:2px}
.actions{display:flex;flex-wrap:wrap;gap:10px;margin-top:14px}
.btn{flex:1 1 140px;padding:13px 18px;font-size:15px;border:0;color:#fff}
.btn.long{background:linear-gradient(135deg,#16a34a,#22c55e)}
.btn.short{background:linear-gradient(135deg,#e11d48,#f43f5e)}
.btn.close{background:linear-gradient(135deg,#334155,#475569)}
.pill{padding:6px 12px;font-size:12.5px;border-radius:999px}
.pill.active{background:var(--ink);color:var(--bg);border-color:var(--ink)}
.pill.tool.active{background:var(--violet);border-color:var(--violet);color:#fff}
.fields{display:grid;grid-template-columns:repeat(auto-fit,minmax(150px,1fr));gap:12px;margin:10px 0}
.fields label,.levbox{display:flex;flex-direction:column;gap:4px;font-size:11.5px;font-weight:700;color:var(--mute);text-transform:uppercase;letter-spacing:.04em}
input,select{width:100%;padding:9px 11px;font:15px ui-sans-serif,system-ui,sans-serif;color:var(--ink);background:var(--field);
  border:1px solid var(--line);border-radius:10px;text-transform:none;letter-spacing:0;font-weight:500}
select option{color:#0f172a}
input[type=range]{padding:0;height:28px;accent-color:var(--accent);background:transparent;border:0}
.levbox{grid-column:1/-1;background:var(--field);border:1px solid var(--line);border-radius:14px;padding:12px 14px}
.lev-top{display:flex;align-items:center;justify-content:space-between;gap:10px}
.lev-top .big{font-size:26px;font-weight:800;color:var(--ink);letter-spacing:-.02em;text-transform:none}
.lev-row{display:flex;flex-wrap:wrap;gap:8px;align-items:center}
.lev-row input[type=number]{width:96px}
.lev-chips{display:flex;flex-wrap:wrap;gap:6px}
.lev-chips button{padding:5px 10px;font-size:12px;border-radius:999px}
.lev-chips button.hot{border-color:rgba(244,63,94,.5);color:var(--down)}
#levInfo{font-size:12px;text-transform:none;letter-spacing:0;font-weight:500;color:var(--amber)}
.sub-card{border:1px solid var(--line);border-left:4px solid var(--amber);background:rgba(251,191,36,.06);border-radius:12px;padding:12px 14px;margin-top:12px}
.on{color:var(--up);font-weight:700;font-size:13px}
.note{font-size:12px;color:var(--mute);display:block;margin-top:4px}
#effRange,#winTxt{font-size:12px;color:var(--amber);font-weight:600}
.tpbox,.slbox,.liqbox{border-radius:12px;padding:10px 12px;margin-top:10px;border-left:4px solid;font-size:13px}
.tpbox{background:rgba(34,197,94,.08);border-color:var(--up)}
.slbox{background:rgba(244,63,94,.08);border-color:var(--down)}
.liqbox{background:rgba(232,121,249,.08);border-color:#e879f9}
.diag{font-size:12.5px;color:var(--amber);margin-top:8px;word-break:break-word}
.streak{margin-top:8px;padding:8px 10px;border-radius:10px;background:rgba(167,139,250,.12);color:var(--violet);font-weight:600;font-size:12.5px}
#pos{font-size:14px}
#trailInfo{margin-top:6px}

/* ---------- chart ---------- */
.chart-top{display:flex;flex-wrap:wrap;gap:8px 14px;align-items:center;justify-content:space-between}
.group{display:flex;flex-wrap:wrap;gap:6px;align-items:center}
.group .lbl{font-size:11.5px;color:var(--mute);font-weight:700;text-transform:uppercase;letter-spacing:.05em;margin-right:2px}
#ohlc{font-size:12.5px;color:var(--mute);min-height:20px;margin:10px 0 6px;display:flex;flex-wrap:wrap;gap:4px 10px}
#ohlc b{color:var(--ink)}
#ohlc .t{color:var(--accent2);font-weight:700}
.chartbox{width:100%;border-radius:12px;overflow:hidden;border:1px solid var(--line);background:rgba(0,0,0,.12)}
#c{display:block;touch-action:pan-y;cursor:crosshair}
.levels{display:grid;grid-template-columns:repeat(auto-fit,minmax(170px,1fr));gap:8px;margin-top:10px}
.lv{border:1px solid var(--line);border-left:4px solid var(--c);background:var(--card2);border-radius:10px;padding:7px 10px;display:flex;flex-direction:column;line-height:1.3}
.lv .lv-n{font-size:11px;font-weight:800;color:var(--c);text-transform:uppercase;letter-spacing:.05em}
.lv b{font-size:15px}
.lv small{font-size:11.5px}

/* ---------- trades table ---------- */
.sumrow{display:flex;flex-wrap:wrap;gap:8px}
.tablewrap{max-height:460px;overflow:auto;border:1px solid var(--line);border-radius:12px}
table{width:100%;border-collapse:collapse;font-size:12.5px;min-width:760px}
thead th{position:sticky;top:0;background:var(--bg2);color:var(--mute);font-size:11px;text-transform:uppercase;letter-spacing:.05em;
  text-align:left;padding:9px 10px;border-bottom:1px solid var(--line);z-index:1}
tbody td{padding:8px 10px;border-bottom:1px solid var(--line);vertical-align:top}
tbody tr:hover{background:var(--card2)}
tbody tr.win td:first-child{box-shadow:inset 3px 0 0 var(--up)}
tbody tr.loss td:first-child{box-shadow:inset 3px 0 0 var(--down)}
td small{display:block;font-size:11px}
.tag{font-size:11px;font-weight:800;padding:2px 8px;border-radius:999px;background:var(--card2);border:1px solid var(--line);white-space:nowrap}
.tag.LIQ{color:#e879f9;border-color:rgba(232,121,249,.5)}
.tag.TP,.tag.TARGET{color:var(--up);border-color:rgba(34,197,94,.45)}
.tag.SL{color:var(--down);border-color:rgba(244,63,94,.45)}
.empty{text-align:center;color:var(--mute);padding:26px}
details summary{cursor:pointer;font-weight:700}
#h{margin-top:10px;max-height:300px;overflow:auto}
#h div{background:var(--card2);border:1px solid var(--line);border-left:4px solid var(--mute);border-radius:8px;padding:7px 10px;margin:6px 0;font-size:12px;word-break:break-word}
#h div.win{border-left-color:var(--up)}#h div.loss{border-left-color:var(--down)}

/* ---------- toast ---------- */
#toasts{position:fixed;right:14px;bottom:14px;display:flex;flex-direction:column;gap:8px;z-index:100;max-width:min(92vw,380px)}
.toast{background:var(--bg2);color:var(--ink);border:1px solid var(--line);border-left:4px solid var(--accent2);border-radius:12px;
  padding:10px 14px;box-shadow:var(--shadow);font-size:13.5px;animation:pop .2s ease-out}
.toast.err{border-left-color:var(--down)}
@keyframes pop{from{opacity:0;transform:translateY(8px)}to{opacity:1;transform:none}}
@media (max-width:600px){.card{padding:13px}.stat b{font-size:21px}.chips{margin-left:0}}
@media (prefers-reduced-motion:reduce){.live{animation:none}#tb_fill{transition:none}.toast{animation:none}}
</style>
</head>
<body>
<header id="topbar">
  <div class="tb-main">
    <div class="brand"><span class="logo">⚡</span><div><b>Future Bot</b><small>__VER__</small></div></div>
    <div class="tb-price"><span id="tb_price">Loading...</span><span id="tb_price_inr"></span></div>
    <div class="chips">
      <span id="tb_ch" class="chip"></span><span id="tb_pnl" class="chip"></span><span id="tb_wallet" class="chip"></span>
      <span id="tb_rate" class="chip dim"></span><span id="tb_feed" class="chip dim"></span><span id="tb_age" class="chip warn"></span>
    </div>
  </div>
  <div class="meter">
    <div id="tb_win">⏱ Bot ke pehle price ka intezaar...</div>
    <div class="track"><div id="tb_fill"></div></div>
    <div id="tb_quote"></div>
    <div id="tb_diag"></div>
  </div>
</header>

<main class="wrap">
  <section class="card hero">
    <div class="coins" id="coins"></div>
    <div>
      <div id="p">Loading...</div>
      <div id="pInr"></div>
      <div id="pCh"></div>
    </div>
    <div><span class="live">● LIVE</span><span id="liveInfo"></span></div>
  </section>

  <section class="stats">
    <div class="stat"><span class="k">Wallet (USDT)</span><b id="bal">$0.00</b><small id="balInr"></small></div>
    <div class="stat"><span class="k">Locked margin</span><b id="locked">$0.00</b><small id="equity"></small></div>
    <div class="stat"><span class="k">Live PnL (net)</span><b id="pnl">$0.00</b><small id="pnlPct"></small></div>
    <div class="stat"><span class="k">Closed trades</span><b id="sumTrades">0</b><small id="sumWin"></small></div>
  </section>

  <section class="card" id="posCard">
    <div class="card-h"><h3>📌 Position</h3><span id="posBadge" class="badge">No Position</span></div>
    <div id="pos">No Position</div>
    <div id="trailInfo" class="note"></div>
    <div id="diag" class="diag"></div>
    <div id="streakInfo" class="streak">Streak: abhi koi nahi</div>
    <div class="actions">
      <button class="btn long" onclick="trade('LONG')">🟢 LONG Lagao</button>
      <button class="btn short" onclick="trade('SHORT')">🔴 SHORT Lagao</button>
      <button class="btn close" onclick="trade('CLOSE')">❌ Band Karo</button>
    </div>
  </section>

  <section class="card">
    <div class="card-h"><h3>⚙️ Setting</h3><span id="autoTxt" class="on">AUTO ON</span></div>
    <div class="fields">
      <div class="levbox">
        <div class="lev-top"><span>Leverage (1x – 150x)</span><span class="big" id="levVal">20x</span></div>
        <input id="levRange" type="range" min="1" max="150" step="1" value="20" oninput="setLev(this.value)" onchange="saveSet()">
        <div class="lev-row">
          <input id="lev" type="number" min="1" max="150" step="1" value="20" oninput="setLev(this.value,true)" onchange="setLev(this.value);saveSet()">
          <div class="lev-chips" id="levChips"></div>
        </div>
        <div id="levInfo"></div>
      </div>
      <label>Amount (USDT)<input id="amt" type="number" value="100" min="1" onchange="saveSet()"></label>
      <label>TP %<input id="tp" type="number" value="1.0" step="0.1" onchange="saveSet()"></label>
      <label>SL %<input id="sl" type="number" value="0.5" step="0.1" onchange="saveSet()"></label>
      <label>Trail %<input id="trail" type="number" value="0.5" step="0.1" onchange="saveSet()"></label>
      <label>🤖 Auto<select id="auto" onchange="saveSet()"><option value="1" selected>ON ✅</option><option value="0">OFF ❌</option></select></label>
      <label>Auto coin<select id="auto_coin" onchange="saveSet();cur=this.value;renderCoins();fetchData()"><option>BTC</option><option>ETH</option><option>SOL</option><option>DOGE</option><option>XRP</option><option>ADA</option><option>BNB</option></select></label>
    </div>
    <input id="auto_pct" type="hidden" value="0.5">

    <div class="sub-card"><b>⚡ HIGH-LOW BREAKOUT LOGIC - CoinSwitch live ticks</b>
      <div class="fields">
        <label>Close %<input id="close_pct" type="number" value="0.25" step="0.05" oninput="updateEff()" onchange="saveSet();updateEff()"></label>
        <label>Min Move X %<input id="min_range_pct" type="number" value="0.40" step="0.05" oninput="updateEff()" onchange="saveSet();updateEff()"></label>
        <label>Time Window (sec)<input id="win_sec" type="number" min="10" max="3600" step="1" value="10" oninput="updateEff()" onchange="saveSet();updateEff()"></label>
        <label>Entry Tol %<input id="tol_pct" type="number" min="0" step="0.01" value="0.02" onchange="saveSet()"></label>
        <label>Max Spread %<input id="max_spread" type="number" min="0" step="0.0001" value="0.1500" onchange="saveSet()"></label>
      </div>
      <span id="effRange"></span> <b id="winTxt"></b>
      <span class="note">Window 10 sec se 3600 sec (60 min) tak. Min Move X% isi window ke andar pura hona chahiye. Bot restart ho to window dobara bharna padta hai (warm-up).</span>
      <span class="note">🔁 Streak rule: lagatar 2 LONG win → agla SHORT, phir LONG. Lagatar 2 SHORT win → agla LONG, phir SHORT.</span>
      <span id="stratTxt" class="note"></span>
      <b id="applyStatus" class="note">Setting abhi apply nahi hui</b>
    </div>
    <div id="tpPreview"></div>
  </section>

  <section class="card">
    <div class="chart-top">
      <h3>📈 Chart</h3>
      <div class="group"><span class="lbl">Price</span>
        <button class="pill unit active" id="unit-usdt" onclick="setUnit('usdt')">$ USDT</button>
        <button class="pill unit" id="unit-inr" onclick="setUnit('inr')">₹ INR</button></div>
    </div>
    <div class="chart-top" style="margin-top:10px">
      <div class="group"><span class="lbl">Time</span>
        <button class="pill tf active" id="tf-1m" onclick="setTF('1m')">1m</button><button class="pill tf" id="tf-5m" onclick="setTF('5m')">5m</button><button class="pill tf" id="tf-15m" onclick="setTF('15m')">15m</button><button class="pill tf" id="tf-1h" onclick="setTF('1h')">1h</button><button class="pill tf" id="tf-4h" onclick="setTF('4h')">4h</button><button class="pill tf" id="tf-1d" onclick="setTF('1d')">1D</button></div>
      <div class="group"><span class="lbl">Tool</span>
        <button class="pill tool active" id="tool-none" onclick="setTool('none')">🖱️ Normal</button><button class="pill tool" id="tool-h" onclick="setTool('h')">➖ H-Line</button><button class="pill tool" id="tool-v" onclick="setTool('v')">➡️ V-Line</button><button class="pill" onclick="clearLines()">🗑️ Clear</button></div>
    </div>
    <div id="ohlc"></div>
    <div class="chartbox"><canvas id="c" width="860" height="420"></canvas></div>
    <div class="levels" id="levels"></div>
  </section>

  <section class="card">
    <div class="card-h"><h3>🧾 Last 50 Closed Trades</h3><div class="sumrow" id="tradeSum"></div></div>
    <div class="tablewrap">
      <table>
        <thead><tr><th>#</th><th>Closed</th><th>Trade</th><th>Lev</th><th>Margin</th><th>Entry</th><th>Exit</th><th>Net PnL</th><th>Reason</th></tr></thead>
        <tbody id="tbody"><tr><td colspan="9" class="empty">Abhi koi closed trade nahi</td></tr></tbody>
      </table>
    </div>
  </section>

  <section class="card">
    <details><summary>📜 Activity log (open + close events)</summary><div id="h"></div></details>
  </section>

  <div style="text-align:center"><button onclick="resetBal()">🔄 Wallet Reset $1,000</button></div>
</main>
<div id="toasts"></div>

<script>
const COINS=['BTC','ETH','SOL','DOGE','XRP','ADA','BNB'];
const $=id=>document.getElementById(id);
let cur='BTC',tf='1m',tool='none',unit='usdt';
let candleErr='';let hLines=[],vLines=[],lastCandles=[],lastPrice=0,rate=0,rateOk=false,lines=null,curPos=null,curEntry=0,tradesData=[];
const G={W:0,H:0,dpr:1,pad:{l:6,r:96,t:10,b:24},g:null,sc:null,hoverI:-1,hoverY:null};
const LV=[
  {k:'liq',n:'LIQ',full:'Liquidation',c:'#e879f9',dash:[3,3],w:1.7},
  {k:'sl',n:'SL',full:'Stop Loss',c:'#f43f5e',dash:[6,4],w:1.2},
  {k:'tp',n:'TP',full:'Take Profit',c:'#22c55e',dash:[6,4],w:1.2},
  {k:'target',n:'TGT',full:'Auto Target',c:'#2dd4bf',dash:[2,3],w:1.2},
  {k:'entry',n:'ENT',full:'Entry',c:'#38bdf8',dash:[],w:1.4},
  {k:'win_hi',n:'W.High',full:'Window High',c:'#fbbf24',dash:[8,4],w:1},
  {k:'win_lo',n:'W.Low',full:'Window Low',c:'#fb923c',dash:[8,4],w:1}
];

/* ---------- format helpers ---------- */
function dec(p){p=Math.abs(p);return p>=100?2:(p>=1?4:6);}
function num(n,loc){n=Number(n);if(!isFinite(n))return '--';const d=dec(n);return n.toLocaleString(loc||'en-US',{minimumFractionDigits:d,maximumFractionDigits:d});}
function usd(n){n=Number(n)||0;return (n<0?'-':'')+'$'+Math.abs(n).toLocaleString('en-US',{minimumFractionDigits:2,maximumFractionDigits:2});}
function usdS(n){n=Number(n)||0;return (n>=0?'+':'-')+'$'+Math.abs(n).toLocaleString('en-US',{minimumFractionDigits:2,maximumFractionDigits:2});}
function usdP(n){return '$'+num(n,'en-US');}
function inrP(n){return '₹'+num(n,'en-IN');}
function inr2(n){return '₹'+(Number(n)||0).toLocaleString('en-IN',{minimumFractionDigits:2,maximumFractionDigits:2});}
function toU(p){return p;}            /* engine price ab seedha USDT futures price hai */
function toI(p){return p*rate;}        /* INR sirf display: USDT x USDT/INR rate */
function axisFmt(p){return unit==='usdt'?num(p,'en-US'):num(toI(p),'en-IN');}
function fmtDur(s){s=Math.round(s);if(s<60)return s+'s';let m=Math.floor(s/60),r=s%60;if(m<60)return m+'m'+(r?r+'s':'');let h=Math.floor(m/60);m=m%60;return h+'h'+(m?m+'m':'');}
function esc(s){return String(s).replace(/[&<>"]/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c]));}
function fmtT(ts){const d=new Date(ts*1000);
  if(tf==='1d')return d.toLocaleDateString('en-IN',{day:'2-digit',month:'short'});
  if(tf==='1h'||tf==='4h')return d.toLocaleString('en-IN',{day:'2-digit',month:'short',hour:'2-digit',minute:'2-digit',hour12:false});
  return d.toLocaleTimeString('en-IN',{hour:'2-digit',minute:'2-digit',hour12:false});}
function toast(msg,err){const t=document.createElement('div');t.className='toast'+(err?' err':'');t.textContent=msg;$('toasts').appendChild(t);setTimeout(()=>t.remove(),4200);}

/* ---------- ui controls ---------- */
function renderCoins(){$('coins').innerHTML=COINS.map(c=>'<button class="coin'+(c===cur?' active':'')+'" onclick="load(\''+c+'\')">'+c+'</button>').join('');}
function setTF(t){tf=t;document.querySelectorAll('.tf').forEach(b=>b.classList.remove('active'));$('tf-'+t).classList.add('active');fetchData();}
function setTool(t){tool=t;document.querySelectorAll('.tool').forEach(b=>b.classList.remove('active'));$('tool-'+t).classList.add('active');}
function setUnit(u){unit=u;document.querySelectorAll('.unit').forEach(b=>b.classList.remove('active'));$('unit-'+u).classList.add('active');drawChart();}
function clearLines(){hLines=[];vLines=[];drawChart();}
async function load(coin){cur=coin;$('auto_coin').value=coin;renderCoins();await saveSet();fetchData();}
function getLev(){let v=parseInt($('lev').value);if(!isFinite(v))v=1;return Math.max(1,Math.min(150,v));}
function setLev(v,typing){
  v=parseInt(v);if(!isFinite(v)){if(typing)return;v=1;}
  v=Math.max(1,Math.min(150,v));
  if(!typing)$('lev').value=v;
  $('levRange').value=v;$('levVal').textContent=v+'x';
  const liq=100/v;
  $('levInfo').textContent='Liquidation ≈ entry se '+liq.toFixed(2)+'% ulta move par (isolated margin) | Fee = size × 0.1%'+(v>=100?' | ⚠️ Bahut high leverage - jaldi liquidate ho sakta hai':'');
  updatePreview();
}
$('levChips').innerHTML=[1,2,5,10,25,50,100,150].map(v=>'<button class="'+(v>=100?'hot':'')+'" onclick="setLev('+v+');saveSet()">'+v+'x</button>').join('');

async function saveSet(){
  const g=id=>$(id).value;
  const q=new URLSearchParams({leverage:getLev(),amount:g('amt'),tp:g('tp'),sl:g('sl'),trail:g('trail'),auto:g('auto'),auto_pct:g('auto_pct'),auto_coin:g('auto_coin'),close_pct:g('close_pct'),min_range_pct:g('min_range_pct'),win_sec:g('win_sec'),max_spread:g('max_spread'),tol_pct:g('tol_pct')});
  try{const r=await fetch('/api/settings?'+q.toString());const d=await r.json();showApplied(d.settings);}
  catch(e){const a=$('applyStatus');a.textContent='❌ Server tak nahi pahunchi - setting apply NAHI hui';a.style.color='var(--down)';}
  $('autoTxt').textContent=g('auto')==='1'?'AUTO ON':'AUTO OFF';
  $('autoTxt').style.color=g('auto')==='1'?'var(--up)':'var(--down)';
  updatePreview();
}
async function trade(side){
  try{const r=await fetch('/api/trade?coin='+cur+'&side='+side);const d=await r.json();toast(d.msg);}
  catch(e){toast('Server error',true);}
  fetchData();
}
async function resetBal(){await fetch('/api/reset');toast('Wallet reset ho gaya');fetchData();}

function updatePreview(){
  const tp=parseFloat($('tp').value)||0,sl=parseFloat($('sl').value)||0,lev=getLev(),amt=parseFloat($('amt').value)||0;
  const size=amt*lev,fee=size*0.001,tpG=size*tp/100,slG=size*sl/100;
  const base=(curPos&&curEntry>0)?curEntry:lastPrice;if(!(base>0)){$('tpPreview').innerHTML='';return;}
  const side=(curPos&&curPos.side)||'LONG',long=side==='LONG';
  const tpP=long?base*(1+tp/100):base*(1-tp/100),slP=long?base*(1-sl/100):base*(1+sl/100),liqP=long?base*(1-1/lev):base*(1+1/lev);
  const lab=(curPos&&curEntry>0)?('Entry '+usdP(toU(base))+' ('+side+') se'):('Live '+usdP(toU(base))+' pe '+side+' lagao to');
  let h='<div class="tpbox"><b>🎯 TP - '+lab+'</b><br>TP '+tp+'% → <b>'+usdP(toU(tpP))+'</b> <small>('+inrP(toI(tpP))+')</small><br>Gross +'+usd(tpG)+' − Fee '+usd(fee)+' = Net <b class="up">'+usdS(tpG-fee)+'</b></div>';
  h+='<div class="slbox"><b>🛑 SL - '+lab+'</b><br>SL '+sl+'% → <b>'+usdP(toU(slP))+'</b> <small>('+inrP(toI(slP))+')</small><br>Gross −'+usd(slG)+' − Fee '+usd(fee)+' = Net <b class="dn">'+usdS(-(slG+fee))+'</b></div>';
  h+='<div class="liqbox"><b>💥 Liquidation ('+lev+'x)</b><br>Price → <b>'+usdP(toU(liqP))+'</b> <small>('+inrP(toI(liqP))+')</small> | Move '+(100/lev).toFixed(2)+'% | Max nuksaan = poora margin '+usd(amt)+'.'+(sl>100/lev?'<br><b class="dn">⚠️ SL '+sl+'% liquidation ('+(100/lev).toFixed(2)+'%) se door hai - SL se pehle liquidation hoga!</b>':'')+'</div>';
  $('tpPreview').innerHTML=h;
}
function updateEff(){
  const mr=parseFloat($('min_range_pct').value)||0,cp=parseFloat($('close_pct').value)||0,amt=parseFloat($('amt').value)||0,lev=getLev();
  const eff=Math.max(mr,cp*1.5),fee=amt*lev*0.001,net=amt*lev*(eff-cp)/100-fee;
  const n=(net>=0?'+':'-')+'$'+Math.abs(net).toFixed(2);
  const ws=parseFloat($('win_sec').value)||10,wt=fmtDur(ws);
  $('winTxt').textContent='= '+wt;
  $('effRange').textContent='→ Asli Min Range = '+eff.toFixed(3)+'% (kam se kam 1.5 x Close %)';
  $('liveInfo').textContent='High pe LONG | Low pe SHORT | Target = Entry ± (Range - '+cp+'%) | Fee $'+fee.toFixed(2)+' | Min Range '+eff.toFixed(3)+'% ('+wt+' me)';
  const st=$('stratTxt');
  st.textContent='Pichhle '+wt+' ka live High/Low. LONG = High pe, SHORT = Low pe. Target = Entry ± (Range − '+cp+'%). Sabse chhoti range par Net lagbhag '+n+' (Fee $'+fee.toFixed(2)+' ke baad).';
  st.style.color=net>=0?'var(--up)':'var(--down)';
}
function showApplied(st){
  if(!st)return;updateEff();
  const a=$('applyStatus');
  a.textContent='✅ Server par apply hui ('+new Date().toLocaleTimeString()+'): Lev '+st.leverage+'x | Amount $'+st.amount+' | Close '+st.close_pct+'% | Min Range '+st.min_range_pct+'%';
  a.style.color='var(--up)';
}
async function syncSettings(){
  try{
    const r=await fetch('/api/get_settings');const d=await r.json();
    const m={amt:'amount',tp:'tp',sl:'sl',trail:'trail',auto_pct:'auto_pct',auto_coin:'auto_coin',close_pct:'close_pct',min_range_pct:'min_range_pct',win_sec:'win_sec',max_spread:'max_spread',tol_pct:'tol_pct'};
    for(const id in m){if(d[m[id]]!==undefined)$(id).value=d[m[id]];}
    $('max_spread').value=Number(d.max_spread).toFixed(4);
    $('auto').value=d.auto?'1':'0';
    $('autoTxt').textContent=d.auto?'AUTO ON':'AUTO OFF';$('autoTxt').style.color=d.auto?'var(--up)':'var(--down)';
    setLev(d.leverage||20);
    cur=d.auto_coin||cur;renderCoins();showApplied(d);
  }catch(e){}
  updateEff();
}

/* ---------- chart ---------- */
function sizeCanvas(){
  const cv=$('c'),w=Math.max(280,Math.floor(cv.parentElement.clientWidth)),h=Math.round(Math.min(500,Math.max(310,w*0.5)));
  const dpr=window.devicePixelRatio||1;
  cv.style.width=w+'px';cv.style.height=h+'px';cv.width=Math.round(w*dpr);cv.height=Math.round(h*dpr);
  G.W=w;G.H=h;G.dpr=dpr;
}
function rrect(x,px,py,w,h,r){x.beginPath();x.moveTo(px+r,py);x.arcTo(px+w,py,px+w,py+h,r);x.arcTo(px+w,py+h,px,py+h,r);x.arcTo(px,py+h,px,py,r);x.arcTo(px,py,px+w,py,r);x.closePath();}
function updateOhlc(i){
  const c=lastCandles[i];if(!c){$('ohlc').innerHTML='';return;}
  const chg=c.open?(c.close-c.open)/c.open*100:0,f=axisFmt,sym=unit==='usdt'?'$':'₹';
  $('ohlc').innerHTML='<span class="t">'+fmtT(c.time)+'</span><span>O <b>'+f(c.open)+'</b></span><span>H <b>'+f(c.high)+'</b></span><span>L <b>'+f(c.low)+'</b></span><span>C <b>'+f(c.close)+'</b></span><span class="'+(chg>=0?'up':'dn')+'">'+(chg>=0?'+':'')+chg.toFixed(2)+'%</span><span>('+sym+')</span>';
}
function drawChart(){
  const cv=$('c');if(!G.W)sizeCanvas();
  const x=cv.getContext('2d');x.setTransform(G.dpr,0,0,G.dpr,0,0);x.clearRect(0,0,G.W,G.H);
  const css=getComputedStyle(document.documentElement);
  const UP=css.getPropertyValue('--up').trim()||'#22c55e',DN=css.getPropertyValue('--down').trim()||'#f43f5e';
  const GRID=css.getPropertyValue('--grid').trim(),AX=css.getPropertyValue('--axis').trim(),INK=css.getPropertyValue('--ink').trim();
  const n=lastCandles.length;
  if(!n){x.fillStyle=AX;x.font='13px system-ui';x.textAlign='center';x.fillText((candleErr?'Candles error: '+candleErr:'Candles load ho rahi hain...'),G.W/2,G.H/2);x.textAlign='left';return;}

  /* 1) price scale (INR) - candles + live price, aur wo lines jo paas hain */
  let lo=Infinity,hi=-Infinity;
  lastCandles.forEach(c=>{if(c.low<lo)lo=c.low;if(c.high>hi)hi=c.high;});
  if(lastPrice>0){lo=Math.min(lo,lastPrice);hi=Math.max(hi,lastPrice);}
  const R=(hi-lo)||hi*0.002||1;
  const defs=lines?LV.filter(v=>lines[v.k]>0):[];
  const near=p=>p>lo-R&&p<hi+R;
  defs.forEach(v=>{const p=lines[v.k];if(near(p)){lo=Math.min(lo,p);hi=Math.max(hi,p);}});
  hLines.forEach(p=>{if(near(p)){lo=Math.min(lo,p);hi=Math.max(hi,p);}});
  const mg=Math.max(hi-lo,R)*0.07;lo-=mg;hi+=mg;

  const P=G.pad,y0=P.t,y1=G.H-P.b,yOf=p=>y0+(hi-p)/(hi-lo)*(y1-y0);

  /* 2) right-axis tags (lines ke label) */
  const tags=[];
  defs.forEach(v=>tags.push({t:v.n+' '+axisFmt(lines[v.k]),c:v.c,p:lines[v.k],fg:'#0b1020'}));
  hLines.forEach(p=>tags.push({t:'H '+axisFmt(p),c:'#a78bfa',p:p,fg:'#0b1020'}));
  if(lastPrice>0)tags.push({t:axisFmt(lastPrice),c:'#6366f1',p:lastPrice,fg:'#ffffff',live:true});
  tags.forEach(t=>{t.off=t.p>hi?-1:(t.p<lo?1:0);t.ly=t.off<0?y0+8:(t.off>0?y1-8:yOf(t.p));if(t.off)t.t=(t.off<0?'▲ ':'▼ ')+t.t;});
  x.font='600 11px ui-sans-serif,system-ui,sans-serif';
  let maxW=0;tags.forEach(t=>{t.w=x.measureText(t.t).width+12;if(t.w>maxW)maxW=t.w;});
  P.r=Math.max(64,Math.min(Math.ceil(maxW)+8,Math.floor(G.W*0.36)));
  const x0=P.l,x1=G.W-P.r,step=(x1-x0)/n,xOf=i=>x0+step*(i+0.5);
  G.g={x0,x1,y0,y1,step,n};G.sc={lo,hi};
  tags.sort((a,b)=>a.ly-b.ly);
  const gap=17;
  tags.forEach((t,i)=>{t.y=t.ly;if(i&&t.y-tags[i-1].y<gap)t.y=tags[i-1].y+gap;});
  for(let i=tags.length-1;i>=0;i--){const lim=(i===tags.length-1)?y1-6:tags[i+1].y-gap;if(tags[i].y>lim)tags[i].y=lim;}

  /* 3) grid + price labels */
  x.lineWidth=1;x.font='11px ui-sans-serif,system-ui,sans-serif';x.textBaseline='middle';x.textAlign='left';
  for(let r=0;r<=6;r++){
    const p=hi-(hi-lo)*r/6,y=Math.round(yOf(p))+0.5;
    x.strokeStyle=GRID;x.beginPath();x.moveTo(x0,y);x.lineTo(x1,y);x.stroke();
    if(tags.some(t=>Math.abs(t.y-y)<9))continue;
    x.fillStyle=AX;x.fillText(axisFmt(p),x1+8,y);
  }
  /* time axis */
  x.textAlign='center';x.textBaseline='top';x.fillStyle=AX;
  const every=Math.max(1,Math.ceil((x.measureText(fmtT(lastCandles[0].time)).width+30)/step));
  for(let i=n-1;i>=0;i-=every){
    const px=Math.round(xOf(i))+0.5;if(px<x0+24||px>x1-14)continue;
    x.strokeStyle=GRID;x.beginPath();x.moveTo(px,y0);x.lineTo(px,y1);x.stroke();
    x.fillStyle=AX;x.fillText(fmtT(lastCandles[i].time),px,y1+6);
  }

  /* 4) plot area (clip) */
  x.save();x.beginPath();x.rect(x0,y0,x1-x0,y1-y0);x.clip();
  if(lines&&lines.win_hi>0&&lines.win_lo>0){
    const a=yOf(lines.win_hi),b=yOf(lines.win_lo);x.fillStyle='rgba(251,191,36,.07)';x.fillRect(x0,Math.min(a,b),x1-x0,Math.abs(b-a));
  }
  const hline=(p,col,dash,w)=>{const y=Math.round(yOf(p))+0.5;x.strokeStyle=col;x.lineWidth=w;x.setLineDash(dash);x.beginPath();x.moveTo(x0,y);x.lineTo(x1,y);x.stroke();x.setLineDash([]);x.lineWidth=1;};
  defs.forEach(v=>{const p=lines[v.k];if(p>=lo&&p<=hi)hline(p,v.c,v.dash,v.w);});
  hLines.forEach(p=>{if(p>=lo&&p<=hi)hline(p,'#a78bfa',[6,4],1);});
  vLines.forEach(t=>{const i=lastCandles.findIndex(c=>c.time===t);if(i<0)return;const px=Math.round(xOf(i))+0.5;x.strokeStyle='#f59e0b';x.setLineDash([6,4]);x.beginPath();x.moveTo(px,y0);x.lineTo(px,y1);x.stroke();x.setLineDash([]);});

  /* candles - har candle ka center = x0 + step*(i+0.5), wick/body pixel-aligned */
  let bw=Math.max(1,Math.min(18,Math.floor(step*0.7)));if(bw>2&&bw%2===0)bw-=1;
  lastCandles.forEach((c,i)=>{
    const px=Math.round(xOf(i))+0.5,up=c.close>=c.open,col=up?UP:DN;
    x.strokeStyle=col;x.fillStyle=col;x.lineWidth=1;
    x.beginPath();x.moveTo(px,Math.round(yOf(c.high)));x.lineTo(px,Math.round(yOf(c.low)));x.stroke();
    const yo=yOf(c.open),yc=yOf(c.close),top=Math.round(Math.min(yo,yc)),h=Math.max(1,Math.round(Math.abs(yc-yo)));
    x.fillRect(Math.floor(px-bw/2),top,bw,h);
  });
  /* live price line + live candle marker */
  if(lastPrice>0&&lastPrice>=lo&&lastPrice<=hi){
    hline(lastPrice,'#6366f1',[4,3],1);
    const lx=xOf(n-1),ly=yOf(lastPrice);x.fillStyle='#6366f1';x.beginPath();x.arc(lx,ly,3.5,0,6.283);x.fill();
    x.strokeStyle='#6366f1';x.globalAlpha=.4;x.beginPath();x.arc(lx,ly,7,0,6.283);x.stroke();x.globalAlpha=1;
  }
  /* crosshair */
  if(G.hoverI>=0){
    const px=Math.round(xOf(G.hoverI))+0.5;x.strokeStyle=AX;x.globalAlpha=.6;x.setLineDash([3,3]);
    x.beginPath();x.moveTo(px,y0);x.lineTo(px,y1);x.stroke();
    if(G.hoverY!==null){x.beginPath();x.moveTo(x0,G.hoverY);x.lineTo(x1,G.hoverY);x.stroke();}
    x.setLineDash([]);x.globalAlpha=1;
  }
  x.restore();

  /* 5) right-axis pills */
  x.textAlign='left';x.textBaseline='middle';x.font='600 11px ui-sans-serif,system-ui,sans-serif';
  tags.forEach(t=>{
    const w=Math.min(t.w,P.r-4);
    x.fillStyle=t.c;rrect(x,x1+2,t.y-8,w,16,4);x.fill();
    x.fillStyle=t.fg;x.fillText(t.t,x1+8,t.y+0.5);
  });
  if(G.hoverI>=0&&G.hoverY!==null){
    const hp=hi-(G.hoverY-y0)/(y1-y0)*(hi-lo),tx=axisFmt(hp),w=x.measureText(tx).width+12;
    x.fillStyle=INK;rrect(x,x1+2,G.hoverY-8,w,16,4);x.fill();
    x.fillStyle=css.getPropertyValue('--bg').trim()||'#000';x.fillText(tx,x1+8,G.hoverY+0.5);
  }
  updateOhlc(G.hoverI>=0?G.hoverI:n-1);
}
const cvEl=$('c');
cvEl.addEventListener('pointermove',e=>{
  const g=G.g;if(!g)return;const r=cvEl.getBoundingClientRect(),mx=e.clientX-r.left,my=e.clientY-r.top,i=Math.floor((mx-g.x0)/g.step);
  if(i<0||i>=g.n||my<g.y0||my>g.y1){if(G.hoverI!==-1){G.hoverI=-1;G.hoverY=null;drawChart();}return;}
  G.hoverI=i;G.hoverY=my;drawChart();
});
cvEl.addEventListener('pointerleave',()=>{if(G.hoverI!==-1){G.hoverI=-1;G.hoverY=null;drawChart();}});
cvEl.addEventListener('click',e=>{
  if(tool==='none'||!G.g||!lastCandles.length)return;
  const r=cvEl.getBoundingClientRect(),mx=e.clientX-r.left,my=e.clientY-r.top,g=G.g,sc=G.sc;
  if(tool==='h'){if(my<g.y0||my>g.y1)return;const p=sc.hi-(my-g.y0)/(g.y1-g.y0)*(sc.hi-sc.lo);hLines.push(p);toast('H-Line: '+usdP(toU(p))+' · '+inrP(toI(p)));}
  if(tool==='v'){const i=Math.max(0,Math.min(g.n-1,Math.floor((mx-g.x0)/g.step)));vLines.push(lastCandles[i].time);}
  drawChart();
});
window.addEventListener('resize',()=>{sizeCanvas();drawChart();});

function renderLevels(){
  const box=$('levels');if(!lines){box.innerHTML='';return;}
  box.innerHTML=LV.filter(v=>lines[v.k]>0).map(v=>{
    const p=lines[v.k],dist=lastPrice>0?(p-lastPrice)/lastPrice*100:0;
    return '<div class="lv" style="--c:'+v.c+'"><span class="lv-n">'+v.full+'</span><b>'+usdP(toU(p))+'</b><small>'+inrP(toI(p))+' · live se '+(dist>=0?'+':'')+dist.toFixed(2)+'%</small></div>';
  }).join('');
}
function renderTrades(){
  const t=tradesData,wins=t.filter(x=>x.net>0).length,tot=t.reduce((a,x)=>a+x.net,0);
  $('sumTrades').textContent=t.length;
  $('sumWin').textContent=t.length?('Win '+wins+' / Loss '+(t.length-wins)+' | '+(wins/t.length*100).toFixed(0)+'%'):'Abhi koi trade nahi';
  $('tradeSum').innerHTML='<span class="chip">Trades '+t.length+'/50</span><span class="chip '+(tot>=0?'up':'dn')+'">Total '+usdS(tot)+'</span><span class="chip">Win rate '+(t.length?(wins/t.length*100).toFixed(0):0)+'%</span>';
  if(!t.length){$('tbody').innerHTML='<tr><td colspan="9" class="empty">Abhi koi closed trade nahi</td></tr>';return;}
  $('tbody').innerHTML=t.map((x,i)=>{
    const when=new Date(x.close_t*1000).toLocaleString('en-IN',{day:'2-digit',month:'short',hour:'2-digit',minute:'2-digit',second:'2-digit',hour12:false});
    return '<tr class="'+(x.net>0?'win':'loss')+'"><td>'+(i+1)+'</td>'
     +'<td>'+when+'<small>'+fmtDur(x.close_t-x.open_t)+' chala</small></td>'
     +'<td><b>'+esc(x.coin)+'</b> <span class="'+(x.side==='LONG'?'up':'dn')+'"><b>'+x.side+'</b></span><small>'+(x.auto?'AUTO':'MANUAL')+'</small></td>'
     +'<td>'+x.lev+'x</td><td>'+usd(x.amount)+'<small>size '+usd(x.amount*x.lev)+'</small></td>'
     +'<td>'+usdP(x.entry_usdt)+'<small>'+inrP(x.entry_inr)+'</small></td>'
     +'<td>'+usdP(x.exit_usdt)+'<small>'+inrP(x.exit_inr)+'</small></td>'
     +'<td class="'+(x.net>0?'up':'dn')+'"><b>'+usdS(x.net)+'</b><small>'+(x.pct>=0?'+':'')+x.pct+'% price | fee '+usd(x.fee)+'</small></td>'
     +'<td><span class="tag '+x.tag+'" title="'+esc(x.reason)+'">'+x.tag+'</span></td></tr>';
  }).join('');
}

/* ---------- data polling ---------- */
let fdSeq=0;
async function fetchData(){
  const seq=++fdSeq;
  try{
    const r=await fetch('/api/data?coin='+cur+'&interval='+tf);const d=await r.json();
    if(seq!==fdSeq)return;
    lastCandles=d.candles||[];lastPrice=d.price_usdt;rate=d.rate||rate;rateOk=d.rate_ok;lines=d.lines;curPos=d.pos_obj;curEntry=d.entry;candleErr=d.candle_err||'';tradesData=d.trades||[];
    $('p').textContent=cur+' '+usdP(d.price_usdt);
    $('pInr').textContent=inrP(d.price_inr)+(d.src&&d.src!=='CoinSwitch Futures'?'  ⚠️ ['+d.src+']':'');
    const pc=$('pCh');pc.textContent=cur+'USDT Futures | 24h '+d.position+' ('+(d.change>=0?'+':'')+d.change+'%)';pc.className=d.change>=0?'up':'dn';
    $('bal').textContent=usd(d.balance);$('balInr').textContent='≈ '+inr2(d.balance*d.rate);
    $('locked').textContent=usd(d.locked);$('equity').textContent='Total equity '+usd(d.balance+d.locked);
    $('pos').textContent=d.pos_msg;$('diag').textContent=d.diag||'';$('trailInfo').textContent=d.trail_msg;
    const bd=$('posBadge');
    if(d.pos_obj){bd.textContent=d.pos_obj.side+' '+d.pos_obj.coin+' '+d.pos_obj.lev+'x';bd.className='badge '+(d.pos_obj.side==='LONG'?'long':'short');}
    else{bd.textContent='No Position';bd.className='badge';}
    const pe=$('pnl');pe.textContent=usdS(d.live_pnl);pe.className=d.live_pnl>=0?'up':'dn';
    $('pnlPct').textContent=d.pos_obj?('Price move '+d.live_pct+'% | Gross '+usdS(d.live_gross)):'Koi open trade nahi';
    $('h').innerHTML=d.history.map(x=>'<div class="'+(x.includes('Net -')?'loss':x.includes('Net +')?'win':'')+'">'+esc(x)+'</div>').join('');
    $('streakInfo').textContent=d.streak_msg||'';
    renderLevels();renderTrades();drawChart();updatePreview();
  }catch(e){}
}
let lastTick=0,lastTickCoin='',lastPid=0,multiPid=false;
async function fetchPrice(){
  const age=$('tb_age');
  try{
    const r=await fetch('/api/price');const d=await r.json();
    const el=$('tb_price');
    if(d.rate>0)rate=d.rate;
    if(d.price>0){
      if(lastTickCoin===d.coin&&lastTick){el.style.color=d.price>lastTick?'var(--up)':(d.price<lastTick?'var(--down)':'');}
      lastTick=d.price;lastTickCoin=d.coin;
      el.textContent=d.coin+' '+usdP(d.price_usdt);$('tb_price_inr').textContent=inrP(d.price_inr);
      /* chart ki live candle har second update */
      if(d.coin===cur&&lastCandles.length){
        const lc=lastCandles[lastCandles.length-1];lc.close=d.price;if(d.price>lc.high)lc.high=d.price;if(d.price<lc.low)lc.low=d.price;lastPrice=d.price;drawChart();
      }
    }else{el.textContent=d.coin+' $ --';$('tb_price_inr').textContent='₹ --';}
    const c=$('tb_ch');c.textContent='24h '+(d.ch24>=0?'+':'')+d.ch24+'%';c.style.color=d.ch24>=0?'var(--up)':'var(--down)';
    const pn=$('tb_pnl');
    if(d.side){pn.textContent=d.side+' Net '+usdS(d.net)+' ('+d.pct+'%)';pn.style.color=d.net>=0?'var(--up)':'var(--down)';}
    else{pn.textContent='No Position';pn.style.color='';}
    $('tb_wallet').textContent='Wallet '+usd(d.balance)+' | Locked '+usd(d.locked);
    $('tb_rate').textContent='1 USDT = '+inr2(d.rate)+(d.rate_ok?'':' (approx)');
    const qq=d.quote,tq=$('tb_quote');
    if(qq&&qq.bid>0){tq.textContent='Bid '+usdP(toU(qq.bid))+' ('+inrP(toI(qq.bid))+') | Ask '+usdP(toU(qq.ask))+' ('+inrP(toI(qq.ask))+') | Spread '+(qq.spread===null?'-':qq.spread.toFixed(4)+'%');}
    else if(qq){tq.textContent='Bid/Ask nahi mila, sirf Last '+usdP(qq.last);}else{tq.textContent='';}
    $('tb_feed').textContent=d.bot?('Futures ✓'+d.bot.ok+' ✗'+d.bot.fail+' ⛔'+d.bot.wide+' ⚡'+d.bot.glitch):'';
    const stale=(d.age===null||d.age>10);
    age.textContent=d.age===null?'⚠️ bot ko abhi tak price nahi mila':(stale?'⚠️ bot data '+Math.round(d.age)+'s purana':'');
    if(!stale&&d.bot&&d.bot.loop_age!==null&&d.bot.loop_age>15&&d.bot.src!=='thread'){age.textContent='⚠️ bot thread atka hai - abhi sirf page khula hone par chal raha hai';}
    const w=d.win,tw=$('tb_win'),f=$('tb_fill');
    if(w&&!stale){
      const pc=w.need>0?Math.min(100,w.move/w.need*100):0;
      tw.textContent='⏱ Pichhle '+fmtDur(w.sec)+' me move: '+w.move.toFixed(3)+'% / chahiye '+w.need.toFixed(3)+'% ('+Math.round(pc)+'%) | High se '+w.d_hi.toFixed(3)+'%, Low se '+w.d_lo.toFixed(3)+'% door | '+w.n+' readings'+(w.warm?'':' | 🔥 warm-up '+fmtDur(w.have)+'/'+fmtDur(w.sec));
      f.style.width=pc+'%';
    }else{tw.textContent='⏱ Window move abhi nahi mil raha (bot ko price chahiye)';f.style.width='0%';}
    const bi=d.bot;if(bi){if(lastPid&&lastPid!==bi.pid)multiPid=true;lastPid=bi.pid;}
    const bs=bi?('🤖 Bot thread '+(bi.alive?'chal raha':'BAND')+' | loops '+bi.loops+' | last loop '+(bi.loop_age===null?'-':bi.loop_age+'s pehle')+' | pid '+bi.pid+(bi.src?' | tick: '+bi.src:'')+(bi.err?' | err: '+bi.err:'')):'';
    const dg=(d.diag||'')+((stale||!d.diag)&&bs?'  ['+bs+']':'')+(multiPid?'  ⚠️ Server me 1 se zyada worker chal rahe hain - Start Command me --workers 1 karo':'');
    $('tb_diag').textContent=dg;const dd=$('diag');if(dd)dd.textContent=dg;
  }catch(e){age.textContent='⚠️ server se connection nahi';}
}
renderCoins();
syncSettings().then(()=>{sizeCanvas();fetchData();});
setInterval(fetchData,5000);setInterval(fetchPrice,1000);fetchPrice();
</script>
</body>
</html>
"""

@app.route("/")
def home(): return HTML.replace("__VER__", VERSION)

@app.before_request
def _watchdog():
    ensure_bot()

@app.after_request
def no_cache(resp):
    # Mobile Chrome purana page/data cache na kare - Ctrl+F5 ki zaroorat nahi
    resp.headers["Cache-Control"] = "no-store, max-age=0"
    return resp

@app.route("/api/settings")
def settings():
    # Sirf wahi fields update hongi jo request me aayi hain; ek galat field baaki ko nahi rokegi
    casts = {"leverage":lambda v:int(float(v)), "amount":float, "tp":float, "sl":float, "trail":float,
             "auto_pct":float, "close_pct":float, "min_range_pct":float, "win_sec":lambda v:int(float(v)), "tol_pct":float, "max_spread":float}
    for k, fn in casts.items():
        if k in request.args:
            try: STATE["settings"][k] = fn(request.args.get(k))
            except Exception: pass
    S = STATE["settings"]
    S["leverage"] = max(LEV_MIN, min(LEV_MAX, int(S.get("leverage", 20))))     # 1x - 150x
    S["amount"] = max(1.0, float(S.get("amount", 100)))
    S["win_sec"] = max(WIN_MIN, min(WIN_MAX, int(S.get("win_sec", 10))))
    S["tol_pct"] = max(0.0, min(1.0, float(S.get("tol_pct", 0.02))))
    S["max_spread"] = max(0.0, min(5.0, float(S.get("max_spread", 0.15))))
    if "auto" in request.args: S["auto"] = request.args.get("auto")=="1"
    if "auto_coin" in request.args: S["auto_coin"] = request.args.get("auto_coin")
    return jsonify({"ok":True, "settings":S})

@app.route("/api/get_settings")
def get_settings():
    return jsonify(STATE["settings"])

@app.route("/api/tick")
def api_tick():
    # Bahar se ping (UptimeRobot etc.) ke liye: ek tick chalata hai
    maybe_tick("ping")
    return jsonify({"ok": True, "tick_age": round(time.time() - STATE["tick_time"], 1) if STATE.get("tick_time") else None})

@app.route("/api/quotes")
def api_quotes():
    # Kachche readings: last / bid / ask (debugging). Dekho ki 'last' bid aur ask ke beech uchhal raha hai ya nahi
    rows = [{"t": round(t, 1), "last": l, "bid": b, "ask": a, "spread_pct": round((a - b) / ((a + b) / 2) * 100, 4) if b > 0 and a >= b else None} for (t, l, b, a) in list(QUOTES)[-40:]]
    return jsonify(rows)

@app.route("/health")
def health():
    return "ok"

def rate_ok():
    u = STATE["usdt_inr"]
    return bool(u.get("ok")) and time.time() - u.get("ok_t", 0) < 300

@app.route("/api/price")
def api_price():
    # Top bar har 1 sec me ise padhta hai. Bot thread atka ho to yahin se tick chala dete hain
    maybe_tick("page")
    with LOCK:
        pos = STATE["pos"]
        coin = pos["coin"] if pos else STATE["settings"].get("auto_coin", "BTC")
        price = STATE["last_price"] if STATE.get("last_coin") == coin else 0
        net = pct = None
        if pos and price > 0:
            pct, _, net = calc_pnl(pos, price)
        age = (time.time() - STATE["tick_time"]) if STATE.get("tick_time") else None
        return jsonify({"coin": coin, "price": round(price, 6), "price_usdt": round(price, 6), "price_inr": round(price * usdt_rate(), 4),
                        "rate": round(usdt_rate(), 4), "rate_ok": rate_ok(),
                        "ch24": round(STATE.get("last_ch24", 0), 2),
                        "side": pos["side"] if pos else None, "net": net, "pct": pct,
                        "balance": round(STATE["balance_usdt"], 2), "locked": round(STATE["locked_usdt"], 2),
                        "age": None if age is None else round(age, 1),
                        "diag": STATE.get("diag", ""), "win": STATE.get("win_info"), "quote": STATE.get("quote"),
                        "bot": {"alive": bool(BOT["thread"] and BOT["thread"].is_alive()), "loops": BOT["loops"],
                                "loop_age": round(time.time() - BOT["last_loop"], 1) if BOT["last_loop"] else None,
                                "err": BOT["err"], "ok": BOT["ok"], "fail": BOT["fail"], "wide": BOT["wide"], "glitch": BOT["glitch"], "pid": os.getpid(), "src": STATE.get("tick_src", "")}})

@app.route("/api/reset")
def reset():
    with LOCK:
        STATE["balance_usdt"]=1000.0; STATE["locked_usdt"]=0.0; STATE["pos"]=None; STATE["history"]=[]; STATE["trades"]=[]; STATE["streak"]=[]; STATE["plan"]=[]
    return jsonify({"ok":True})

@app.route("/api/trade")
def trade():
    coin=request.args.get("coin","BTC"); side=request.args.get("side","LONG")
    price_px,_ = get_live_price(coin, allow_fallback=False)
    if price_px==0: return jsonify({"msg":"CoinSwitch se live price nahi mila - thodi der baad try karo"})
    if side=="CLOSE":
        with LOCK:
            if not STATE["pos"]: return jsonify({"msg":"Koi trade khula nahi hai"})
            close_pos("MANUAL BAND", price_px)
            return jsonify({"msg":f"Trade band! Wallet ab ${STATE['balance_usdt']:,.2f}"})
    with LOCK:
        if STATE["pos"]: return jsonify({"msg":f"Pehle {STATE['pos']['coin']} {STATE['pos']['side']} band karo"})
        if open_pos(coin, side, price_px, auto=False):
            return jsonify({"msg":f"{coin} {side} {STATE['pos']['lev']}x lag gaya @ {px(STATE['pos']['entry_px'])}"})
    return jsonify({"msg":"Trade nahi lag paya - wallet me USDT kam hai ya pichhla trade abhi band hua hai (2 sec ruko)"})

@app.route("/api/data")
def api():
    coin=request.args.get("coin","BTC")
    interval=request.args.get("interval","1m")
    price_px, ch24, candles = get_data_coin(coin, interval)
    live_p, live_ch = get_live_price(coin)
    if live_p>0: price_px = live_p; ch24 = live_ch
    candles = [{"time":c["time"],"open":round(c["open"],6),"high":round(c["high"],6),"low":round(c["low"],6),"close":round(c["close"],6)} for c in candles]
    # network call LOCK ke bahar (bot thread ko na rokein)
    pos_coin = STATE["pos"]["coin"] if STATE["pos"] else None
    curr_p = get_live_price(pos_coin, allow_fallback=False)[0] if pos_coin else 0
    live_pct, live_gross, live_pnl = 0, 0, 0
    pos_msg = "No Position"
    trail_msg = "Trailing: -"
    pos_obj = None
    entry_px = 0
    lines = None
    with LOCK:
        s = STATE["settings"]
        pos = STATE["pos"]
        if pos:
            curr = curr_p if curr_p>0 else (STATE["last_price"] if STATE.get("last_coin")==pos["coin"] and STATE["last_price"]>0 else price_px)
            cp = s["close_pct"]
            off = pos["entry_px"] * (cp/100)
            rng = pos["c_high"] - pos["c_low"]
            target = None
            if not pos.get("auto"):
                trail_msg = f"Trailing: Manual trade - range target nahi, sirf TP/SL/Trail | Peak {px(pos['peak'])} Low {px(pos['trough'])}"
            elif pos["side"]=="LONG":
                target = pos["entry_px"] + (rng - off)
                trail_msg = f"Trailing: High {px(pos['peak'])} | Entry Window High {px(pos['c_high'])} Low {px(pos['c_low'])} | Close Target = Entry + (Range - {cp}%) = {px(target)}"
            else:
                target = pos["entry_px"] - (rng - off)
                trail_msg = f"Trailing: Low {px(pos['trough'])} | Entry Window High {px(pos['c_high'])} Low {px(pos['c_low'])} | Close Target = Entry - (Range - {cp}%) = {px(target)}"
            live_pct, live_gross, live_pnl = calc_pnl(pos, curr)
            size = pos["amount"] * pos["lev"]
            pos_msg = f"Open: {pos['coin']} {pos['side']} @ {px(pos['entry_px'])} | Margin ${pos['amount']:,.2f} × {pos['lev']}x = Size ${size:,.2f} | Fee ${size*FEE_RATE:.2f}"
            pos_obj = {"side": pos["side"], "coin": pos["coin"], "lev": pos["lev"], "amount": pos["amount"]}
            entry_px = pos["entry_px"]
            if pos["coin"] == coin:
                e = pos["entry_px"]; long_ = pos["side"]=="LONG"
                lines = {"entry": e,
                         "tp": e*(1+s["tp"]/100) if long_ else e*(1-s["tp"]/100),
                         "sl": e*(1-s["sl"]/100) if long_ else e*(1+s["sl"]/100),
                         "liq": liq_price(pos),
                         "target": target if (target and target > 0) else 0,
                         "win_hi": pos["c_high"], "win_lo": pos["c_low"]}
        else:
            wi = STATE.get("win_info")
            if wi and wi.get("hi") and STATE.get("tick_coin")==coin:
                lines = {"win_hi": wi["hi"], "win_lo": wi["lo"]}
        trades = list(STATE["trades"])
        history = list(STATE["history"])
        bal, locked = STATE["balance_usdt"], STATE["locked_usdt"]
        streak_msg = streak_text()
        diag = STATE.get("diag","Bot ka pehla check abhi baaki hai")
    pos_sig = "UP 🟢" if ch24>=0 else "DOWN 🔴"
    return jsonify({"price":round(price_px,6),"price_usdt":round(price_px,6),"price_inr":round(price_px*usdt_rate(),4),"candle_err":CANDLE_ERR["v"],"rate":round(usdt_rate(),4),"rate_ok":rate_ok(),
                    "change":round(ch24,2),"position":pos_sig,"candles":candles,"history":history,"trades":trades,
                    "balance":round(bal,2),"locked":round(locked,2),"pos_msg":pos_msg,"trail_msg":trail_msg,
                    "live_pnl":live_pnl,"live_gross":live_gross,"live_pct":live_pct,"pos_obj":pos_obj,"entry":entry_px,
                    "lines":lines,"src":PRICE_SRC["v"],"streak_msg":streak_msg,"diag":diag})

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=int(os.environ.get("PORT",10000)))
