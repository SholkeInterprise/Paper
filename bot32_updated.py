import requests
from flask import Flask, jsonify, render_template_string, request
import os, time, threading
from urllib.parse import unquote_plus
try:
    from cryptography.hazmat.primitives.asymmetric import ed25519   # CoinSwitch Ed25519 signing
except Exception:
    ed25519 = None

VERSION = "v13 tick-filter | CoinSwitch | breakout"   # top bar me dikhta hai: isse pata chalta hai naya code load hua ya nahi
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
    "balance_inr": 10000.0,
    "locked_inr": 0.0,
    "pos": None,
    "history": [],
    "settings": {"auto": True, "leverage": 20, "amount": 1000, "tp": 1.0, "sl": 0.5, "trail": 0.5, "auto_pct": 0.5, "auto_coin": "BTC", "close_pct": 0.1, "min_range_pct": 0.25, "win_sec": 10, "tol_pct": 0.02, "max_spread": 0.15},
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

def get_quote(coin):
    """CoinSwitch se last, bid, ask. Bid/ask order book se, last/24h ticker se. Kuch na mile to None."""
    bid = ask = 0.0; derr = None
    try: bid, ask = cs_depth(coin)
    except Exception as e: derr = e
    depth_ok = bid > 0 and ask >= bid
    try:
        tk = cs_ticker(coin, max_age=15 if depth_ok else 0)
    except Exception:
        tk = None
        if not depth_ok: raise (derr or RuntimeError("CoinSwitch se price nahi mila"))
    last = _num(tk.get("lastPrice")) if tk else 0.0
    ch24 = _num(tk.get("percentageChange")) if tk else 0.0
    if not depth_ok and tk:
        bid = _num(tk.get("bidPrice")); ask = _num(tk.get("askPrice"))
    if last <= 0 and bid > 0 and ask >= bid: last = (bid + ask) / 2
    if last <= 0: return None
    return {"last": last, "bid": bid, "ask": ask, "ch24": ch24, "n": 1}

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
            PRICE_SRC["v"] = "CoinSwitch"
            pr = (q["bid"] + q["ask"]) / 2 if quote_ok(q) else q["last"]
            return pr, q["ch24"]
    except Exception:
        pass
    return 0, 0

def get_data_coin(coin, interval="1m"):
    """Chart ke liye candles (CoinSwitch). Candles fail ho to chart khali, bot par koi asar nahi."""
    price_inr, ch24 = get_live_price(coin)
    candles_inr = []
    try:
        mins = CS_INTERVAL.get(interval, 1)
        ck = (coin, mins); hit = CANDLE_CACHE.get(ck)
        if hit and time.time() - hit[0] < 3:
            raw = hit[1]
        else:
            end = int(time.time() * 1000); start = end - mins * 60 * 1000 * 60
            js = cs_get("/trade/api/v2/candles", {"exchange": CS_EXCHANGE, "symbol": f"{coin}/INR", "interval": mins,
                                                  "start_time": start, "end_time": end}, timeout=8)
            raw = (js.get("data") if isinstance(js, dict) else js) or []
            CANDLE_CACHE[ck] = (time.time(), raw)
        for k in raw:
            ts = int(float(k.get("start_time", 0))); ts = int(ts / 1000) if ts > 10000000000 else ts
            candles_inr.append({"time": ts, "open": float(k["o"]), "high": float(k["h"]), "low": float(k["l"]), "close": float(k["c"])})
        candles_inr = sorted(candles_inr, key=lambda x: x["time"])[-50:]
        if not candles_inr: raise Exception("no candles")
        if price_inr == 0: price_inr = candles_inr[-1]["close"]
        last = candles_inr[-1]
        last["close"] = price_inr
        if price_inr > last["high"]: last["high"] = price_inr
        if price_inr < last["low"]: last["low"] = price_inr
        return price_inr, ch24, candles_inr
    except Exception:
        return price_inr, ch24, []

def calc_pnl(pos, curr_inr):
    if not pos: return 0, 0, 0
    pct = ((curr_inr - pos["entry_inr"]) / pos["entry_inr"] * 100) if pos["side"]=="LONG" else ((pos["entry_inr"] - curr_inr) / pos["entry_inr"] * 100)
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

def close_pos(reason, curr_inr):
    pos = STATE["pos"]
    if not pos: return
    curr_inr = fill_price(pos["coin"], "SELL" if pos["side"] == "LONG" else "BUY", curr_inr)   # LONG bid par band, SHORT ask par
    pct, gross, net = calc_pnl(pos, curr_inr)
    fee = pos["amount"] * pos["lev"] * 0.001
    STATE["locked_inr"] -= pos["amount"]
    STATE["balance_inr"] += pos["amount"] + net
    STATE["history"].insert(0, f"{pos['coin']} {pos['side']} {reason} @ ₹{curr_inr:,.2f} | Gross ₹{gross:.2f} - Fee ₹{fee:.2f} = Net ₹{net:.2f} ({pct}%) | Lev {pos['lev']}x | Window High ₹{pos.get('c_high',0):,.2f} Low ₹{pos.get('c_low',0):,.2f}")
    STATE["history"] = STATE["history"][:30]
    update_streak(pos, net)
    STATE["pos"] = None
    STATE["last_close_time"] = time.time()

def open_pos(coin, side, entry_inr, auto=False, c_low=0, c_high=0):
    s = STATE["settings"]
    if STATE["pos"]: return False
    if STATE["balance_inr"] < s["amount"]: return False
    if time.time() - STATE["last_close_time"] < 2: return False
    sp = current_spread(coin)
    forced = bool(auto and STATE["plan"])
    if forced:                      # signal ki timing wahi, side streak rule wali
        side = STATE["plan"][0]
    entry_inr = fill_price(coin, "BUY" if side == "LONG" else "SELL", entry_inr)   # LONG ask par, SHORT bid par
    STATE["balance_inr"] -= s["amount"]
    STATE["locked_inr"] += s["amount"]
    STATE["pos"] = {"coin":coin,"side":side,"entry_inr":entry_inr,"amount":s["amount"],"lev":s["leverage"],"time":time.time(),"auto":auto,"peak":entry_inr,"trough":entry_inr,"c_low":c_low,"c_high":c_high,"candle_time":0,"forced":forced}
    if forced:
        STATE["plan"].pop(0)
    STATE["history"].insert(0, f"{coin} {side} {'STREAK-RULE' if forced else 'HIGH-LOW' if auto else 'MANUAL'} Open @ ₹{entry_inr:,.2f} | Amt ₹{s['amount']} Lev {s['leverage']}x" + (f" | Spread {sp:.3f}%" if sp is not None else ""))
    return True

def check_trade_logic(coin, price_inr, candles=None):
    with LOCK:
        _check_trade_logic(coin, price_inr, candles)

WIN_MIN, WIN_MAX = 10, 3600     # time window: 10 sec se 60 min
TICK_KEEP = WIN_MAX + 5         # itne sec tak ke live ticks yaad rakhte hain

def fmt_dur(sec):
    sec = int(round(sec))
    if sec < 60: return f"{sec}s"
    m, s = divmod(sec, 60)
    if m < 60: return f"{m}m" + (f"{s}s" if s else "")
    h, m = divmod(m, 60)
    return f"{h}h" + (f"{m}m" if m else "")

def _check_trade_logic(coin, price_inr, candles=None):
    s = STATE["settings"]
    now = time.time()
    # Live readings: coin badle to purane ticks hata do
    if STATE.get("tick_coin") != coin:
        TICKS.clear(); STATE["tick_coin"] = coin
    TICKS.append((now, price_inr))
    while TICKS and now - TICKS[0][0] > TICK_KEEP: TICKS.popleft()
    # Time Window: pichhle win_sec seconds (10s - 60m) ka live High/Low
    win_sec = max(WIN_MIN, min(WIN_MAX, float(s.get("win_sec", 10))))
    win_t = [(t, pr) for (t, pr) in TICKS if now - t <= win_sec]
    win = [pr for (_, pr) in win_t]
    c_low = min(win); c_high = max(win)
    have = now - win_t[0][0]            # window me kitne sec ka data jama hai
    warm = have >= win_sec - 3          # window poora bhara hai? (bot abhi start hua ho to nahi)
    # Entry Tolerance = Price ka tol_pct % (default 0.02%)
    tol = price_inr * (s.get("tol_pct", 0.02) / 100)
    close_off = price_inr * (s.get("close_pct", 0.25) / 100)
    # --- Diagnostic: dashboard par dikhane ke liye ki trade kyon nahi khula
    candle_range = c_high - c_low
    min_range = price_inr * (s.get("min_range_pct", 0.40) / 100)
    try:
        eff_pct = max(s.get("min_range_pct", 0.40), s.get("close_pct", 0.25) * 1.5)
        rng_pct = candle_range / price_inr * 100
        d_hi = (c_high - price_inr) / price_inr * 100
        d_lo = (price_inr - c_low) / price_inr * 100
        tp_ = s.get("tol_pct", 0.02)
        wl = fmt_dur(win_sec)
        STATE["win_info"] = {"move": round(rng_pct, 3), "need": round(eff_pct, 3), "sec": win_sec, "n": len(win),
                             "d_hi": round(d_hi, 3), "d_lo": round(d_lo, 3), "have": round(have), "warm": warm}
        if STATE["pos"]:
            STATE["diag"] = "🔒 Trade khula hai - band hone ka intezaar"
        elif not s.get("auto", True):
            STATE["diag"] = "⛔ AUTO OFF hai - nayi entry nahi lagegi (manual LONG/SHORT chalega)"
        elif (current_spread(coin) is not None) and current_spread(coin) > s.get("max_spread", 0.15):
            STATE["diag"] = f"⛔ Spread {current_spread(coin):.3f}% hai, Max {s.get('max_spread', 0.15)}% se zyada - entry skip (asli order me ye nuksaan hota)"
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
            STATE["last_price"] = price_inr; STATE["last_time"] = time.time()
        if not s.get("auto", True): return _skip()
        _sp = current_spread(coin)
        if _sp is not None and _sp > s.get("max_spread", 0.15): return _skip()
        # Window poora bhara nahi (bot abhi start hua) - 60m ka window 2 min ke data par nahi chalna chahiye
        if not warm: return _skip()
        # Range chhota hai to skip - nahi to turant fee me band hoga
        if candle_range < min_range: return _skip()
        # Target tak jagah chahiye: Range - close_off, kam se kam close_off ka aadha
        if (c_high - c_low - close_off) < close_off * 0.5: return _skip()
        if price_inr >= (c_high - tol):
            # HIGH pe LONG (breakout upar)
            open_pos(coin, "LONG", price_inr, auto=True, c_low=c_low, c_high=c_high)
            return _skip()
        if price_inr <= (c_low + tol):
            # LOW pe SHORT (breakdown neeche)
            open_pos(coin, "SHORT", price_inr, auto=True, c_low=c_low, c_high=c_high)
            return _skip()
    STATE["last_price"] = price_inr; STATE["last_time"] = time.time()
    if STATE["pos"]:
        pos = STATE["pos"]
        curr = price_inr
        if pos["side"]=="LONG":
            if curr > pos["peak"]: pos["peak"]=curr
        else:
            if curr < pos["trough"]: pos["trough"]=curr
        live_pct, gross, net = calc_pnl(pos, curr)
        # Close Offset ko Entry wale Price se lock karo - baad me Price badle to Target na badle
        off = pos["entry_inr"] * (s.get("close_pct", 0.25) / 100)
        if pos.get("auto"):
            # Target = Entry se (Window Range - close%) utna move, trade ki disha me
            dist = (pos["c_high"] - pos["c_low"]) - off
            if pos["side"]=="LONG":
                target = pos["entry_inr"] + dist
                if curr >= target and (curr - pos["entry_inr"]) >= off * 0.5:
                    close_pos(f"CLOSE ✅ Target ₹{target:,.2f} (Entry + Range - {s.get('close_pct',0.25)}%) pe aaya", curr); return
            else:
                target = pos["entry_inr"] - dist
                if curr <= target and (pos["entry_inr"] - curr) >= off * 0.5:
                    close_pos(f"CLOSE ✅ Target ₹{target:,.2f} (Entry - Range + {s.get('close_pct',0.25)}%) pe aaya", curr); return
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
            # Chauda spread wala tick: bid/ask me uchhal hai, mid ka bhaav bharosemand nahi - window, entry, close kisi me use mat karo
            BOT["wide"] += 1
            STATE["diag"] = f"⛔ Spread {spread:.3f}% > Max {max_sp}% - ye tick ignore kiya (nakli uchhal se bachne ke liye)"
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

HTML = """
<meta name="viewport" content="width=device-width, initial-scale=1">
<style>
:root{--ink:#14213d;--mute:#64748b;--bg:#eef2f7;--card:#fff;--line:#d8dfea;--up:#15803d;--down:#c62f3b;--blue:#1d4ed8;--violet:#6d28d9;--amber:#b45309}
*{box-sizing:border-box}
html,body{max-width:100%;overflow-x:clip}
body{margin:0;padding:0 12px 40px;background:var(--bg);color:var(--ink);font:15px/1.5 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;text-align:center;font-variant-numeric:tabular-nums}
#topbar{position:sticky;top:0;z-index:50;background:#0f1b33;color:#fff;margin:0 -12px 16px;padding:10px 14px;display:flex;flex-wrap:wrap;gap:4px 16px;justify-content:center;align-items:center;font-weight:700;font-size:17px;border-bottom:3px solid #f59e0b}
#topbar .sm{font-size:13px;font-weight:400;color:#cbd5e1}
#tb_age{color:#fbbf24;font-size:12px}
.meter{flex-basis:100%;max-width:860px;margin:0 auto;text-align:left}
#tb_win{font-size:13px;color:#fbbf24}
.track{height:6px;background:#2c3a57;border-radius:6px;margin:4px 0;overflow:hidden}
#tb_fill{height:6px;width:0;background:#f59e0b;transition:width .4s}
#tb_quote{font-size:12px;color:#93c5fd;font-weight:400}
#tb_diag{font-size:12px;font-weight:400;color:#fde68a;word-break:break-word}
h1,h2,h3{margin:0}
.title{font-size:18px;line-height:1.35;max-width:860px;margin:0 auto 12px}
.row,.box,.panel{max-width:860px;margin:10px auto}
#p{font-size:clamp(22px,5.5vw,34px);line-height:1.2;margin:14px auto 4px}
#liveInfo{font-size:13px;color:var(--mute)}
.live{color:var(--down);font-weight:700;font-size:12px;animation:blink 1.4s infinite}
@keyframes blink{50%{opacity:.35}}
.box,.panel{background:var(--card);border:1px solid var(--line);border-radius:14px;padding:14px;text-align:left}
#bal{font-size:24px;color:var(--up)}
#locked{font-size:14px;font-weight:500;color:var(--amber)}
#pos{font-size:15px;margin-top:10px;padding-top:10px;border-top:1px solid var(--line)}
#trailInfo{font-size:13px;font-weight:400;color:var(--violet)}
#pnl{font-size:19px;margin-top:8px}
#diag{font-size:13px;color:var(--amber);margin-top:6px}
#streakInfo{margin-top:8px;padding:8px 10px;border-radius:8px;background:#f3efff;color:var(--violet);font-weight:600;font-size:13px}
button{font:600 14px system-ui,sans-serif;padding:9px 14px;margin:3px;border-radius:9px;border:1px solid var(--line);background:var(--card);color:var(--ink);cursor:pointer}
button:hover{filter:brightness(.94)}
button:active{transform:translateY(1px)}
:focus-visible{outline:3px solid #60a5fa;outline-offset:2px}
.long,.short,.close{color:#fff;border-color:transparent;font-size:15px;padding:12px 20px}
.long{background:var(--up)}.short{background:var(--down)}.close{background:var(--ink)}
.tf.active{background:var(--ink);color:#fff;border-color:var(--ink)}
.tool.active{background:var(--violet);color:#fff;border-color:var(--violet)}
.fields{display:grid;grid-template-columns:repeat(auto-fit,minmax(140px,1fr));gap:10px;margin:10px 0}
.fields label{display:flex;flex-direction:column;gap:3px;font-size:12px;font-weight:600;color:var(--mute)}
input,select{width:100%;padding:8px 10px;font:15px system-ui,sans-serif;color:var(--ink);background:#f8fafc;border:1px solid var(--line);border-radius:8px}
.on{color:var(--up);font-weight:700;font-size:13px}
.hlbox,.tpbox,.slbox{border-radius:10px;padding:10px 12px;margin-top:10px;border-left:4px solid}
.hlbox{background:#fffaf0;border-color:#f59e0b}
.tpbox{background:#f0fdf4;border-color:var(--up)}
.slbox{background:#fef2f2;border-color:var(--down)}
.note{font-size:12px;color:var(--mute);display:block}
#effRange,#winTxt{font-size:12px;color:var(--amber);font-weight:500}
#c{display:block;width:100%;max-width:860px;margin:10px auto;background:var(--card);border:1px solid var(--line);border-radius:12px;cursor:crosshair}
#h{max-width:860px;margin:8px auto;text-align:left}
#h div{background:var(--card);border:1px solid var(--line);border-left:4px solid var(--mute);border-radius:8px;padding:8px 10px;margin:6px 0;font-size:13px;word-break:break-word}
#h div.win{border-left-color:var(--up)}
#h div.loss{border-left-color:var(--down)}
@media (prefers-reduced-motion:reduce){ .live{animation:none} #tb_fill{transition:none} }
</style>
<div id="topbar"><span id="tb_price">Loading...</span><span class="sm">__VER__</span><span id="tb_ch" class="sm"></span><span id="tb_pnl" class="sm"></span><span id="tb_wallet" class="sm"></span><span id="tb_feed" class="sm"></span><span id="tb_age"></span>
<div class="meter"><div id="tb_win">⏱ Bot ke pehle price ka intezaar...</div>
<div class="track"><div id="tb_fill"></div></div>
<div id="tb_quote"></div>
<div id="tb_diag"></div></div></div>
<h2 class="title">🚀 Future Bot - CoinSwitch BREAKOUT (High pe LONG / Low pe SHORT) ✅ + Fee Cover + 24x7 AUTO 🤖</h2>
<div class="row"><button onclick="load('BTC')">BTC</button><button onclick="load('ETH')">ETH</button><button onclick="load('SOL')">SOL</button><button onclick="load('DOGE')">DOGE</button><button onclick="load('XRP')">XRP</button><button onclick="load('ADA')">ADA</button><button onclick="load('BNB')">BNB</button></div>
<h1 id="p">Loading...</h1>
<div class="row"><span class="live">● LIVE</span> <span id="liveInfo"></span></div>
<div class="panel">
<h2 id="bal">💰 Wallet: ₹10,000</h2>
<h3 id="locked">🔒 Locked: ₹0 | Total: ₹10,000</h3>
<h3 id="pos">No Position</h3>
<h3 id="trailInfo">Trailing: -</h3>
<h3 id="pnl">Live PnL: ₹0</h3>
<div id="diag"></div>
<div id="streakInfo">Streak: abhi koi nahi</div>
</div>
<div class="row"><button class="long" onclick="trade('LONG')">🟢 LONG Lagao</button><button class="short" onclick="trade('SHORT')">🔴 SHORT Lagao</button><button class="close" onclick="trade('CLOSE')">❌ Band Karo</button></div>
<div class="box"><b>⚙️ SETTING</b>
<div class="fields">
<label>Leverage (x)<select id="lev" onchange="saveSet()"><option>1</option><option>2</option><option>5</option><option selected>10</option><option>20</option></select></label>
<label>Amount ₹<input id="amt" type="number" value="1000" onchange="saveSet()"></label>
<label>TP %<input id="tp" type="number" value="1.0" step="0.1" onchange="saveSet()"></label>
<label>SL %<input id="sl" type="number" value="0.5" step="0.1" onchange="saveSet()"></label>
<label>Trail %<input id="trail" type="number" value="0.5" step="0.1" onchange="saveSet()"></label>
<label>🤖 Auto<select id="auto" onchange="saveSet()"><option value="1" selected>ON ✅</option><option value="0">OFF ❌</option></select></label>
<label>Auto coin<select id="auto_coin" onchange="saveSet()"><option>BTC</option><option>ETH</option><option>SOL</option><option>DOGE</option><option>XRP</option><option>ADA</option><option>BNB</option></select></label>
</div><input id="auto_pct" type="hidden" value="0.5">
<span id="autoTxt" class="on">AUTO ON</span>
<div class="hlbox"><b>⚡ HIGH-LOW BREAKOUT LOGIC - CoinSwitch live ticks</b>
<div class="fields">
<label>Close %<input id="close_pct" type="number" value="0.25" step="0.05" oninput="updateEff()" onchange="saveSet();updateEff()"></label>
<label>Min Move X %<input id="min_range_pct" type="number" value="0.40" step="0.05" oninput="updateEff()" onchange="saveSet();updateEff()"></label>
<label>Time Window (sec)<input id="win_sec" type="number" min="10" max="3600" step="1" value="10" oninput="updateEff()" onchange="saveSet();updateEff()"></label>
<label>Entry Tol %<input id="tol_pct" type="number" min="0" step="0.01" value="0.02" onchange="saveSet()"></label>
<label>Max Spread %<input id="max_spread" type="number" min="0" step="0.01" value="0.15" onchange="saveSet()"></label>
</div>
<span id="effRange"></span> <b id="winTxt"></b>
<span class="note">Window 10 sec se 3600 sec (60 min) tak. Min Move X% isi window ke andar pura hona chahiye. Bot restart ho to window dobara bharna padta hai (warm-up).</span>
<span class="note">🔁 Streak rule: lagatar 2 LONG win → agla SHORT, phir LONG. Lagatar 2 SHORT win → agla LONG, phir SHORT.</span>
<span id="stratTxt" style="font-size:13px"></span><br><b id="applyStatus" style="font-size:13px;color:#888">Setting abhi apply nahi hui</b>
</div>
<div id="tpPreview"></div>
</div>
<div class="row"><b>⏱️ Time frame</b><br><button class="tf active" id="tf-1m" onclick="setTF('1m')">1m</button><button class="tf" id="tf-5m" onclick="setTF('5m')">5m</button><button class="tf" id="tf-15m" onclick="setTF('15m')">15m</button><button class="tf" id="tf-1h" onclick="setTF('1h')">1h</button><button class="tf" id="tf-4h" onclick="setTF('4h')">4h</button><button class="tf" id="tf-1d" onclick="setTF('1d')">1D</button></div>
<div class="row"><b>📐 Line tool</b><br><button class="tool active" id="tool-none" onclick="setTool('none')">🖱️ Normal</button><button class="tool" id="tool-h" onclick="setTool('h')">➖ H-Line (Price)</button><button class="tool" id="tool-v" onclick="setTool('v')">➡️ V-Line (Time)</button><button class="tool" onclick="clearLines()">🗑️ Lines Clear</button></div>
<canvas id="c" width="860" height="340"></canvas>
<h3>📜 History</h3><div id="h"></div>
<div class="row"><button onclick="resetBal()">🔄 Wallet Reset ₹10,000</button></div>
<script>
let cur='BTC'; let tf='1m'; let tool='none'; let hLines=[]; let vLines=[]; let lastCandles=[]; let lastPrice=0; let curPos=null; let curEntry=0;
function setTF(t){tf=t;document.querySelectorAll('.tf').forEach(b=>b.classList.remove('active'));document.getElementById('tf-'+t).classList.add('active');fetchData();}
function setTool(t){tool=t;document.querySelectorAll('.tool').forEach(b=>b.classList.remove('active'));if(t!='none')document.getElementById('tool-'+t).classList.add('active');else document.getElementById('tool-none').classList.add('active');}
function clearLines(){hLines=[];vLines=[];drawChart();}
async function load(coin){cur=coin;document.getElementById('auto_coin').value=coin;saveSet();fetchData();}
async function saveSet(){let s={leverage:document.getElementById('lev').value,amount:document.getElementById('amt').value,tp:document.getElementById('tp').value,sl:document.getElementById('sl').value,trail:document.getElementById('trail').value,auto:document.getElementById('auto').value,auto_pct:document.getElementById('auto_pct').value,auto_coin:document.getElementById('auto_coin').value,close_pct:document.getElementById('close_pct').value,min_range_pct:document.getElementById('min_range_pct').value,win_sec:document.getElementById('win_sec').value,max_spread:document.getElementById('max_spread').value,tol_pct:document.getElementById('tol_pct').value};await fetch('/api/settings?leverage='+s.leverage+'&amount='+s.amount+'&tp='+s.tp+'&sl='+s.sl+'&trail='+s.trail+'&auto='+s.auto+'&auto_pct='+s.auto_pct+'&auto_coin='+s.auto_coin+'&close_pct='+s.close_pct+'&min_range_pct='+s.min_range_pct+'&win_sec='+s.win_sec+'&max_spread='+s.max_spread+'&tol_pct='+s.tol_pct).then(r=>r.json()).then(d=>showApplied(d.settings)).catch(()=>{let a=document.getElementById('applyStatus');a.innerText='❌ Server tak nahi pahunchi - setting apply NAHI hui';a.style.color='#dc2626';});document.getElementById('autoTxt').innerText=s.auto=='1'?'AUTO ON - High pe LONG | Low pe SHORT | Target Range - '+s.close_pct+'%':'AUTO OFF';updateTpSlPreview();}
async function trade(side){let r=await fetch('/api/trade?coin='+cur+'&side='+side);let d=await r.json();alert(d.msg);fetchData();}
async function resetBal(){await fetch('/api/reset');fetchData();}
function fmtINR(n){return '₹'+Number(n).toLocaleString('en-IN',{minimumFractionDigits:2, maximumFractionDigits:2});}
function fmtPrice(n){return Number(n).toLocaleString('en-IN',{minimumFractionDigits:2, maximumFractionDigits:2});}
function fmtDur(s){s=Math.round(s);if(s<60)return s+'s';let m=Math.floor(s/60),r=s%60;if(m<60)return m+'m'+(r?r+'s':'');let h=Math.floor(m/60);m=m%60;return h+'h'+(m?m+'m':'');}
function updateTpSlPreview(){
let tp=parseFloat(document.getElementById('tp').value)||0;let sl=parseFloat(document.getElementById('sl').value)||0;let lev=parseFloat(document.getElementById('lev').value)||10;let amt=parseFloat(document.getElementById('amt').value)||1000;let fee=amt*lev*0.001;let tpGross=amt*lev*tp/100;let slGross=amt*lev*sl/100;let tpNet=tpGross-fee;let slNet=-(slGross+fee);let basePrice=(curPos&&curEntry>0)?curEntry:lastPrice;let side=(curPos&&curPos.side)?curPos.side:'LONG';let tpPrice,slPrice;if(side=='LONG'){tpPrice=basePrice*(1+tp/100);slPrice=basePrice*(1-sl/100);}else{tpPrice=basePrice*(1-tp/100);slPrice=basePrice*(1+sl/100);}let baseLabel=(curPos&&curEntry>0)?('Entry ₹'+fmtPrice(basePrice)+' ('+side+') se'):('Live ₹'+fmtPrice(basePrice)+' pe '+side+' lagao to');let html='<div class="tpbox"><b>🎯 TP Preview - '+baseLabel+'</b><br>✅ TP '+tp+'% → Price <b>₹'+fmtPrice(tpPrice)+'</b> | Gross +₹'+tpGross.toFixed(2)+' - Fee ₹'+fee.toFixed(2)+' = Net <b style="color:green">+₹'+tpNet.toFixed(2)+'</b></div>';html+='<div class="slbox"><b>🛑 SL Preview - '+baseLabel+'</b><br>❌ SL '+sl+'% → Price <b>₹'+fmtPrice(slPrice)+'</b> | Gross -₹'+slGross.toFixed(2)+' - Fee ₹'+fee.toFixed(2)+' = Net <b style="color:red">₹'+slNet.toFixed(2)+'</b></div>';document.getElementById('tpPreview').innerHTML=html;}
function drawChart(){let cv=document.getElementById('c');let x=cv.getContext('2d');x.clearRect(0,0,860,340);if(!lastCandles.length)return;let allLow=[...lastCandles.map(a=>a.low),lastPrice];let allHigh=[...lastCandles.map(a=>a.high),lastPrice];let lo=Math.min(...allLow);let hi=Math.max(...allHigh);let rg=hi-lo||1;lo-=rg*0.08;hi+=rg*0.08;rg=hi-lo;let chartW=700;let w=chartW/lastCandles.length;let yOf=p=>10+((hi-p)/rg)*300;let xOf=i=>i*w+w/2;x.font='12px Arial';x.fillStyle='#666';x.strokeStyle='#eee';for(let i=0;i<=5;i++){let p=lo+(rg*i/5);let y=yOf(p);x.beginPath();x.moveTo(0,y);x.lineTo(chartW,y);x.stroke();x.fillText(fmtINR(p),708,y+4);}let yL=yOf(lastPrice);x.strokeStyle='#2563eb';x.setLineDash([4,3]);x.lineWidth=1;x.beginPath();x.moveTo(0,yL);x.lineTo(chartW,yL);x.stroke();x.setLineDash([]);x.lineWidth=1;hLines.forEach(p=>{let y=yOf(p);x.strokeStyle='#7c3aed';x.setLineDash([6,4]);x.lineWidth=1;x.beginPath();x.moveTo(0,y);x.lineTo(chartW,y);x.stroke();x.setLineDash([]);});vLines.forEach(idx=>{let px=xOf(idx);x.strokeStyle='#f59e0b';x.setLineDash([6,4]);x.lineWidth=1;x.beginPath();x.moveTo(px,0);x.lineTo(px,310);x.stroke();x.setLineDash([]);});lastCandles.forEach((c,i)=>{let px=xOf(i);let yH=yOf(c.high);let yL2=yOf(c.low);let yO=yOf(c.open);let yC=yOf(c.close);let isLast=(i==lastCandles.length-1);let g=c.close>=c.open;x.strokeStyle=g?'green':'red';x.fillStyle=g?'green':'red';x.beginPath();x.moveTo(px,yH);x.lineTo(px,yL2);x.stroke();let bw=isLast?10:7;x.fillRect(px-bw/2,Math.min(yO,yC),bw,Math.max(3,Math.abs(yC-yO)));if(isLast){x.strokeStyle='#000';x.lineWidth=2.5;x.setLineDash([]);x.strokeRect(px-bw/2-1,Math.min(yO,yC)-1,bw+2,Math.max(4,Math.abs(yC-yO))+2);x.lineWidth=1;x.fillStyle='#000';x.font='bold 11px Arial';x.fillText('● LIVE',px-18,Math.min(yO,yC)-6);x.font='12px Arial';}});x.fillStyle='#2563eb';x.fillRect(708,yL-10,142,20);x.fillStyle='#fff';x.fillText(fmtINR(lastPrice),712,yL+4);x.fillStyle='#666';hLines.forEach(p=>{let y=yOf(p);x.fillStyle='#7c3aed';x.fillRect(708,y-10,142,20);x.fillStyle='#fff';x.fillText(fmtINR(p),712,y+4);x.fillStyle='#666';});}
document.getElementById('c').addEventListener('click',function(e){if(tool=='none')return;let rect=this.getBoundingClientRect();let cx=(e.clientX-rect.left)*(860/rect.width);let cy=(e.clientY-rect.top)*(340/rect.height);if(!lastCandles.length)return;let lo=Math.min(...lastCandles.map(a=>a.low));let hi=Math.max(...lastCandles.map(a=>a.high));let rg=hi-lo||1;lo-=rg*0.08;hi+=rg*0.08;rg=hi-lo;if(tool=='h'){let price=hi-((cy-10)/300)*rg;hLines.push(price);alert('H-Line Price: ₹'+price.toFixed(2));}if(tool=='v'){let idx=Math.floor(cx/(700/lastCandles.length));vLines.push(idx);}drawChart();});
async function fetchData(){let r=await fetch('/api/data?coin='+cur+'&interval='+tf);let d=await r.json();lastCandles=d.candles;lastPrice=d.price_inr;curPos=d.pos_obj;curEntry=d.entry_inr;document.getElementById('p').innerText=(d.src&&d.src!=='CoinSwitch'?'⚠️ ['+d.src+'] ':'')+cur+' : ₹'+d.price_inr.toLocaleString('en-IN',{maximumFractionDigits:2})+' | '+d.position+' ('+d.change+'%)';document.getElementById('bal').innerText='💰 Available Wallet: ₹'+d.balance.toLocaleString('en-IN',{maximumFractionDigits:2});document.getElementById('locked').innerText='🔒 Locked: ₹'+d.locked.toLocaleString('en-IN',{maximumFractionDigits:2})+' | Total: ₹'+(d.balance+d.locked).toLocaleString('en-IN',{maximumFractionDigits:2});document.getElementById('pos').innerText=d.pos_msg;document.getElementById('diag').innerText=d.diag||'';document.getElementById('trailInfo').innerText=d.trail_msg;let p=document.getElementById('pnl');p.innerText='Live PnL Net (Fee kat ke): ₹'+d.live_pnl+' ('+d.live_pct+'%) | Gross ₹'+d.live_gross; p.style.color=d.live_pnl>=0?'green':'red';document.getElementById('h').innerHTML=d.history.map(x=>'<div class="'+(x.includes('Net ₹-')?'loss':x.includes('Net ₹')?'win':'')+'">'+x+'</div>').join('');document.getElementById('streakInfo').innerText=d.streak_msg||'';drawChart();updateTpSlPreview();}
function updateEff(){let mr=parseFloat(document.getElementById('min_range_pct').value)||0;let cp=parseFloat(document.getElementById('close_pct').value)||0;let amt=parseFloat(document.getElementById('amt').value)||0;let lev=parseFloat(document.getElementById('lev').value)||1;let eff=Math.max(mr,cp*1.5);let fee=amt*lev*0.001;let net=amt*lev*(eff-cp)/100-fee;let n=(net>=0?'+':'-')+'₹'+Math.abs(net).toFixed(2);let ws=parseFloat(document.getElementById('win_sec').value)||10;let wt=fmtDur(ws);document.getElementById('winTxt').innerText='= '+wt;document.getElementById('effRange').innerText='→ Asli Min Range = '+eff.toFixed(3)+'% (kam se kam 1.5 x Close %)';document.getElementById('liveInfo').innerText='High pe LONG | Low pe SHORT | Target = Entry ± (Range - '+cp+'%) | Fee ₹'+fee.toFixed(2)+' | Min Range '+eff.toFixed(3)+'% (Move '+wt+' me) | Kam Move Skip';let st=document.getElementById('stratTxt');st.innerText='Pichhle '+wt+' ka live High/Low (CoinSwitch). LONG = High pe khulega, Target = Entry + (Range - '+cp+'%). SHORT = Low pe khulega, Target = Entry - (Range - '+cp+'%). Asli Min Range '+eff.toFixed(3)+'% se kam move pe trade nahi khulega. Sabse chhoti range par Net lagbhag '+n+' (Fee ₹'+fee.toFixed(2)+' ke baad).';st.style.color=net>=0?'#166534':'#b91c1c';}
function showApplied(st){if(!st)return;updateEff();let a=document.getElementById('applyStatus');a.innerText='✅ Server par apply hui ('+new Date().toLocaleTimeString()+'): Close '+st.close_pct+'% | Min Range '+st.min_range_pct+'% | Asli Min '+Math.max(st.min_range_pct,st.close_pct*1.5).toFixed(3)+'%';a.style.color='#16a34a';}
async function syncSettings(){try{let r=await fetch('/api/get_settings');let d=await r.json();let m={lev:'leverage',amt:'amount',tp:'tp',sl:'sl',trail:'trail',auto_pct:'auto_pct',auto_coin:'auto_coin',close_pct:'close_pct',min_range_pct:'min_range_pct',win_sec:'win_sec',max_spread:'max_spread',tol_pct:'tol_pct'};for(let id in m){if(d[m[id]]!==undefined)document.getElementById(id).value=d[m[id]];}document.getElementById('auto').value=d.auto?'1':'0';cur=d.auto_coin||cur;showApplied(d);}catch(e){}updateEff();}
let lastTick=0,lastTickCoin='',lastPid=0,multiPid=false;
async function fetchPrice(){let age=document.getElementById('tb_age');try{let r=await fetch('/api/price');let d=await r.json();let el=document.getElementById('tb_price');if(d.price>0){if(lastTickCoin==d.coin&&lastTick){el.style.color=d.price>lastTick?'#4ade80':(d.price<lastTick?'#f87171':'#fff');}lastTick=d.price;lastTickCoin=d.coin;el.innerText=d.coin+' ₹'+fmtPrice(d.price);}else{el.innerText=d.coin+' ₹ --';}let c=document.getElementById('tb_ch');c.innerText='24h '+d.ch24+'%';c.style.color=d.ch24>=0?'#4ade80':'#f87171';let pn=document.getElementById('tb_pnl');if(d.side){pn.innerText=d.side+' Net ₹'+d.net+' ('+d.pct+'%)';pn.style.color=d.net>=0?'#4ade80':'#f87171';}else{pn.innerText='No Position';pn.style.color='#ddd';}document.getElementById('tb_wallet').innerText='Wallet ₹'+Number(d.balance).toLocaleString('en-IN')+' | Locked ₹'+Number(d.locked).toLocaleString('en-IN');let qq=d.quote;let tq=document.getElementById('tb_quote');if(qq&&qq.bid>0){tq.innerText='Bid ₹'+fmtPrice(qq.bid)+' | Ask ₹'+fmtPrice(qq.ask)+' | Spread '+(qq.spread===null?'-':qq.spread.toFixed(3)+'%')+' | Last ₹'+fmtPrice(qq.last)+(qq.n>1?' | ⚠️ ticker me '+qq.n+' entries':'');}else if(qq){tq.innerText='Bid/Ask nahi mila, sirf Last ₹'+fmtPrice(qq.last);}else{tq.innerText='';}document.getElementById('tb_feed').innerText=d.bot?('CoinSwitch ✓'+d.bot.ok+' ✗'+d.bot.fail+' ⛔'+d.bot.wide+' ⚡'+d.bot.glitch):'';let stale=(d.age===null||d.age>10);age.innerText=d.age===null?'⚠️ bot ko abhi tak price nahi mila':(stale?'⚠️ bot data '+Math.round(d.age)+'s purana':'');if(!stale&&d.bot&&d.bot.loop_age!==null&&d.bot.loop_age>15&&d.bot.src!=='thread'){age.innerText='⚠️ bot thread atka hai - abhi sirf page khula hone par chal raha hai';}let w=d.win;let tw=document.getElementById('tb_win');let f=document.getElementById('tb_fill');if(w&&!stale){let pc=w.need>0?Math.min(100,w.move/w.need*100):0;tw.innerText='⏱ Pichhle '+fmtDur(w.sec)+' me move: '+w.move.toFixed(3)+'% / chahiye '+w.need.toFixed(3)+'%  ('+Math.round(pc)+'%)  | High se '+w.d_hi.toFixed(3)+'% , Low se '+w.d_lo.toFixed(3)+'% door | '+w.n+' readings'+(w.warm?'':' | 🔥 warm-up '+fmtDur(w.have)+'/'+fmtDur(w.sec));f.style.width=pc+'%';f.style.background=pc>=100?'#22c55e':'#f59e0b';}else{tw.innerText='⏱ Window move abhi nahi mil raha (bot ko price chahiye)';f.style.width='0%';}let bi=d.bot;if(bi){if(lastPid&&lastPid!==bi.pid)multiPid=true;lastPid=bi.pid;}let bs=bi?('🤖 Bot thread '+(bi.alive?'chal raha':'BAND')+' | loops '+bi.loops+' | last loop '+(bi.loop_age===null?'-':bi.loop_age+'s pehle')+' | pid '+bi.pid+(bi.src?' | tick: '+bi.src:'')+(bi.err?' | err: '+bi.err:'')):'';let dg=(d.diag||'')+((stale||!d.diag)&&bs?'  ['+bs+']':'')+(multiPid?'  ⚠️ Server me 1 se zyada worker chal rahe hain - Start Command me --workers 1 karo':'');document.getElementById('tb_diag').innerText=dg;let dd=document.getElementById('diag');if(dd)dd.innerText=dg;}catch(e){age.innerText='⚠️ server se connection nahi';}}
syncSettings().then(()=>{fetchData();});setInterval(fetchData,5000);setInterval(fetchPrice,1000);fetchPrice();
</script>
"""

@app.route("/")
def home(): return render_template_string(HTML.replace("__VER__", VERSION))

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
    casts = {"leverage":int, "amount":float, "tp":float, "sl":float, "trail":float,
             "auto_pct":float, "close_pct":float, "min_range_pct":float, "win_sec":int, "tol_pct":float, "max_spread":float}
    for k, fn in casts.items():
        if k in request.args:
            try: STATE["settings"][k] = fn(request.args.get(k))
            except Exception: pass
    STATE["settings"]["win_sec"] = max(WIN_MIN, min(WIN_MAX, int(STATE["settings"].get("win_sec", 10))))
    STATE["settings"]["tol_pct"] = max(0.0, min(1.0, float(STATE["settings"].get("tol_pct", 0.02))))
    STATE["settings"]["max_spread"] = max(0.0, min(5.0, float(STATE["settings"].get("max_spread", 0.15))))
    if "auto" in request.args: STATE["settings"]["auto"] = request.args.get("auto")=="1"
    if "auto_coin" in request.args: STATE["settings"]["auto_coin"] = request.args.get("auto_coin")
    return jsonify({"ok":True, "settings":STATE["settings"]})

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
    rows = [{"t": round(t, 1), "last": l, "bid": b, "ask": a, "spread_pct": round((a - b) / ((a + b) / 2) * 100, 3) if b > 0 and a >= b else None} for (t, l, b, a) in list(QUOTES)[-40:]]
    return jsonify(rows)

@app.route("/health")
def health():
    return "ok"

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
        return jsonify({"coin": coin, "price": round(price, 2), "ch24": round(STATE.get("last_ch24", 0), 2),
                        "side": pos["side"] if pos else None, "net": net, "pct": pct,
                        "balance": round(STATE["balance_inr"], 2), "locked": round(STATE["locked_inr"], 2),
                        "age": None if age is None else round(age, 1),
                        "diag": STATE.get("diag", ""), "win": STATE.get("win_info"), "quote": STATE.get("quote"),
                        "bot": {"alive": bool(BOT["thread"] and BOT["thread"].is_alive()), "loops": BOT["loops"],
                                "loop_age": round(time.time() - BOT["last_loop"], 1) if BOT["last_loop"] else None,
                                "err": BOT["err"], "ok": BOT["ok"], "fail": BOT["fail"], "wide": BOT["wide"], "glitch": BOT["glitch"], "pid": os.getpid(), "src": STATE.get("tick_src", "")}})

@app.route("/api/reset")
def reset():
    with LOCK:
        STATE["balance_inr"]=10000.0; STATE["locked_inr"]=0.0; STATE["pos"]=None; STATE["history"]=[]; STATE["streak"]=[]; STATE["plan"]=[]
    return jsonify({"ok":True})

@app.route("/api/trade")
def trade():
    coin=request.args.get("coin","BTC"); side=request.args.get("side","LONG")
    interval=request.args.get("interval","1m")
    price_inr,_ = get_live_price(coin, allow_fallback=False)
    if price_inr==0: return jsonify({"msg":"CoinSwitch se live price nahi mila - thodi der baad try karo"})
    if side=="CLOSE":
        with LOCK:
            if not STATE["pos"]: return jsonify({"msg":"Koi trade khula nahi hai"})
            close_pos("MANUAL BAND", price_inr)
            return jsonify({"msg":f"Trade band! Wallet ab ₹{STATE['balance_inr']:.2f}"})
    with LOCK:
        if STATE["pos"]: return jsonify({"msg":f"Pehle {STATE['pos']['coin']} {STATE['pos']['side']} band karo"})
        if open_pos(coin, side, price_inr, auto=False):
            return jsonify({"msg":f"{coin} {side} lag gaya @ ₹{price_inr:,.2f}"})
    return jsonify({"msg":"Wallet me paisa kam hai!"})

@app.route("/api/data")
def api():
    coin=request.args.get("coin","BTC")
    interval=request.args.get("interval","1m")
    price_inr, ch24, candles = get_data_coin(coin, interval)
    live_p, live_ch = get_live_price(coin)
    if live_p>0: price_inr = live_p; ch24 = live_ch
    candles = [{"time":c["time"],"open":round(c["open"],2),"high":round(c["high"],2),"low":round(c["low"],2),"close":round(c["close"],2)} for c in candles]
    live_pct, live_gross, live_pnl = 0, 0, 0
    pos_msg = "No Position"
    trail_msg = "Trailing: -"
    pos_obj = None
    entry_inr = 0
    if STATE["pos"]:
        pos = STATE["pos"]
        curr_p, _ = get_live_price(pos["coin"], allow_fallback=False)
        curr = curr_p if curr_p>0 else (STATE["last_price"] if STATE.get("last_coin")==pos["coin"] and STATE["last_price"]>0 else price_inr)
        off = pos["entry_inr"] * (STATE["settings"]["close_pct"]/100)
        cp = STATE["settings"]["close_pct"]
        rng = pos["c_high"] - pos["c_low"]
        if not pos.get("auto"):
            trail_msg = f"Trailing: Manual trade - range target nahi, sirf TP/SL/Trail | Peak ₹{pos['peak']:,.2f} Low ₹{pos['trough']:,.2f}"
        elif pos["side"]=="LONG":
            tgt = pos["entry_inr"] + (rng - off)
            trail_msg = f"Trailing: High ₹{pos['peak']:,.2f} | Entry Window High ₹{pos['c_high']:,.2f} Low ₹{pos['c_low']:,.2f} | Close Target = Entry + (Range - {cp}%) = ₹{tgt:,.2f} | Window Range ₹{rng:,.2f}"
        else:
            tgt = pos["entry_inr"] - (rng - off)
            trail_msg = f"Trailing: Low ₹{pos['trough']:,.2f} | Entry Window High ₹{pos['c_high']:,.2f} Low ₹{pos['c_low']:,.2f} | Close Target = Entry - (Range - {cp}%) = ₹{tgt:,.2f} | Window Range ₹{rng:,.2f}"
        live_pct, live_gross, live_pnl = calc_pnl(pos, curr)
        pos_msg = f"Open: {pos['coin']} {pos['side']} @ ₹{pos['entry_inr']:,.2f} | Amt ₹{pos['amount']} Lev {pos['lev']}x | Fee ₹{pos['amount']*pos['lev']*0.001:.2f}"
        pos_obj = {"side": pos["side"], "coin": pos["coin"]}
        entry_inr = pos["entry_inr"]
    pos_sig = "24h UP 🟢" if ch24>=0 else "24h DOWN 🔴"
    return jsonify({"price_inr":round(price_inr,2),"change":round(ch24,2),"position":pos_sig,"candles":candles,"history":STATE["history"],"balance":round(STATE["balance_inr"],2),"locked":round(STATE["locked_inr"],2),"pos_msg":pos_msg,"trail_msg":trail_msg,"live_pnl":live_pnl,"live_gross":live_gross,"live_pct":live_pct,"pos_obj":pos_obj,"entry_inr":entry_inr,"src":PRICE_SRC["v"],"streak_msg":streak_text(),"diag":STATE.get("diag","Bot ka pehla check abhi baaki hai")})

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=int(os.environ.get("PORT",10000)))

