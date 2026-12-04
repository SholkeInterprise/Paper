"""CoinSwitch Futures V2 - PAPER TRADING Bot (Render-ready).

OPEN-skew strategy on 5m / 15m candles (with 1m candle range filter):
compares candle open vs High and Low, checks 1m range >= 0.1% (adjustable),
and enters LONG or SHORT based on which side's excursion from open is larger by skew_pct% (default 0.01% of live price).
Every order is SIMULATED on a virtual USDT wallet. This file has no order,
leverage-change or cancel API calls at all: it only READS market data (ticker,
klines, instrument info, USDT/INR rate), so it cannot place a real trade.

Simulated : taker fees, slippage, isolated-margin liquidation, SL/TP triggers,
            trailing stop, candle exit, daily risk guards.
Not simulated: order-book depth, funding fees, API latency, price wicks that
            happen between two 1.5s polls. Real results can differ.
"""
import os
import json
import time
import threading
import urllib.parse
import hmac
from decimal import Decimal, InvalidOperation, ROUND_DOWN, ROUND_HALF_UP, ROUND_CEILING, ROUND_FLOOR
from flask import Flask, jsonify, render_template_string, request, Response
import requests
from cryptography.hazmat.primitives.asymmetric import ed25519

BASE_URL = "https://coinswitch.co"
API_KEY = os.getenv("COINSWITCH_API_KEY", "").strip()
SECRET_KEY = os.getenv("COINSWITCH_SECRET_KEY", "").strip()

# Risk guards for auto mode (same as the live bot; tunable from Render env)
MAX_DAILY_LOSS_USDT = float(os.getenv("MAX_DAILY_LOSS_USDT", "5"))
MAX_TRADES_PER_DAY = int(os.getenv("MAX_TRADES_PER_DAY", "20"))
MAX_CONSEC_LOSSES = int(os.getenv("MAX_CONSEC_LOSSES", "3"))
AUTO_COOLDOWN_SEC = int(os.getenv("AUTO_COOLDOWN_SEC", "15"))
MAX_MARGIN_USDT = os.getenv("MAX_MARGIN_USDT", "50")
MIN_MARGIN_USDT = os.getenv("MIN_MARGIN_USDT", "1")
MIN_LEVERAGE = int(os.getenv("MIN_LEVERAGE", "1"))
MAX_LEVERAGE = int(os.getenv("MAX_LEVERAGE", "100"))
DEFAULT_LEVERAGE = int(os.getenv("DEFAULT_LEVERAGE", "10"))
DEFAULT_MARGIN_USDT = os.getenv("DEFAULT_MARGIN_USDT", "").strip() or MIN_MARGIN_USDT
USDT_INR_RATE_FALLBACK = os.getenv("USDT_INR_RATE", "").strip()

# Paper account / simulation assumptions
PAPER_START_BALANCE = float(os.getenv("PAPER_START_BALANCE", "100"))
PAPER_FEE_PCT = float(os.getenv("PAPER_FEE_PCT", "0.06"))              # taker fee per side, %
PAPER_SLIPPAGE_PCT = float(os.getenv("PAPER_SLIPPAGE_PCT", "0.01"))    # adverse slippage per fill, %
PAPER_MAINT_MARGIN_PCT = float(os.getenv("PAPER_MAINT_MARGIN_PCT", "0.5"))  # liquidation buffer, %
PAPER_STATE_FILE = os.getenv("PAPER_STATE_FILE", "/tmp/paper_state.json")

DASHBOARD_USER = os.getenv("DASHBOARD_USER", "admin")
DASHBOARD_PASSWORD = os.getenv("DASHBOARD_PASSWORD", "")

app = Flask(__name__)
HTTP = requests.Session()
COINS = ["BTC", "ETH", "SOL", "DOGE", "XRP", "ADA", "BNB"]
INTERVALS = {"1m": "1", "5m": "5", "15m": "15", "1h": "60", "4h": "240", "1d": "1440"}
LOCK = threading.RLock()
RATE = {"until": 0.0, "wait": 15.0}   # CoinSwitch 429 backoff state
INTERVAL_SECS = {"1m": 60, "5m": 300, "15m": 900, "1h": 3600, "4h": 14400, "1d": 86400}
TZ_OFFSET_MIN = int(os.getenv("TZ_OFFSET_MIN", "330"))   # 330 = IST (UTC+5:30)
TZ_LABEL = os.getenv("TZ_LABEL", "IST")

# Strategy defaults (can be changed on the dashboard; env only sets the starting values)
STRATEGY_TFS = ("5m", "15m")
_t = os.getenv("STRATEGY_TF", "5m").strip().lower()
DEFAULT_STRATEGY_TF = _t if _t in STRATEGY_TFS else "5m"
DEFAULT_MIN_1M_RANGE_PCT = float(os.getenv("MIN_1M_RANGE_PCT", "0.1"))     # 1m candle (High - Low) / Low * 100, in %
DEFAULT_SKEW_PCT = float(os.getenv("SKEW_PCT", "0.01"))                    # |up - down| / live price * 100, in %
DEFAULT_TP_NET_PCT = float(os.getenv("TP_NET_PCT", "0.5"))                 # net profit after both-side fees + slippage, % of position size


def now_ist(fmt="%Y-%m-%d %H:%M:%S"):
    return time.strftime(fmt, time.gmtime(time.time() + TZ_OFFSET_MIN * 60))


# heartbeat / error counters shown on the dashboard, and keys of cached data that was served stale
HB = {"loop": 0.0, "ok": 0.0, "err": 0, "err_day": "", "last_err": "", "last_err_t": 0.0,
      "in_error": False, "err_since": 0.0}
STALE = {}


STATE = {
    "settings": {
        "auto": False,
        "leverage": max(MIN_LEVERAGE, min(MAX_LEVERAGE, DEFAULT_LEVERAGE)),
        "amount": float(DEFAULT_MARGIN_USDT),
        "sl": 0.5,             # 0.5% Stop Loss
        "min_1m_range_pct": DEFAULT_MIN_1M_RANGE_PCT, # 1m candle high vs low min diff 0.1% (adjustable)
        "auto_coin": "BTC",
        "one_trade_per_candle": True,
        "strategy_tf": DEFAULT_STRATEGY_TF,       # 5m / 15m candle open vs high/low
        "skew_pct": DEFAULT_SKEW_PCT,             # |up - down| >= 0.01% of live price (adjustable)
        "tp_net_pct": DEFAULT_TP_NET_PCT,         # exit at both-side fees + slippage + 0.5% of position size
    },
    "history": [],
    "last_price": 0.0,
    "last_time": 0.0,
    "last_close_time": 0.0,
    "traded_candle_ts": None,
    "last_error": None,
    "fx_error": None,
    "pos_meta": None,
    "risk": {"day": "", "trades": 0, "pnl": 0.0, "consec_losses": 0, "halted": None},
}


class CoinSwitchError(RuntimeError):
    pass


class CoinSwitchMarketData:
    """READ-ONLY CoinSwitch Futures V2 market-data client (no order endpoints exist here)."""

    def __init__(self, api_key, secret_hex):
        if not api_key or not secret_hex:
            raise CoinSwitchError("Render Environment Variables me COINSWITCH_API_KEY aur COINSWITCH_SECRET_KEY set karein.")
        try:
            seed = bytes.fromhex(secret_hex)
            if len(seed) != 32:
                raise ValueError("Secret key hex decode ke baad 32 bytes honi chahiye")
            self.private_key = ed25519.Ed25519PrivateKey.from_private_bytes(seed)
        except Exception as exc:
            raise CoinSwitchError(f"CoinSwitch secret key format invalid: {exc}")
        self.api_key = api_key

    def request(self, method, path, params=None, body=None):
        if time.time() < RATE["until"]:
            raise CoinSwitchError(f"CoinSwitch HTTP 429: rate-limit backoff, {int(RATE['until'] - time.time()) + 1}s baad dobara koshish")
        method = method.upper()
        if params:
            query = urllib.parse.urlencode(params)
            path += ("&" if "?" in path else "?") + query
        signed_path = urllib.parse.unquote_plus(path)
        epoch = str(int(time.time() * 1000))
        message = (method + signed_path + epoch).encode("utf-8")
        signature = self.private_key.sign(message).hex()
        headers = {
            "Content-Type": "application/json",
            "X-AUTH-APIKEY": self.api_key,
            "X-AUTH-SIGNATURE": signature,
            "X-AUTH-EPOCH": epoch,
        }
        resp = None
        for attempt in range(2):          # read-only calls: one quick retry on timeout / server error
            try:
                resp = HTTP.request(
                    method,
                    BASE_URL + signed_path,
                    headers=headers,
                    json=body if body is not None else None,
                    timeout=(3.5, 7),
                )
            except (requests.exceptions.Timeout, requests.exceptions.ConnectionError):
                if attempt == 0:
                    time.sleep(0.5)
                    continue
                raise
            if attempt == 0 and resp.status_code in (500, 502, 503, 504, 520, 521, 522, 523, 524):
                time.sleep(0.5)
                continue
            break
        try:
            data = resp.json()
        except Exception:
            data = {"raw": resp.text[:1000]}
        if resp.status_code == 429:
            RATE["until"] = time.time() + RATE["wait"]
            RATE["wait"] = min(RATE["wait"] * 2, 120.0)
        if not resp.ok:
            raise CoinSwitchError(f"CoinSwitch HTTP {resp.status_code}: {data}")
        if isinstance(data, dict) and data.get("error"):
            raise CoinSwitchError(str(data["error"]))
        RATE["wait"] = 15.0
        return data

    def usdt_inr_ticker(self):
        return self.request(
            "GET",
            "/trade/api/v2/24hr/ticker",
            {"exchange": "coinswitchx", "symbol": "USDT/INR"},
        )

    def ticker(self, symbol):
        return self.request(
            "GET",
            "/trade/api/v2/futures/ticker",
            {"exchange": "EXCHANGE_2", "symbol": symbol},
        )

    def klines(self, symbol, interval):
        return self.request(
            "GET",
            "/trade/api/v2/futures/klines",
            {"exchange": "EXCHANGE_2", "symbol": symbol, "interval": interval, "limit": 50},
        )

    def instruments(self):
        return self.request(
            "GET",
            "/trade/api/v2/futures/instrument_info",
            {"exchange": "EXCHANGE_2"},
        )


CLIENT = None
CLIENT_ERROR = None
try:
    CLIENT = CoinSwitchMarketData(API_KEY, SECRET_KEY)
except Exception as exc:
    CLIENT_ERROR = str(exc)


def unwrap(obj):
    return obj.get("data", obj) if isinstance(obj, dict) else obj


def D(value):
    try:
        return Decimal(str(value))
    except (InvalidOperation, TypeError):
        raise CoinSwitchError(f"Invalid number: {value}")


def find_num(obj, names):
    if isinstance(obj, dict):
        for key, val in obj.items():
            if key.lower() in names:
                try:
                    return Decimal(str(val))
                except Exception:
                    pass
        for val in obj.values():
            found = find_num(val, names)
            if found is not None:
                return found
    elif isinstance(obj, list):
        for val in obj:
            found = find_num(val, names)
            if found is not None:
                return found
    return None


def require_client():
    if CLIENT is None:
        raise CoinSwitchError(CLIENT_ERROR or "CoinSwitch API client unavailable")
    return CLIENT


def get_instrument(symbol):
    data = unwrap(cached_call("instruments", 600.0, lambda: require_client().instruments(), 86400.0))
    if isinstance(data, dict):
        item = data.get(symbol) or data.get(symbol.lower()) or data.get(symbol.upper())
        if item:
            return item
    raise CoinSwitchError(f"{symbol} ke liye CoinSwitch Futures V2 instrument info nahi mila.")


def get_usdt_inr_rate():
    try:
        raw = unwrap(require_client().usdt_inr_ticker())
        item = raw.get("USDT/INR", raw) if isinstance(raw, dict) else raw
        rate = find_num(item, {"lastprice", "last_price", "price"})
        if rate and rate > 0:
            return float(rate), "CoinSwitch spot ticker"
    except Exception as exc:
        STATE["fx_error"] = str(exc)[:300]
    if USDT_INR_RATE_FALLBACK:
        try:
            rate = float(D(USDT_INR_RATE_FALLBACK))
            if rate > 0:
                return rate, "Render USDT_INR_RATE fallback"
        except Exception:
            pass
    return 0.0, "INR conversion unavailable"


def get_price(coin):
    symbol = coin + "USDT"
    data = unwrap(require_client().ticker(symbol))
    p = find_num(data, {"last_price", "lastprice", "mark_price", "price", "index_price"})
    if p is None or p <= 0:
        raise CoinSwitchError(f"Ticker me valid price nahi mila: {data}")
    change = find_num(data, {"price_change_percent", "change_24_hour", "change_percent", "pricechangepercent"}) or Decimal("0")
    return float(p), float(change)


def get_candles(coin, interval="1m"):
    symbol = coin + "USDT"
    data = unwrap(require_client().klines(symbol, INTERVALS.get(interval, "1")))
    if isinstance(data, dict):
        data = data.get("candles", data.get("list", []))
    candles = []
    for c in data if isinstance(data, list) else []:
        try:
            ts = int(Decimal(str(c.get("start_time", c.get("time", 0)))))
            if ts > 10_000_000_000:
                ts //= 1000
            candles.append({
                "time": ts,
                "open": float(c.get("o", c.get("open"))),
                "high": float(c.get("h", c.get("high"))),
                "low": float(c.get("l", c.get("low"))),
                "close": float(c.get("c", c.get("close"))),
            })
        except Exception:
            continue
    candles.sort(key=lambda x: x["time"])
    return candles


def record(msg):
    STATE["history"].insert(0, now_ist() + " " + TZ_LABEL + " | " + str(msg)[:700])
    del STATE["history"][100:]


def round_step(value, step):
    value, step = D(value), D(step)
    if step <= 0:
        raise CoinSwitchError("Exchange quantity/price step invalid")
    return (value / step).to_integral_value(rounding=ROUND_DOWN) * step


def tick_step(info):
    precision = int(info.get("price_precision", 2))
    tick = D(info.get("tick_size", "1"))
    return tick * (Decimal(10) ** (-precision))


_CACHE = {}
_TICKS = {}
LAST_LOG = {"key": None, "t": 0.0}


def cached_call(key, ttl, fn, max_stale=0.0):
    """Return a cached value younger than ttl; otherwise call fn(). If fn fails, serve a value
    no older than ttl+max_stale (display use only) and mark it stale, else re-raise."""
    now = time.time()
    hit = _CACHE.get(key)
    if hit and now - hit[0] <= ttl:
        return hit[1]
    try:
        val = fn()
    except Exception:
        if hit and now - hit[0] <= ttl + max_stale:
            STALE[key] = time.time()
            return hit[1]
        raise
    _CACHE[key] = (time.time(), val)
    STALE.pop(key, None)
    return val


def price_cached(coin, ttl=2.0, max_stale=0.0):
    return cached_call("price:" + coin, ttl, lambda: get_price(coin), max_stale)


def candles_cached(coin, interval="1m", max_stale=0.0):
    """Klines are re-fetched every 20s, and immediately when a new candle period starts."""
    step = INTERVAL_SECS.get(interval, 60)
    key = "candles:" + coin + ":" + interval
    now = time.time()
    bucket = int(now // step)
    hit = _CACHE.get(key)
    if hit and now - hit[0] <= 20.0 and hit[2] == bucket:
        return [dict(c) for c in hit[1]]
    try:
        candles = get_candles(coin, interval)
    except Exception:
        if hit and now - hit[0] <= 20.0 + max_stale:
            STALE[key] = time.time()
            return [dict(c) for c in hit[1]]
        raise
    _CACHE[key] = (time.time(), candles, bucket)
    STALE.pop(key, None)
    return [dict(c) for c in candles]


def live_candles(coin, interval, price, max_stale=0.0):
    """Cached klines with the live price merged in. We also track our own tick open/high/low for the
    current candle (any interval), so its range is not lost between two kline refreshes, and a candle the
    exchange has not published yet is built from live ticks."""
    candles = candles_cached(coin, interval, max_stale)
    if price <= 0:
        return candles
    step = INTERVAL_SECS.get(interval, 60)
    now = time.time()
    current = bool(candles) and now < candles[-1]["time"] + step
    start = candles[-1]["time"] if current else int(now // step) * step
    key = (coin, interval)
    tk = _TICKS.get(key)
    if not tk or tk["start"] != start:
        tk = {"start": start, "open": price, "high": price, "low": price}
        _TICKS[key] = tk
    tk["high"] = max(tk["high"], price)
    tk["low"] = min(tk["low"], price)
    if current:
        last = candles[-1]
        last["close"] = price
        last["high"] = max(last["high"], tk["high"])
        last["low"] = min(last["low"], tk["low"])
    else:
        candles.append({"time": start, "open": tk["open"], "high": tk["high"], "low": tk["low"], "close": price})
    return candles


def fx_cached():
    """Last known USDT/INR rate without any network call (0.0 if unknown)."""
    hit = _CACHE.get("fx")
    try:
        return float(hit[1][0]) if hit else 0.0
    except Exception:
        return 0.0


def fx_rate():
    """USDT/INR rate, refreshed at most once a minute."""
    try:
        rate, _src = cached_call("fx", 60.0, get_usdt_inr_rate, 3600.0)
        return float(rate or 0.0)
    except Exception:
        return 0.0


def inr_fmt(x, dec=2):
    """Indian digit grouping: 6173401.2 -> ₹61,73,401.20"""
    x = float(x)
    neg = x < 0
    whole, _, frac = f"{abs(x):.{dec}f}".partition(".")
    if len(whole) > 3:
        head, tail, parts = whole[:-3], whole[-3:], []
        while len(head) > 2:
            parts.insert(0, head[-2:])
            head = head[:-2]
        if head:
            parts.insert(0, head)
        whole = ",".join(parts + [tail])
    return ("-" if neg else "") + "₹" + whole + ("." + frac if dec else "")


def px(usdt, dec=2):
    r = fx_cached()
    return inr_fmt(float(usdt) * r, dec) if r > 0 else f"{float(usdt):,.{dec}f} USDT"


def px_both(usdt):
    r = fx_cached()
    return f"{inr_fmt(float(usdt) * r)} ({float(usdt):.4f} USDT)" if r > 0 else f"{float(usdt):.4f} USDT"


def dist(usdt):
    r = fx_cached()
    return inr_fmt(float(usdt) * r) if r > 0 else f"{float(usdt):.2f} USDT"


def money(usdt):
    r = fx_cached()
    return f"{inr_fmt(float(usdt) * r)} ({float(usdt):+.4f} USDT)" if r > 0 else f"{float(usdt):+.4f} USDT"


def set_diag(coin, text):
    STATE["auto_diag"] = {"coin": coin, "t": time.time(), "text": text}


def net_tp_price(side, entry, qty, fee_open, net_pct):
    """Price at which closing leaves a NET profit of net_pct% of the position size, AFTER the entry fee,
    the exit fee and the exit slippage (entry slippage is already inside `entry`)."""
    f = PAPER_FEE_PCT / 100.0
    sl_ = PAPER_SLIPPAGE_PCT / 100.0
    target = qty * entry * net_pct / 100.0
    if side == "LONG":
        return (qty * entry + fee_open + target) / (qty * (1.0 - sl_) * (1.0 - f))
    return (qty * entry - fee_open - target) / (qty * (1.0 + sl_) * (1.0 + f))


def net_tp_move_pct(net_pct):
    """Price move (in %) the net-profit TP needs, per side, for the dashboard preview."""
    f = PAPER_FEE_PCT / 100.0
    return {
        "long": (net_tp_price("LONG", 1.0, 1.0, f, net_pct) - 1.0) * 100.0,
        "short": (1.0 - net_tp_price("SHORT", 1.0, 1.0, f, net_pct)) * 100.0,
    }


def tp_to_tick(side, value, info):
    """Round the TP to the tick in the direction that never reduces the profit."""
    if not info:
        return float(value)
    try:
        tick = tick_step(info)
        mode = ROUND_CEILING if side == "LONG" else ROUND_FLOOR
        return float((D(value) / tick).to_integral_value(rounding=mode) * tick)
    except Exception:
        return float(value)


PAPER = {
    "start": PAPER_START_BALANCE, "cash": PAPER_START_BALANCE, "positions": {}, "trades": [],
    "fees": 0.0, "peak": PAPER_START_BALANCE, "max_dd": 0.0, "created": time.time(),
}
MARK = {}
MARK_TS = {}
BG_THREAD = None
BOT_STATUS = "not started"


def bot_status_text():
    if BG_THREAD is not None and BG_THREAD.is_alive():
        return "running"
    if BG_THREAD is not None:
        return "worker thread stopped (Render logs dekhein)"
    return BOT_STATUS


BG_PID = None
START_LOCK = threading.Lock()


def background_guard():
    """Runs the worker loop and records the reason if it ever dies."""
    try:
        background_bot()
    except BaseException as exc:
        import traceback
        traceback.print_exc()
        STATE["worker_death"] = repr(exc)[:300]
        record("WORKER DIED: " + repr(exc)[:200])


def ensure_worker():
    """Start (or restart) the background worker in THIS process. Called at import and on every request,
    so it also recovers when gunicorn forked after import (threads do not survive a fork)."""
    global BG_THREAD, BG_PID, BOT_STATUS
    if CLIENT is None or not DASHBOARD_PASSWORD:
        return
    if BG_THREAD is not None and BG_THREAD.is_alive():
        return
    with START_LOCK:
        if BG_THREAD is not None and BG_THREAD.is_alive():
            return
        restarted = BG_THREAD is not None
        why = ""
        if restarted:
            if BG_PID != os.getpid():
                why = "process fork ke baad (gunicorn preload/fork)"
            else:
                why = "thread mar gaya: " + str(STATE.get("worker_death"))
        BG_THREAD = threading.Thread(target=background_guard, daemon=True, name="paper-bot-worker")
        BG_THREAD.start()
        BG_PID = os.getpid()
        BOT_STATUS = "running"
        if restarted:
            record("Background worker restart hua - " + why)
            print("[paper-bot] worker restarted:", why, flush=True)


def paper_save():
    try:
        payload = {
            "paper": PAPER, "risk": STATE["risk"], "pos_meta": STATE["pos_meta"],
            "traded_candle_ts": STATE["traded_candle_ts"], "last_close_time": STATE["last_close_time"],
        }
        tmp = PAPER_STATE_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(payload, f)
        os.replace(tmp, PAPER_STATE_FILE)
    except Exception as exc:
        STATE["last_error"] = "paper state save failed: " + str(exc)[:200]


def paper_load():
    try:
        if not os.path.exists(PAPER_STATE_FILE):
            return
        with open(PAPER_STATE_FILE, encoding="utf-8") as f:
            data = json.load(f)
        PAPER.update(data.get("paper", {}))
        STATE["risk"].update(data.get("risk", {}))
        STATE["pos_meta"] = data.get("pos_meta")
        STATE["traded_candle_ts"] = data.get("traded_candle_ts")
        STATE["last_close_time"] = data.get("last_close_time", 0.0)
        record("Paper state restored from " + PAPER_STATE_FILE)
    except Exception as exc:
        STATE["last_error"] = "paper state load failed: " + str(exc)[:200]


def set_mark(coin, price):
    MARK[coin] = float(price)
    MARK_TS[coin] = time.time()


def mark_price(coin, max_age=5.0):
    if coin in MARK and time.time() - MARK_TS.get(coin, 0.0) <= max_age:
        return MARK[coin]
    price, _ = price_cached(coin, 1.0)
    set_mark(coin, price)
    return price


def paper_upnl(p, price):
    if p["side"] == "LONG":
        return (price - p["entry"]) * p["qty"]
    return (p["entry"] - price) * p["qty"]


def paper_equity():
    eq = PAPER["cash"]
    for coin, p in PAPER["positions"].items():
        eq += p["margin"] + paper_upnl(p, MARK.get(coin, p["entry"]))
    return eq


def paper_touch_equity():
    eq = paper_equity()
    if eq > PAPER["peak"]:
        PAPER["peak"] = eq
    if PAPER["peak"] > 0:
        dd = (PAPER["peak"] - eq) / PAPER["peak"] * 100.0
        if dd > PAPER["max_dd"]:
            PAPER["max_dd"] = dd


def wallet_balances():
    with LOCK:
        locked = sum(p["margin"] for p in PAPER["positions"].values())
        return {
            "total": paper_equity(),
            "available": PAPER["cash"],
            "blocked": locked,
            "source": "PAPER simulated wallet",
        }


def get_position(coin):
    """Paper position in the same shape the live exchange used, so the strategy code is unchanged."""
    with LOCK:
        p = PAPER["positions"].get(coin)
        if not p:
            return None
        mark = MARK.get(coin, p["entry"])
        return {
            "symbol": coin + "USDT", "status": "OPEN", "position_size": p["qty"],
            "position_side": p["side"], "avg_entry_price": p["entry"],
            "unrealised_pnl": round(paper_upnl(p, mark), 8), "position_margin": p["margin"],
            "leverage": p["leverage"], "liquidation_price": round(p["liq"], 6),
            "stop_loss": p["sl"], "take_profit": p["tp"],
        }


def instrument_or_empty(symbol):
    try:
        return get_instrument(symbol)
    except Exception as exc:
        record(f"WARN: instrument info unavailable for {symbol}, default sizing used: {exc}")
        return {}


def to_tick(value, info):
    if not info:
        return float(value)
    try:
        tick = tick_step(info)
        return float((D(value) / tick).to_integral_value(rounding=ROUND_HALF_UP) * tick)
    except Exception:
        return float(value)


def open_paper(coin, side, margin, leverage, auto=False, candle_low=0.0, candle_high=0.0, candle_ts=None):
    margin = D(margin)
    min_margin = D(MIN_MARGIN_USDT)
    if margin < min_margin:
        raise CoinSwitchError(f"Margin kam se kam {min_margin} USDT hona chahiye.")
    if margin > D(MAX_MARGIN_USDT):
        raise CoinSwitchError(f"Per-trade margin {D(MAX_MARGIN_USDT)} USDT cap se zyada hai.")
    side = str(side).upper()
    if side not in ("LONG", "SHORT"):
        raise CoinSwitchError("Side LONG ya SHORT hona chahiye.")
    leverage = int(leverage)
    symbol = coin + "USDT"

    with LOCK:
        if coin in PAPER["positions"]:
            raise CoinSwitchError(f"{symbol} par pehle se paper position khuli hai.")
        price = mark_price(coin, 3.0)
        info = instrument_or_empty(symbol)
        if info and str(info.get("status", "TRADING")).upper() != "TRADING":
            raise CoinSwitchError(f"{symbol} abhi trading status me nahi hai.")
        if info:
            lev_min, lev_max = D(info.get("min_leverage", 1)), D(info.get("max_leverage", 1))
            if D(leverage) < lev_min or D(leverage) > lev_max:
                raise CoinSwitchError(f"Leverage allowed range {lev_min}-{lev_max}x hai.")

        slip = PAPER_SLIPPAGE_PCT / 100.0
        entry = price * (1.0 + slip) if side == "LONG" else price * (1.0 - slip)
        notional = float(margin) * leverage
        if info:
            qty_step = D(info.get("base_quantity_step_size", info.get("lot_size", "0.000001")))
        else:
            qty_step = D("0.000001")
        qty = round_step(D(notional) / D(entry), qty_step)
        if info:
            min_qty = D(info.get("min_base_quantity", "0"))
            max_qty = D(info.get("max_market_base_quantity", "0"))
            if qty < min_qty:
                raise CoinSwitchError(f"{symbol}: margin {margin} x {leverage}x = {notional:.2f} USDT se quantity {qty} bani, minimum {min_qty} chahiye (~{float(min_qty) * entry:.2f} USDT notional). Margin/leverage badhayein ya sasta coin chunein.")
            if max_qty > 0 and qty > max_qty:
                raise CoinSwitchError(f"Calculated quantity {qty} maximum {max_qty} se zyada hai.")
        if qty <= 0:
            raise CoinSwitchError("Calculated quantity 0 hai; margin ya leverage badhayein.")
        qty_f = float(qty)

        fee_open = qty_f * entry * PAPER_FEE_PCT / 100.0
        need = float(margin) + fee_open
        if need > PAPER["cash"] + 1e-12:
            raise CoinSwitchError(f"Paper wallet me sirf {PAPER['cash']:.4f} USDT available hai (zaroorat {need:.4f}).")

        s = STATE["settings"]
        sl_pct = s["sl"] / 100.0
        sl = entry * (1.0 - sl_pct) if side == "LONG" else entry * (1.0 + sl_pct)
        sl = to_tick(sl, info)
        tp = tp_to_tick(side, net_tp_price(side, entry, qty_f, fee_open, s["tp_net_pct"]), info)
        tp_kind = "NET"
        net_target = qty_f * entry * s["tp_net_pct"] / 100.0
        mm, inv = PAPER_MAINT_MARGIN_PCT / 100.0, 1.0 / leverage
        liq = entry * (1.0 - inv + mm) if side == "LONG" else entry * (1.0 + inv - mm)

        PAPER["cash"] -= need
        PAPER["fees"] += fee_open
        PAPER["positions"][coin] = {
            "coin": coin, "side": side, "entry": entry, "qty": qty_f, "margin": float(margin),
            "leverage": leverage, "fee_open": fee_open, "sl": sl, "tp": tp, "liq": liq,
            "opened": now_ist(), "auto": bool(auto),
            "mode": "OPEN", "tf": s.get("strategy_tf"), "tp_kind": tp_kind,
        }
        STATE["pos_meta"] = {
            "coin": coin, "side": side, "entry": entry,
            "candle_low": float(candle_low) if candle_low else entry,
            "candle_high": float(candle_high) if candle_high else entry,
            "candle_ts": candle_ts, "auto": bool(auto),
        }
        if auto:
            STATE["risk"]["trades"] += 1
            if candle_ts is not None:
                STATE["traded_candle_ts"] = candle_ts
        paper_touch_equity()
        record(
            f"{coin} {side} {'AUTO' if auto else 'MANUAL'} PAPER OPEN @ {px_both(entry)} | Qty {qty_f} | "
            f"Lev {leverage}x | SL {px(sl)} | Net TP {px(tp)} [target {money(net_target)}] | Liq {px(liq)} | Fee {px_both(fee_open)}"
        )
        paper_save()
        return {"paper": True, "position": get_position(coin)}


def close_paper(coin, reason="MANUAL CLOSE", price=None, liquidated=False):
    with LOCK:
        p = PAPER["positions"].get(coin)
        if not p:
            STATE["pos_meta"] = None
            return {"message": "Is coin par open paper position nahi mili."}
        mark = float(price) if price is not None else mark_price(coin, 3.0)
        if liquidated:
            exit_fill, fee_close, gross = mark, 0.0, -p["margin"]
        else:
            slip = PAPER_SLIPPAGE_PCT / 100.0
            exit_fill = mark * (1.0 - slip) if p["side"] == "LONG" else mark * (1.0 + slip)
            gross = paper_upnl(p, exit_fill)
            fee_close = p["qty"] * exit_fill * PAPER_FEE_PCT / 100.0
            PAPER["fees"] += fee_close
        refund = max(0.0, p["margin"] + gross - fee_close)
        PAPER["cash"] += refund
        net = (refund - p["margin"]) - p["fee_open"]
        trade = {
            "opened": p["opened"], "closed": now_ist(), "coin": coin,
            "side": p["side"], "entry": round(p["entry"], 6), "exit": round(exit_fill, 6),
            "qty": p["qty"], "leverage": p["leverage"], "margin": p["margin"],
            "gross": round(gross, 6), "fees": round(p["fee_open"] + fee_close, 6), "net": round(net, 6),
            "reason": reason, "auto": p["auto"], "mode": p.get("mode"), "tf": p.get("tf"),
        }
        PAPER["trades"].append(trade)
        del PAPER["trades"][:-2000]
        del PAPER["positions"][coin]
        record_trade_result(net)
        STATE["pos_meta"] = None
        STATE["last_close_time"] = time.time()
        paper_touch_equity()
        record(f"{coin} {p['side']} PAPER CLOSE ({reason}) @ {px_both(exit_fill)} | Net PnL: {money(net)}")
        paper_save()
        return trade


def paper_protect(coin, price):
    """Exchange-side style protection: liquidation, hard SL and hard TP, checked on every poll."""
    with LOCK:
        p = PAPER["positions"].get(coin)
        if not p:
            return
        set_mark(coin, price)
        liq, sl, tp = p["liq"], p["sl"], p["tp"]
        if p["side"] == "LONG":
            if price <= max(sl, liq):
                if liq >= sl:
                    close_paper(coin, "LIQUIDATED", price=liq, liquidated=True)
                else:
                    close_paper(coin, "SL TRIGGER", price=min(sl, price))
            elif price >= tp:
                close_paper(coin, "NET TP" if p.get("tp_kind") == "NET" else "TP TRIGGER", price=tp)
        else:
            if price >= min(sl, liq):
                if liq <= sl:
                    close_paper(coin, "LIQUIDATED", price=liq, liquidated=True)
                else:
                    close_paper(coin, "SL TRIGGER", price=max(sl, price))
            elif price <= tp:
                close_paper(coin, "NET TP" if p.get("tp_kind") == "NET" else "TP TRIGGER", price=tp)


def paper_stats():
    with LOCK:
        tr = PAPER["trades"]
        wins = [t["net"] for t in tr if t["net"] > 0]
        losses = [t["net"] for t in tr if t["net"] <= 0]
        gp, gl = sum(wins), -sum(losses)
        eq = paper_equity()
        start = PAPER["start"]
        return {
            "start": start, "equity": eq, "net_pnl": eq - start,
            "return_pct": ((eq - start) / start * 100.0) if start else 0.0,
            "trades": len(tr), "wins": len(wins), "losses": len(losses),
            "win_rate": (len(wins) / len(tr) * 100.0) if tr else 0.0,
            "profit_factor": (gp / gl) if gl > 0 else None,
            "avg_win": (gp / len(wins)) if wins else 0.0,
            "avg_loss": (gl / len(losses)) if losses else 0.0,
            "fees": PAPER["fees"], "max_dd_pct": PAPER["max_dd"],
        }


def _risk_roll():
    r = STATE["risk"]
    today = now_ist("%Y-%m-%d")
    if r["day"] != today:
        r.update({"day": today, "trades": 0, "pnl": 0.0, "consec_losses": 0})
    return r


def halt_auto(reason):
    STATE["settings"]["auto"] = False
    STATE["risk"]["halted"] = reason
    record("AUTO HALTED: " + str(reason))


def risk_allows_new_trade():
    r = _risk_roll()
    if r["halted"]:
        return False
    if r["pnl"] <= -abs(MAX_DAILY_LOSS_USDT):
        halt_auto(f"Daily loss limit {MAX_DAILY_LOSS_USDT} USDT hit")
        return False
    if r["trades"] >= MAX_TRADES_PER_DAY:
        halt_auto("Max trades/day reached")
        return False
    if r["consec_losses"] >= MAX_CONSEC_LOSSES:
        halt_auto(f"{MAX_CONSEC_LOSSES} consecutive losses hit")
        return False
    if time.time() - STATE["last_close_time"] < AUTO_COOLDOWN_SEC:
        return False
    return True


def record_trade_result(pnl):
    r = _risk_roll()
    r["pnl"] += float(pnl)
    r["consec_losses"] = (r["consec_losses"] + 1) if pnl < 0 else 0


def check_auto_strategy(coin, price, candles, candles_1m=None):
    """OPEN-skew strategy on 5m / 15m candle with 1m High-vs-Low range filter.

    Entry Logic:
      1. 1m candle High vs Low range >= min_1m_range_pct (default 0.1%, adjustable)
      2. On selected strategy candle (5m or 15m), measure excursions from candle OPEN:
           up   = candle_high - open  (how far price pushed above open)
           down = open - candle_low   (how far price pushed below open)
           skew = (up - down) / live_price * 100
      3. Whichever side has larger excursion and |skew| >= skew_pct (default 0.01%, adjustable):
           skew >= +skew_pct -> LONG
           skew <= -skew_pct -> SHORT

    Exit Logic (handled in paper_protect):
      - Net TP: both-side fees + slippage + tp_net_pct (default 0.5%, adjustable) of position size
      - Hard SL (default 0.5%) & Liquidation
    """
    s = STATE["settings"]
    if not s["auto"] or not candles:
        return
    if get_position(coin):
        return
    if not risk_allows_new_trade():
        _r = STATE["risk"]
        set_diag(coin, "AUTO ruka hua: " + (str(_r["halted"]) if _r["halted"] else "cooldown / risk guard"))
        return

    live_c = candles[-1]
    c_open, c_ts = float(live_c["open"]), live_c["time"]
    tf = s.get("strategy_tf", "5m")
    if c_open <= 0 or price <= 0:
        return

    # 1m candle high vs low range check
    range_1m_pct = 0.0
    if candles_1m:
        c1 = candles_1m[-1]
        lo1 = min(float(c1["low"]), price)
        hi1 = max(float(c1["high"]), price)
        if lo1 > 0:
            range_1m_pct = ((hi1 - lo1) / lo1) * 100.0
    min_1m = s.get("min_1m_range_pct", 0.1)

    c_low = min(float(live_c["low"]), price)
    c_high = max(float(live_c["high"]), price)
    up = max(0.0, c_high - c_open)
    down = max(0.0, c_open - c_low)
    skew = (up - down) / price * 100.0
    need = s["skew_pct"]

    if range_1m_pct < min_1m:
        set_diag(coin, (
            f"OPEN scan {coin} ({tf}): 1m range {range_1m_pct:.3f}% < {min_1m}% (wait) | "
            f"{tf} open {px(c_open)}, up {dist(up)}, down {dist(down)}, skew {skew:+.4f}%"
        ))
        return

    verdict = " -> LONG" if skew >= need else (" -> SHORT" if skew <= -need else " -> wait")
    set_diag(coin, (
        f"OPEN scan {coin} ({tf}): 1m range {range_1m_pct:.3f}% >= {min_1m}% ✅ | "
        f"{tf} open {px(c_open)}, High +{dist(up)}, Low -{dist(down)} | "
        f"antar {skew:+.4f}% (chahiye >= {need}%){verdict}"
    ))

    if s.get("one_trade_per_candle", True) and STATE.get("traded_candle_ts") == c_ts:
        set_diag(coin, f"AUTO: is {tf} candle mein trade ho chuka, agli {tf} candle ka wait")
        return

    if skew >= need:
        open_paper(coin, "LONG", s["amount"], s["leverage"], True, c_low, c_high, c_ts)
    elif skew <= -need:
        open_paper(coin, "SHORT", s["amount"], s["leverage"], True, c_low, c_high, c_ts)


def background_bot():
    while True:
        HB["loop"] = time.time()
        try:
            s = STATE["settings"]
            with LOCK:
                coins = set(PAPER["positions"].keys())
            auto_coin = s.get("auto_coin", "BTC")
            if s["auto"]:
                coins.add(auto_coin)
            if not coins:
                time.sleep(2)
                continue
            fx_rate()      # keeps the USDT/INR cache warm for INR log lines (at most 1 call/min)
            for coin in sorted(coins):
                price, _ = price_cached(coin, 1.5)
                if price <= 0:
                    continue
                set_mark(coin, price)
                STATE["last_price"] = price
                STATE["last_time"] = time.time()
                run_strategy = bool(s["auto"]) and coin == auto_coin
                candles = live_candles(coin, s.get("strategy_tf", "5m"), price) if run_strategy else []
                candles_1m = live_candles(coin, "1m", price) if run_strategy else []
                with LOCK:
                    paper_protect(coin, price)
                    if run_strategy:
                        check_auto_strategy(coin, price, candles, candles_1m)
                    paper_touch_equity()
            STATE["last_error"] = None
            now = time.time()
            if HB["in_error"]:
                record(f"✅ Data wapas aa gaya (recovered) | error {int(now - HB['err_since'])}s raha")
                HB["in_error"] = False
            HB["ok"] = now
        except Exception as exc:
            msg = str(exc)
            rate_limited = "HTTP 429" in msg
            key = "429" if rate_limited else msg
            now = time.time()
            day = now_ist("%Y-%m-%d")
            if HB["err_day"] != day:
                HB["err_day"], HB["err"] = day, 0
            HB["err"] += 1
            HB["last_err"], HB["last_err_t"] = msg[:160], now
            if not HB["in_error"]:
                HB["in_error"], HB["err_since"] = True, now
            if key != LAST_LOG["key"] or now - LAST_LOG["t"] > 300:
                if rate_limited:
                    record("AUTO: CoinSwitch rate limit (429), bot kuch der ruk kar dobara koshish karega")
                else:
                    record("AUTO error: " + msg)
                LAST_LOG["key"], LAST_LOG["t"] = key, now
            STATE["last_error"] = msg
            if rate_limited:
                time.sleep(max(2.0, RATE["until"] - time.time()))
        time.sleep(2.0)


def auth_required():
    if not DASHBOARD_PASSWORD:
        return Response("Set DASHBOARD_PASSWORD in Render Environment before using this app.", 503)
    auth = request.authorization
    if (
        not auth
        or not hmac.compare_digest(auth.username or "", DASHBOARD_USER)
        or not hmac.compare_digest(auth.password or "", DASHBOARD_PASSWORD)
    ):
        return Response("Login required", 401, {"WWW-Authenticate": "Basic realm=FutureV2Bot"})
    return None


@app.before_request
def protect_dashboard():
    ensure_worker()
    if request.path == "/healthz":
        return None
    return auth_required()


HTML = """
<!doctype html>
<html>
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>PAPER Trading Bot</title>
<style>
body{font-family:Arial,sans-serif;text-align:center;padding:8px;background:#fafafa;color:#111}
button{padding:9px 14px;margin:3px;font-size:14px;border-radius:8px;border:1px solid #222;cursor:pointer}
.long{background:#16a34a;color:#fff;border-color:#15803d}
.short{background:#dc2626;color:#fff;border-color:#b91c1c}
.close{background:#111;color:#fff}
.tf{background:#e5e7eb}.tf.active{background:#111;color:#fff}
.tool{background:#fff;border:2px solid #7c3aed}.tool.active{background:#7c3aed;color:#fff}
.box{background:#fff;border:1px solid #d1d5db;border-radius:10px;padding:12px;margin:10px auto;max-width:860px;text-align:left}
input,select{padding:7px;margin:4px;font-size:14px;width:95px;border:1px solid #9ca3af;border-radius:6px}
.hlbox{background:#fffbeb;border:1px solid #f59e0b;border-radius:8px;padding:9px;margin-top:8px}
.tpbox{background:#f0fdf4;border:1px solid #22c55e;border-radius:8px;padding:8px;margin-top:8px}
.slbox{background:#fef2f2;border:1px solid #ef4444;border-radius:8px;padding:8px;margin-top:6px}
</style>
</head>
<body>
<h2>CoinSwitch Futures V2 — PAPER Trading Bot</h2>
<div style="background:#eff6ff;border:2px solid #2563eb;border-radius:8px;padding:6px;max-width:860px;margin:6px auto;font-weight:bold;color:#1d4ed8">📝 PAPER MODE: virtual paisa, exchange par koi real order nahi jaata</div>
<div>
  <button onclick="load('BTC')">BTC</button>
  <button onclick="load('ETH')">ETH</button>
  <button onclick="load('SOL')">SOL</button>
  <button onclick="load('DOGE')">DOGE</button>
  <button onclick="load('XRP')">XRP</button>
  <button onclick="load('ADA')">ADA</button>
  <button onclick="load('BNB')">BNB</button>
</div>

<h1 id="p">Loading...</h1>
<div id="rangeBox" class="box" style="font-size:14px;max-width:860px;margin:6px auto">📏 Live candle range: loading...</div>
<div>
  <b style="color:#1d4ed8">● PAPER (simulated) — live market data from Futures V2</b> |
  <span style="font-size:13px" id="stratHdr">5m/15m Open Skew · 1m range ≥0.1% · Open se High vs Low antar ≥0.01% → bada side · Net TP 0.5%</span>
</div>

<h2 id="bal" style="color:#0a7">💰 Futures V2 Wallet: Available USDT -- | ₹ --</h2>
<h3 id="locked" style="color:#d97706">🔒 Locked USDT -- | Total USDT --</h3>
<h4 id="fx">USDT/INR rate: loading...</h4>
<div id="hb" style="font-size:13px;margin:4px 0">🫀 Bot status: loading...</div>
<div style="font-size:12px;margin-bottom:6px"><a href="/api/diag" target="_blank">🔧 API connection check</a></div>

<div class="box" id="paperStats">
  <b>📊 PAPER ACCOUNT</b> <button onclick="resetPaper()">♻️ Reset Account</button>
  <div id="statsBody" style="font-size:13px;line-height:1.7">loading...</div>
</div>
<div class="box"><b>🧾 Closed Trades (latest 20)</b>
  <div id="tradesBody" style="max-height:220px;overflow:auto;font-family:monospace;font-size:12px"></div>
</div>

<h3 id="pos">No Position</h3>
<h3 id="trailInfo" style="color:#7c3aed">Trailing / Candle Target: -</h3>
<h3 id="pnl" style="color:blue">Live Unrealised PnL: USDT 0</h3>

<div style="margin:10px 0">
  <button class="long" onclick="trade('LONG')">🟢 Manual LONG</button>
  <button class="short" onclick="trade('SHORT')">🔴 Manual SHORT</button>
  <button class="close" onclick="trade('CLOSE')">❌ Close Position</button>
  <button onclick="refreshWallet()">🔄 Refresh Wallet</button>
</div>

<div class="box">
  <b>⚙️ STRATEGY & RISK SETTINGS (Futures V2 — OPEN Skew)</b><br>
  Coin: <select id="auto_coin" onchange="saveSet()">
    <option selected>BTC</option><option>ETH</option><option>SOL</option><option>DOGE</option><option>XRP</option><option>ADA</option><option>BNB</option>
  </select> &nbsp;
  Leverage (__MIN_LEV__–__MAX_LEV__x): <input id="lev" type="number" value="__DEF_LEV__" min="__MIN_LEV__" max="__MAX_LEV__" onchange="saveSet()"> &nbsp;
  Margin USDT (__MIN_MARGIN__–__MAX_MARGIN__): <input id="amt" type="number" value="__DEF_MARGIN__" min="__MIN_MARGIN__" max="__MAX_MARGIN__" step="0.1" onchange="saveSet()"> &nbsp;
  Hard SL %: <input id="sl" type="number" value="0.5" step="0.1" onchange="saveSet()"><br>

  <div class="hlbox">
    <b>🧭 OPEN SKEW STRATEGY (5m / 15m Open + 1m Range Filter)</b><br>
    Entry Candle: <select id="strategy_tf" onchange="stratChanged()"><option value="5m" selected>5m</option><option value="15m">15m</option></select> &nbsp;
    1m High-Low Min Range %: <input id="min_1m_range_pct" type="number" value="0.1" step="0.01" onchange="stratChanged()"> % &nbsp;
    1 Trade / Candle: <select id="one_trade" onchange="saveSet()"><option value="1" selected>YES</option><option value="0">NO</option></select>
    <div id="openBox" style="margin-top:6px">
      Open High-vs-Low Antar % (live price ka): <input id="skew_pct" type="number" value="0.01" step="0.005" onchange="stratChanged()"> % &nbsp;
      Exit Net Profit % (position size ka): <input id="tp_net_pct" type="number" value="0.5" step="0.1" onchange="stratChanged()"> %<br>
      <small>1m candle range ≥ 0.1% hone par, 5m/15m candle ke Open se High (up) aur Low (down) ka antar dekha jata hai: up &gt; down aur antar ≥ skew% → <b>LONG</b> | down &gt; up → <b>SHORT</b>. Exit: dono taraf ki fees + slippage + position size ka Net Profit% (ya Hard SL).</small>
    </div>
  </div>

  <div style="margin-top:10px">
    <b>🤖 AUTO TRADING:</b>
    <select id="auto" onchange="saveSet()">
      <option value="0" selected>OFF</option>
      <option value="1">ON (Paper)</option>
    </select>
    <span id="autoTxt" style="font-weight:bold">AUTO OFF</span>
    <button class="close" onclick="fetch('/api/kill?close=1',{method:'POST'}).then(()=>{document.getElementById('auto').value='0';document.getElementById('autoTxt').innerText='AUTO OFF';alert('KILL SWITCH: Auto stopped & close requested');})">🛑 KILL + CLOSE</button>
  </div>
  <div id="tpPreview"></div>
</div>

<div style="margin-top:10px">
  <b>⏱️ TIMEFRAME:</b>
  <button class="tf active" id="tf-1m" onclick="setTF('1m')">1m</button>
  <button class="tf" id="tf-5m" onclick="setTF('5m')">5m</button>
  <button class="tf" id="tf-15m" onclick="setTF('15m')">15m</button>
  <button class="tf" id="tf-1h" onclick="setTF('1h')">1h</button>
  <button class="tf" id="tf-4h" onclick="setTF('4h')">4h</button>
  <button class="tf" id="tf-1d" onclick="setTF('1d')">1D</button>
</div>

<div style="margin-top:8px">
  <b>📐 CHART LINES:</b>
  <button class="tool active" id="tool-none" onclick="setTool('none')">🖱️ Normal</button>
  <button class="tool" id="tool-h" onclick="setTool('h')">➖ H-Line</button>
  <button class="tool" id="tool-v" onclick="setTool('v')">➡️ V-Line</button>
  <button class="tool" onclick="clearLines()">🗑️ Clear</button>
</div>

<canvas id="c" width="860" height="340" style="border:1px solid #222;background:#fff;width:100%;max-width:860px;margin-top:10px;cursor:crosshair"></canvas>

<h3>📜 Trade & Bot Logs</h3>
<div class="box" id="h" style="max-height:260px;overflow-y:auto;font-family:monospace;font-size:12px"></div>

<script>
let FEE_RT=0.0012, FX=0, NET_MOVE={long:0,short:0}, STRAT_TF=null, cur='BTC', tf='1m', tool='none', hLines=[], vLines=[], lastCandles=[], lastPrice=0, curPos=null, curEntry=0;

function setTF(t){
  tf=t;
  document.querySelectorAll('.tf').forEach(b=>b.classList.remove('active'));
  document.getElementById('tf-'+t).classList.add('active');
  fetchData();
}
function setTool(t){
  tool=t;
  document.querySelectorAll('.tool').forEach(b=>b.classList.remove('active'));
  document.getElementById('tool-'+t).classList.add('active');
}
function clearLines(){hLines=[];vLines=[];drawChart();}
async function load(coin){
  cur=coin;            // only changes the chart / manual-trade coin; the AUTO coin has its own dropdown
  fetchData();
}
async function saveSet(){
  let payload={
    leverage: document.getElementById('lev').value,
    amount: document.getElementById('amt').value,
    sl: document.getElementById('sl').value,
    auto: document.getElementById('auto').value,
    auto_coin: document.getElementById('auto_coin').value,
    min_1m_range_pct: document.getElementById('min_1m_range_pct').value,
    one_trade_per_candle: document.getElementById('one_trade').value === '1',
    strategy_tf: document.getElementById('strategy_tf').value,
    skew_pct: document.getElementById('skew_pct').value,
    tp_net_pct: document.getElementById('tp_net_pct').value
  };
  let r=await fetch('/api/settings',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(payload)});
  let d=await r.json();
  if(!r.ok||!d.ok){alert(d.msg||'Invalid setting'); loadSettings(); return;}
  document.getElementById('autoTxt').innerText = payload.auto=='1'
    ? ('AUTO ON ('+payload.auto_coin+' | OPEN '+payload.strategy_tf+')')
    : 'AUTO OFF';
  updateStratUi();
  if(STRAT_TF!==payload.strategy_tf){STRAT_TF=payload.strategy_tf; if(tf!==STRAT_TF) setTF(STRAT_TF);}
  updateTpSlPreview();
}
async function trade(side){
  if(side!=='CLOSE' && !confirm('PAPER order: '+side+' '+cur+'?')) return;
  let r=await fetch('/api/trade',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({coin:cur,side:side})});
  let d=await r.json();
  alert(d.msg||JSON.stringify(d));
  fetchData();
}
async function refreshWallet(){
  try{
    let r=await fetch('/api/wallet',{cache:'no-store'});
    let d=await r.json();
    if(!r.ok||!d.ok) throw new Error(d.error||'Wallet error');
    alert('Paper Wallet\\nAvailable: '+Number(d.available).toFixed(4)+' USDT\\nTotal (equity): '+Number(d.total).toFixed(4)+' USDT');
    fetchData();
  }catch(e){alert('Wallet error: '+e.message);}
}
function fmtINR(n,d){d=(d==null)?2:d;return '₹'+Number(n).toLocaleString('en-IN',{minimumFractionDigits:d,maximumFractionDigits:d});}
function fmtUSDT(n){return 'USDT '+Number(n).toLocaleString('en-US',{minimumFractionDigits:2,maximumFractionDigits:4});}
function fmtP(n){return FX>0?fmtINR(n,2):fmtUSDT(n);}
function fmtPrice(n){return fmtP(n);}

function updateTpSlPreview(){
  let sl=parseFloat(document.getElementById('sl').value)||0;
  let lev=parseFloat(document.getElementById('lev').value)||10;
  let amt=parseFloat(document.getElementById('amt').value)||1;
  let netp=parseFloat(document.getElementById('tp_net_pct').value)||0;
  let fee=amt*lev*FEE_RT;
  let slGross=amt*lev*sl/100;
  let basePrice=(curPos&&curEntry>0)?curEntry:lastPrice;
  let side=(curPos&&curPos.side)?curPos.side:'LONG';
  let slPrice=side=='LONG'?basePrice*(1-sl/100):basePrice*(1+sl/100);
  let mv=Number(side=='LONG'?NET_MOVE.long:NET_MOVE.short)||0;
  let tpPrice=side=='LONG'?basePrice*(1+mv/100):basePrice*(1-mv/100);
  let net=amt*lev*netp/100;
  let tpHtml='<div class="tpbox"><b>🎯 NET TP (Fees + Slippage + '+netp+'% of position)</b> → Price <b>'+fmtPrice(tpPrice)+'</b> ('+mv.toFixed(3)+'% move) | Est Net: <b style="color:green">+'+net.toFixed(3)+' USDT'+(FX>0?' (₹'+(net*FX).toFixed(2)+')':'')+'</b></div>';
  document.getElementById('tpPreview').innerHTML=tpHtml+
    '<div class="slbox"><b>🛑 SL ('+sl+'%)</b> → Price <b>'+fmtPrice(slPrice)+'</b> | Est Net: <b style="color:red">-'+ (slGross+fee).toFixed(3)+' USDT'+(FX>0?' (₹'+((slGross+fee)*FX).toFixed(2)+')':'')+'</b></div>';
}
function updateStratUi(){
  let stf=document.getElementById('strategy_tf').value;
  let r1m=document.getElementById('min_1m_range_pct').value;
  let sk=document.getElementById('skew_pct').value;
  let np=document.getElementById('tp_net_pct').value;
  document.getElementById('stratHdr').innerText='OPEN skew · '+stf+' candle | 1m range ≥'+r1m+'% | Open High-vs-Low antar ≥'+sk+'% → bada side | Net TP '+np+'%';
}
async function stratChanged(){ updateStratUi(); await saveSet(); }

function drawChart(){
  let cv=document.getElementById('c'), x=cv.getContext('2d');
  x.clearRect(0,0,860,340);
  if(!lastCandles.length) return;
  let allLow=[...lastCandles.map(a=>a.low),lastPrice];
  let allHigh=[...lastCandles.map(a=>a.high),lastPrice];
  let lo=Math.min(...allLow), hi=Math.max(...allHigh), rg=(hi-lo)||1;
  lo-=rg*0.08; hi+=rg*0.08; rg=hi-lo;
  let chartW=700, w=chartW/lastCandles.length;
  let yOf=p=>10+((hi-p)/rg)*300;
  let xOf=i=>i*w+w/2;

  x.font='11px Arial'; x.fillStyle='#555'; x.strokeStyle='#eee';
  for(let i=0;i<=5;i++){
    let p=lo+(rg*i/5), y=yOf(p);
    x.beginPath(); x.moveTo(0,y); x.lineTo(chartW,y); x.stroke();
    x.fillText(fmtP(p),706,y+4);
  }
  let yL=yOf(lastPrice);
  x.strokeStyle='#2563eb'; x.setLineDash([4,3]);
  x.beginPath(); x.moveTo(0,yL); x.lineTo(chartW,yL); x.stroke();
  x.setLineDash([]);

  hLines.forEach(p=>{let y=yOf(p);x.strokeStyle='#7c3aed';x.setLineDash([6,4]);x.beginPath();x.moveTo(0,y);x.lineTo(chartW,y);x.stroke();x.setLineDash([]);});
  vLines.forEach(idx=>{let px=xOf(idx);x.strokeStyle='#f59e0b';x.setLineDash([6,4]);x.beginPath();x.moveTo(px,0);x.lineTo(px,310);x.stroke();x.setLineDash([]);});

  lastCandles.forEach((c,i)=>{
    let px=xOf(i), yH=yOf(c.high), yL2=yOf(c.low), yO=yOf(c.open), yC=yOf(c.close);
    let g=c.close>=c.open;
    x.strokeStyle=g?'#16a34a':'#dc2626'; x.fillStyle=g?'#16a34a':'#dc2626';
    x.beginPath(); x.moveTo(px,yH); x.lineTo(px,yL2); x.stroke();
    let bw=(i==lastCandles.length-1)?10:7;
    x.fillRect(px-bw/2,Math.min(yO,yC),bw,Math.max(3,Math.abs(yC-yO)));
  });

  x.fillStyle='#2563eb'; x.fillRect(706,yL-10,146,20);
  x.fillStyle='#fff'; x.fillText(fmtP(lastPrice),710,yL+4);
}

document.getElementById('c').addEventListener('click',function(e){
  if(tool=='none'||!lastCandles.length) return;
  let rect=this.getBoundingClientRect();
  let cx=(e.clientX-rect.left)*(860/rect.width);
  let cy=(e.clientY-rect.top)*(340/rect.height);
  let lo=Math.min(...lastCandles.map(a=>a.low)), hi=Math.max(...lastCandles.map(a=>a.high)), rg=(hi-lo)||1;
  lo-=rg*0.08; hi+=rg*0.08; rg=hi-lo;
  if(tool=='h') hLines.push(hi-((cy-10)/300)*rg);
  if(tool=='v') vLines.push(Math.floor(cx/(700/lastCandles.length)));
  drawChart();
});

async function fetchData(){
  try{
    let r=await fetch('/api/data?coin='+cur+'&interval='+tf,{cache:'no-store'});
    let d=await r.json();
    FX=(d.usdt_inr&&d.usdt_inr>0)?d.usdt_inr:0;
    let K=FX>0?FX:1;
    if(Array.isArray(d.candles) && d.candles.length) lastCandles=d.candles.map(function(c){return {time:c.time,open:c.open*K,high:c.high*K,low:c.low*K,close:c.close*K};});
    let pUsdt=(typeof d.price_usdt==='number' && d.price_usdt>0)?d.price_usdt:(lastPrice/K);
    if(typeof d.price_usdt==='number' && d.price_usdt>0) lastPrice=d.price_usdt*K;
    curPos=d.pos_obj||null;
    curEntry=(d.entry_usdt||0)*K;
    if(d.fee_roundtrip_pct) FEE_RT=d.fee_roundtrip_pct/100;
    if(d.net_tp_move_pct) NET_MOVE=d.net_tp_move_pct;
    document.getElementById('p').innerText=cur+' : '+fmtP(lastPrice)+(FX>0?(' ('+Number(pUsdt).toFixed(2)+' USDT)'):'')+' | '+(d.position||'')+' | 24h '+(d.change||0)+'%';
    document.getElementById('bal').innerText='💰 Paper Available: '+Number(d.balance||0).toFixed(4)+' USDT | ₹ '+(d.balance_inr==null?'--':Number(d.balance_inr).toLocaleString('en-IN',{maximumFractionDigits:2}));
    document.getElementById('locked').innerText='🔒 Locked: '+Number(d.locked||0).toFixed(4)+' USDT | Total: '+Number(d.total||0).toFixed(4)+' USDT';
    document.getElementById('fx').innerText='1 USDT = ₹ '+(d.usdt_inr||'Unavailable')+' | '+(d.fx_source||'')+(d.error?(' | ⚠️ '+d.error):'');
    document.getElementById('pos').innerText=d.pos_msg||'No Position';
    document.getElementById('trailInfo').innerText=d.trail_msg||'Trailing / Candle Target: -';
    let p=document.getElementById('pnl');
    p.innerText='Live Unrealised PnL: '+(d.live_pnl||0)+' USDT ('+(d.live_pct||0)+'% on margin / '+(d.pos_size_pct||0)+'% of pos size) | ₹ '+(d.live_pnl_inr==null?'--':d.live_pnl_inr);
    p.style.color=(d.live_pnl||0)>=0?'green':'red';
    if(Array.isArray(d.history)) document.getElementById('h').innerHTML=d.history.map(x=>'<div>'+x+'</div>').join('');
    drawChart();
    updateTpSlPreview();
    renderRange(d);
    renderHB(d);
    loadPaper();
  }catch(e){
    document.getElementById('fx').innerText='⚠️ Fetch error: '+e.message;
  }
}
async function loadPaper(){
  try{
    let r=await fetch('/api/paper',{cache:'no-store'}); let d=await r.json(); if(!d.ok) return;
    let s=d.stats, a=d.assumptions;
    document.getElementById('statsBody').innerHTML=
      'Start: <b>'+s.start.toFixed(2)+'</b> | Equity: <b>'+s.equity.toFixed(4)+'</b> | Net PnL: <b style="color:'+(s.net_pnl>=0?'green':'red')+'">'+s.net_pnl.toFixed(4)+' USDT'+(FX>0?(' (₹'+(s.net_pnl*FX).toFixed(2)+')'):'')+' ('+s.return_pct.toFixed(2)+'%)</b><br>'+
      'Trades: <b>'+s.trades+'</b> | Win rate: <b>'+s.win_rate.toFixed(1)+'%</b> ('+s.wins+'W / '+s.losses+'L) | Profit factor: <b>'+(s.profit_factor==null?'--':s.profit_factor.toFixed(2))+'</b><br>'+
      'Avg win: '+s.avg_win.toFixed(4)+' | Avg loss: '+s.avg_loss.toFixed(4)+' | Fees paid: '+s.fees.toFixed(4)+' | Max drawdown: '+s.max_dd_pct.toFixed(2)+'%<br>'+
      'Aaj: '+d.risk.trades+' auto trades, PnL '+d.risk.pnl.toFixed(4)+(d.risk.halted?(' | <b style="color:red">HALTED: '+d.risk.halted+'</b>'):'')+
      '<br><small>Assumptions: fee '+a.fee_pct+'%/side, slippage '+a.slippage_pct+'%, maint. margin '+a.maint_pct+'%</small>';
    document.getElementById('tradesBody').innerHTML=d.trades.map(function(t){
      return '<div style="color:'+(t.net>=0?'green':'red')+'">'+t.closed+' | '+t.coin+' '+t.side+' '+fmtP(t.entry*(FX>0?FX:1))+' → '+fmtP(t.exit*(FX>0?FX:1))+' | '+t.reason+(t.mode?(' ['+t.mode+' '+t.tf+']'):'')+' | net '+t.net.toFixed(4)+' USDT'+(FX>0?(' (₹'+(t.net*FX).toFixed(2)+')'):'')+'</div>';
    }).join('')||'Abhi koi closed trade nahi';
  }catch(e){}
}
async function resetPaper(){
  let b=prompt('Paper account reset. Starting balance (USDT)?','100'); if(b===null) return;
  let r=await fetch('/api/paper/reset?balance='+encodeURIComponent(b),{method:'POST'}); let d=await r.json();
  alert(d.ok?'Paper account reset ho gaya':(d.msg||'Reset failed')); fetchData();
}
function renderRange(d){
  let el=document.getElementById('rangeBox'), lr=d.live_range||{}, m=lr.strat, c1=lr.c1m, t=lr.tf, K=FX>0?FX:1;
  if(!m){el.innerHTML='📏 Live candle: --';return;}
  let mny=function(v){return FX>0?fmtINR(v*K,2):fmtUSDT(v);};
  let tfLine=((t&&t.interval!==m.interval)?(' | '+t.interval+' (chart) range: <b>'+t.pct.toFixed(3)+'%</b>'):'');
  let r1Pct=c1?Number(c1.pct)||0:0, r1Min=Number(lr.min_1m_pct)||0.1, r1Ok=r1Pct>=r1Min;
  let r1Line='1m Range: <b style="color:'+(r1Ok?'#15803d':'#b45309')+'">'+r1Pct.toFixed(3)+'%</b> (chahiye &ge; '+r1Min+'%) '+(r1Ok?'✅':'⏳');
  let sk=Number(m.skew_now)||0, need=Number(lr.skew_pct)||0, col=(Math.abs(sk)>=need && r1Ok)?'#15803d':'#b45309';
  let dir=(!r1Ok)?'→ 1m range wait':((sk>=need)?'→ LONG':((sk<=-need)?'→ SHORT':'→ skew wait'));
  el.innerHTML='📏 <b>'+m.interval+' candle Open: '+mny(m.open)+'</b> | High open se <b>+'+mny(m.up_ex)+'</b> | Low open se <b>-'+mny(m.down_ex)+'</b>'
    +'<br>'+r1Line+' | Open antar <b style="color:'+col+'">'+(sk>=0?'+':'')+sk.toFixed(4)+'%</b> (chahiye &ge; '+need+'%) <b>'+dir+'</b> | ⏱ '+m.secs_left+'s me '+m.interval+' band'
    +'<br><small>'+m.interval+' High '+mny(m.high)+' | Low '+mny(m.low)+' | Range '+m.pct.toFixed(3)+'%'+tfLine+'</small>';
}
function renderHB(d){
  let h=d.hb||{}, el=document.getElementById('hb'), s=[], col='#15803d';
  if(!h.running){s.push('❌ Background bot band hai'); col='#b91c1c';}
  else if(!h.active){s.push('😴 Bot idle (AUTO OFF, koi position nahi)'); col='#475569';}
  else if(h.ok_age!=null && h.ok_age>20){s.push('⚠️ Bot chal raha par data '+h.ok_age+'s se purana'); col='#b45309';}
  else s.push('✅ Bot chal raha');
  if(h.loop_age!=null) s.push('loop '+h.loop_age+'s pehle');
  if(h.active && h.ok_age!=null) s.push('last data '+h.ok_age+'s pehle');
  s.push('errors aaj: '+(h.errors_today||0));
  let txt='🫀 '+s.join(' | ');
  if(h.stale_age!=null) txt+='<br>⚠️ Exchange error: dashboard par '+h.stale_age+'s purana data dikh raha hai';
  if(h.last_error && h.last_error_age!=null && h.last_error_age<1800) txt+='<br><small>Last error ('+Math.round(h.last_error_age/60)+' min pehle): '+String(h.last_error).replace(/</g,'&lt;')+(h.in_error?' (abhi bhi chal raha)':' (theek ho gaya)')+'</small>';
  el.style.color=col; el.innerHTML=txt;
}
async function loadSettings(){
  try{
    let r=await fetch('/api/settings',{cache:'no-store'}); let d=await r.json(); if(!d.ok||!d.settings) return;
    let s=d.settings, set=function(id,v){let e=document.getElementById(id); if(e&&v!==undefined&&v!==null) e.value=v;};
    set('lev',s.leverage); set('amt',s.amount); set('sl',s.sl);
    set('auto',s.auto?'1':'0'); set('auto_coin',s.auto_coin); set('min_1m_range_pct',s.min_1m_range_pct);
    set('one_trade',s.one_trade_per_candle?'1':'0');
    set('strategy_tf',s.strategy_tf);
    set('skew_pct',s.skew_pct); set('tp_net_pct',s.tp_net_pct);
    updateStratUi(); STRAT_TF=s.strategy_tf; if(s.strategy_tf && tf!==s.strategy_tf) setTF(s.strategy_tf);
    document.getElementById('autoTxt').innerText=s.auto?('AUTO ON ('+s.auto_coin+' | OPEN '+s.strategy_tf+')'):'AUTO OFF';
  }catch(e){}
}
setInterval(fetchData, 4000);
loadSettings().then(fetchData);
</script>
</body>
</html>
"""


@app.route("/")
def home():
    page = (
        HTML.replace("__MIN_MARGIN__", str(MIN_MARGIN_USDT))
        .replace("__MAX_MARGIN__", str(MAX_MARGIN_USDT))
        .replace("__DEF_MARGIN__", str(STATE["settings"]["amount"]))
        .replace("__MIN_LEV__", str(MIN_LEVERAGE))
        .replace("__MAX_LEV__", str(MAX_LEVERAGE))
        .replace("__DEF_LEV__", str(STATE["settings"]["leverage"]))
    )
    return render_template_string(page)


@app.route("/api/settings", methods=["GET", "POST"])
def settings():
    s = STATE["settings"]
    backup = dict(s)
    try:
        data = request.get_json(silent=True) or request.args
        if "leverage" in data:
            s["leverage"] = int(data["leverage"])
        if "amount" in data:
            s["amount"] = float(data["amount"])
        if "sl" in data:
            s["sl"] = float(data["sl"])
        if "auto" in data:
            s["auto"] = str(data["auto"]).lower() in ("1", "true", "on", "yes")
        if "auto_coin" in data and str(data["auto_coin"]).upper() in COINS:
            s["auto_coin"] = str(data["auto_coin"]).upper()
        if "min_1m_range_pct" in data:
            s["min_1m_range_pct"] = float(data["min_1m_range_pct"])
        if "one_trade_per_candle" in data:
            s["one_trade_per_candle"] = str(data["one_trade_per_candle"]).lower() in ("1", "true", "yes")

        if "strategy_tf" in data:
            t = str(data["strategy_tf"]).lower()
            if t not in STRATEGY_TFS:
                raise ValueError("Strategy candle 5m ya 15m hona chahiye.")
            s["strategy_tf"] = t
        if "skew_pct" in data:
            s["skew_pct"] = float(data["skew_pct"])
        if "tp_net_pct" in data:
            s["tp_net_pct"] = float(data["tp_net_pct"])

        if s["amount"] <= 0 or s["sl"] <= 0 or s["min_1m_range_pct"] <= 0:
            raise ValueError("Amount, SL% aur 1m Min Range% positive hone chahiye.")
        if not (MIN_LEVERAGE <= s["leverage"] <= MAX_LEVERAGE):
            raise ValueError(f"Leverage {MIN_LEVERAGE}–{MAX_LEVERAGE}x ke beech honi chahiye.")
        lo, hi = D(MIN_MARGIN_USDT), D(MAX_MARGIN_USDT)
        if not (lo <= D(str(s["amount"])) <= hi):
            raise ValueError(f"Margin {lo}–{hi} USDT ke beech hona chahiye.")
        if s["skew_pct"] <= 0 or s["tp_net_pct"] <= 0:
            raise ValueError("Open High-Low antar% aur Net Profit% positive hone chahiye.")
        if s["strategy_tf"] != backup.get("strategy_tf"):
            if PAPER["positions"]:
                raise ValueError("Position khuli hai: entry candle badalne se pehle position band karein.")
            STATE["traded_candle_ts"] = None
    except Exception as exc:
        s.clear()
        s.update(backup)
        return jsonify({"ok": False, "msg": str(exc)}), 400
    return jsonify({"ok": True, "settings": s, "paper": True})


@app.route("/healthz")
def healthz():
    return jsonify({
        "ok": True,
        "engine": "paper_futures_v2",
        "paper": True,
        "market_data_client": CLIENT is not None,
        "bot_running": bool(BG_THREAD is not None and BG_THREAD.is_alive()),
        "bot_status": bot_status_text(),
        "worker_death": STATE.get("worker_death"),
        "pid": os.getpid(),
        "worker_pid": BG_PID,
    })


@app.route("/api/diag")
def diag_api():
    """Tests each CoinSwitch endpoint separately, so a 401 can be traced to its exact cause."""
    checks = []

    def add(name, fn):
        t0 = time.time()
        try:
            res = fn()
            checks.append({"name": name, "ok": True, "ms": int((time.time() - t0) * 1000), "detail": str(res)[:160]})
        except Exception as exc:
            checks.append({"name": name, "ok": False, "ms": int((time.time() - t0) * 1000), "detail": str(exc)[:300]})

    add("server time (public)", lambda: requests.get(BASE_URL + "/trade/api/v2/time", timeout=6).json())
    add("outbound IP of this server", lambda: requests.get("https://api.ipify.org?format=json", timeout=5).json())
    if CLIENT is not None:
        add("validate keys", lambda: CLIENT.request("GET", "/trade/api/v2/validate/keys"))
        add("spot ticker USDT/INR", CLIENT.usdt_inr_ticker)
        add("futures ticker BTCUSDT", lambda: CLIENT.ticker("BTCUSDT"))
        add("futures klines BTCUSDT 1m", lambda: CLIENT.klines("BTCUSDT", "1"))
        add("futures instrument_info", CLIENT.instruments)
    ok = {c["name"]: c["ok"] for c in checks}
    fut = [ok.get(n) for n in ("futures ticker BTCUSDT", "futures klines BTCUSDT 1m", "futures instrument_info")]
    spot_ok = bool(ok.get("spot ticker USDT/INR"))
    if CLIENT is None:
        verdict = "API client nahi bana: " + (CLIENT_ERROR or "COINSWITCH_API_KEY / COINSWITCH_SECRET_KEY set nahi hain")
    elif all(fut):
        verdict = "Sab futures endpoints theek hain."
    elif spot_ok and not any(fut):
        verdict = ("Key aur signature theek hain (spot chal raha hai), par teeno futures endpoints reject ho rahe hain. "
                   "Sambhavna: is API key ko futures access nahi hai ya futures access band ho gaya. "
                   "CoinSwitch mein API key ki permissions dekhein, ya nayi key banakar Render env update karein.")
    elif not spot_ok and not any(fut):
        verdict = ("Spot aur futures dono reject ho rahe hain: API key/secret galat ya badli hui hai, "
                   "ya server ka clock 60s se zyada aage-peeche hai. Nayi key banakar Render env update karein.")
    else:
        verdict = "Kuch endpoints chal rahe hain aur kuch nahi: neeche ki list dekhein."
    return jsonify({
        "a_verdict": verdict,
        "checks": checks,
        "api_key_length": len(API_KEY),
        "api_key_last4": API_KEY[-4:] if API_KEY else "",
        "secret_set": bool(SECRET_KEY),
        "local_epoch_ms": int(time.time() * 1000),
        "time_ist": now_ist(),
    })


@app.route("/api/wallet")
def wallet_api():
    try:
        wallet = wallet_balances()
        rate, fx_source = cached_call("fx", 60.0, get_usdt_inr_rate, 3600.0)
        return jsonify({
            "ok": True, **wallet,
            "usdt_inr": rate or None,
            "available_inr": round(wallet["available"] * rate, 2) if rate else None,
            "total_inr": round(wallet["total"] * rate, 2) if rate else None,
            "fx_source": fx_source,
        })
    except Exception as exc:
        return jsonify({"ok": False, "error": str(exc)}), 502


@app.route("/api/kill", methods=["POST"])
def kill_switch():
    halt_auto("Manual kill switch")
    out = {"ok": True, "auto": False}
    if request.args.get("close") == "1":
        closed = []
        try:
            with LOCK:
                for coin in list(PAPER["positions"].keys()):
                    close_paper(coin, "KILL SWITCH")
                    closed.append(coin)
            out["closed"] = closed
        except Exception as exc:
            out["close_error"] = str(exc)
    return jsonify(out)


@app.route("/api/auto/resume", methods=["POST"])
def auto_resume():
    STATE["risk"]["halted"] = None
    STATE["settings"]["auto"] = True
    record("AUTO resumed manually")
    return jsonify({"ok": True})


@app.route("/api/risk")
def risk_status():
    return jsonify({
        "paper": True,
        "auto_on": STATE["settings"]["auto"],
        "risk": _risk_roll(),
        "limits": {
            "daily_loss": MAX_DAILY_LOSS_USDT,
            "trades_per_day": MAX_TRADES_PER_DAY,
            "consec_losses": MAX_CONSEC_LOSSES,
            "cooldown_sec": AUTO_COOLDOWN_SEC,
        },
    })


@app.route("/api/paper")
def paper_api():
    with LOCK:
        paper_touch_equity()
        positions = []
        for coin, p in PAPER["positions"].items():
            positions.append({
                "coin": coin, "side": p["side"], "entry": p["entry"], "qty": p["qty"], "margin": p["margin"],
                "leverage": p["leverage"], "liq": p["liq"], "sl": p["sl"], "tp": p["tp"],
                "upnl": paper_upnl(p, MARK.get(coin, p["entry"])),
            })
        trades = list(reversed(PAPER["trades"][-20:]))
        return jsonify({
            "ok": True,
            "stats": paper_stats(),
            "risk": dict(_risk_roll()),
            "positions": positions,
            "trades": trades,
            "assumptions": {
                "fee_pct": PAPER_FEE_PCT, "slippage_pct": PAPER_SLIPPAGE_PCT, "maint_pct": PAPER_MAINT_MARGIN_PCT,
            },
        })


@app.route("/api/paper/reset", methods=["POST"])
def paper_reset():
    try:
        bal = float(request.args.get("balance", PAPER_START_BALANCE))
        if not (0 < bal <= 10_000_000):
            raise ValueError("Balance 0 se bada aur 10,000,000 se chhota hona chahiye.")
    except Exception as exc:
        return jsonify({"ok": False, "msg": str(exc)}), 400
    with LOCK:
        PAPER.update({
            "start": bal, "cash": bal, "positions": {}, "trades": [], "fees": 0.0,
            "peak": bal, "max_dd": 0.0, "created": time.time(),
        })
        STATE["risk"].update({"day": "", "trades": 0, "pnl": 0.0, "consec_losses": 0, "halted": None})
        STATE["pos_meta"] = None
        STATE["traded_candle_ts"] = None
        STATE["last_close_time"] = 0.0
        STATE["settings"]["auto"] = False
        record(f"PAPER account reset to {bal} USDT")
        paper_save()
    return jsonify({"ok": True})


@app.route("/api/trade", methods=["POST"])
def trade_api():
    data = request.get_json(silent=True) or {}
    coin = str(data.get("coin", "SOL")).upper()
    side = str(data.get("side", "")).upper()
    if coin not in COINS:
        return jsonify({"ok": False, "msg": "Unsupported coin"}), 400
    try:
        with LOCK:
            if side == "CLOSE":
                result = close_paper(coin, "MANUAL CLOSE")
            elif side in ("LONG", "SHORT"):
                price_now, _ = price_cached(coin, 1.5)
                candles = live_candles(coin, STATE["settings"].get("strategy_tf", "5m"), price_now)
                c_low = candles[-1]["low"] if candles else 0.0
                c_high = candles[-1]["high"] if candles else 0.0
                c_ts = candles[-1]["time"] if candles else None
                result = open_paper(
                    coin, side, STATE["settings"]["amount"], STATE["settings"]["leverage"],
                    False, c_low, c_high, c_ts,
                )
            else:
                raise CoinSwitchError("Side LONG, SHORT ya CLOSE hona chahiye.")
        return jsonify({"ok": True, "msg": f"{coin} {side} PAPER order execute ho gaya.", "result": result})
    except Exception as exc:
        record(f"ORDER ERROR {coin} {side}: {exc}")
        return jsonify({"ok": False, "msg": str(exc)}), 400


@app.route("/api/data")
def api_data():
    coin = request.args.get("coin", "SOL").upper()
    interval = request.args.get("interval", "1m")
    if coin not in COINS:
        coin = "SOL"

    price, change = 0.0, 0.0
    candles = []
    errors = []

    try:
        price, change = price_cached(coin, 2.0, 300.0)
    except Exception as exc:
        errors.append(f"Price: {exc}")

    try:
        candles = live_candles(coin, interval, price, 300.0)
        if candles and price == 0:
            price = float(candles[-1]["close"])
    except Exception as exc:
        errors.append(f"Candles: {exc}")

    wallet = wallet_balances()

    usdt_inr, fx_source = 0.0, "unavailable"
    try:
        usdt_inr, fx_source = cached_call("fx", 60.0, get_usdt_inr_rate, 3600.0)
    except Exception as exc:
        errors.append(f"FX: {exc}")

    if price > 0:
        with LOCK:
            paper_protect(coin, price)
            paper_touch_equity()

    pos = get_position(coin)
    pos_msg, trail_msg, pos_obj, entry, live_pct, pos_size_pct, live_gross, live_pnl = (
        "No Position", "Trailing / Candle Target: -", None, 0.0, 0.0, 0.0, 0.0, 0.0,
    )
    if pos:
        side = pos["position_side"]
        entry = float(pos["avg_entry_price"])
        live_pnl = float(pos["unrealised_pnl"])
        margin = float(pos["position_margin"])
        notional_val = float(pos["position_size"]) * entry
        live_pct = (live_pnl / margin * 100) if margin else 0.0
        pos_size_pct = (live_pnl / notional_val * 100) if notional_val else 0.0
        live_gross = live_pnl
        _raw_p = PAPER["positions"].get(coin, {})
        _net_tgt_usdt = float(pos["position_size"]) * entry * STATE["settings"]["tp_net_pct"] / 100.0
        trail_msg = f"Net TP Price: {px_both(pos['take_profit'])} (Net Profit Target: {money(_net_tgt_usdt)} = +{STATE['settings']['tp_net_pct']}% of pos size) | Hard SL: {px_both(pos['stop_loss'])}"
        pos_msg = (
            f"PAPER Open: {coin} {side} @ {px_both(entry)} | Size {pos['position_size']} | "
            f"Lev {pos['leverage']}x | Liq {px(pos['liquidation_price'])} | SL {px(pos['stop_loss'])} | TP {px(pos['take_profit'])}"
        )
        pos_obj = {"side": side, "coin": coin}

    if not pos and STATE["settings"]["auto"]:
        dg = STATE.get("auto_diag")
        if dg and dg.get("coin") == coin and time.time() - dg.get("t", 0) < 15:
            trail_msg = dg["text"]
    pos_sig = "LONG 🟢" if change >= 0 else "SHORT 🔴"
    bot_running = bool(BG_THREAD is not None and BG_THREAD.is_alive())
    if not bot_running:
        errors.append("Background bot band hai: " + bot_status_text())
    if any("HTTP 401" in e for e in errors):
        errors.append("➡️ 401: CoinSwitch ne access nahi diya. /api/diag kholkar dekhein kaun sa endpoint reject kar raha hai")
    err_text = " | ".join(errors) if errors else STATE.get("last_error")

    now_t = time.time()
    with LOCK:
        has_pos = bool(PAPER["positions"])
    stale_age = None
    for k in ("price:" + coin, "candles:" + coin + ":" + interval):
        if k in _CACHE and now_t - STALE.get(k, 0.0) < 15.0:
            stale_age = max(stale_age or 0, int(now_t - _CACHE[k][0]))
    hb_info = {
        "running": bot_running,
        "active": bool(STATE["settings"]["auto"]) or has_pos,
        "loop_age": int(now_t - HB["loop"]) if HB["loop"] else None,
        "ok_age": int(now_t - HB["ok"]) if HB["ok"] else None,
        "errors_today": HB["err"] if HB["err_day"] == now_ist("%Y-%m-%d") else 0,
        "last_error": HB["last_err"],
        "last_error_age": int(now_t - HB["last_err_t"]) if HB["last_err_t"] else None,
        "in_error": HB["in_error"],
        "stale_age": stale_age,
    }

    stf = STATE["settings"].get("strategy_tf", "5m")
    live_range = {
        "min_1m_pct": STATE["settings"]["min_1m_range_pct"],
        "mode": "OPEN",
        "skew_pct": STATE["settings"].get("skew_pct", 0.01),
    }

    def _rng(cs, step):
        lc = cs[-1]
        lo, hi = float(lc["low"]), float(lc["high"])
        return {"open": float(lc.get("open", 0.0)), "high": hi, "low": lo,
                "pct": ((hi - lo) / lo * 100.0) if lo > 0 else 0.0,
                "secs_left": int(step - (time.time() % step))}

    try:
        if candles:
            live_range["tf"] = dict(_rng(candles, INTERVAL_SECS.get(interval, 60)), interval=interval)
        cs1 = candles if interval == "1m" else live_candles(coin, "1m", price, 300.0)
        if cs1:
            live_range["c1m"] = dict(_rng(cs1, 60), interval="1m")
        cs = candles if interval == stf else live_candles(coin, stf, price, 300.0)
        if cs:
            st = dict(_rng(cs, INTERVAL_SECS.get(stf, 300)), interval=stf)
            if st["open"] > 0 and price > 0:
                up_ex = max(0.0, max(st["high"], price) - st["open"])
                dn_ex = max(0.0, st["open"] - min(st["low"], price))
                st.update(up_ex=up_ex, down_ex=dn_ex, skew_now=(up_ex - dn_ex) / price * 100.0)
            live_range["strat"] = st
    except Exception:
        pass

    return jsonify({
        "hb": hb_info,
        "live_range": live_range,
        "net_tp_move_pct": net_tp_move_pct(STATE["settings"]["tp_net_pct"]),
        "price_usdt": price,
        "change": change,
        "position": pos_sig,
        "candles": candles,
        "history": STATE["history"][:60],
        "balance": wallet["available"],
        "locked": wallet["blocked"],
        "total": wallet["total"],
        "pos_msg": pos_msg,
        "trail_msg": trail_msg,
        "live_pnl": round(live_pnl, 6),
        "live_gross": round(live_gross, 6),
        "live_pct": round(live_pct, 3),
        "pos_size_pct": round(pos_size_pct, 4),
        "pos_obj": pos_obj,
        "entry_usdt": entry,
        "usdt_inr": usdt_inr,
        "fx_source": fx_source,
        "balance_inr": round(wallet["available"] * usdt_inr, 2) if usdt_inr else None,
        "locked_inr": round(wallet["blocked"] * usdt_inr, 2) if usdt_inr else None,
        "total_inr": round(wallet["total"] * usdt_inr, 2) if usdt_inr else None,
        "live_pnl_inr": round(live_pnl * usdt_inr, 2) if usdt_inr else None,
        "paper": True,
        "fee_roundtrip_pct": PAPER_FEE_PCT * 2,
        "bot_running": bot_running,
        "error": err_text,
    })


paper_load()

if CLIENT is None:
    BOT_STATUS = "market-data client nahi bana: " + (CLIENT_ERROR or "COINSWITCH_API_KEY / COINSWITCH_SECRET_KEY set nahi hain")
elif not DASHBOARD_PASSWORD:
    BOT_STATUS = "DASHBOARD_PASSWORD set nahi hai"
else:
    ensure_worker()
print("[paper-bot] background worker:", BOT_STATUS, flush=True)

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=int(os.getenv("PORT", 10000)), debug=False)
