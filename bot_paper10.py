"""CoinSwitch Futures V2 - PAPER TRADING Bot (Render-ready).

v10: 6h Resistance / Spot ZONE strategy (both sides) + CoinSwitch-app match / data-safety layer.
  - Latest CLOSED 6h candle with range >= MIN % (default 4%) makes two zones:
      Resistance zone = HIGH +/- zone%   |   Spot zone = LOW +/- zone%   (zone% default 0.5)
  - LONG open : price touches Spot zone, then breaks UP above Spot top (low + zone%).
  - LONG close: price reaches Resistance top (high + zone%)  OR  touches Resistance zone and then
                reverses and breaks below Resistance bottom (high - zone%).
  - SHORT open: price touches Resistance zone, then breaks DOWN below Resistance bottom (high - zone%).
  Data safety (v10): native 6h klines (interval 360) | entry blocked if 6h feed late, ticker stale, or
  last/mark/index price mismatch | dashboard "Data Match" panel to compare with the CoinSwitch app.
  - SHORT close: price reaches Spot bottom (low - zone%)  OR  touches Spot zone and then reverses
                and breaks above Spot top (low + zone%).
Every order is SIMULATED on a virtual USDT wallet. This file has NO real order,
leverage-change, or cancel API calls at all: it only READS market data (ticker,
klines, instrument info, USDT/INR rate), so it cannot place a real trade.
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
EXCHANGE = "EXCHANGE_2"
API_KEY = os.getenv("COINSWITCH_API_KEY", "").strip()
SECRET_KEY = os.getenv("COINSWITCH_SECRET_KEY", "").strip()

MAX_DAILY_LOSS_USDT = float(os.getenv("MAX_DAILY_LOSS_USDT", "5"))
MAX_TRADES_PER_DAY = int(os.getenv("MAX_TRADES_PER_DAY", "20"))
MAX_CONSEC_LOSSES = int(os.getenv("MAX_CONSEC_LOSSES", "3"))
AUTO_COOLDOWN_SEC = int(os.getenv("AUTO_COOLDOWN_SEC", "15"))
MAX_MARGIN_USDT = os.getenv("MAX_MARGIN_USDT", "50")
MIN_MARGIN_USDT = os.getenv("MIN_MARGIN_USDT", "1")
MIN_LEVERAGE = int(os.getenv("MIN_LEVERAGE", "1"))
MAX_LEVERAGE = int(os.getenv("MAX_LEVERAGE", "100"))
DEFAULT_LEVERAGE = int(os.getenv("DEFAULT_LEVERAGE", "10"))
DEFAULT_MARGIN_USDT = os.getenv("DEFAULT_MARGIN_USDT", "").strip() or "10"
USDT_INR_RATE_FALLBACK = os.getenv("USDT_INR_RATE", "").strip()

PAPER_START_BALANCE = float(os.getenv("PAPER_START_BALANCE", "100"))
TAKER_FEE_PCT = float(os.getenv("PAPER_FEE_PCT", os.getenv("TAKER_FEE_PCT", "0.06")))
SLIPPAGE_BUFFER_PCT = float(os.getenv("PAPER_SLIPPAGE_PCT", os.getenv("SLIPPAGE_BUFFER_PCT", "0.01")))
PAPER_MAINT_MARGIN_PCT = float(os.getenv("PAPER_MAINT_MARGIN_PCT", "0.5"))
PAPER_STATE_FILE = os.getenv("PAPER_STATE_FILE", "/tmp/paper_body_chain_state.json")

DEFAULT_ZONE_PCT = float(os.getenv("ZONE_PCT", "0.5"))
DEFAULT_MIN_CANDLE_PCT = float(os.getenv("MIN_ZONE_CANDLE_PCT", "4"))
DEFAULT_TP_NET_PCT = float(os.getenv("TP_NET_PCT", "0.8"))
ZONE_TF_SECS = 6 * 3600          # 6h candle (UTC aligned: 00/06/12/18 UTC)
ZONE_LOOKBACK_WINDOWS = 2        # fallback: 2 x 50 one-hour candles = ~16 closed 6h candles
ZONE_CANDLES = 18                # native 6h: itni candles ka window (~4.5 din)
ZONE_REFRESH_SEC = 60            # 6h data refresh (klines limit 30/60s hai, isliye kam calls)
ZONE_GRACE_SEC = int(os.getenv("ZONE_GRACE_SEC", "120"))   # candle close ke baad itna wait, phir "feed late"
MAX_TICK_AGE_SEC = float(os.getenv("MAX_TICK_AGE_SEC", "10"))   # 0 = ticker age check off
PRICE_DEV_PCT = float(os.getenv("PRICE_DEV_PCT", "0.3"))        # last vs mark max % fark (index ke liye 2x)

DASHBOARD_USER = os.getenv("DASHBOARD_USER", "admin")
DASHBOARD_PASSWORD = os.getenv("DASHBOARD_PASSWORD", "")

app = Flask(__name__)
HTTP = requests.Session()
COINS = ["BTC", "ETH", "SOL", "DOGE", "XRP", "ADA", "BNB"]
INTERVALS = {"1m": "1", "5m": "5", "15m": "15", "1h": "60", "4h": "240", "1d": "1440"}
LOCK = threading.RLock()
RATE = {"until": 0.0, "wait": 15.0}
INTERVAL_SECS = {"1m": 60, "5m": 300, "15m": 900, "1h": 3600, "4h": 14400, "1d": 86400}
TZ_OFFSET_MIN = int(os.getenv("TZ_OFFSET_MIN", "330"))
TZ_LABEL = os.getenv("TZ_LABEL", "IST")


def now_ist(fmt="%Y-%m-%d %H:%M:%S"):
    return time.strftime(fmt, time.gmtime(time.time() + TZ_OFFSET_MIN * 60))


HB = {"loop": 0.0, "ok": 0.0, "err": 0, "err_day": "", "last_err": "", "last_err_t": 0.0, "in_error": False, "err_since": 0.0}
STALE = {}

STATE = {
    "settings": {
        "auto": False,
        "leverage": max(MIN_LEVERAGE, min(MAX_LEVERAGE, DEFAULT_LEVERAGE)),
        "amount": float(DEFAULT_MARGIN_USDT),
        "sl": 1.0,
        "auto_coin": "SOL",
        "zone_pct": DEFAULT_ZONE_PCT,
        "min_candle_pct": DEFAULT_MIN_CANDLE_PCT,
        "tp_net_pct": DEFAULT_TP_NET_PCT,
    },
    "paper_balance": PAPER_START_BALANCE,
    "positions": {},
    "history": [],
    "trades": [],
    "last_price": 0.0,
    "last_time": 0.0,
    "last_close_time": 0.0,
    "traded_candle_ts": None,
    "zone_state": {},
    "last_error": None,
    "fx_error": None,
    "risk": {"day": "", "trades": 0, "pnl": 0.0, "consec_losses": 0, "halted": None},
}


class CoinSwitchError(RuntimeError):
    pass


class CoinSwitchMarketClient:
    """READ-ONLY CoinSwitch Futures V2 market data client."""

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

    def get(self, path, params=None):
        if time.time() < RATE["until"]:
            raise CoinSwitchError(f"CoinSwitch HTTP 429: rate-limit backoff, {int(RATE['until'] - time.time()) + 1}s baad dobara koshish")
        full_path = path
        if params:
            query = urllib.parse.urlencode(params)
            full_path += ("&" if "?" in full_path else "?") + query
        signed_path = urllib.parse.unquote_plus(full_path)

        resp = None
        for attempt in range(2):
            epoch = str(int(time.time() * 1000))
            message = ("GET" + signed_path + epoch).encode("utf-8")
            signature = self.private_key.sign(message).hex()
            headers = {
                "Content-Type": "application/json",
                "X-AUTH-APIKEY": self.api_key,
                "X-AUTH-SIGNATURE": signature,
                "X-AUTH-EPOCH": epoch,
            }
            try:
                resp = HTTP.get(BASE_URL + signed_path, headers=headers, timeout=(4.0, 10.0))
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
        return self.get("/trade/api/v2/24hr/ticker", {"exchange": "coinswitchx", "symbol": "USDT/INR"})

    def ticker(self, symbol):
        return self.get("/trade/api/v2/futures/ticker", {"exchange": EXCHANGE, "symbol": symbol})

    def klines(self, symbol, interval, window_secs=None, end_offset_secs=0):
        params = {"exchange": EXCHANGE, "symbol": symbol, "interval": interval, "limit": 50}
        if window_secs:
            end_ms = int(time.time() * 1000) - int(end_offset_secs) * 1000
            params["start_time"] = end_ms - int(window_secs) * 1000
            params["end_time"] = end_ms
        return self.get("/trade/api/v2/futures/klines", params)

    def instruments(self):
        return self.get("/trade/api/v2/futures/instrument_info", {"exchange": EXCHANGE})


CLIENT = None
CLIENT_ERROR = None
try:
    CLIENT = CoinSwitchMarketClient(API_KEY, SECRET_KEY)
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
        raise CoinSwitchError(CLIENT_ERROR or "CoinSwitch market data client unavailable")
    return CLIENT


def get_instrument(symbol):
    data = unwrap(cached_call("instruments", 600.0, lambda: require_client().instruments(), 86400.0))
    if isinstance(data, dict):
        item = data.get(symbol) or data.get(symbol.lower()) or data.get(symbol.upper())
        if item:
            return item
    return None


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


PRICE_META = {}   # coin -> ticker ka last/mark/index/timestamp (data-match + safety checks ke liye)


def _ticker_obj(data):
    if isinstance(data, dict):
        if "last_price" in data:
            return data
        for v in data.values():
            r = _ticker_obj(v)
            if r:
                return r
    elif isinstance(data, list):
        for v in data:
            r = _ticker_obj(v)
            if r:
                return r
    return None


def _fnum(x):
    try:
        v = float(x)
        return v if v > 0 else 0.0
    except Exception:
        return 0.0


def get_price(coin):
    symbol = coin + "USDT"
    data = unwrap(require_client().ticker(symbol))
    obj = _ticker_obj(data)
    p = None
    if obj:                                    # exchange ka last traded price pehle
        try:
            p = Decimal(str(obj.get("last_price")))
        except Exception:
            p = None
    if p is None or p <= 0:
        p = find_num(data, {"last_price", "lastprice", "mark_price", "price", "index_price"})
    if p is None or p <= 0:
        raise CoinSwitchError(f"Ticker me valid price nahi mila: {data}")
    if obj:
        ts = 0
        try:
            ts = int(float(obj.get("timestamp", 0) or 0))
        except Exception:
            ts = 0
        if 0 < ts < 10_000_000_000:
            ts *= 1000
        PRICE_META[coin] = {
            "last": float(p), "mark": _fnum(obj.get("mark_price")), "index": _fnum(obj.get("index_price")),
            "bid": _fnum(obj.get("best_bid_price")), "ask": _fnum(obj.get("best_ask_price")),
            "ts": ts, "fetched": time.time(),
        }
    change = find_num(data, {"price_change_percent", "change_24_hour", "change_percent", "pricechangepercent", "price_24h_pcnt"}) or Decimal("0")
    return float(p), float(change)


def price_health(coin):
    """(ok, reason, info). Sirf NAYI entry rokta hai; open position ka SL/TP/exit nahi."""
    m = PRICE_META.get(coin)
    if not m:
        return False, "ticker data abhi nahi aaya", {}
    now = time.time()
    last, mark, idx = m["last"], m["mark"], m["index"]
    age = max(0.0, now - m["ts"] / 1000.0) if m.get("ts") else None
    dev_mark = abs(last - mark) / mark * 100.0 if mark else None
    dev_idx = abs(last - idx) / idx * 100.0 if idx else None
    info = {"last": last, "mark": mark, "index": idx, "tick_age": age, "dev_mark": dev_mark, "dev_index": dev_idx}
    if MAX_TICK_AGE_SEC > 0 and age is not None and age > MAX_TICK_AGE_SEC:
        return False, f"ticker {age:.0f}s purana", info
    if dev_mark is not None and dev_mark > PRICE_DEV_PCT:
        return False, f"last vs mark price {dev_mark:.2f}% alag", info
    if dev_idx is not None and dev_idx > PRICE_DEV_PCT * 2:
        return False, f"last vs index price {dev_idx:.2f}% alag", info
    return True, "", info


def _fetch_klines_raw(symbol, interval):
    """Pehle explicit time-window ke saath (latest candles pakkad me aayein), fail/empty ho to purana tarika."""
    step = INTERVAL_SECS.get(interval, 60)
    iv = INTERVALS.get(interval, "1")
    try:
        data = unwrap(require_client().klines(symbol, iv, window_secs=step * 50))
        if isinstance(data, dict):
            data = data.get("candles", data.get("list", []))
        if isinstance(data, list) and data:
            return data
    except CoinSwitchError as exc:
        if "429" in str(exc):
            raise
    except Exception:
        pass
    data = unwrap(require_client().klines(symbol, iv))
    if isinstance(data, dict):
        data = data.get("candles", data.get("list", []))
    return data


def _parse_candles(data):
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


def get_candles(coin, interval="1m"):
    symbol = coin + "USDT"
    return _parse_candles(_fetch_klines_raw(symbol, interval))


def record(msg):
    STATE["history"].insert(0, now_ist() + " " + TZ_LABEL + " | " + str(msg)[:700])
    del STATE["history"][150:]


def round_step(value, step):
    value, step = D(value), D(step)
    if step <= 0:
        raise CoinSwitchError("Exchange quantity/price step invalid")
    return (value / step).to_integral_value(rounding=ROUND_DOWN) * step


def tick_step(info):
    precision = int(info.get("price_precision", 2))
    tick = D(info.get("tick_size", "1"))
    return tick * (Decimal(10) ** (-precision))


def to_tick(value, info):
    if not info:
        return round(float(value), 6)
    try:
        tick = tick_step(info)
        return float((D(value) / tick).to_integral_value(rounding=ROUND_HALF_UP) * tick)
    except Exception:
        return round(float(value), 6)


def tp_to_tick(side, value, info):
    if not info:
        return round(float(value), 6)
    try:
        tick = tick_step(info)
        mode = ROUND_CEILING if side == "LONG" else ROUND_FLOOR
        return float((D(value) / tick).to_integral_value(rounding=mode) * tick)
    except Exception:
        return round(float(value), 6)


_CACHE = {}
_TICKS = {}
_LOCAL = {}      # (coin, interval) -> {bucket_ts: candle} : bot ke apne tick-based finished candles
FEED_LAG = {}    # (coin, interval) -> last 2 closed candles me se kitni missing hain (0 = feed theek)
FEED_WARN = {}   # log spam rokne ke liye
LAST_LOG = {"key": None, "t": 0.0}


def cached_call(key, ttl, fn, max_stale=0.0):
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


def price_cached(coin, ttl=1.5, max_stale=0.0):
    return cached_call("price:" + coin, ttl, lambda: get_price(coin), max_stale)


def candles_cached(coin, interval="1m", max_stale=0.0):
    step = INTERVAL_SECS.get(interval, 60)
    key = "candles:" + coin + ":" + interval
    now = time.time()
    bucket = int(now // step)
    hit = _CACHE.get(key)
    if hit and now - hit[0] <= 5.0 and hit[2] == bucket:
        return [dict(c) for c in hit[1]]
    try:
        candles = get_candles(coin, interval)
    except Exception:
        if hit and now - hit[0] <= 5.0 + max_stale:
            STALE[key] = time.time()
            return [dict(c) for c in hit[1]]
        raise
    _CACHE[key] = (time.time(), candles, bucket)
    STALE.pop(key, None)
    return [dict(c) for c in candles]


def live_candles(coin, interval, price, max_stale=0.0):
    candles = candles_cached(coin, interval, max_stale)
    step = INTERVAL_SECS.get(interval, 60)
    now = time.time()
    cur_bucket = int(now // step) * step

    api_closed = [dict(c) for c in candles if int(c["time"]) < cur_bucket]
    live_from_api = next((dict(c) for c in candles if int(c["time"]) == cur_bucket), None)

    px_val = float(price) if price and price > 0 else (
        float(live_from_api["close"]) if live_from_api else (float(api_closed[-1]["close"]) if api_closed else 0.0)
    )

    key = (coin, interval)
    local = _LOCAL.setdefault(key, {})
    tk = _TICKS.get(key)

    # purani (ab complete) bucket ko local candle ke roop me save karo
    if tk and tk["start"] < cur_bucket and tk.get("close"):
        local[tk["start"]] = {
            "time": tk["start"], "open": tk["open"], "high": tk["high"],
            "low": tk["low"], "close": tk["close"], "src": "local",
        }
        for t in sorted(local)[:-60]:
            local.pop(t, None)

    if px_val <= 0:
        return api_closed + ([live_from_api] if live_from_api else [])

    base_open = float(live_from_api["open"]) if live_from_api else (
        float(tk["close"]) if (tk and tk["start"] < cur_bucket and tk.get("close")) else
        (float(api_closed[-1]["close"]) if api_closed else px_val)
    )
    api_high = float(live_from_api["high"]) if live_from_api else px_val
    api_low = float(live_from_api["low"]) if live_from_api else px_val

    if not tk or tk["start"] != cur_bucket:
        tk = {
            "start": cur_bucket,
            "open": base_open,
            "high": max(base_open, px_val, api_high),
            "low": min(base_open, px_val, api_low),
            "close": px_val,
        }
        _TICKS[key] = tk
    else:
        if live_from_api:
            tk["open"] = base_open
        tk["high"] = max(tk["high"], px_val, api_high)
        tk["low"] = min(tk["low"], px_val, api_low)
        tk["close"] = px_val

    # API candle ko priority; jo candles API me missing hain unhe local se bharo
    by_time = {int(c["time"]): c for c in api_closed}
    for t, lc in local.items():
        if t < cur_bucket and t not in by_time and t >= cur_bucket - step * 40:
            by_time[t] = dict(lc)
    closed = [by_time[t] for t in sorted(by_time)]

    # feed health: last 2 closed candles (cur-1, cur-2) maujood honi chahiye
    lag = sum(1 for k in (1, 2) if (cur_bucket - step * k) not in by_time)
    FEED_LAG[key] = lag
    prev = FEED_WARN.get(key, {"lag": 0, "t": 0.0})
    if lag != prev["lag"] and now - prev["t"] >= 60:
        try:
            if lag > 0:
                record(f"⚠️ {coin} {interval} chart kline feed peeche hai ({lag} candle missing) - sirf chart; 6h zone strategy par asar nahi")
            elif prev["lag"] > 0:
                record(f"✅ {coin} {interval} kline feed theek ho gaya")
        except Exception:
            pass
        FEED_WARN[key] = {"lag": lag, "t": now}
    elif key not in FEED_WARN:
        FEED_WARN[key] = {"lag": lag, "t": 0.0}

    live_bar = {
        "time": cur_bucket,
        "open": tk["open"],
        "high": tk["high"],
        "low": tk["low"],
        "close": px_val,
    }
    return closed[-34:] + [live_bar]


def fx_cached():
    hit = _CACHE.get("fx")
    try:
        return float(hit[1][0]) if hit else 0.0
    except Exception:
        return 0.0


def fx_rate():
    try:
        rate, _src = cached_call("fx", 60.0, get_usdt_inr_rate, 3600.0)
        return float(rate or 0.0)
    except Exception:
        return 0.0


def inr_fmt(x, dec=2):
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


def money(usdt):
    r = fx_cached()
    return f"{inr_fmt(float(usdt) * r)} ({float(usdt):+.4f} USDT)" if r > 0 else f"{float(usdt):+.4f} USDT"


def set_diag(coin, text):
    STATE["auto_diag"] = {"coin": coin, "t": time.time(), "text": text}


def net_tp_price(side, entry, qty, fee_open, net_pct):
    f = TAKER_FEE_PCT / 100.0
    sl_ = SLIPPAGE_BUFFER_PCT / 100.0
    target = qty * entry * net_pct / 100.0
    if side == "LONG":
        return (qty * entry + fee_open + target) / (qty * (1.0 - sl_) * (1.0 - f))
    return (qty * entry - fee_open - target) / (qty * (1.0 + sl_) * (1.0 + f))


def net_tp_move_pct(net_pct):
    f = TAKER_FEE_PCT / 100.0
    return {
        "long": (net_tp_price("LONG", 1.0, 1.0, f, net_pct) - 1.0) * 100.0,
        "short": (1.0 - net_tp_price("SHORT", 1.0, 1.0, f, net_pct)) * 100.0,
    }


def calc_liq_price(side, entry, leverage, info=None):
    lev = max(1.0, float(leverage))
    maint = PAPER_MAINT_MARGIN_PCT / 100.0
    raw = entry * (1.0 - (1.0 / lev) + maint) if side == "LONG" else entry * (1.0 + (1.0 / lev) - maint)
    return to_tick(max(0.0, raw), info)


def paper_save():
    try:
        payload = {
            "paper_balance": STATE["paper_balance"],
            "positions": STATE["positions"],
            "risk": STATE["risk"],
            "traded_candle_ts": STATE["traded_candle_ts"],
            "last_close_time": STATE["last_close_time"],
            "trades": STATE["trades"][-200:],
            "settings": STATE["settings"],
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
        STATE["paper_balance"] = float(data.get("paper_balance", PAPER_START_BALANCE))
        STATE["positions"] = data.get("positions") or {}
        STATE["risk"].update(data.get("risk", {}))
        STATE["traded_candle_ts"] = data.get("traded_candle_ts")
        STATE["last_close_time"] = data.get("last_close_time", 0.0)
        STATE["trades"] = data.get("trades", [])
        saved = data.get("settings")
        if isinstance(saved, dict):
            for k in STATE["settings"]:
                if k in saved:
                    STATE["settings"][k] = saved[k]
        record("Paper state restored from " + PAPER_STATE_FILE)
    except Exception as exc:
        STATE["last_error"] = "paper state load failed: " + str(exc)[:200]


def paper_wallet():
    avail = float(STATE["paper_balance"])
    locked = sum(float(p.get("margin", 0)) for p in STATE["positions"].values())
    return {"available": avail, "blocked": locked, "total": avail + locked, "source": "PAPER VIRTUAL WALLET"}


def get_position(coin):
    return STATE["positions"].get(coin)


def calc_unrealised(pos, price):
    entry = float(pos["entry"])
    qty = float(pos["qty"])
    return (price - entry) * qty if pos["side"] == "LONG" else (entry - price) * qty


def open_paper_position(coin, side, margin, leverage, auto=False, candle_low=0.0, candle_high=0.0, candle_ts=None, zone=None):
    margin = D(margin)
    if margin < D(MIN_MARGIN_USDT):
        raise CoinSwitchError(f"Margin kam se kam {D(MIN_MARGIN_USDT)} USDT hona chahiye.")
    if margin > D(MAX_MARGIN_USDT):
        raise CoinSwitchError(f"Per-trade margin {D(MAX_MARGIN_USDT)} USDT cap se zyada hai.")
    side = str(side).upper()
    if side not in ("LONG", "SHORT"):
        raise CoinSwitchError("Side LONG ya SHORT hona chahiye.")
    leverage = int(leverage)
    symbol = coin + "USDT"

    with LOCK:
        if coin in STATE["positions"]:
            raise CoinSwitchError(f"{symbol} par pehle se PAPER position khuli hai.")

        price, _ = price_cached(coin, 1.0)
        info = get_instrument(symbol)
        if info:
            lev_min, lev_max = D(info.get("min_leverage", 1)), D(info.get("max_leverage", 100))
            if D(leverage) < lev_min or D(leverage) > lev_max:
                raise CoinSwitchError(f"Leverage allowed range {lev_min}-{lev_max}x hai.")

        avail = float(STATE["paper_balance"])
        if float(margin) * 1.01 > avail:
            raise CoinSwitchError(f"Paper wallet me sirf {avail:.4f} USDT available hai.")

        slip = SLIPPAGE_BUFFER_PCT / 100.0
        fill_raw = price * (1.0 + slip) if side == "LONG" else price * (1.0 - slip)
        entry = to_tick(fill_raw, info)

        qty_step = D(info.get("base_quantity_step_size", info.get("lot_size", "0.001"))) if info else D("0.001")
        notional = D(margin) * D(leverage)
        qty = round_step(notional / D(str(entry)), qty_step)
        min_qty = D(info.get("min_base_quantity", "0")) if info else D("0")
        if qty < min_qty or qty <= 0:
            raise CoinSwitchError(f"{symbol}: calculated qty {qty} minimum {min_qty} se kam hai.")

        qty_f = float(qty)
        margin_f = float(margin)
        fee_open = qty_f * entry * TAKER_FEE_PCT / 100.0

        s = STATE["settings"]
        sl_pct = s["sl"] / 100.0
        sl = to_tick(entry * (1.0 - sl_pct) if side == "LONG" else entry * (1.0 + sl_pct), info)
        tp = tp_to_tick(side, net_tp_price(side, entry, qty_f, fee_open, s["tp_net_pct"]), info)
        liq = calc_liq_price(side, entry, leverage, info)

        STATE["paper_balance"] = round(avail - margin_f - fee_open, 6)
        STATE["positions"][coin] = {
            "coin": coin,
            "symbol": symbol,
            "side": side,
            "entry": entry,
            "qty": qty_f,
            "margin": margin_f,
            "leverage": leverage,
            "sl": sl,
            "tp": tp,
            "liq": liq,
            "fee_open": fee_open,
            "opened": now_ist(),
            "candle_low": float(candle_low) if candle_low else entry,
            "candle_high": float(candle_high) if candle_high else entry,
            "candle_ts": candle_ts,
            "auto": bool(auto),
            "tf": "6h-zone" if zone else "manual",
            "zone": zone,
        }
        if auto:
            STATE["risk"]["trades"] += 1
            if candle_ts is not None:
                STATE["traded_candle_ts"] = candle_ts

        net_target = qty_f * entry * s["tp_net_pct"] / 100.0
        record(
            f"🟡 PAPER {coin} {side} {'AUTO' if auto else 'MANUAL'} OPEN @ {px_both(entry)} | Qty {qty_f} | "
            f"Lev {leverage}x | Liq {px(liq)} | SL {px(sl)} | Net TP {px(tp)} [target {money(net_target)}]"
        )
        paper_save()
        return STATE["positions"][coin]


def close_paper_position(coin, reason="MANUAL CLOSE", exit_override=None):
    with LOCK:
        pos = STATE["positions"].pop(coin, None)
        if not pos:
            return {"message": "Is coin par koi open paper position nahi hai."}

        price_now = float(exit_override) if exit_override else price_cached(coin, 1.0)[0]
        slip = SLIPPAGE_BUFFER_PCT / 100.0
        exit_px = price_now * (1.0 - slip) if pos["side"] == "LONG" else price_now * (1.0 + slip)

        entry = float(pos["entry"])
        qty = float(pos["qty"])
        margin = float(pos["margin"])
        fee_open = float(pos.get("fee_open", 0.0))
        fee_close = qty * exit_px * TAKER_FEE_PCT / 100.0

        gross = (exit_px - entry) * qty if pos["side"] == "LONG" else (entry - exit_px) * qty
        net_pnl = gross - fee_open - fee_close

        if reason == "LIQUIDATION":
            returned = 0.0
            net_pnl = -margin - fee_open
        else:
            returned = max(0.0, margin + gross - fee_close)

        STATE["paper_balance"] = round(float(STATE["paper_balance"]) + returned, 6)
        closed_at = now_ist()
        trade = {
            "opened": pos.get("opened", "--"),
            "closed": closed_at,
            "day": closed_at[:10],
            "coin": coin,
            "side": pos["side"],
            "entry": round(entry, 6),
            "exit": round(exit_px, 6),
            "qty": qty,
            "leverage": pos["leverage"],
            "margin": margin,
            "net": round(net_pnl, 6),
            "reason": reason,
            "tf": pos.get("tf", "1m"),
        }
        STATE["trades"].append(trade)
        del STATE["trades"][:-500]
        record_trade_result(net_pnl)
        STATE["last_close_time"] = time.time()
        record(f"🟡 PAPER {coin} {pos['side']} CLOSE ({reason}) @ {px_both(exit_px)} | Net PnL: {money(net_pnl)}")
        paper_save()
        return trade


def _check_zone_exit(pos, price):
    """LONG : price >= res_hi  ya  (res zone touch -> reverse -> price < res_lo).
    SHORT: price <= spot_lo ya  (spot zone touch -> reverse -> price > spot_hi).
    Zone wahi use hota hai jo entry ke time tha. pos["touched"] flag position ke saath save hota hai."""
    z = pos.get("zone")
    if not z or price <= 0:
        return None
    if pos["side"] == "LONG":
        if price >= float(z["res_hi"]):
            return "RESISTANCE TOP HIT (high+zone)"
        if price >= float(z["res_lo"]):
            if not pos.get("touched"):
                pos["touched"] = True
                paper_save()
        elif pos.get("touched"):
            return "RESISTANCE TOUCH + REVERSAL BREAK DOWN"
    else:
        if price <= float(z["spot_lo"]):
            return "SPOT BOTTOM HIT (low-zone)"
        if price <= float(z["spot_hi"]):
            if not pos.get("touched"):
                pos["touched"] = True
                paper_save()
        elif pos.get("touched"):
            return "SPOT TOUCH + REVERSAL BREAK UP"
    return None


def monitor_paper_protection(coin, price, pos):
    if not pos or price <= 0:
        return
    sl, tp, liq = float(pos.get("sl", 0)), float(pos.get("tp", 0)), float(pos.get("liq", 0))
    if pos["side"] == "LONG":
        if liq > 0 and price <= liq:
            close_paper_position(coin, "LIQUIDATION", liq)
            return
        elif sl > 0 and price <= sl:
            close_paper_position(coin, "PAPER SL TRIGGER", price)   # gap ho to asli (kharab) price par fill
            return
        elif tp > 0 and price >= tp:
            close_paper_position(coin, "PAPER NET TP", tp)
            return
    else:
        if liq > 0 and price >= liq:
            close_paper_position(coin, "LIQUIDATION", liq)
            return
        elif sl > 0 and price >= sl:
            close_paper_position(coin, "PAPER SL TRIGGER", price)
            return
        elif tp > 0 and price <= tp:
            close_paper_position(coin, "PAPER NET TP", tp)
            return

    try:
        reason = _check_zone_exit(pos, price)
        if reason:
            close_paper_position(coin, reason)
    except Exception:
        pass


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


def risk_block_reason():
    r = _risk_roll()
    if r["halted"]:
        return f"HALTED: {r['halted']}"
    if r["pnl"] <= -abs(MAX_DAILY_LOSS_USDT):
        halt_auto(f"Daily loss limit {MAX_DAILY_LOSS_USDT} USDT hit")
        return f"Daily loss limit {MAX_DAILY_LOSS_USDT} USDT hit"
    if r["trades"] >= MAX_TRADES_PER_DAY:
        halt_auto("Max trades/day reached")
        return "Max trades/day reached"
    if r["consec_losses"] >= MAX_CONSEC_LOSSES:
        halt_auto(f"{MAX_CONSEC_LOSSES} consecutive losses hit")
        return f"{MAX_CONSEC_LOSSES} consecutive losses hit"
    rem = AUTO_COOLDOWN_SEC - (time.time() - STATE["last_close_time"])
    if rem > 0:
        return f"Cooldown {int(rem) + 1}s"
    return None


def record_trade_result(pnl):
    r = _risk_roll()
    r["pnl"] += float(pnl)
    r["consec_losses"] = (r["consec_losses"] + 1) if pnl < 0 else 0


def _aggregate_6h(coin):
    """1h klines (2 windows) -> completed 6h candles (UTC aligned). Incomplete 6h groups skip."""
    symbol = coin + "USDT"
    rows = {}
    first_err = None
    for i in range(ZONE_LOOKBACK_WINDOWS):
        try:
            data = unwrap(require_client().klines(symbol, INTERVALS["1h"], window_secs=50 * 3600, end_offset_secs=i * 50 * 3600))
            if isinstance(data, dict):
                data = data.get("candles", data.get("list", []))
            for c in _parse_candles(data):
                rows[int(c["time"])] = c
        except Exception as exc:
            if i == 0:
                raise
            first_err = exc
    now = time.time()
    groups = {}
    for t, c in rows.items():
        groups.setdefault(t // ZONE_TF_SECS * ZONE_TF_SECS, {})[t] = c
    out = []
    for b in sorted(groups):
        if b + ZONE_TF_SECS > now:
            continue                      # abhi chal rahi 6h candle
        g = groups[b]
        if len(g) < 6:
            continue                      # hourly data incomplete -> high/low galat ho sakta hai
        cs = [g[t] for t in sorted(g)]
        out.append({
            "time": b,
            "open": cs[0]["open"],
            "high": max(x["high"] for x in cs),
            "low": min(x["low"] for x in cs),
            "close": cs[-1]["close"],
        })
    return out


Z6 = {}   # coin -> {"t": fetch time, "c6": closed 6h candles, "src": data source}


def _native_6h(coin):
    """CoinSwitch ke native 6h klines (interval '360'). Sirf poori band (closed) candles."""
    symbol = coin + "USDT"
    data = unwrap(require_client().klines(symbol, "360", window_secs=ZONE_CANDLES * ZONE_TF_SECS))
    if isinstance(data, dict):
        data = data.get("candles", data.get("list", []))
    now = time.time()
    out = [c for c in _parse_candles(data) if c["time"] + ZONE_TF_SECS <= now]
    if not out:
        raise CoinSwitchError("native 6h klines me koi closed candle nahi mili")
    return out


def _z6_fresh(c6, now):
    """Last closed candle ko band hue 6h + grace se zyada na hua ho, warna naya candle missing = feed late."""
    if not c6:
        return False, 0.0
    lag = now - (c6[-1]["time"] + ZONE_TF_SECS)          # last closed candle band hue kitne sec ho gaye
    return lag <= ZONE_TF_SECS + ZONE_GRACE_SEC, lag


def get_c6(coin):
    now = time.time()
    z = Z6.get(coin)
    if z:
        age = now - z["t"]
        fresh, _ = _z6_fresh(z["c6"], now)
        if age < ZONE_REFRESH_SEC and (fresh or age < 15):
            return z
    try:
        try:
            c6, src = _native_6h(coin), "native 6h (interval 360)"
        except Exception as exc:
            if "429" in str(exc):
                raise
            c6, src = _aggregate_6h(coin), "1h se bani (native fail)"
        z = {"t": now, "c6": c6, "src": src}
        Z6[coin] = z
    except Exception:
        if z and now - z["t"] < 10800:        # purana data max 3 ghante; freshness check entry rokta hai
            return z
        raise
    return z


def build_zone(c6, zone_pct, min_candle_pct):
    """Latest closed 6h candle jiski range (high-low)/low >= min_candle_pct ho -> zones."""
    z = max(0.0, float(zone_pct)) / 100.0
    for c in reversed(c6):
        hi, lo = float(c["high"]), float(c["low"])
        if lo <= 0:
            continue
        rng = (hi - lo) / lo * 100.0
        if rng + 1e-12 >= float(min_candle_pct):
            return {
                "key": f"{int(c['time'])}|{zone_pct}|{min_candle_pct}",
                "ts": int(c["time"]),
                "open": float(c.get("open", 0) or 0), "close": float(c.get("close", 0) or 0),
                "high": hi, "low": lo, "range_pct": rng,
                "res_lo": hi * (1.0 - z), "res_hi": hi * (1.0 + z),
                "spot_lo": lo * (1.0 - z), "spot_hi": lo * (1.0 + z),
            }
    return None


def get_zone(coin):
    s = STATE["settings"]
    z6 = get_c6(coin)
    return build_zone(z6["c6"], s.get("zone_pct", DEFAULT_ZONE_PCT), s.get("min_candle_pct", DEFAULT_MIN_CANDLE_PCT))


def entry_data_block(coin):
    """Nayi entry ke liye data bharosemand hai? (open position ke exit par asar nahi)"""
    z = Z6.get(coin)
    if not z:
        return "6h data nahi mila"
    fresh, lag = _z6_fresh(z["c6"], time.time())
    if not fresh:
        late = int(max(0.0, lag - ZONE_TF_SECS) // 60)
        return f"6h feed peeche hai (naya 6h candle ~{late} min se missing)"
    ok, reason, _ = price_health(coin)
    if not ok:
        return "price check: " + reason
    if ("price:" + coin) in STALE:
        return "price feed stale (cache)"
    return None


def _zone_state(coin, z):
    zs = STATE["zone_state"].get(coin)
    if not zs or zs.get("key") != z["key"]:
        zs = {"key": z["key"], "long": 0, "short": 0}
        STATE["zone_state"][coin] = zs
    return zs


def _advance_zone_stages(zs, z, p):
    """LONG : 0 wait Spot zone touch -> 1 touched; phir price > spot_hi (Spot breakup) = LONG
       SHORT: 0 wait Resistance zone touch -> 1 touched; phir price < res_lo (Res breakdown) = SHORT
       Entry tabhi jab price doosre zone tak pahunch na chuka ho (warna turant exit ho jata)."""
    sig = None
    if zs["long"] == 0 and p <= z["spot_hi"]:
        zs["long"] = 1
    elif zs["long"] == 1 and p > z["spot_hi"]:
        if p < z["res_lo"]:
            sig = "LONG"
        zs["long"] = 0

    if sig is None:
        if zs["short"] == 0 and p >= z["res_lo"]:
            zs["short"] = 1
        elif zs["short"] == 1 and p < z["res_lo"]:
            if p > z["spot_hi"]:
                sig = "SHORT"
            zs["short"] = 0
    return sig


LONG_STAGE_TXT = ("wait Spot zone touch", "Spot touched -> wait breakup above Spot top")
SHORT_STAGE_TXT = ("wait Resistance zone touch", "Resistance touched -> wait breakdown below Res bottom")


def check_auto_strategy(coin, price, zone, zerr=None):
    s = STATE["settings"]
    if not s["auto"] or get_position(coin):
        return
    if zerr:
        set_diag(coin, f"{coin}: 6h zone data error: {str(zerr)[:140]}")
        return
    if not zone:
        set_diag(coin, f"{coin}: last ~16 closed 6h candles me {s.get('min_candle_pct')}%+ candle nahi mili - trade skip")
        return

    dblock = entry_data_block(coin)
    if dblock:
        set_diag(coin, f"{coin}: entry paused - {dblock}")
        return

    zs = _zone_state(coin, zone)
    sig = _advance_zone_stages(zs, zone, price)
    set_diag(coin, f"{coin} 6h zone | LONG: {LONG_STAGE_TXT[zs['long']]} | SHORT: {SHORT_STAGE_TXT[zs['short']]}")
    if sig not in ("LONG", "SHORT"):
        return

    block = risk_block_reason()
    if block:
        set_diag(coin, f"{coin} {sig} signal | {block}")
        return

    zsave = {k: zone[k] for k in ("ts", "high", "low", "res_lo", "res_hi", "spot_lo", "spot_hi")}
    open_paper_position(coin, sig, s["amount"], s["leverage"], True, 0.0, 0.0, None, zsave)
    zs["long"] = 0
    zs["short"] = 0


BG_THREAD = None
BOT_STATUS = "not started"
START_LOCK = threading.Lock()


def background_guard():
    try:
        background_bot()
    except BaseException as exc:
        STATE["worker_death"] = repr(exc)[:300]
        record("WORKER DIED: " + repr(exc)[:200])


def ensure_worker():
    global BG_THREAD, BOT_STATUS
    if CLIENT is None or not DASHBOARD_PASSWORD:
        return
    if BG_THREAD is not None and BG_THREAD.is_alive():
        return
    with START_LOCK:
        if BG_THREAD is not None and BG_THREAD.is_alive():
            return
        BG_THREAD = threading.Thread(target=background_guard, daemon=True, name="paper-body-worker")
        BG_THREAD.start()
        BOT_STATUS = "running"


def background_bot():
    while True:
        HB["loop"] = time.time()
        try:
            s = STATE["settings"]
            coins = set(STATE["positions"].keys())
            auto_coin = s.get("auto_coin", "SOL")
            if s["auto"]:
                coins.add(auto_coin)
            if not coins:
                time.sleep(2)
                continue
            fx_rate()
            for coin in sorted(coins):
                price, _ = price_cached(coin, 1.5)
                if price <= 0:
                    continue
                STATE["last_price"] = price
                STATE["last_time"] = time.time()
                zone, zerr = None, None
                if bool(s["auto"]) and coin == auto_coin and not get_position(coin):
                    try:
                        zone = get_zone(coin)          # network call lock ke bahar
                    except Exception as exc:
                        zerr = str(exc)
                with LOCK:
                    pos = get_position(coin)
                    if pos:
                        monitor_paper_protection(coin, price, pos)
                    if bool(s["auto"]) and coin == auto_coin and not get_position(coin):
                        check_auto_strategy(coin, price, zone, zerr)
            STATE["last_error"] = None
            now = time.time()
            if HB["in_error"]:
                record(f"✅ Market feed recovered | error {int(now - HB['err_since'])}s raha")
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
            if not HB["in_error"]:
                HB["in_error"], HB["err_since"] = True, now
            if key != LAST_LOG["key"] or now - LAST_LOG["t"] > 300:
                record("PAPER BOT error: " + msg)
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
        return Response("Login required", 401, {"WWW-Authenticate": "Basic realm=FutureV2PaperBot"})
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
<title>PAPER Futures V2 Bot — 6H Zone Breakout</title>
<style>
body{font-family:Arial,sans-serif;text-align:center;padding:8px;background:#0f172a;color:#f1f5f9;margin:0}
button{padding:9px 14px;margin:3px;font-size:13px;border-radius:8px;border:1px solid #334155;background:#1e293b;color:#f8fafc;cursor:pointer;font-weight:600}
button:hover{background:#334155}
.long{background:#16a34a;color:#fff;border-color:#15803d}
.long:hover{background:#15803d}
.short{background:#dc2626;color:#fff;border-color:#b91c1c}
.short:hover{background:#b91c1c}
.close{background:#334155;color:#fff;border-color:#475569}
.tf{background:#1e293b;color:#cbd5e1}.tf.active{background:#3b82f6;color:#fff;border-color:#2563eb}
.box{background:#1e293b;border:1px solid #334155;border-radius:10px;padding:12px;margin:10px auto;max-width:900px;text-align:left;box-shadow:0 4px 14px rgba(0,0,0,0.25)}
input,select{padding:7px;margin:4px;font-size:13px;width:105px;border:1px solid #475569;border-radius:6px;background:#0f172a;color:#f8fafc}
.hlbox{background:#0f172a;border:1px solid #3b82f6;border-radius:8px;padding:10px;margin-top:8px}
.tpbox{background:#052e16;border:1px solid #22c55e;border-radius:8px;padding:8px;margin-top:8px;color:#dcfce7}
.slbox{background:#450a0a;border:1px solid #ef4444;border-radius:8px;padding:8px;margin-top:6px;color:#fee2e2}
.liqbox{background:#27272a;border:1px solid #f59e0b;border-radius:8px;padding:8px;margin-top:6px;color:#fef3c7}
.posbox{background:#172554;border:1px solid #60a5fa;border-radius:8px;padding:10px;margin-top:8px}
.today-pnl{padding:8px 10px;border-radius:8px;background:#0f172a;border:1px solid #475569;margin-bottom:8px;font-size:13px}
</style>
</head>
<body>
<h2 style="margin:8px 0">CoinSwitch Futures V2 — PAPER BOT</h2>
<div style="background:#064e3b;border:1px solid #10b981;border-radius:8px;padding:7px;max-width:900px;margin:6px auto;font-weight:bold;color:#a7f3d0;font-size:13px">
  🟡 PAPER TRADING MODE: Virtual USDT wallet simulation — koi REAL order nahi jayega. Strategy: 6h Resistance/Spot zone breakout.
</div>
<div>
  <button onclick="load('BTC')">BTC</button>
  <button onclick="load('ETH')">ETH</button>
  <button onclick="load('SOL')">SOL</button>
  <button onclick="load('DOGE')">DOGE</button>
  <button onclick="load('XRP')">XRP</button>
  <button onclick="load('ADA')">ADA</button>
  <button onclick="load('BNB')">BNB</button>
</div>

<h1 id="p" style="margin:8px 0;color:#38bdf8">Loading...</h1>
<div id="rangeBox" class="box" style="font-size:13px;margin:6px auto">🧱 6h Zone: loading...</div>
<div id="matchBox" class="box" style="font-size:12px;margin:6px auto">🔍 Data Match: loading...</div>

<div class="box" style="display:flex;flex-wrap:wrap;justify-content:space-between;gap:8px;align-items:center">
  <div id="bal" style="color:#34d399;font-weight:bold">💰 Paper Available: --</div>
  <div id="locked" style="color:#fbbf24;font-weight:bold">🔒 Locked: -- | Total: --</div>
  <div id="fx" style="font-size:12px;color:#94a3b8">USDT/INR: loading...</div>
</div>
<div id="hb" style="font-size:12px;margin:4px 0;color:#cbd5e1">🫀 Bot status: loading...</div>

<div class="box">
  <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:6px">
    <b>🧾 Recent Paper Closed Trades (Latest 20)</b>
    <span id="todayPnlBadge" class="today-pnl" style="margin:0">Aaj ka Total P&L: --</span>
  </div>
  <div id="tradesBody" style="max-height:180px;overflow:auto;font-family:monospace;font-size:12px;background:#0f172a;padding:8px;border-radius:6px">Abhi koi closed trade nahi</div>
</div>

<div class="box">
  <div id="pos" style="font-weight:bold;font-size:15px">No Position</div>
  <div id="trailInfo" style="color:#c4b5fd;margin-top:4px;font-size:13px">Net TP / Hard SL: -</div>
  <div id="pnl" style="color:#38bdf8;font-weight:bold;margin-top:4px;font-size:14px">Paper Unrealised PnL: USDT 0</div>

  <div id="openTpSlBox" class="posbox" style="display:none">
    <b>🎯 Open Position TP / SL Update (INR ↔ % Sync)</b><br>
    SL %: <input id="pos_sl_pct" type="number" step="0.05" oninput="syncPosFromPct('sl')">
    SL ₹: <input id="pos_sl_inr" type="number" step="1" oninput="syncPosFromInr('sl')"> &nbsp;|&nbsp;
    TP %: <input id="pos_tp_pct" type="number" step="0.05" oninput="syncPosFromPct('tp')">
    TP ₹: <input id="pos_tp_inr" type="number" step="1" oninput="syncPosFromInr('tp')">
    <button class="long" onclick="updateOpenTpSl()">💾 Reset / Apply TP & SL</button>
  </div>

  <div style="margin-top:10px">
    <button class="long" onclick="trade('LONG')">🟢 PAPER LONG</button>
    <button class="short" onclick="trade('SHORT')">🔴 PAPER SHORT</button>
    <button class="close" onclick="trade('CLOSE')">❌ Close Position</button>
    <button onclick="resetPaper()">🔄 Reset Wallet (__START_BAL__ USDT)</button>
  </div>
</div>

<div class="box">
  <b>⚙️ STRATEGY, MARGIN/LEVERAGE & TP/SL SETTINGS</b><br>
  Coin: <select id="auto_coin" onchange="saveSet()">
    <option>BTC</option><option>ETH</option><option selected>SOL</option><option>DOGE</option><option>XRP</option><option>ADA</option><option>BNB</option>
  </select>
  Lev (__MIN_LEV__–__MAX_LEV__x): <input id="lev" type="number" value="__DEF_LEV__" min="__MIN_LEV__" max="__MAX_LEV__" oninput="onMarginLevInput()" onchange="saveSet()">
  Margin USDT (__MIN_MARGIN__–__MAX_MARGIN__): <input id="amt" type="number" value="__DEF_MARGIN__" min="__MIN_MARGIN__" max="__MAX_MARGIN__" step="0.1" oninput="onMarginLevInput()" onchange="saveSet()">
  <br>
  <b>SL %:</b> <input id="sl" type="number" value="1.0" step="0.05" oninput="syncSetFromPct('sl')" onchange="saveSet()">
  <b>SL ₹:</b> <input id="sl_inr" type="number" step="1" oninput="syncSetFromInr('sl')" onchange="saveSet()">
  <b>TP Net %:</b> <input id="tp_net_pct" type="number" value="0.8" step="0.05" oninput="syncSetFromPct('tp')" onchange="saveSet()">
  <b>TP ₹:</b> <input id="tp_inr" type="number" step="1" oninput="syncSetFromInr('tp')" onchange="saveSet()">

  <div class="hlbox">
    <b>🧱 6H RESISTANCE / SPOT ZONE BREAKOUT</b><br>
    Zone ± %: <input id="zone_pct" type="number" value="__DEF_ZONE__" step="0.1" min="0" onchange="stratChanged()">
    Min 6h Candle %: <input id="min_candle_pct" type="number" value="__DEF_MINC__" step="0.5" min="0" onchange="stratChanged()">
    <div style="font-size:12px;color:#94a3b8;margin-top:4px">
      • Zone: latest closed 6h candle (range &ge; Min %) ka High &plusmn; Zone% = Resistance, Low &plusmn; Zone% = Spot.<br>
      • LONG open: Spot zone touch &rarr; Spot top (low+Zone%) ke upar breakup. SHORT open: Resistance zone touch &rarr; Resistance bottom (high&minus;Zone%) ke niche breakdown.<br>
      • LONG close: Resistance top (high+Zone%) hit YA Resistance zone touch &rarr; reverse &rarr; Resistance bottom ke niche break. SHORT close: Spot bottom (low&minus;Zone%) hit YA Spot zone touch &rarr; reverse &rarr; Spot top ke upar break. (Net TP / SL bhi active.)
    </div>
  </div>

  <div style="margin-top:10px">
    <b>🤖 AUTO PAPER TRADING:</b>
    <select id="auto" onchange="saveSet()">
      <option value="0" selected>OFF</option>
      <option value="1">ON (PAPER)</option>
    </select>
    <span id="autoTxt" style="font-weight:bold;color:#38bdf8">AUTO OFF</span>
    <button class="close" onclick="fetch('/api/kill?close=1',{method:'POST'}).then(()=>{document.getElementById('auto').value='0';document.getElementById('autoTxt').innerText='AUTO OFF';fetchData();})">🛑 STOP + CLOSE</button>
    <button onclick="fetch('/api/auto/resume',{method:'POST'}).then(r=>r.json()).then(d=>{alert(d.ok?'AUTO halt reset ho gaya':'Error');loadSettings();})">♻️ Reset Halt</button>
  </div>
  <div id="tpPreview"></div>
</div>

<div style="margin-top:10px">
  <b>⏱️ CHART TIMEFRAME:</b>
  <button class="tf active" id="tf-1m" onclick="setTF('1m')">1m</button>
  <button class="tf" id="tf-5m" onclick="setTF('5m')">5m</button>
  <button class="tf" id="tf-15m" onclick="setTF('15m')">15m</button>
  <button class="tf" id="tf-1h" onclick="setTF('1h')">1h</button>
</div>

<canvas id="c" width="900" height="360" style="border:1px solid #334155;border-radius:10px;background:#090d16;width:100%;max-width:900px;margin-top:8px"></canvas>

<div class="box">
  <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:6px">
    <b>📜 Paper Trade & Bot Logs</b>
    <button class="close" onclick="clearLogs()">🗑️ Clear Logs</button>
  </div>
  <div id="h" style="max-height:240px;overflow-y:auto;font-family:monospace;font-size:12px;background:#0f172a;padding:8px;border-radius:6px"></div>
</div>

<script>
let FEE_RT=0.0012, MAINT_PCT=0.5, FX=0, NET_MOVE={long:0,short:0}, lastZone=null, cur='SOL', tf='1m', lastCandles=[], lastPriceUsdt=0, curPos=null, posSyncedFor='';

function setTF(t){
  tf=t;
  document.querySelectorAll('.tf').forEach(b=>b.classList.remove('active'));
  let el=document.getElementById('tf-'+t); if(el) el.classList.add('active');
  fetchData();
}
function load(coin){ cur=coin; posSyncedFor=''; fetchData(); }

function fmtINR(n,d){d=(d==null)?2:d;return '₹'+Number(n).toLocaleString('en-IN',{minimumFractionDigits:d,maximumFractionDigits:d});}
function fmtUSDT(n){return 'USDT '+Number(n).toLocaleString('en-US',{minimumFractionDigits:2,maximumFractionDigits:4});}
function fmtPUsdt(u){return FX>0?fmtINR(u*FX,2):fmtUSDT(u);}

function getRefUsdt(){
  if(curPos && Number(curPos.entry)>0) return Number(curPos.entry);
  return Number(lastPriceUsdt)||0;
}

function estLiqUsdt(side, entryUsdt, lev){
  if(!entryUsdt || entryUsdt<=0) return 0;
  let L=Math.max(1, Number(lev)||1);
  let m=(MAINT_PCT||0.5)/100;
  return side==='LONG' ? entryUsdt*(1-(1/L)+m) : entryUsdt*(1+(1/L)-m);
}

function syncSetFromPct(kind){
  let ref=getRefUsdt();
  if(!ref || FX<=0) return;
  let side=(curPos&&curPos.side)?curPos.side:'LONG';
  if(kind==='sl'){
    let pct=parseFloat(document.getElementById('sl').value)||0;
    let pxU=side==='LONG'?ref*(1-pct/100):ref*(1+pct/100);
    document.getElementById('sl_inr').value=(pxU*FX).toFixed(2);
  } else {
    let pct=parseFloat(document.getElementById('tp_net_pct').value)||0;
    let mv=(side==='LONG'?Number(NET_MOVE.long):Number(NET_MOVE.short))||pct;
    let pxU=side==='LONG'?ref*(1+mv/100):ref*(1-mv/100);
    document.getElementById('tp_inr').value=(pxU*FX).toFixed(2);
  }
  updateTpSlPreview();
}

function syncSetFromInr(kind){
  let ref=getRefUsdt();
  if(!ref || FX<=0) return;
  let side=(curPos&&curPos.side)?curPos.side:'LONG';
  if(kind==='sl'){
    let inr=parseFloat(document.getElementById('sl_inr').value)||0;
    let pxU=inr/FX;
    let pct=side==='LONG'?((ref-pxU)/ref*100):((pxU-ref)/ref*100);
    document.getElementById('sl').value=Math.max(0.01,pct).toFixed(3);
  } else {
    let inr=parseFloat(document.getElementById('tp_inr').value)||0;
    let pxU=inr/FX;
    let pct=side==='LONG'?((pxU-ref)/ref*100):((ref-pxU)/ref*100);
    document.getElementById('tp_net_pct').value=Math.max(0.01,pct).toFixed(3);
  }
  updateTpSlPreview();
}

function onMarginLevInput(){
  syncSetFromPct('sl');
  syncSetFromPct('tp');
  updateTpSlPreview();
}

function syncPosInputsIfNeeded(){
  let box=document.getElementById('openTpSlBox');
  if(!curPos){ box.style.display='none'; posSyncedFor=''; return; }
  box.style.display='block';
  let key=cur+'_'+curPos.side+'_'+curPos.entry+'_'+curPos.sl+'_'+curPos.tp;
  if(posSyncedFor===key) return;
  posSyncedFor=key;
  let entry=Number(curPos.entry)||0, sl=Number(curPos.sl)||0, tp=Number(curPos.tp)||0;
  let slPct=entry>0 ? Math.abs((entry-sl)/entry*100) : 0;
  let tpPct=entry>0 ? Math.abs((tp-entry)/entry*100) : 0;
  document.getElementById('pos_sl_pct').value=slPct.toFixed(3);
  document.getElementById('pos_tp_pct').value=tpPct.toFixed(3);
  if(FX>0){
    document.getElementById('pos_sl_inr').value=(sl*FX).toFixed(2);
    document.getElementById('pos_tp_inr').value=(tp*FX).toFixed(2);
  }
}

function syncPosFromPct(kind){
  if(!curPos) return;
  let entry=Number(curPos.entry)||0, side=curPos.side;
  if(kind==='sl'){
    let pct=parseFloat(document.getElementById('pos_sl_pct').value)||0;
    let pxU=side==='LONG'?entry*(1-pct/100):entry*(1+pct/100);
    if(FX>0) document.getElementById('pos_sl_inr').value=(pxU*FX).toFixed(2);
  } else {
    let pct=parseFloat(document.getElementById('pos_tp_pct').value)||0;
    let pxU=side==='LONG'?entry*(1+pct/100):entry*(1-pct/100);
    if(FX>0) document.getElementById('pos_tp_inr').value=(pxU*FX).toFixed(2);
  }
}

function syncPosFromInr(kind){
  if(!curPos || FX<=0) return;
  let entry=Number(curPos.entry)||0, side=curPos.side;
  if(kind==='sl'){
    let inr=parseFloat(document.getElementById('pos_sl_inr').value)||0;
    let pxU=inr/FX;
    let pct=side==='LONG'?((entry-pxU)/entry*100):((pxU-entry)/entry*100);
    document.getElementById('pos_sl_pct').value=Math.max(0.01,pct).toFixed(3);
  } else {
    let inr=parseFloat(document.getElementById('pos_tp_inr').value)||0;
    let pxU=inr/FX;
    let pct=side==='LONG'?((pxU-entry)/entry*100):((entry-pxU)/entry*100);
    document.getElementById('pos_tp_pct').value=Math.max(0.01,pct).toFixed(3);
  }
}

async function updateOpenTpSl(){
  if(!curPos) return;
  let slPriceUsdt = (FX>0 && parseFloat(document.getElementById('pos_sl_inr').value)>0)
    ? (parseFloat(document.getElementById('pos_sl_inr').value)/FX)
    : null;
  let tpPriceUsdt = (FX>0 && parseFloat(document.getElementById('pos_tp_inr').value)>0)
    ? (parseFloat(document.getElementById('pos_tp_inr').value)/FX)
    : null;
  let payload={
    coin: cur,
    sl_pct: parseFloat(document.getElementById('pos_sl_pct').value),
    tp_pct: parseFloat(document.getElementById('pos_tp_pct').value),
    sl_price: slPriceUsdt,
    tp_price: tpPriceUsdt
  };
  let r=await fetch('/api/position/tpsl',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(payload)});
  let d=await r.json();
  if(!r.ok||!d.ok){ alert(d.msg||'TP/SL update failed'); return; }
  posSyncedFor='';
  fetchData();
}

async function clearLogs(){
  let r=await fetch('/api/history/clear',{method:'POST'});
  let d=await r.json();
  if(d.ok) fetchData();
}

async function saveSet(){
  let autoVal = document.getElementById('auto').value;
  let payload={
    leverage: document.getElementById('lev').value,
    amount: document.getElementById('amt').value,
    sl: document.getElementById('sl').value,
    auto: autoVal,
    auto_coin: document.getElementById('auto_coin').value,
    zone_pct: document.getElementById('zone_pct').value,
    min_candle_pct: document.getElementById('min_candle_pct').value,
    tp_net_pct: document.getElementById('tp_net_pct').value
  };
  let r=await fetch('/api/settings',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(payload)});
  let d=await r.json();
  if(!r.ok||!d.ok){alert(d.msg||'Invalid setting'); loadSettings(); return;}
  document.getElementById('autoTxt').innerText = payload.auto=='1' ? ('AUTO ON ('+payload.auto_coin+' | 6h zones)') : 'AUTO OFF';
  syncSetFromPct('sl'); syncSetFromPct('tp'); updateTpSlPreview();
}
async function stratChanged(){ await saveSet(); }
async function trade(side){
  let r=await fetch('/api/trade',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({coin:cur,side:side})});
  let d=await r.json();
  if(!r.ok||!d.ok) alert(d.msg||'Error');
  posSyncedFor='';
  fetchData();
}
async function resetPaper(){
  if(!confirm('Paper wallet aur trade history reset karein?')) return;
  await fetch('/api/paper/reset',{method:'POST'});
  posSyncedFor='';
  fetchData();
}

function updateTpSlPreview(){
  let sl=parseFloat(document.getElementById('sl').value)||0;
  let lev=parseFloat(document.getElementById('lev').value)||10;
  let amt=parseFloat(document.getElementById('amt').value)||10;
  let netp=parseFloat(document.getElementById('tp_net_pct').value)||0;
  let fee=amt*lev*FEE_RT;
  let slGross=amt*lev*sl/100;
  let baseUsdt=getRefUsdt();
  let side=(curPos&&curPos.side)?curPos.side:'LONG';
  let slPriceUsdt=side=='LONG'?baseUsdt*(1-sl/100):baseUsdt*(1+sl/100);
  let mv=Number(side=='LONG'?NET_MOVE.long:NET_MOVE.short)||0;
  let tpPriceUsdt=side=='LONG'?baseUsdt*(1+mv/100):baseUsdt*(1-mv/100);
  let liqUsdt=curPos ? Number(curPos.liq||0) : estLiqUsdt(side, baseUsdt, lev);
  let net=amt*lev*netp/100;

  document.getElementById('tpPreview').innerHTML=
    '<div class="liqbox"><b>⚠️ Est. Liquidation ('+lev+'x | Margin '+amt+' USDT)</b> → Price <b>'+fmtPUsdt(liqUsdt)+'</b>'+(FX>0?' ('+liqUsdt.toFixed(4)+' USDT)':'')+' | Exit: 6h zone break</div>'+
    '<div class="tpbox"><b>🎯 NET TP (+'+netp+'% of pos size)</b> → Price <b>'+fmtPUsdt(tpPriceUsdt)+'</b> | Est Net: <b>+'+net.toFixed(3)+' USDT</b>'+(FX>0?' ('+fmtINR(net*FX)+')':'')+'</div>'+
    '<div class="slbox"><b>🛑 SL ('+sl+'%)</b> → Price <b>'+fmtPUsdt(slPriceUsdt)+'</b> | Est Net: <b>-'+(slGross+fee).toFixed(3)+' USDT</b>'+(FX>0?' ('+fmtINR(-(slGross+fee)*FX)+')':'')+'</div>';
}

function drawChart(){
  let cv=document.getElementById('c'), x=cv.getContext('2d');
  let W=cv.width, H=cv.height;
  x.clearRect(0,0,W,H);
  x.fillStyle='#090d16'; x.fillRect(0,0,W,H);
  if(!lastCandles.length || lastPriceUsdt<=0) return;

  let K=FX>0?FX:1;
  let dispPrice=lastPriceUsdt*K;
  let dispCandles=lastCandles.map(c=>({
    time:c.time, open:c.open*K, high:c.high*K, low:c.low*K, close:c.close*K
  }));

  let priceAxisW=130, padTop=16, padBot=24, plotW=W-priceAxisW, plotH=H-padTop-padBot;
  let vals=[...dispCandles.flatMap(a=>[a.low,a.high]), dispPrice];
  if(curPos){
    if(curPos.entry) vals.push(Number(curPos.entry)*K);
    if(curPos.tp) vals.push(Number(curPos.tp)*K);
    if(curPos.sl) vals.push(Number(curPos.sl)*K);
    if(curPos.liq) vals.push(Number(curPos.liq)*K);
  }
  let lo=Math.min(...vals), hi=Math.max(...vals), rg=(hi-lo)||1;
  lo-=rg*0.06; hi+=rg*0.06; rg=hi-lo;

  let yOf=p=>padTop+((hi-p)/rg)*plotH;
  x.font='11px monospace';
  for(let i=0;i<=6;i++){
    let p=lo+(rg*i/6), y=yOf(p);
    x.strokeStyle='#1e293b'; x.lineWidth=1;
    x.beginPath(); x.moveTo(0,y); x.lineTo(plotW,y); x.stroke();
    x.fillStyle='#94a3b8';
    x.fillText(FX>0?fmtINR(p,2):fmtUSDT(p), plotW+6, y+4);
  }

  const drawLevel=(valUsdt, color, label)=>{
    if(!valUsdt || valUsdt<=0) return;
    let y=yOf(valUsdt*K);
    if(y<padTop || y>padTop+plotH) return;
    x.save();
    x.strokeStyle=color; x.setLineDash([5,4]); x.lineWidth=1.2;
    x.beginPath(); x.moveTo(0,y); x.lineTo(plotW,y); x.stroke();
    x.restore();
    x.fillStyle=color; x.font='bold 10px sans-serif';
    x.fillText(label+' '+(FX>0?fmtINR(valUsdt*K,2):valUsdt.toFixed(2)), 8, y-3);
  };
  if(curPos){
    drawLevel(curPos.entry, '#60a5fa', 'ENTRY');
    drawLevel(curPos.tp, '#22c55e', 'TP');
    drawLevel(curPos.sl, '#ef4444', 'SL');
    drawLevel(curPos.liq, '#f59e0b', 'LIQ');
  }

  const drawBand=(lo,hi,color,fill,label)=>{
    if(!lo||!hi) return;
    let yA=yOf(hi*K), yB=yOf(lo*K);
    if(yB<padTop || yA>padTop+plotH) return;
    let top=Math.max(padTop,yA), bot=Math.min(padTop+plotH,yB);
    x.fillStyle=fill; x.fillRect(0, top, plotW, Math.max(2,bot-top));
    x.strokeStyle=color; x.lineWidth=1; x.setLineDash([]);
    if(yA>=padTop){x.beginPath(); x.moveTo(0,yA); x.lineTo(plotW,yA); x.stroke();}
    if(yB<=padTop+plotH){x.beginPath(); x.moveTo(0,yB); x.lineTo(plotW,yB); x.stroke();}
    x.fillStyle=color; x.font='bold 10px sans-serif';
    x.fillText(label, plotW-92, Math.min(padTop+plotH-3, Math.max(padTop+11, top+11)));
  };
  if(lastZone && !lastZone.none){
    drawBand(lastZone.res_lo, lastZone.res_hi, '#f87171', 'rgba(239,68,68,0.15)', 'RESISTANCE');
    drawBand(lastZone.spot_lo, lastZone.spot_hi, '#4ade80', 'rgba(34,197,94,0.15)', 'SPOT');
  }

  let n=dispCandles.length;
  let slots=Math.max(n+1.5, 14);
  let stepW=plotW/slots;
  let candleW=Math.max(6, Math.min(16, stepW*0.64));
  let lastLabelX=-999;

  dispCandles.forEach((c,i)=>{
    let cx=(i+0.5)*stepW;
    let yH=yOf(c.high), yL=yOf(c.low), yO=yOf(c.open), yC=yOf(c.close);
    let isLive=(i===dispCandles.length-1);
    let bull=c.close>=c.open;
    let col=bull?'#22c55e':'#ef4444';

    if(isLive){
      x.fillStyle='rgba(56,189,248,0.08)';
      x.fillRect(cx-stepW*0.48, padTop, stepW*0.96, plotH);
    }

    x.strokeStyle=col; x.lineWidth=isLive?2:1.4;
    x.beginPath(); x.moveTo(cx,yH); x.lineTo(cx,yL); x.stroke();

    let top=Math.min(yO,yC), h=Math.max(2.5, Math.abs(yC-yO));
    x.fillStyle=col;
    x.fillRect(cx-candleW/2, top, candleW, h);
    if(isLive){
      x.strokeStyle='#e0f2fe'; x.lineWidth=1.4;
      x.strokeRect(cx-candleW/2, top, candleW, h);
    }

    if(cx - lastLabelX >= 58 || isLive){
      let dt=new Date((c.time+19800)*1000);
      let lbl=dt.toISOString().substr(11,5)+(isLive?'*':'');
      x.fillStyle=isLive?'#38bdf8':'#64748b';
      x.font='10px monospace';
      x.fillText(lbl, cx-14, H-6);
      lastLabelX=cx;
    }
  });

  let yL=yOf(dispPrice);
  x.strokeStyle='#38bdf8'; x.setLineDash([4,3]); x.lineWidth=1.3;
  x.beginPath(); x.moveTo(0,yL); x.lineTo(plotW,yL); x.stroke();
  x.setLineDash([]);
  x.fillStyle='#0284c7'; x.fillRect(plotW+2, yL-11, priceAxisW-4, 22);
  x.fillStyle='#ffffff'; x.font='bold 11px monospace';
  x.fillText(FX>0?fmtINR(dispPrice,2):fmtUSDT(dispPrice), plotW+6, yL+4);
}

async function fetchData(){
  try{
    let r=await fetch('/api/data?coin='+cur+'&interval='+tf,{cache:'no-store'});
    let d=await r.json();
    FX=(d.usdt_inr&&d.usdt_inr>0)?d.usdt_inr:0;
    if(Array.isArray(d.candles)&&d.candles.length) lastCandles=d.candles;
    if(typeof d.price_usdt==='number'&&d.price_usdt>0) lastPriceUsdt=d.price_usdt;
    curPos=d.pos_obj||null;
    lastZone=d.zone||null;
    if(d.fee_roundtrip_pct) FEE_RT=d.fee_roundtrip_pct/100;
    if(d.maint_margin_pct) MAINT_PCT=d.maint_margin_pct;
    if(d.net_tp_move_pct) NET_MOVE=d.net_tp_move_pct;

    let dispP=lastPriceUsdt*(FX>0?FX:1);
    document.getElementById('p').innerText=cur+' : '+(FX>0?fmtINR(dispP,2)+' ('+Number(lastPriceUsdt).toFixed(2)+' USDT)':fmtUSDT(lastPriceUsdt))+' | 24h '+(d.change||0)+'%';
    document.getElementById('bal').innerText='💰 Paper Available: '+Number(d.balance||0).toFixed(4)+' USDT | ₹ '+(d.balance_inr==null?'--':Number(d.balance_inr).toLocaleString('en-IN',{maximumFractionDigits:2}));
    document.getElementById('locked').innerText='🔒 Locked: '+Number(d.locked||0).toFixed(4)+' USDT | Total: '+Number(d.total||0).toFixed(4)+' USDT';
    document.getElementById('fx').innerText='1 USDT = ₹ '+(d.usdt_inr||'Unavailable')+' | '+(d.fx_source||'')+(d.error?(' | ⚠️ '+d.error):'');
    document.getElementById('pos').innerText=d.pos_msg||'No Position';
    document.getElementById('trailInfo').innerText=d.trail_msg||'Net TP / Hard SL: -';

    let p=document.getElementById('pnl');
    let pnlVal=Number(d.live_pnl||0);
    let pnlInrStr=(FX>0 && typeof d.live_pnl_inr==='number')?(' | '+fmtINR(d.live_pnl_inr)):'';
    p.innerText='Paper Unrealised PnL: '+pnlVal.toFixed(4)+' USDT'+pnlInrStr+' ('+(d.live_pct||0)+'% on margin / '+(d.pos_size_pct||0)+'% of pos size)';
    p.style.color=pnlVal>=0?'#22c55e':'#ef4444';

    let tPnl=Number(d.today_pnl||0);
    let tPnlInr=(FX>0 && typeof d.today_pnl_inr==='number')?(' ('+fmtINR(d.today_pnl_inr)+')'):'';
    let badge=document.getElementById('todayPnlBadge');
    badge.innerText='Aaj ka Total P&L: '+(tPnl>=0?'+':'')+tPnl.toFixed(4)+' USDT'+tPnlInr;
    badge.style.color=tPnl>=0?'#22c55e':'#ef4444';

    if(Array.isArray(d.history)) document.getElementById('h').innerHTML=d.history.map(x=>'<div>'+x+'</div>').join('')||'No logs';
    if(Array.isArray(d.trades)){
      let K=FX>0?FX:1;
      document.getElementById('tradesBody').innerHTML=d.trades.map(t=>
        '<div style="color:'+(t.net>=0?'#4ade80':'#f87171')+';margin-bottom:2px">'+t.closed+' | '+t.coin+' '+t.side+' '+(FX>0?fmtINR(t.entry*K,2)+' → '+fmtINR(t.exit*K,2):t.entry+' → '+t.exit)+' | '+t.reason+' | net '+Number(t.net).toFixed(4)+' USDT</div>'
      ).join('')||'Abhi koi closed trade nahi';
    }

    syncPosInputsIfNeeded();
    drawChart();
    updateTpSlPreview();
    renderRange(d);
    renderMatch(d);
    document.getElementById('hb').innerText='🫀 Bot: '+(d.bot_running?'✅ Running':'❌ Stopped')+' | Aaj ka Risk/Realised PnL: '+Number(d.risk_pnl||0).toFixed(4)+' USDT'+(d.halted?(' | ⛔ HALTED: '+d.halted):'');
  }catch(e){
    document.getElementById('fx').innerText='⚠️ Fetch error: '+e.message;
  }
}

const LONG_ST=['wait Spot zone touch','Spot touched → wait breakup above Spot top'];
const SHORT_ST=['wait Resistance zone touch','Resistance touched → wait breakdown below Res bottom'];
function renderMatch(d){
  let el=document.getElementById('matchBox'), h=d.health, K=FX>0?FX:1;
  if(!h){el.innerHTML='🔍 Data Match: --';return;}
  let mny=v=>(v&&v>0)?(FX>0?fmtINR(v*K,2)+' <span style="color:#64748b">('+fmtUSDT(v)+')</span>':fmtUSDT(v)):'--';
  let ist=t=>new Date((t+19800)*1000).toISOString().substr(5,11).replace('T',' ');
  let ok=h.price_ok&&!h.stale_cache;
  let s='🔍 <b>Data Match</b> (app se milao) — '+(ok?'<span style="color:#4ade80">✅ price data OK</span>':'<span style="color:#f87171">⛔ entry paused: '+(h.stale_cache?'price stale (cache)':h.price_reason)+'</span>');
  s+='<br>Last: <b>'+mny(h.last)+'</b> | Mark: '+mny(h.mark)+' | Index: '+mny(h.index);
  s+='<br>Ticker age: '+(h.tick_age==null?'--':h.tick_age.toFixed(1)+'s')+' | last vs mark: '+(h.dev_mark==null?'--':h.dev_mark.toFixed(3)+'%')+' (limit '+h.dev_limit+'%)';
  let c=h.last6;
  if(c){
    s+='<br>'+(c.fresh?'<span style="color:#4ade80">✅</span>':'<span style="color:#f87171">⛔ 6h feed '+c.late_min+' min late</span>')+' Last closed 6h candle <b>'+ist(c.ts)+' → '+ist(c.end)+' IST</b> ['+c.src+']';
    s+='<br>O '+mny(c.open)+' | H '+mny(c.high)+' | L '+mny(c.low)+' | C '+mny(c.close);
  } else s+='<br>6h candle data: --';
  el.innerHTML=s;
}
function renderRange(d){
  let el=document.getElementById('rangeBox'), z=d.zone, K=FX>0?FX:1;
  if(!z){el.innerHTML='🧱 6h Zone: --';return;}
  if(z.none){el.innerHTML='🧱 <b>6h Zone</b>: '+(z.msg||'koi qualifying 6h candle nahi');return;}
  let mny=v=>FX>0?fmtINR(v*K,2):fmtUSDT(v);
  let t=new Date((z.ts+19800)*1000).toISOString().substr(5,11).replace('T',' ');
  el.innerHTML='🧱 <b>6h Zone</b> (candle '+t+' IST, range '+Number(z.range_pct).toFixed(2)+'%, High '+mny(z.high)+' / Low '+mny(z.low)+')'+
    '<br><span style="color:#f87171">🔴 Resistance: <b>'+mny(z.res_lo)+' – '+mny(z.res_hi)+'</b></span> | <span style="color:#4ade80">🟢 Spot: <b>'+mny(z.spot_lo)+' – '+mny(z.spot_hi)+'</b></span>'+
    '<br><span style="color:#cbd5e1">LONG: <b>'+LONG_ST[z.long_stage||0]+'</b> | SHORT: <b>'+SHORT_ST[z.short_stage||0]+'</b></span>';
}

async function loadSettings(){
  try{
    let r=await fetch('/api/settings',{cache:'no-store'}); let d=await r.json(); if(!d.ok||!d.settings) return;
    let s=d.settings, set=(id,v)=>{let e=document.getElementById(id); if(e&&v!==undefined) e.value=v;};
    set('lev',s.leverage); set('amt',s.amount); set('sl',s.sl);
    set('auto',s.auto?'1':'0'); set('auto_coin',s.auto_coin);
    set('zone_pct',s.zone_pct); set('min_candle_pct',s.min_candle_pct); set('tp_net_pct',s.tp_net_pct);
    document.getElementById('autoTxt').innerText=s.auto?('AUTO ON ('+s.auto_coin+' | 6h zones)'):'AUTO OFF';
  }catch(e){}
}
setInterval(fetchData, 2000);
loadSettings().then(fetchData);
</script>
</body>
</html>
"""


@app.route("/")
def home():
    page = (
        HTML.replace("__START_BAL__", str(PAPER_START_BALANCE))
        .replace("__MIN_MARGIN__", str(MIN_MARGIN_USDT))
        .replace("__MAX_MARGIN__", str(MAX_MARGIN_USDT))
        .replace("__DEF_MARGIN__", str(STATE["settings"]["amount"]))
        .replace("__MIN_LEV__", str(MIN_LEVERAGE))
        .replace("__MAX_LEV__", str(MAX_LEVERAGE))
        .replace("__DEF_LEV__", str(STATE["settings"]["leverage"]))
        .replace("__DEF_ZONE__", str(STATE["settings"]["zone_pct"]))
        .replace("__DEF_MINC__", str(STATE["settings"]["min_candle_pct"]))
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
        if "zone_pct" in data:
            s["zone_pct"] = float(data["zone_pct"])
        if "min_candle_pct" in data:
            s["min_candle_pct"] = float(data["min_candle_pct"])
        if "tp_net_pct" in data:
            s["tp_net_pct"] = float(data["tp_net_pct"])

        if s["amount"] <= 0 or s["sl"] <= 0 or s["tp_net_pct"] <= 0 or s["zone_pct"] < 0 or s["min_candle_pct"] < 0:
            raise ValueError("Amount, SL%, Net Profit% positive aur Zone%/Min Candle% >= 0 hone chahiye.")
        if not (MIN_LEVERAGE <= s["leverage"] <= MAX_LEVERAGE):
            raise ValueError(f"Leverage {MIN_LEVERAGE}–{MAX_LEVERAGE}x ke beech honi chahiye.")
        if not (D(MIN_MARGIN_USDT) <= D(str(s["amount"])) <= D(MAX_MARGIN_USDT)):
            raise ValueError(f"Margin {MIN_MARGIN_USDT}–{MAX_MARGIN_USDT} USDT ke beech hona chahiye.")
    except Exception as exc:
        s.clear()
        s.update(backup)
        return jsonify({"ok": False, "msg": str(exc)}), 400
    paper_save()
    return jsonify({"ok": True, "settings": s, "mode": "paper"})


@app.route("/api/position/tpsl", methods=["POST"])
def update_position_tpsl():
    data = request.get_json(silent=True) or {}
    coin = str(data.get("coin", "SOL")).upper()
    with LOCK:
        pos = STATE["positions"].get(coin)
        if not pos:
            return jsonify({"ok": False, "msg": f"{coin} par koi open position nahi hai."}), 400
        info = get_instrument(coin + "USDT")
        entry = float(pos["entry"])
        side = pos["side"]

        new_sl = None
        new_tp = None
        if data.get("sl_price") is not None and float(data["sl_price"]) > 0:
            new_sl = to_tick(float(data["sl_price"]), info)
        elif data.get("sl_pct") is not None and float(data["sl_pct"]) > 0:
            p = float(data["sl_pct"]) / 100.0
            new_sl = to_tick(entry * (1.0 - p) if side == "LONG" else entry * (1.0 + p), info)

        if data.get("tp_price") is not None and float(data["tp_price"]) > 0:
            new_tp = tp_to_tick(side, float(data["tp_price"]), info)
        elif data.get("tp_pct") is not None and float(data["tp_pct"]) > 0:
            p = float(data["tp_pct"]) / 100.0
            new_tp = tp_to_tick(side, entry * (1.0 + p) if side == "LONG" else entry * (1.0 - p), info)

        if new_sl is not None:
            pos["sl"] = new_sl
        if new_tp is not None:
            pos["tp"] = new_tp
        paper_save()
        record(f"🎯 {coin} {side} TP/SL reset -> SL {px_both(pos['sl'])} | TP {px_both(pos['tp'])}")
        return jsonify({"ok": True, "position": pos})


@app.route("/api/history/clear", methods=["POST"])
def clear_history():
    with LOCK:
        STATE["history"] = []
        record("🗑️ Log history cleared")
    return jsonify({"ok": True})


@app.route("/healthz")
def healthz():
    return jsonify({
        "ok": True,
        "engine": "paper_futures_v2",
        "bot_running": bool(BG_THREAD is not None and BG_THREAD.is_alive()),
    })


@app.route("/api/paper/reset", methods=["POST"])
def paper_reset():
    with LOCK:
        STATE["paper_balance"] = PAPER_START_BALANCE
        STATE["positions"] = {}
        STATE["trades"] = []
        STATE["traded_candle_ts"] = None
        STATE["risk"] = {"day": now_ist("%Y-%m-%d"), "trades": 0, "pnl": 0.0, "consec_losses": 0, "halted": None}
        record(f"🔄 Paper wallet reset to {PAPER_START_BALANCE} USDT")
        paper_save()
    return jsonify({"ok": True})


@app.route("/api/kill", methods=["POST"])
def kill_switch():
    halt_auto("Manual kill switch")
    out = {"ok": True, "auto": False}
    if request.args.get("close") == "1":
        closed = []
        for coin in list(STATE["positions"].keys()):
            close_paper_position(coin, "KILL SWITCH")
            closed.append(coin)
        out["closed"] = closed
    return jsonify(out)


@app.route("/api/auto/resume", methods=["POST"])
def auto_resume():
    STATE["risk"]["halted"] = None
    STATE["settings"]["auto"] = True
    record("AUTO resumed manually")
    return jsonify({"ok": True})


@app.route("/api/trade", methods=["POST"])
def trade_api():
    data = request.get_json(silent=True) or {}
    coin = str(data.get("coin", "SOL")).upper()
    side = str(data.get("side", "")).upper()
    if coin not in COINS:
        return jsonify({"ok": False, "msg": "Unsupported coin"}), 400
    try:
        if side == "CLOSE":
            result = close_paper_position(coin, "MANUAL CLOSE")
        elif side in ("LONG", "SHORT"):
            result = open_paper_position(
                coin, side, STATE["settings"]["amount"], STATE["settings"]["leverage"], False,
            )
        else:
            raise CoinSwitchError("Side LONG, SHORT ya CLOSE hona chahiye.")
        return jsonify({"ok": True, "msg": f"PAPER {coin} {side} execute ho gaya.", "result": result})
    except Exception as exc:
        record(f"PAPER ORDER ERROR {coin} {side}: {exc}")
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
        price, change = price_cached(coin, 1.5, 300.0)
    except Exception as exc:
        errors.append(f"Price: {exc}")

    try:
        candles = live_candles(coin, interval, price, 300.0)
        if candles and price == 0:
            price = float(candles[-1]["close"])
    except Exception as exc:
        errors.append(f"Candles: {exc}")

    usdt_inr, fx_source = 0.0, "unavailable"
    try:
        usdt_inr, fx_source = cached_call("fx", 60.0, get_usdt_inr_rate, 3600.0)
    except Exception as exc:
        errors.append(f"FX: {exc}")

    _lag = FEED_LAG.get((coin, interval), 0)
    if _lag > 0:
        errors.append(f"Chart feed: {interval} klines {_lag} candle peeche hai (sirf chart, strategy par asar nahi)")

    pos = get_position(coin)
    if price > 0 and pos and ("price:" + coin) not in STALE:
        with LOCK:
            monitor_paper_protection(coin, price, pos)
            pos = get_position(coin)

    wallet = paper_wallet()
    pos_msg, trail_msg, pos_obj, entry, live_pct, pos_size_pct, live_pnl = (
        "No Position", "Net TP / Hard SL: -", None, 0.0, 0.0, 0.0, 0.0
    )
    if pos:
        side = pos["side"]
        entry = float(pos["entry"])
        live_pnl = calc_unrealised(pos, price) if price > 0 else 0.0
        margin = float(pos["margin"])
        notional_val = float(pos["qty"]) * entry
        live_pct = (live_pnl / margin * 100) if margin else 0.0
        pos_size_pct = (live_pnl / notional_val * 100) if notional_val else 0.0
        net_tgt_usdt = notional_val * STATE["settings"]["tp_net_pct"] / 100.0
        trail_msg = (
            f"Net TP: {px_both(pos['tp'])} (Target: {money(net_tgt_usdt)} = +{STATE['settings']['tp_net_pct']}% pos size) | "
            f"Hard SL: {px_both(pos['sl'])}"
        )
        pos_msg = (
            f"PAPER Open: {coin} {side} @ {px_both(entry)} | Size {pos['qty']} | "
            f"Lev {pos['leverage']}x | Liq {px(pos['liq'])} | SL {px(pos['sl'])} | TP {px(pos['tp'])}"
        )
        pos_obj = {
            "side": side,
            "coin": coin,
            "entry": entry,
            "sl": float(pos.get("sl", 0)),
            "tp": float(pos.get("tp", 0)),
            "liq": float(pos.get("liq", 0)),
        }
    elif STATE["settings"]["auto"]:
        dg = STATE.get("auto_diag")
        if dg and dg.get("coin") == coin and time.time() - dg.get("t", 0) < 20:
            trail_msg = dg["text"]

    zone_out = None
    try:
        z = get_zone(coin)
        if z:
            zs = STATE["zone_state"].get(coin) or {}
            same = zs.get("key") == z["key"]
            zone_out = dict(z)
            zone_out["long_stage"] = zs.get("long", 0) if same else 0
            zone_out["short_stage"] = zs.get("short", 0) if same else 0
        else:
            zone_out = {"none": True, "msg": f"last ~16 closed 6h candles me {STATE['settings'].get('min_candle_pct')}%+ candle nahi mili"}
    except Exception as exc:
        errors.append(f"Zone: {exc}")

    health = None
    try:
        ok, reason, pinfo = price_health(coin)
        z6 = Z6.get(coin)
        h6 = None
        if z6 and z6["c6"]:
            fresh, lag = _z6_fresh(z6["c6"], time.time())
            lc = z6["c6"][-1]
            h6 = {"src": z6["src"], "fresh": fresh, "late_min": int(max(0.0, lag - ZONE_TF_SECS) // 60),
                  "ts": lc["time"], "end": lc["time"] + ZONE_TF_SECS,
                  "open": lc["open"], "high": lc["high"], "low": lc["low"], "close": lc["close"]}
        health = {"price_ok": ok, "price_reason": reason, "stale_cache": ("price:" + coin) in STALE,
                  "max_tick_age": MAX_TICK_AGE_SEC, "dev_limit": PRICE_DEV_PCT, **pinfo, "last6": h6}
    except Exception as exc:
        errors.append(f"Health: {exc}")

    today_str = now_ist("%Y-%m-%d")
    today_pnl = sum(float(t.get("net", 0.0)) for t in STATE["trades"] if (t.get("day") or str(t.get("closed", ""))[:10]) == today_str)

    bot_running = bool(BG_THREAD is not None and BG_THREAD.is_alive())
    err_text = " | ".join(errors) if errors else STATE.get("last_error")
    return jsonify({
        "zone": zone_out,
        "health": health,
        "net_tp_move_pct": net_tp_move_pct(STATE["settings"]["tp_net_pct"]),
        "price_usdt": price,
        "change": change,
        "candles": candles,
        "history": STATE["history"][:100],
        "trades": list(reversed(STATE["trades"][-20:])),
        "today_pnl": round(today_pnl, 6),
        "today_pnl_inr": round(today_pnl * usdt_inr, 2) if usdt_inr else None,
        "balance": wallet["available"],
        "locked": wallet["blocked"],
        "total": wallet["total"],
        "pos_msg": pos_msg,
        "trail_msg": trail_msg,
        "live_pnl": round(live_pnl, 6),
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
        "fee_roundtrip_pct": TAKER_FEE_PCT * 2,
        "maint_margin_pct": PAPER_MAINT_MARGIN_PCT,
        "bot_running": bot_running,
        "risk_pnl": _risk_roll()["pnl"],
        "halted": _risk_roll()["halted"],
        "error": err_text,
    })


paper_load()
if CLIENT is not None and DASHBOARD_PASSWORD:
    ensure_worker()

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=int(os.getenv("PORT", 10000)), debug=False)