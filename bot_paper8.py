"""CoinSwitch Futures V2 - PAPER TRADING Bot (Render-ready).

v10.1: 6h Resistance / Spot ZONE strategy (both sides) + CoinSwitch-app match / data-safety layer.
  - Latest CLOSED 6h candle with range >= MIN % (default 4%) makes two zones:
      Resistance zone = HIGH +/- zone%   |   Spot zone = LOW +/- zone%   (zone% default 0.5)
  - LONG open : price touches Spot zone, then breaks UP above Spot top (low + zone%).
  - LONG close: price reaches Resistance top (high + zone%)  OR  touches Resistance zone and then
                reverses and breaks below Resistance bottom (high - zone%).
  - SHORT open: price touches Resistance zone, then breaks DOWN below Resistance bottom (high - zone%).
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
ZONE_REFRESH_SEC = 30            # 6h data refresh
ZONE_GRACE_SEC = int(os.getenv("ZONE_GRACE_SEC", "120"))
MAX_TICK_AGE_SEC = float(os.getenv("MAX_TICK_AGE_SEC", "10"))
PRICE_DEV_PCT = float(os.getenv("PRICE_DEV_PCT", "0.3"))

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
    data = unwrap(cached_call("instruments", 600.0, lambda: require_client().instruments(), 3600.0))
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


PRICE_META = {}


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
    if obj:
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
_LOCAL = {}
FEED_LAG = {}
FEED_WARN = {}
LAST_LOG = {"key": None, "t": 0.0}


def cached_call(key, ttl, fn, max_stale=0.0):
    now = time.time()
    hit = _CACHE.get(key)
    if hit and now - hit[0] <= ttl:
        STALE.pop(key, None)
        return hit[1]
    try:
        val = fn()
    except Exception:
        if max_stale > 0 and hit and now - hit[0] <= ttl + max_stale:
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
        STALE.pop(key, None)
        return [dict(c) for c in hit[1]]
    try:
        candles = get_candles(coin, interval)
    except Exception:
        if max_stale > 0 and hit and now - hit[0] <= 5.0 + max_stale:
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

    by_time = {int(c["time"]): c for c in api_closed}
    for t, lc in local.items():
        if t < cur_bucket and t not in by_time and t >= cur_bucket - step * 40:
            by_time[t] = dict(lc)
    closed = [by_time[t] for t in sorted(by_time)]

    # feed health: latest closed candle check (timeframe switch par false lag kam karein)
    latest_closed_ts = int(closed[-1]["time"]) if closed else 0
    if not closed or latest_closed_ts < cur_bucket - step * 3:
        lag = 2
    elif latest_closed_ts < cur_bucket - step:
        lag = 1
    else:
        lag = 0

    FEED_LAG[key] = lag
    prev = FEED_WARN.get(key)
    if prev is None:
        FEED_WARN[key] = {"lag": lag, "t": now, "since": now if lag > 0 else 0.0, "confirmed": 0}
    else:
        if lag > 0 and prev.get("since", 0.0) == 0.0:
            prev["since"] = now
        elif lag == 0:
            prev["since"] = 0.0

        confirmed_lag = (
            lag
            if (lag > 0 and prev.get("since") and now - prev["since"] >= 10.0)
            else (0 if lag == 0 else prev.get("confirmed", 0))
        )
        if confirmed_lag != prev.get("confirmed", 0) and now - prev["t"] >= 60:
            try:
                if confirmed_lag > 0:
                    record(f"⚠️ {coin} {interval} chart kline feed peeche hai ({confirmed_lag} candle missing)")
                elif prev.get("confirmed", 0) > 0:
                    record(f"✅ {coin} {interval} chart kline feed sync ho gaya")
            except Exception:
                pass
            prev["t"] = now
        prev["lag"] = lag
        prev["confirmed"] = confirmed_lag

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
        rate, _src = cached_call("fx", 30.0, get_usdt_inr_rate, 60.0)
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
            close_paper_position(coin, "PAPER SL TRIGGER", price)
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
