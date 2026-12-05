code = '''"""CoinSwitch Futures V2 - PAPER TRADING Bot (Render-ready).

Features included:
- All key prices, PnL, balances, and previews shown in INR (alongside USDT)
- Movable Horizontal (H) & Vertical (V) chart lines with live price/time readout + fixed live candle rendering
- History clear option (UI button + /api/history/clear endpoint)
- One-trade setting per candle/line
- Last-5 Jump/Dump rolling window decision logic with Pullback + Bounce entry & Previous 5m Candle trend filter
- Trailing SL with ₹50 minimum profit guard (triggers only after unrealised profit >= ₹50)
- Open position reversal % alert + Reversal Auto-Exit toggle/threshold
"""
import os
import json
import time
import threading
import urllib.parse
import hmac
from decimal import Decimal, InvalidOperation, ROUND_DOWN, ROUND_HALF_UP, ROUND_CEILING, ROUND_FLOOR
from collections import deque
from flask import Flask, jsonify, render_template_string, request, Response
import requests
from cryptography.hazmat.primitives.asymmetric import ed25519

BASE_URL = "https://coinswitch.co"
EXCHANGE = "EXCHANGE_2"
API_KEY = os.getenv("COINSWITCH_API_KEY", "").strip()
SECRET_KEY = os.getenv("COINSWITCH_SECRET_KEY", "").strip()

# Risk guards for auto mode (tunable from Render env)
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

# Paper account / simulation assumptions
PAPER_START_BALANCE = float(os.getenv("PAPER_START_BALANCE", "100"))
TAKER_FEE_PCT = float(os.getenv("PAPER_FEE_PCT", os.getenv("TAKER_FEE_PCT", "0.06")))
SLIPPAGE_BUFFER_PCT = float(os.getenv("PAPER_SLIPPAGE_PCT", os.getenv("SLIPPAGE_BUFFER_PCT", "0.01")))
PAPER_MAINT_MARGIN_PCT = float(os.getenv("PAPER_MAINT_MARGIN_PCT", "0.5"))
PAPER_STATE_FILE = os.getenv("PAPER_STATE_FILE", "/tmp/paper_jump_dump_state.json")

# Last-5 Jump/Dump Strategy parameters + Pullback/Bounce & Anti-Reversal Filters
JUMP_WINDOW_STEPS = int(os.getenv("JUMP_WINDOW_STEPS", "5"))
REQUIRED_BREAKOUT_JUMPS = int(os.getenv("REQUIRED_BREAKOUT_JUMPS", "4"))
MIN_LEG_MOVE_PCT = float(os.getenv("MIN_LEG_MOVE_PCT", "0.04"))          # Minimum 0.04% move to count as a valid jump/dump leg
MIN_CANDLE_BODY_PCT = float(os.getenv("MIN_CANDLE_BODY_PCT", "0.05"))    # Candle must move at least 0.05% from open
MAX_ENTRY_ELAPSED_SEC = int(os.getenv("MAX_ENTRY_ELAPSED_SEC", "225"))   # Avoid final 75s exhaustion of a 5m candle
DEFAULT_PULLBACK_PCT = float(os.getenv("PULLBACK_PCT", "0.12"))          # Required pullback from peak/trough before bounce entry
DEFAULT_REVERSAL_EXIT_PCT = float(os.getenv("REVERSAL_EXIT_PCT", "0.40"))

# Trailing SL & Reversal alert defaults
TRAIL_MIN_PROFIT_INR = float(os.getenv("TRAIL_MIN_PROFIT_INR", "50.0"))
DEFAULT_TRAIL_GAP_PCT = float(os.getenv("TRAIL_GAP_PCT", "0.4"))
DEFAULT_REVERSAL_ALERT_PCT = float(os.getenv("REVERSAL_ALERT_PCT", "0.35"))

DASHBOARD_USER = os.getenv("DASHBOARD_USER", "admin")
DASHBOARD_PASSWORD = os.getenv("DASHBOARD_PASSWORD", "")

app = Flask(__name__)
HTTP = requests.Session()
COINS = ["BTC", "ETH", "SOL", "DOGE", "XRP", "ADA", "BNB"]
INTERVALS = {"1m": "1", "5m": "5", "15m": "15", "1h": "60", "4h": "240", "1d": "1440"}
LOCK = threading.RLock()
RATE = {"until": 0.0, "wait": 15.0}
INTERVAL_SECS = {"1m": 60, "5m": 300, "15m": 900, "1h": 3600, "4h": 14400, "1d": 86400}
TZ_OFFSET_MIN = int(os.getenv("TZ_OFFSET_MIN", "330"))   # IST (UTC+5:30)
TZ_LABEL = os.getenv("TZ_LABEL", "IST")

DEFAULT_TP_NET_PCT = float(os.getenv("TP_NET_PCT", "0.8"))


def now_ist(fmt="%Y-%m-%d %H:%M:%S"):
    return time.strftime(fmt, time.gmtime(time.time() + TZ_OFFSET_MIN * 60))


HB = {
    "loop": 0.0, "ok": 0.0, "err": 0, "err_day": "",
    "last_err": "", "last_err_t": 0.0, "in_error": False, "err_since": 0.0,
}
STALE = {}

STATE = {
    "settings": {
        "auto": False,
        "leverage": max(MIN_LEVERAGE, min(MAX_LEVERAGE, DEFAULT_LEVERAGE)),
        "amount": float(DEFAULT_MARGIN_USDT),
        "sl": 1.0,
        "auto_coin": "SOL",
        "one_trade_per_candle": True,
        "one_trade_per_line": True,
        "strategy_tf": "5m",
        "tp_net_pct": DEFAULT_TP_NET_PCT,
        "trail_enabled": True,
        "trail_gap_pct": DEFAULT_TRAIL_GAP_PCT,
        "reversal_alert_pct": DEFAULT_REVERSAL_ALERT_PCT,
        "reversal_auto_exit": True,
        "reversal_exit_pct": DEFAULT_REVERSAL_EXIT_PCT,
        "pullback_pct": DEFAULT_PULLBACK_PCT,
        "min_leg_pct": MIN_LEG_MOVE_PCT,
        "daily_loss_limit": MAX_DAILY_LOSS_USDT,
    },
    "paper_balance": PAPER_START_BALANCE,
    "positions": {},   # coin -> dict
    "history": [],
    "trades": [],
    "alerts": [],
    "last_price": 0.0,
    "last_time": 0.0,
    "last_close_time": 0.0,
    "traded_candle_ts": None,
    "traded_line_key": None,
    "last_error": None,
    "fx_error": None,
    "risk": {"day": "", "trades": 0, "pnl": 0.0, "consec_losses": 0, "halted": None},
}


class CoinSwitchError(RuntimeError):
    pass


class CoinSwitchMarketClient:
    """READ-ONLY CoinSwitch Futures V2 market data client (NO live order endpoints)."""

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

    def klines(self, symbol, interval):
        return self.get("/trade/api/v2/futures/klines", {"exchange": EXCHANGE, "symbol": symbol, "interval": interval, "limit": 60})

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
    return 85.0, "Default INR fallback (85.0)"


def get_price(coin):
    symbol = coin + "USDT"
    data = unwrap(require_client().ticker(symbol))
    p = find_num(data, {"last_price", "lastprice", "mark_price", "price", "index_price"})
    if p is None or p <= 0:
        raise CoinSwitchError(f"Ticker me valid price nahi mila: {data}")
    change = find_num(data, {"price_change_percent", "change_24_hour", "change_percent", "pricechangepercent"}) or Decimal("0")
    return float(p), float(change)


def get_candles(coin, interval="5m"):
    symbol = coin + "USDT"
    data = unwrap(require_client().klines(symbol, INTERVALS.get(interval, "5")))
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
    del STATE["history"][150:]


def push_alert(msg):
    entry = now_ist() + " " + TZ_LABEL + " | " + str(msg)[:300]
    STATE["alerts"].insert(0, entry)
    del STATE["alerts"][25:]
    record("🚨 REVERSAL ALERT: " + str(msg))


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
        return float(value)
    try:
        tick = tick_step(info)
        return float((D(value) / tick).to_integral_value(rounding=ROUND_HALF_UP) * tick)
    except Exception:
        return float(value)


def tp_to_tick(side, value, info):
    if not info:
        return float(value)
    try:
        tick = tick_step(info)
        mode = ROUND_CEILING if side == "LONG" else ROUND_FLOOR
        return float((D(value) / tick).to_integral_value(rounding=mode) * tick)
    except Exception:
        return float(value)


_CACHE = {}
_TICKS = {}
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


def price_cached(coin, ttl=2.0, max_stale=0.0):
    return cached_call("price:" + coin, ttl, lambda: get_price(coin), max_stale)


def candles_cached(coin, interval="5m", max_stale=0.0):
    step = INTERVAL_SECS.get(interval, 300)
    key = "candles:" + coin + ":" + interval
    now = time.time()
    bucket = int(now // step)
    hit = _CACHE.get(key)
    if hit and now - hit[0] <= 15.0 and hit[2] == bucket:
        return [dict(c) for c in hit[1]]
    try:
        candles = get_candles(coin, interval)
    except Exception:
        if hit and now - hit[0] <= 15.0 + max_stale:
            STALE[key] = time.time()
            return [dict(c) for c in hit[1]]
        raise
    _CACHE[key] = (time.time(), candles, bucket)
    STALE.pop(key, None)
    return [dict(c) for c in candles]


def live_candles(coin, interval, price, max_stale=0.0):
    """Fixed live candle builder: preserves candle open/high/low/close across ticks & rolls cleanly."""
    candles = candles_cached(coin, interval, max_stale)
    step = INTERVAL_SECS.get(interval, 300)
    now = time.time()
    cur_start = int(now // step) * step
    key = (coin, interval)
    tk = _TICKS.get(key)

    if candles and candles[-1]["time"] == cur_start:
        base = dict(candles[-1])
        if not tk or tk["start"] != cur_start:
            tk = {
                "start": cur_start,
                "open": float(base["open"]),
                "high": float(base["high"]),
                "low": float(base["low"]),
                "close": float(base["close"]),
            }
            _TICKS[key] = tk
        if price > 0:
            tk["high"] = max(tk["high"], tk["open"], price)
            tk["low"] = min(tk["low"], tk["open"], price)
            tk["close"] = price
        candles[-1] = {
            "time": cur_start,
            "open": tk["open"],
            "high": max(float(base["high"]), tk["high"]),
            "low": min(float(base["low"]), tk["low"]) if float(base["low"]) > 0 else tk["low"],
            "close": tk["close"],
        }
    else:
        prev_close = float(candles[-1]["close"]) if candles else (price if price > 0 else 0.0)
        ref_p = price if price > 0 else prev_close
        if not tk or tk["start"] != cur_start:
            op_val = prev_close if prev_close > 0 else ref_p
            tk = {
                "start": cur_start,
                "open": op_val,
                "high": max(op_val, ref_p),
                "low": min(op_val, ref_p),
                "close": ref_p,
            }
            _TICKS[key] = tk
        elif price > 0:
            tk["high"] = max(tk["high"], tk["open"], price)
            tk["low"] = min(tk["low"], tk["open"], price)
            tk["close"] = price
        if ref_p > 0:
            candles.append({
                "time": cur_start,
                "open": tk["open"],
                "high": tk["high"],
                "low": tk["low"],
                "close": tk["close"],
            })
    return candles


def fx_cached():
    hit = _CACHE.get("fx")
    try:
        val = float(hit[1][0]) if hit else 0.0
        return val if val > 0 else 85.0
    except Exception:
        return 85.0


def fx_rate():
    try:
        rate, _src = cached_call("fx", 60.0, get_usdt_inr_rate, 3600.0)
        return float(rate or 85.0)
    except Exception:
        return 85.0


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


def paper_save():
    try:
        payload = {
            "paper_balance": STATE["paper_balance"],
            "positions": STATE["positions"],
            "risk": STATE["risk"],
            "traded_candle_ts": STATE["traded_candle_ts"],
            "traded_line_key": STATE["traded_line_key"],
            "trades": STATE["trades"][-200:],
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
        STATE["traded_line_key"] = data.get("traded_line_key")
        STATE["trades"] = data.get("trades", [])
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


def open_paper_position(coin, side, margin, leverage, auto=False, candle_low=0.0, candle_high=0.0, candle_ts=None, line_key=None):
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
        lev_min, lev_max = D(info.get("min_leverage", 1)), D(info.get("max_leverage", 100))
        if D(leverage) < lev_min or D(leverage) > lev_max:
            raise CoinSwitchError(f"Leverage allowed range {lev_min}-{lev_max}x hai.")

        avail = float(STATE["paper_balance"])
        if float(margin) * 1.01 > avail:
            raise CoinSwitchError(f"Paper wallet me sirf {avail:.4f} USDT available hai.")

        slip = SLIPPAGE_BUFFER_PCT / 100.0
        fill_raw = price * (1.0 + slip) if side == "LONG" else price * (1.0 - slip)
        entry = to_tick(fill_raw, info)

        qty_step = D(info.get("base_quantity_step_size", info.get("lot_size", "0.001")))
        notional = D(margin) * D(leverage)
        qty = round_step(notional / D(str(entry)), qty_step)
        min_qty = D(info.get("min_base_quantity", "0"))
        if qty < min_qty or qty <= 0:
            raise CoinSwitchError(f"{symbol}: calculated qty {qty} minimum {min_qty} se kam hai.")

        qty_f = float(qty)
        margin_f = float(margin)
        fee_open = qty_f * entry * TAKER_FEE_PCT / 100.0

        s = STATE["settings"]
        sl_pct = s["sl"] / 100.0
        sl = to_tick(entry * (1.0 - sl_pct) if side == "LONG" else entry * (1.0 + sl_pct), info)
        tp = tp_to_tick(side, net_tp_price(side, entry, qty_f, fee_open, s["tp_net_pct"]), info)

        maint = PAPER_MAINT_MARGIN_PCT / 100.0
        if side == "LONG":
            liq = to_tick(entry * (1.0 - (1.0 / leverage) + maint), info)
        else:
            liq = to_tick(entry * (1.0 + (1.0 / leverage) - maint), info)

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
            "trail_sl": None,
            "trail_active": False,
            "best_price": entry,
            "peak_pnl_inr": 0.0,
            "last_rev_alert_pct": 0.0,
            "tp": tp,
            "liq": liq,
            "fee_open": fee_open,
            "opened": now_ist(),
            "candle_low": float(candle_low) if candle_low else entry,
            "candle_high": float(candle_high) if candle_high else entry,
            "candle_ts": candle_ts,
            "line_key": line_key,
            "auto": bool(auto),
            "tf": "5m",
        }
        if auto:
            STATE["risk"]["trades"] += 1
            if candle_ts is not None:
                STATE["traded_candle_ts"] = candle_ts
            if line_key:
                STATE["traded_line_key"] = line_key

        net_target = qty_f * entry * s["tp_net_pct"] / 100.0
        record(
            f"🟡 PAPER {coin} {side} {'AUTO' if auto else 'MANUAL'} OPEN @ {px_both(entry)} | Qty {qty_f} | "
            f"Lev {leverage}x | SL {px(sl)} | Net TP {px(tp)} [target {money(net_target)}]"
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
        trade = {
            "opened": pos.get("opened", "--"),
            "closed": now_ist(),
            "coin": coin,
            "side": pos["side"],
            "entry": round(entry, 6),
            "exit": round(exit_px, 6),
            "qty": qty,
            "leverage": pos["leverage"],
            "margin": margin,
            "net": round(net_pnl, 6),
            "net_inr": round(net_pnl * fx_cached(), 2),
            "reason": reason,
            "tf": pos.get("tf", "5m"),
        }
        STATE["trades"].append(trade)
        del STATE["trades"][:-500]
        record_trade_result(net_pnl)
        STATE["last_close_time"] = time.time()
        record(f"🟡 PAPER {coin} {pos['side']} CLOSE ({reason}) @ {px_both(exit_px)} | Net PnL: {money(net_pnl)}")
        paper_save()
        return trade


def monitor_paper_protection(coin, price, pos):
    """Option C exit + protection: Liquidation, Trailing SL (after ₹50 profit), Reversal Auto-Exit, Hard SL, Net TP & Alert."""
    if not pos or price <= 0:
        return
    s = STATE["settings"]
    fx = fx_cached()
    side = pos["side"]
    entry = float(pos["entry"])
    unreal_usdt = calc_unrealised(pos, price)
    unreal_inr = unreal_usdt * fx

    peak_inr = max(float(pos.get("peak_pnl_inr", 0.0)), unreal_inr)
    pos["peak_pnl_inr"] = peak_inr

    if side == "LONG":
        best_p = max(float(pos.get("best_price", entry)), price)
        pos["best_price"] = best_p
    else:
        best_p = min(float(pos.get("best_price", entry)), price)
        pos["best_price"] = best_p

    rev_move_pct = (((best_p - price) / best_p * 100.0) if side == "LONG" else ((price - best_p) / best_p * 100.0)) if best_p > 0 else 0.0

    # 1. Reversal % alert on open position
    rev_cfg_pct = float(s.get("reversal_alert_pct", DEFAULT_REVERSAL_ALERT_PCT))
    if rev_cfg_pct > 0 and rev_move_pct >= rev_cfg_pct and abs(rev_move_pct - float(pos.get("last_rev_alert_pct", 0.0))) >= 0.15:
        pos["last_rev_alert_pct"] = round(rev_move_pct, 2)
        push_alert(
            f"{coin} {side} reversal {rev_move_pct:.2f}% from best {px(best_p)} -> now {px(price)} | PnL {inr_fmt(unreal_inr)}"
        )

    # 2. Trailing SL: strictly does NOT trigger/trail until unrealised profit >= ₹50
    trail_on = bool(s.get("trail_enabled", True))
    gap_pct = max(0.05, float(s.get("trail_gap_pct", DEFAULT_TRAIL_GAP_PCT))) / 100.0
    if trail_on and unreal_inr >= TRAIL_MIN_PROFIT_INR:
        pos["trail_active"] = True
        if side == "LONG":
            candidate_trail = best_p * (1.0 - gap_pct)
            floor_p = entry + (TRAIL_MIN_PROFIT_INR / max(fx, 1.0)) / max(float(pos["qty"]), 1e-9)
            new_trail = max(float(pos.get("trail_sl") or 0.0), candidate_trail, min(best_p * 0.999, floor_p))
            pos["trail_sl"] = new_trail
        else:
            candidate_trail = best_p * (1.0 + gap_pct)
            floor_p = entry - (TRAIL_MIN_PROFIT_INR / max(fx, 1.0)) / max(float(pos["qty"]), 1e-9)
            cur_t = pos.get("trail_sl")
            new_trail = min(cur_t, candidate_trail, max(best_p * 1.001, floor_p)) if cur_t else min(candidate_trail, max(best_p * 1.001, floor_p))
            pos["trail_sl"] = new_trail

    sl, tp, liq = float(pos.get("sl", 0)), float(pos.get("tp", 0)), float(pos.get("liq", 0))
    trail_sl = pos.get("trail_sl")
    rev_exit_on = bool(s.get("reversal_auto_exit", True))
    rev_exit_pct = max(0.05, float(s.get("reversal_exit_pct", DEFAULT_REVERSAL_EXIT_PCT)))

    if side == "LONG":
        if liq > 0 and price <= liq:
            close_paper_position(coin, "LIQUIDATION", liq)
        elif trail_sl is not None and unreal_inr >= TRAIL_MIN_PROFIT_INR and price <= float(trail_sl):
            close_paper_position(coin, f"TRAILING SL (₹{unreal_inr:.0f} profit)", float(trail_sl))
        elif rev_exit_on and rev_move_pct >= rev_exit_pct:
            close_paper_position(coin, f"REVERSAL EXIT ({rev_move_pct:.2f}%)", price)
        elif sl > 0 and price <= sl:
            close_paper_position(coin, "PAPER SL TRIGGER", sl)
        elif tp > 0 and price >= tp:
            close_paper_position(coin, "PAPER NET TP", tp)
    else:
        if liq > 0 and price >= liq:
            close_paper_position(coin, "LIQUIDATION", liq)
        elif trail_sl is not None and unreal_inr >= TRAIL_MIN_PROFIT_INR and price >= float(trail_sl):
            close_paper_position(coin, f"TRAILING SL (₹{unreal_inr:.0f} profit)", float(trail_sl))
        elif rev_exit_on and rev_move_pct >= rev_exit_pct:
            close_paper_position(coin, f"REVERSAL EXIT ({rev_move_pct:.2f}%)", price)
        elif sl > 0 and price >= sl:
            close_paper_position(coin, "PAPER SL TRIGGER", sl)
        elif tp > 0 and price <= tp:
            close_paper_position(coin, "PAPER NET TP", tp)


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
    daily_limit = float(STATE["settings"].get("daily_loss_limit", MAX_DAILY_LOSS_USDT))
    if r["pnl"] <= -abs(daily_limit):
        halt_auto(f"Daily loss limit {daily_limit} USDT hit")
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


# --- Last-5 Jump/Dump Breakout Strategy (Option C: Pullback + Bounce + Trend Confirm) ---
_JD_TRACKER = {}


def _update_jump_dump_state(coin, c_ts, price):
    """Track rolling last-5 jump/dump legs + pullback & bounce state for Option C entry."""
    min_leg_pct = max(0.0, float(STATE["settings"].get("min_leg_pct", MIN_LEG_MOVE_PCT))) / 100.0
    pb_pct = max(0.02, float(STATE["settings"].get("pullback_pct", DEFAULT_PULLBACK_PCT))) / 100.0
    tr = _JD_TRACKER.get(coin)
    if not tr or tr.get("candle_ts") != c_ts:
        tr = {
            "candle_ts": c_ts,
            "last_price": price,
            "anchor_price": price,
            "dir": None,  # "up" or "down"
            "leg_peak": price,
            "leg_trough": price,
            "jump_history": deque(maxlen=JUMP_WINDOW_STEPS),
            "dump_history": deque(maxlen=JUMP_WINDOW_STEPS),
            "last_jump_high": None,
            "last_dump_low": None,
            # Pullback & bounce tracking after breakout signal
            "long_armed": False,
            "long_peak": price,
            "long_pb_low": price,
            "long_pulled_back": False,
            "short_armed": False,
            "short_trough": price,
            "short_pb_high": price,
            "short_pulled_back": False,
        }
        _JD_TRACKER[coin] = tr
        return tr

    prev_p = tr["last_price"]
    if price > prev_p:
        if tr["dir"] != "up":
            if tr["dir"] == "down":
                leg_drop = (tr["anchor_price"] - tr["leg_trough"]) / max(tr["anchor_price"], 1e-9)
                if leg_drop >= min_leg_pct:
                    d_low = tr["leg_trough"]
                    is_desc = tr["last_dump_low"] is None or d_low < tr["last_dump_low"]
                    tr["dump_history"].append(is_desc)
                    tr["last_dump_low"] = d_low
            tr["dir"] = "up"
            tr["anchor_price"] = prev_p
            tr["leg_peak"] = price
        else:
            if price > tr["leg_peak"]:
                tr["leg_peak"] = price
    elif price < prev_p:
        if tr["dir"] != "down":
            if tr["dir"] == "up":
                leg_rise = (tr["leg_peak"] - tr["anchor_price"]) / max(tr["anchor_price"], 1e-9)
                if leg_rise >= min_leg_pct:
                    j_high = tr["leg_peak"]
                    is_asc = tr["last_jump_high"] is None or j_high > tr["last_jump_high"]
                    tr["jump_history"].append(is_asc)
                    tr["last_jump_high"] = j_high
            tr["dir"] = "down"
            tr["anchor_price"] = prev_p
            tr["leg_trough"] = price
        else:
            if price < tr["leg_trough"]:
                tr["leg_trough"] = price

    # Update armed pullback & bounce trackers
    if tr["long_armed"]:
        if price > tr["long_peak"] and not tr["long_pulled_back"]:
            tr["long_peak"] = price
            tr["long_pb_low"] = price
        else:
            tr["long_pb_low"] = min(tr["long_pb_low"], price)
            if (tr["long_peak"] - tr["long_pb_low"]) / max(tr["long_peak"], 1e-9) >= pb_pct:
                tr["long_pulled_back"] = True

    if tr["short_armed"]:
        if price < tr["short_trough"] and not tr["short_pulled_back"]:
            tr["short_trough"] = price
            tr["short_pb_high"] = price
        else:
            tr["short_pb_high"] = max(tr["short_pb_high"], price)
            if (tr["short_pb_high"] - tr["short_trough"]) / max(tr["short_trough"], 1e-9) >= pb_pct:
                tr["short_pulled_back"] = True

    tr["last_price"] = price
    return tr


def _finalize_last5_legs(tr):
    """Evaluate strictly over the LAST 5 jump legs and LAST 5 dump legs."""
    min_leg_pct = max(0.0, float(STATE["settings"].get("min_leg_pct", MIN_LEG_MOVE_PCT))) / 100.0
    j_list = list(tr["jump_history"])
    d_list = list(tr["dump_history"])

    if tr["dir"] == "up":
        leg_rise = (tr["leg_peak"] - tr["anchor_price"]) / max(tr["anchor_price"], 1e-9)
        if leg_rise >= min_leg_pct:
            is_asc = tr["last_jump_high"] is None or tr["leg_peak"] > tr["last_jump_high"]
            j_list = (j_list + [is_asc])[-JUMP_WINDOW_STEPS:]
    elif tr["dir"] == "down":
        leg_drop = (tr["anchor_price"] - tr["leg_trough"]) / max(tr["anchor_price"], 1e-9)
        if leg_drop >= min_leg_pct:
            is_desc = tr["last_dump_low"] is None or tr["leg_trough"] < tr["last_dump_low"]
            d_list = (d_list + [is_desc])[-JUMP_WINDOW_STEPS:]

    j_ev = len(j_list)
    a_jmp = sum(1 for x in j_list if x)
    d_ev = len(d_list)
    d_dmp = sum(1 for x in d_list if x)
    return j_ev, a_jmp, d_ev, d_dmp


def check_auto_strategy(coin, price, candles_5m):
    s = STATE["settings"]
    if not s["auto"] or not candles_5m:
        return
    if get_position(coin):
        return
    if not risk_allows_new_trade():
        _r = STATE["risk"]
        set_diag(coin, "AUTO ruka hua: " + (str(_r["halted"]) if _r["halted"] else "cooldown / risk guard"))
        return

    live_c = candles_5m[-1]
    c_open, c_ts = float(live_c["open"]), live_c["time"]
    if c_open <= 0 or price <= 0:
        return

    # Previous closed 5m candle trend check
    prev_bull = True
    prev_bear = True
    if len(candles_5m) >= 2:
        p_c = candles_5m[-2]
        p_o, p_cl = float(p_c.get("open", 0)), float(p_c.get("close", 0))
        if p_o > 0 and p_cl > 0:
            prev_bull = p_cl >= p_o * 0.999
            prev_bear = p_cl <= p_o * 1.001

    tr = _update_jump_dump_state(coin, c_ts, price)
    j_ev, a_jmp, d_ev, d_dmp = _finalize_last5_legs(tr)
    c_low = min(float(live_c["low"]), price)
    c_high = max(float(live_c["high"]), price)

    need_req = REQUIRED_BREAKOUT_JUMPS
    win_cap = JUMP_WINDOW_STEPS

    if s.get("one_trade_per_candle", True) and STATE.get("traded_candle_ts") == c_ts:
        set_diag(coin, f"AUTO: is 5m candle mein trade ho chuka | Last-5 Jumps {a_jmp}/{j_ev}, Dumps {d_dmp}/{d_ev}")
        return

    elapsed_sec = time.time() - float(c_ts)
    min_body = c_open * (MIN_CANDLE_BODY_PCT / 100.0)

    # Arm pullback setup once last-5 breakout + directional candle body + prev trend align
    long_setup = (
        (j_ev >= win_cap)
        and (a_jmp >= need_req)
        and (a_jmp > d_dmp)
        and (price > c_open + min_body)
        and prev_bull
        and (elapsed_sec <= MAX_ENTRY_ELAPSED_SEC)
    )
    short_setup = (
        (d_ev >= win_cap)
        and (d_dmp >= need_req)
        and (d_dmp > a_jmp)
        and (price < c_open - min_body)
        and prev_bear
        and (elapsed_sec <= MAX_ENTRY_ELAPSED_SEC)
    )

    if long_setup and not tr["long_armed"]:
        tr["long_armed"] = True
        tr["long_peak"] = price
        tr["long_pb_low"] = price
        tr["long_pulled_back"] = False

    if short_setup and not tr["short_armed"]:
        tr["short_armed"] = True
        tr["short_trough"] = price
        tr["short_pb_high"] = price
        tr["short_pulled_back"] = False

    # Pullback occurred, now price bounces back in breakout direction
    long_ready = (
        tr["long_armed"]
        and tr["long_pulled_back"]
        and (price > tr["long_pb_low"] * 1.0003)
        and (price > c_open + min_body)
        and prev_bull
        and (elapsed_sec <= MAX_ENTRY_ELAPSED_SEC)
    )
    short_ready = (
        tr["short_armed"]
        and tr["short_pulled_back"]
        and (price < tr["short_pb_high"] * 0.9997)
        and (price < c_open - min_body)
        and prev_bear
        and (elapsed_sec <= MAX_ENTRY_ELAPSED_SEC)
    )

    line_key = f"{coin}:{c_ts}:{'LONG' if long_ready else 'SHORT'}:{a_jmp}/{j_ev}:{d_dmp}/{d_ev}"
    if s.get("one_trade_per_line", True) and STATE.get("traded_line_key") == line_key:
        set_diag(coin, f"AUTO: is signal line par trade ho chuka | Last-5 Jumps {a_jmp}/{j_ev}, Dumps {d_dmp}/{d_ev}")
        return

    if long_ready:
        status_txt = " -> PAPER LONG (Pullback Bounce)"
    elif short_ready:
        status_txt = " -> PAPER SHORT (Pullback Bounce)"
    elif tr["long_armed"]:
        status_txt = " -> LONG armed, pullback bounce wait" if tr["long_pulled_back"] else " -> LONG armed, pullback wait"
    elif tr["short_armed"]:
        status_txt = " -> SHORT armed, pullback bounce wait" if tr["short_pulled_back"] else " -> SHORT armed, pullback wait"
    else:
        status_txt = f" -> wait ({need_req}/{win_cap} + trend)"

    set_diag(
        coin,
        f"Last-5 {coin}: J {a_jmp}/{j_ev} | D {d_dmp}/{d_ev}{status_txt}",
    )

    if long_ready:
        tr["long_armed"] = False
        tr["long_pulled_back"] = False
        open_paper_position(coin, "LONG", s["amount"], s["leverage"], True, c_low, c_high, c_ts, line_key=line_key)
    elif short_ready:
        tr["short_armed"] = False
        tr["short_pulled_back"] = False
        open_paper_position(coin, "SHORT", s["amount"], s["leverage"], True, c_low, c_high, c_ts, line_key=line_key)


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
        BG_THREAD = threading.Thread(target=background_guard, daemon=True, name="paper-bot-worker")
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
                with LOCK:
                    pos = get_position(coin)
                    monitor_paper_protection(coin, price, pos)
                    if coin == auto_coin:
                        candles_5m = live_candles(coin, "5m", price)
                        if candles_5m:
                            _update_jump_dump_state(coin, candles_5m[-1]["time"], price)
                        if bool(s["auto"]) and not get_position(coin):
                            check_auto_strategy(coin, price, candles_5m)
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
<title>PAPER Futures V2 Trading Bot — Option C (Pullback + Reversal Exit)</title>
<style>
body{font-family:Arial,sans-serif;text-align:center;padding:8px;background:#fafafa;color:#111}
button{padding:8px 13px;margin:3px;font-size:13px;border-radius:8px;border:1px solid #222;cursor:pointer}
.long{background:#16a34a;color:#fff;border-color:#15803d}
.short{background:#dc2626;color:#fff;border-color:#b91c1c}
.close{background:#111;color:#fff}
.tf{background:#e5e7eb}.tf.active{background:#111;color:#fff}
.box{background:#fff;border:1px solid #d1d5db;border-radius:10px;padding:12px;margin:10px auto;max-width:900px;text-align:left}
input,select{padding:6px;margin:4px;font-size:13px;width:90px;border:1px solid #9ca3af;border-radius:6px}
.hlbox{background:#eff6ff;border:1px solid #3b82f6;border-radius:8px;padding:9px;margin-top:8px}
.tpbox{background:#f0fdf4;border:1px solid #22c55e;border-radius:8px;padding:8px;margin-top:8px}
.slbox{background:#fef2f2;border:1px solid #ef4444;border-radius:8px;padding:8px;margin-top:6px}
.alertbox{background:#fff7ed;border:2px solid #ea580c;color:#9a3412;border-radius:8px;padding:8px;max-width:900px;margin:8px auto;font-weight:bold;display:none}
</style>
</head>
<body>
<h2>CoinSwitch Futures V2 — PAPER TRADING BOT (Option C: Pullback + Reversal Exit)</h2>
<div style="background:#ecfdf5;border:2px solid #10b981;border-radius:8px;padding:8px;max-width:900px;margin:6px auto;font-weight:bold;color:#065f46">
  🟡 PAPER TRADING MODE ACTIVE: Pullback bounce entry + Reversal auto-exit active — koi REAL order nahi jayega!
</div>
<div id="revAlertBox" class="alertbox"></div>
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
<div id="rangeBox" class="box" style="font-size:14px;max-width:900px;margin:6px auto">📏 Live 5m candle: loading...</div>

<h2 id="bal" style="color:#0a7">💰 Paper Available: ₹ -- | USDT --</h2>
<h3 id="locked" style="color:#d97706">🔒 Locked Margin: ₹ -- | Total: ₹ --</h3>
<h4 id="fx">USDT/INR rate: loading...</h4>
<div id="hb" style="font-size:13px;margin:4px 0">🫀 Bot status: loading...</div>

<div class="box"><b>🧾 Recent Paper Closed Trades (latest 20)</b>
  <div id="tradesBody" style="max-height:180px;overflow:auto;font-family:monospace;font-size:12px">Abhi koi closed trade nahi</div>
</div>

<h3 id="pos">No Position</h3>
<h3 id="trailInfo" style="color:#7c3aed">Net TP / Hard SL / Trail SL: -</h3>
<h3 id="pnl" style="color:blue">Paper Unrealised PnL: ₹ 0 (USDT 0)</h3>

<div style="margin:10px 0">
  <button class="long" onclick="trade('LONG')">🟢 PAPER LONG</button>
  <button class="short" onclick="trade('SHORT')">🔴 PAPER SHORT</button>
  <button class="close" onclick="trade('CLOSE')">❌ Close Position</button>
  <button onclick="resetPaper()">🔄 Reset Paper Wallet (__START_BAL__ USDT)</button>
</div>

<div class="box">
  <b>⚙️ STRATEGY, PULLBACK, TRAIL SL & REVERSAL SETTINGS</b><br>
  Coin: <select id="auto_coin" onchange="saveSet()">
    <option>BTC</option><option>ETH</option><option selected>SOL</option><option>DOGE</option><option>XRP</option><option>ADA</option><option>BNB</option>
  </select> &nbsp;
  Leverage (__MIN_LEV__–__MAX_LEV__x): <input id="lev" type="number" value="__DEF_LEV__" min="__MIN_LEV__" max="__MAX_LEV__" onchange="saveSet()"> &nbsp;
  Margin USDT (__MIN_MARGIN__–__MAX_MARGIN__): <input id="amt" type="number" value="__DEF_MARGIN__" min="__MIN_MARGIN__" max="__MAX_MARGIN__" step="0.1" onchange="saveSet()"> &nbsp;
  Hard SL %: <input id="sl" type="number" value="1.0" step="0.1" onchange="saveSet()"><br>
  Daily Loss Limit (USDT): <input id="daily_loss" type="number" value="__DEF_LOSS__" step="1" min="1" onchange="saveSet()"> &nbsp;
  Pullback %: <input id="pullback_pct" type="number" value="0.12" step="0.02" min="0.02" onchange="saveSet()"> % &nbsp;
  Min Leg %: <input id="min_leg_pct" type="number" value="0.04" step="0.01" min="0" onchange="saveSet()"> %

  <div class="hlbox">
    <b>🧭 LAST-5 JUMP / DUMP + PULLBACK BOUNCE ENTRY (OPTION A)</b><br>
    • Last <b>__WIN_CAP__</b> legs (min <b>__REQ_JUMPS__/__WIN_CAP__</b>) + prev 5m trend confirm hone par pullback bounce ka wait hota hai.<br>
    • 1 Trade / Candle: <select id="one_trade" onchange="saveSet()"><option value="1" selected>YES</option><option value="0">NO</option></select> &nbsp;
    1 Trade / Line: <select id="one_line" onchange="saveSet()"><option value="1" selected>YES</option><option value="0">NO</option></select> &nbsp;
    Net TP %: <input id="tp_net_pct" type="number" value="0.8" step="0.1" onchange="saveSet()"> %
  </div>

  <div class="hlbox" style="background:#faf5ff;border-color:#9333ea">
    <b>🛡️ TRAILING SL (Min Profit ₹50) + REVERSAL AUTO-EXIT & ALERT (OPTION B)</b><br>
    Trail SL: <select id="trail_en" onchange="saveSet()"><option value="1" selected>ON</option><option value="0">OFF</option></select> &nbsp;
    Trail Gap %: <input id="trail_gap" type="number" value="0.4" step="0.1" onchange="saveSet()"> % (<b>₹50</b> profit ke baad)<br>
    Reversal Auto-Exit: <select id="rev_exit_en" onchange="saveSet()"><option value="1" selected>ON</option><option value="0">OFF</option></select> &nbsp;
    Rev Exit %: <input id="rev_exit_pct" type="number" value="0.40" step="0.05" onchange="saveSet()"> % &nbsp;
    Rev Alert %: <input id="rev_pct" type="number" value="0.35" step="0.05" onchange="saveSet()"> %
  </div>

  <div style="margin-top:10px">
    <b>🤖 AUTO PAPER TRADING:</b>
    <select id="auto" onchange="saveSet()">
      <option value="0" selected>OFF</option>
      <option value="1">ON (PAPER)</option>
    </select>
    <span id="autoTxt" style="font-weight:bold">AUTO OFF</span>
    <button class="close" onclick="fetch('/api/kill?close=1',{method:'POST'}).then(()=>{document.getElementById('auto').value='0';document.getElementById('autoTxt').innerText='AUTO OFF';fetchData();})">🛑 STOP + CLOSE</button>
    <button onclick="fetch('/api/auto/resume',{method:'POST'}).then(r=>r.json()).then(d=>{alert(d.ok?'AUTO halt reset ho gaya':'Error');loadSettings();})">♻️ Reset Halt</button>
  </div>
  <div id="tpPreview"></div>
</div>

<div style="margin-top:10px">
  <b>⏱️ CHART TIMEFRAME:</b>
  <button class="tf" id="tf-1m" onclick="setTF('1m')">1m</button>
  <button class="tf active" id="tf-5m" onclick="setTF('5m')">5m</button>
  <button class="tf" id="tf-15m" onclick="setTF('15m')">15m</button>
  <button class="tf" id="tf-1h" onclick="setTF('1h')">1h</button>
  &nbsp; | &nbsp;
  <button onclick="centerLines()">🎯 Center H & V Lines</button>
</div>

<canvas id="c" width="900" height="360" style="border:1px solid #222;background:#fff;width:100%;max-width:900px;margin-top:10px;cursor:crosshair"></canvas>

<div style="max-width:900px;margin:10px auto 2px;display:flex;justify-content:space-between;align-items:center">
  <h3 style="margin:0">📜 Paper Trade & Bot Logs</h3>
  <button onclick="clearHistory()">🗑️ History Clear</button>
</div>
<div class="box" id="h" style="max-height:260px;overflow-y:auto;font-family:monospace;font-size:12px"></div>

<script>
let FEE_RT=0.0012, FX=85, NET_MOVE={long:0,short:0}, cur='SOL', tf='5m', lastCandles=[], lastPrice=0, curPos=null, curEntry=0;
let chartMeta={lo:0,hi:1,rg:1,chartW:730,w:10};
let hLineY=140, vLineX=360, dragMode=null;

function setTF(t){
  tf=t;
  document.querySelectorAll('.tf').forEach(b=>b.classList.remove('active'));
  document.getElementById('tf-'+t).classList.add('active');
  fetchData();
}
function load(coin){ cur=coin; fetchData(); }
function centerLines(){ hLineY=160; vLineX=350; drawChart(); }

async function saveSet(){
  let autoVal = document.getElementById('auto').value;
  let payload={
    leverage: document.getElementById('lev').value,
    amount: document.getElementById('amt').value,
    sl: document.getElementById('sl').value,
    daily_loss_limit: document.getElementById('daily_loss').value,
    pullback_pct: document.getElementById('pullback_pct').value,
    min_leg_pct: document.getElementById('min_leg_pct').value,
    auto: autoVal,
    auto_coin: document.getElementById('auto_coin').value,
    one_trade_per_candle: document.getElementById('one_trade').value === '1',
    one_trade_per_line: document.getElementById('one_line').value === '1',
    tp_net_pct: document.getElementById('tp_net_pct').value,
    trail_enabled: document.getElementById('trail_en').value === '1',
    trail_gap_pct: document.getElementById('trail_gap').value,
    reversal_auto_exit: document.getElementById('rev_exit_en').value === '1',
    reversal_exit_pct: document.getElementById('rev_exit_pct').value,
    reversal_alert_pct: document.getElementById('rev_pct').value
  };
  let r=await fetch('/api/settings',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify(payload)});
  let d=await r.json();
  if(!r.ok||!d.ok){alert(d.msg||'Invalid setting'); loadSettings(); return;}
  document.getElementById('autoTxt').innerText = payload.auto=='1' ? ('AUTO ON ('+payload.auto_coin+' | Option C)') : 'AUTO OFF';
  updateTpSlPreview();
}
async function trade(side){
  let r=await fetch('/api/trade',{method:'POST',headers:{'Content-Type':'application/json'},body:JSON.stringify({coin:cur,side:side})});
  let d=await r.json();
  if(!r.ok||!d.ok) alert(d.msg||'Error');
  fetchData();
}
async function resetPaper(){
  if(!confirm('Paper wallet aur trade history reset karein?')) return;
  await fetch('/api/paper/reset',{method:'POST'});
  fetchData();
}
async function clearHistory(){
  await fetch('/api/history/clear',{method:'POST'});
  fetchData();
}
function fmtINR(n,d){d=(d==null)?2:d;return '₹'+Number(n).toLocaleString('en-IN',{minimumFractionDigits:d,maximumFractionDigits:d});}
function fmtBoth(inrVal, usdtVal){
  let r=(FX>0)?FX:85;
  let i=(inrVal!==undefined && inrVal!==null)?inrVal:(Number(usdtVal)*r);
  let u=(usdtVal!==undefined && usdtVal!==null)?usdtVal:(Number(inrVal)/r);
  return fmtINR(i,2)+' ('+Number(u).toFixed(4)+' USDT)';
}
function fmtP(n){
  let r=(FX>0)?FX:85;
  return fmtINR(n,2)+' ('+(Number(n)/r).toFixed(4)+' USDT)';
}

function updateTpSlPreview(){
  let sl=parseFloat(document.getElementById('sl').value)||0;
  let lev=parseFloat(document.getElementById('lev').value)||10;
  let amt=parseFloat(document.getElementById('amt').value)||10;
  let netp=parseFloat(document.getElementById('tp_net_pct').value)||0;
  let fee=amt*lev*FEE_RT;
  let slGross=amt*lev*sl/100;
  let basePrice=(curPos&&curEntry>0)?curEntry:lastPrice;
  let side=(curPos&&curPos.side)?curPos.side:'LONG';
  let slPrice=side=='LONG'?basePrice*(1-sl/100):basePrice*(1+sl/100);
  let mv=Number(side=='LONG'?NET_MOVE.long:NET_MOVE.short)||0;
  let tpPrice=side=='LONG'?basePrice*(1+mv/100):basePrice*(1-mv/100);
  let netUsdt=amt*lev*netp/100;
  let lossUsdt=-(slGross+fee);
  document.getElementById('tpPreview').innerHTML=
    '<div class="tpbox"><b>🎯 NET TP (+'+netp+'% of pos size)</b> → Price <b>'+fmtP(tpPrice)+'</b> | Est Net: <b style="color:green">+'+fmtBoth(netUsdt*FX, netUsdt)+'</b></div>'+
    '<div class="slbox"><b>🛑 SL ('+sl+'%)</b> → Price <b>'+fmtP(slPrice)+'</b> | Est Net: <b style="color:red">'+fmtBoth(lossUsdt*FX, lossUsdt)+'</b></div>';
}

function priceAtY(y){
  let clamped=Math.max(12,Math.min(312,y));
  return chartMeta.hi - ((clamped-12)/300)*chartMeta.rg;
}
function candleAtX(x){
  if(!lastCandles.length) return null;
  let idx=Math.max(0,Math.min(lastCandles.length-1,Math.floor(x/chartMeta.w)));
  return lastCandles[idx];
}

function drawChart(){
  let cv=document.getElementById('c'), x=cv.getContext('2d');
  x.clearRect(0,0,900,360);
  if(!lastCandles.length) return;
  let allLow=[...lastCandles.map(a=>a.low),lastPrice].filter(v=>v>0);
  let allHigh=[...lastCandles.map(a=>a.high),lastPrice].filter(v=>v>0);
  if(!allLow.length||!allHigh.length) return;
  let lo=Math.min(...allLow), hi=Math.max(...allHigh), rg=(hi-lo)||1;
  lo-=rg*0.08; hi+=rg*0.08; rg=hi-lo;
  let chartW=730, w=chartW/lastCandles.length;
  let yOf=p=>12+((hi-p)/rg)*300, xOf=i=>i*w+w/2;
  chartMeta={lo:lo,hi:hi,rg:rg,chartW:chartW,w:w};

  x.font='11px Arial'; x.fillStyle='#555'; x.strokeStyle='#eee';
  for(let i=0;i<=5;i++){
    let p=lo+(rg*i/5), y=yOf(p);
    x.beginPath();x.moveTo(0,y);x.lineTo(chartW,y);x.stroke();
    x.fillText('₹'+Number(p).toLocaleString('en-IN',{maximumFractionDigits:2}),736,y+4);
  }

  let yL=yOf(lastPrice);
  x.strokeStyle='#2563eb'; x.setLineDash([4,3]);
  x.beginPath(); x.moveTo(0,yL); x.lineTo(chartW,yL); x.stroke();
  x.setLineDash([]);
  lastCandles.forEach((c,i)=>{
    let px=xOf(i), yH=yOf(c.high), yL2=yOf(c.low), yO=yOf(c.open), yC=yOf(c.close), g=c.close>=c.open;
    x.strokeStyle=g?'#16a34a':'#dc2626'; x.fillStyle=g?'#16a34a':'#dc2626';
    x.beginPath(); x.moveTo(px,yH); x.lineTo(px,yL2); x.stroke();
    let bw=(i==lastCandles.length-1)?10:7;
    x.fillRect(px-bw/2,Math.min(yO,yC),bw,Math.max(3,Math.abs(yC-yO)));
  });
  x.fillStyle='#2563eb'; x.fillRect(736,yL-10,156,20);
  x.fillStyle='#fff'; x.fillText('₹'+Number(lastPrice).toLocaleString('en-IN',{maximumFractionDigits:2}),740,yL+4);

  hLineY=Math.max(12,Math.min(312,hLineY));
  let hPrice=priceAtY(hLineY);
  x.strokeStyle='#d97706'; x.lineWidth=1.5; x.setLineDash([6,3]);
  x.beginPath(); x.moveTo(0,hLineY); x.lineTo(chartW,hLineY); x.stroke();
  x.setLineDash([]); x.lineWidth=1;
  x.fillStyle='#d97706'; x.fillRect(736,hLineY-10,156,20);
  x.fillStyle='#fff'; x.fillText('H: ₹'+Number(hPrice).toLocaleString('en-IN',{maximumFractionDigits:2}),740,hLineY+4);
  x.fillStyle='rgba(217,119,6,0.9)'; x.fillRect(6,hLineY-18,145,16);
  x.fillStyle='#fff'; x.fillText('H Line: ₹'+Number(hPrice).toLocaleString('en-IN',{maximumFractionDigits:2}),10,hLineY-6);

  vLineX=Math.max(10,Math.min(chartW-10,vLineX));
  let cnd=candleAtX(vLineX);
  x.strokeStyle='#7c3aed'; x.lineWidth=1.5; x.setLineDash([5,4]);
  x.beginPath(); x.moveTo(vLineX,0); x.lineTo(vLineX,320); x.stroke();
  x.setLineDash([]); x.lineWidth=1;
  let vTimeStr=cnd?new Date(cnd.time*1000).toLocaleTimeString('en-IN',{hour:'2-digit',minute:'2-digit'}):'--';
  let vPriceStr=cnd?('C: ₹'+Number(cnd.close).toLocaleString('en-IN',{maximumFractionDigits:2})):('₹'+Number(hPrice).toFixed(2));
  x.fillStyle='#7c3aed'; x.fillRect(Math.max(4,vLineX-55),324,112,18);
  x.fillStyle='#fff'; x.fillText('V '+vTimeStr+' | '+vPriceStr,Math.max(8,vLineX-50),337);
}

(function bindChartDrag(){
  let cv=document.getElementById('c');
  function getPos(e){
    let rect=cv.getBoundingClientRect();
    let clientX=e.touches?e.touches[0].clientX:e.clientX;
    let clientY=e.touches?e.touches[0].clientY:e.clientY;
    let scaleX=cv.width/rect.width, scaleY=cv.height/rect.height;
    return {x:(clientX-rect.left)*scaleX, y:(clientY-rect.top)*scaleY};
  }
  function startDrag(e){
    let pt=getPos(e);
    if(Math.abs(pt.y-hLineY)<=12) dragMode='h';
    else if(Math.abs(pt.x-vLineX)<=12) dragMode='v';
    else { hLineY=pt.y; vLineX=pt.x; dragMode='h'; drawChart(); }
  }
  function moveDrag(e){
    if(!dragMode) return;
    let pt=getPos(e);
    if(dragMode==='h') hLineY=pt.y;
    if(dragMode==='v') vLineX=pt.x;
    drawChart();
  }
  cv.addEventListener('mousedown', startDrag);
  window.addEventListener('mousemove', moveDrag);
  window.addEventListener('mouseup', ()=>{ dragMode=null; });
  cv.addEventListener('touchstart', e=>{ startDrag(e); }, {passive:true});
  window.addEventListener('touchmove', moveDrag, {passive:true});
  window.addEventListener('touchend', ()=>{ dragMode=null; });
})();

async function fetchData(){
  try{
    let r=await fetch('/api/data?coin='+cur+'&interval='+tf,{cache:'no-store'});
    let d=await r.json();
    FX=(d.usdt_inr&&d.usdt_inr>0)?d.usdt_inr:85;
    let K=FX;
    if(Array.isArray(d.candles)&&d.candles.length){
      lastCandles=d.candles.map(c=>({
        time:c.time,
        open:Number(c.open)*K,
        high:Number(c.high)*K,
        low:Number(c.low)*K,
        close:Number(c.close)*K
      }));
    }
    let pUsdt=(typeof d.price_usdt==='number'&&d.price_usdt>0)?d.price_usdt:(lastPrice/K);
    if(typeof d.price_usdt==='number'&&d.price_usdt>0) lastPrice=d.price_usdt*K;
    curPos=d.pos_obj||null; curEntry=(d.entry_usdt||0)*K;
    if(d.fee_roundtrip_pct) FEE_RT=d.fee_roundtrip_pct/100;
    if(d.net_tp_move_pct) NET_MOVE=d.net_tp_move_pct;

    let alertEl=document.getElementById('revAlertBox');
    if(Array.isArray(d.alerts)&&d.alerts.length){
      alertEl.style.display='block';
      alertEl.innerText='🚨 Reversal Alert: '+d.alerts[0];
    } else {
      alertEl.style.display='none';
    }

    document.getElementById('p').innerText=cur+' : '+fmtINR(lastPrice,2)+' ('+Number(pUsdt).toFixed(2)+' USDT) | 24h '+(d.change||0)+'%';
    document.getElementById('bal').innerText='💰 Paper Available: '+fmtINR(d.balance_inr||0,2)+' ('+Number(d.balance||0).toFixed(4)+' USDT)';
    document.getElementById('locked').innerText='🔒 Locked Margin: '+fmtINR(d.locked_inr||0,2)+' ('+Number(d.locked||0).toFixed(4)+' USDT) | Total: '+fmtINR(d.total_inr||0,2);
    document.getElementById('fx').innerText='1 USDT = ₹ '+Number(FX).toFixed(2)+' | '+(d.fx_source||'')+(d.error?(' | ⚠️ '+d.error):'');
    document.getElementById('pos').innerText=d.pos_msg||'No Position';
    document.getElementById('trailInfo').innerText=d.trail_msg||'Net TP / Hard SL / Trail SL: -';

    let pnlUsdt=Number(d.live_pnl||0);
    let pnlInr=(d.live_pnl_inr!==undefined && d.live_pnl_inr!==null)?Number(d.live_pnl_inr):(pnlUsdt*K);
    let p=document.getElementById('pnl');
    p.innerText='Paper Unrealised PnL: '+fmtINR(pnlInr,2)+' ('+pnlUsdt.toFixed(4)+' USDT | '+(d.live_pct||0)+'% margin)';
    p.style.color=pnlInr>=0?'green':'red';

    if(Array.isArray(d.history)) document.getElementById('h').innerHTML=d.history.map(x=>'<div>'+x+'</div>').join('')||'History khali hai';
    if(Array.isArray(d.trades)){
      document.getElementById('tradesBody').innerHTML=d.trades.map(t=>{
        let tInr=(t.net_inr!==undefined)?Number(t.net_inr):(Number(t.net)*K);
        return '<div style="color:'+(tInr>=0?'green':'red')+'">'+t.closed+' | '+t.coin+' '+t.side+' '+fmtINR(t.entry*K,2)+' → '+fmtINR(t.exit*K,2)+' | '+t.reason+' | '+fmtINR(tInr,2)+' ('+Number(t.net).toFixed(4)+' USDT)</div>';
      }).join('')||'Abhi koi closed trade nahi';
    }
    drawChart(); updateTpSlPreview(); renderRange(d);
    let rInr=Number(d.risk_pnl||0)*K;
    document.getElementById('hb').innerText='🫀 Bot: '+(d.bot_running?'✅ Running':'❌ Stopped')+' | Paper PnL aaj: '+fmtINR(rInr,2)+' ('+Number(d.risk_pnl||0).toFixed(4)+' USDT)'+(d.halted?(' | ⛔ HALTED: '+d.halted):'');
  }catch(e){
    document.getElementById('fx').innerText='⚠️ Fetch error: '+e.message;
  }
}
function renderRange(d){
  let el=document.getElementById('rangeBox'), lr=d.live_range||{}, m=lr.strat, K=FX;
  if(!m){el.innerHTML='📏 Live 5m candle: --';return;}
  let aj=Number(m.asc_jumps)||0, je=Number(m.jump_events)||0;
  let dd=Number(m.desc_dumps)||0, de=Number(m.dump_events)||0;
  let req=Number(lr.req_jumps)||4, cap=Number(lr.cap_steps)||5;
  let dir=(je>=cap&&aj>=req&&aj>dd)?'→ LONG setup (pullback/bounce check)':((de>=cap&&dd>=req&&dd>aj)?'→ SHORT setup (pullback/bounce check)':('→ wait ('+req+'/'+cap+' in last '+cap+')'));
  el.innerHTML='📏 <b>5m Open: '+fmtINR(m.open*K,2)+'</b> | High +'+fmtINR(m.up_ex*K,2)+' | Low -'+fmtINR(m.down_ex*K,2)+
    '<br>⬆️ Last-'+cap+' Jumps: <b>'+aj+'/'+je+'</b> | ⬇️ Last-'+cap+' Dumps: <b>'+dd+'/'+de+'</b> <b>'+dir+'</b>';
}
async function loadSettings(){
  try{
    let r=await fetch('/api/settings',{cache:'no-store'}); let d=await r.json(); if(!d.ok||!d.settings) return;
    let s=d.settings, set=(id,v)=>{let e=document.getElementById(id); if(e&&v!==undefined) e.value=v;};
    set('lev',s.leverage); set('amt',s.amount); set('sl',s.sl);
    set('daily_loss',s.daily_loss_limit!==undefined?s.daily_loss_limit:__DEF_LOSS__);
    set('pullback_pct',s.pullback_pct!==undefined?s.pullback_pct:0.12);
    set('min_leg_pct',s.min_leg_pct!==undefined?s.min_leg_pct:0.04);
    set('auto',s.auto?'1':'0'); set('auto_coin',s.auto_coin);
    set('one_trade',s.one_trade_per_candle?'1':'0');
    set('one_line',s.one_trade_per_line!==false?'1':'0');
    set('tp_net_pct',s.tp_net_pct);
    set('trail_en',s.trail_enabled!==false?'1':'0');
    set('trail_gap',s.trail_gap_pct!==undefined?s.trail_gap_pct:0.4);
    set('rev_exit_en',s.reversal_auto_exit!==false?'1':'0');
    set('rev_exit_pct',s.reversal_exit_pct!==undefined?s.reversal_exit_pct:0.40);
    set('rev_pct',s.reversal_alert_pct!==undefined?s.reversal_alert_pct:0.35);
    document.getElementById('autoTxt').innerText=s.auto?('AUTO ON ('+s.auto_coin+' | Option C)'):'AUTO OFF';
  }catch(e){}
}
setInterval(fetchData, 3000);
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
        .replace("__WIN_CAP__", str(JUMP_WINDOW_STEPS))
        .replace("__REQ_JUMPS__", str(REQUIRED_BREAKOUT_JUMPS))
        .replace("__DEF_LOSS__", str(STATE["settings"]["daily_loss_limit"]))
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
        if "daily_loss_limit" in data:
            s["daily_loss_limit"] = float(data["daily_loss_limit"])
        if "pullback_pct" in data:
            s["pullback_pct"] = float(data["pullback_pct"])
        if "min_leg_pct" in data:
            s["min_leg_pct"] = float(data["min_leg_pct"])
        if "auto" in data:
            s["auto"] = str(data["auto"]).lower() in ("1", "true", "on", "yes")
        if "auto_coin" in data and str(data["auto_coin"]).upper() in COINS:
            s["auto_coin"] = str(data["auto_coin"]).upper()
        if "one_trade_per_candle" in data:
            s["one_trade_per_candle"] = str(data["one_trade_per_candle"]).lower() in ("1", "true", "yes")
        if "one_trade_per_line" in data:
            s["one_trade_per_line"] = str(data["one_trade_per_line"]).lower() in ("1", "true", "yes")
        if "tp_net_pct" in data:
            s["tp_net_pct"] = float(data["tp_net_pct"])
        if "trail_enabled" in data:
            s["trail_enabled"] = str(data["trail_enabled"]).lower() in ("1", "true", "yes")
        if "trail_gap_pct" in data:
            s["trail_gap_pct"] = float(data["trail_gap_pct"])
        if "reversal_auto_exit" in data:
            s["reversal_auto_exit"] = str(data["reversal_auto_exit"]).lower() in ("1", "true", "yes")
        if "reversal_exit_pct" in data:
            s["reversal_exit_pct"] = float(data["reversal_exit_pct"])
        if "reversal_alert_pct" in data:
            s["reversal_alert_pct"] = float(data["reversal_alert_pct"])

        if s["amount"] <= 0 or s["sl"] <= 0 or s["tp_net_pct"] <= 0 or s["daily_loss_limit"] <= 0:
            raise ValueError("Amount, SL%, Net Profit% aur Daily Loss Limit positive hone chahiye.")
        if s["trail_gap_pct"] <= 0 or s["reversal_alert_pct"] < 0 or s["min_leg_pct"] < 0 or s["pullback_pct"] <= 0 or s["reversal_exit_pct"] <= 0:
            raise ValueError("Trail Gap%, Pullback%, Rev Exit%, Min Leg% aur Reversal Alert% valid positive hone chahiye.")
        if not (MIN_LEVERAGE <= s["leverage"] <= MAX_LEVERAGE):
            raise ValueError(f"Leverage {MIN_LEVERAGE}–{MAX_LEVERAGE}x ke beech honi chahiye.")
        if not (D(MIN_MARGIN_USDT) <= D(str(s["amount"])) <= D(MAX_MARGIN_USDT)):
            raise ValueError(f"Margin {MIN_MARGIN_USDT}–{MAX_MARGIN_USDT} USDT ke beech hona chahiye.")
    except Exception as exc:
        s.clear()
        s.update(backup)
        return jsonify({"ok": False, "msg": str(exc)}), 400
    return jsonify({"ok": True, "settings": s, "mode": "paper"})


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
        STATE["alerts"] = []
        STATE["traded_candle_ts"] = None
        STATE["traded_line_key"] = None
        STATE["risk"] = {"day": now_ist("%Y-%m-%d"), "trades": 0, "pnl": 0.0, "consec_losses": 0, "halted": None}
        _JD_TRACKER.clear()
        record(f"🔄 Paper wallet reset to {PAPER_START_BALANCE} USDT")
        paper_save()
    return jsonify({"ok": True})


@app.route("/api/history/clear", methods=["POST"])
def history_clear():
    with LOCK:
        STATE["history"] = []
        STATE["alerts"] = []
    record("🗑️ History cleared")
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
            price_now, _ = price_cached(coin, 1.5)
            candles = live_candles(coin, "5m", price_now)
            c_low = candles[-1]["low"] if candles else 0.0
            c_high = candles[-1]["high"] if candles else 0.0
            c_ts = candles[-1]["time"] if candles else None
            result = open_paper_position(
                coin, side, STATE["settings"]["amount"], STATE["settings"]["leverage"],
                False, c_low, c_high, c_ts,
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
    interval = request.args.get("interval", "5m")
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

    usdt_inr, fx_source = 85.0, "fallback"
    try:
        usdt_inr, fx_source = cached_call("fx", 60.0, get_usdt_inr_rate, 3600.0)
    except Exception as exc:
        errors.append(f"FX: {exc}")

    pos = get_position(coin)
    if price > 0 and pos:
        with LOCK:
            monitor_paper_protection(coin, price, pos)
            pos = get_position(coin)

    wallet = paper_wallet()
    pos_msg, trail_msg, pos_obj, entry, live_pct, pos_size_pct, live_pnl = (
        "No Position", "Net TP / Hard SL / Trail SL: -", None, 0.0, 0.0, 0.0, 0.0
    )
    if pos:
        side = pos["side"]
        entry = float(pos["entry"])
        live_pnl = calc_unrealised(pos, price) if price > 0 else 0.0
        live_inr = live_pnl * float(usdt_inr or 85.0)
        margin = float(pos["margin"])
        notional_val = float(pos["qty"]) * entry
        live_pct = (live_pnl / margin * 100) if margin else 0.0
        pos_size_pct = (live_pnl / notional_val * 100) if notional_val else 0.0
        net_tgt_usdt = notional_val * STATE["settings"]["tp_net_pct"] / 100.0
        trail_txt = (
            f"Trail SL: {px(pos['trail_sl'])} (ACTIVE)"
            if pos.get("trail_sl") is not None and live_inr >= TRAIL_MIN_PROFIT_INR
            else f"Trail SL: ₹50 profit ke baad active ({inr_fmt(max(0.0, TRAIL_MIN_PROFIT_INR - live_inr), 0)} baaki)"
        )
        rev_txt = f"RevExit: {STATE['settings'].get('reversal_exit_pct', DEFAULT_REVERSAL_EXIT_PCT)}%" if STATE["settings"].get("reversal_auto_exit", True) else "RevExit: OFF"
        trail_msg = (
            f"Net TP: {px_both(pos['tp'])} [Target {money(net_tgt_usdt)}] | "
            f"Hard SL: {px_both(pos['sl'])} | {trail_txt} | {rev_txt}"
        )
        pos_msg = (
            f"PAPER Open: {coin} {side} @ {px_both(entry)} | Size {pos['qty']} | "
            f"Lev {pos['leverage']}x | Liq {px(pos['liq'])}"
        )
        pos_obj = {"side": side, "coin": coin}
    elif STATE["settings"]["auto"]:
        dg = STATE.get("auto_diag")
        if dg and dg.get("coin") == coin and time.time() - dg.get("t", 0) < 15:
            trail_msg = dg["text"]

    live_range = {"req_jumps": REQUIRED_BREAKOUT_JUMPS, "cap_steps": JUMP_WINDOW_STEPS}
    try:
        cs = candles if interval == "5m" else live_candles(coin, "5m", price, 300.0)
        if cs and price > 0:
            op, hi, lo = float(cs[-1]["open"]), float(cs[-1]["high"]), float(cs[-1]["low"])
            c_ts = cs[-1]["time"]
            tr = _JD_TRACKER.get(coin)
            if tr and tr.get("candle_ts") == c_ts:
                j_ev, a_jmp, d_ev, d_dmp = _finalize_last5_legs(tr)
            else:
                j_ev, a_jmp, d_ev, d_dmp = (0, 0, 0, 0)
            up_ex = max(0.0, max(hi, price) - op)
            dn_ex = max(0.0, op - min(lo, price))
            live_range["strat"] = {
                "interval": "5m", "open": op, "up_ex": up_ex, "down_ex": dn_ex,
                "jump_events": j_ev, "asc_jumps": a_jmp,
                "dump_events": d_ev, "desc_dumps": d_dmp,
            }
    except Exception:
        pass

    bot_running = bool(BG_THREAD is not None and BG_THREAD.is_alive())
    err_text = " | ".join(errors) if errors else STATE.get("last_error")
    return jsonify({
        "live_range": live_range,
        "net_tp_move_pct": net_tp_move_pct(STATE["settings"]["tp_net_pct"]),
        "price_usdt": price,
        "change": change,
        "candles": candles,
        "history": STATE["history"][:80],
        "alerts": STATE["alerts"][:10],
        "trades": list(reversed(STATE["trades"][-20:])),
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
'''

with open("10jump_dup_paper_option_c.py", "w", encoding="utf-8") as f:
    f.write(code)
print("Saved successfully, length:", len(code))