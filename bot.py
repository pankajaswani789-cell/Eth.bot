# =========================================================================
# ETH REAL-TIME SMART-MONEY RADAR v2 — 24/7 RENDER CLOUD EDITION (bot.py)
# - Built-in HTTP Keep-Alive Server (binds Render PORT for cron-job.org)
# - Auto-detects Binance / OKX + Calibrated SpotCVD ($350k OKX / $1.2M Bin)
# - Secure Telegram Alerts via Render Environment Variables
# - Exact Delta India Costs (0.14% RT) + 1.0% Min SL + 1.25x Trailing SL
# =========================================================================

import os
import json
import time
import asyncio
import threading
from collections import deque
from datetime import datetime, timezone, timedelta
from http.server import HTTPServer, BaseHTTPRequestHandler

import requests
import numpy as np
import pandas as pd
import websockets

# ===================== SETTINGS =====================
INITIAL_CAPITAL_INR  = 10000.0
RISK_PCT_PER_TRADE   = 0.02      # 2.0% risk per trade
FEE_RT_PCT           = 0.0014    # 0.14% Delta India RT (Taker + 18% GST + Slip)
MIN_SL_PCT           = 0.010     # 1.0% min SL floor
TRAIL_MULT_OF_SL     = 1.25      # Trailing SL = 1.25x Initial SL
MAX_HOLD_HOURS       = 8.0
COOLDOWN_MINS        = 20
WARMUP_SECS          = 180

SPOT_CVD_MIN_OKX     = 350_000
SPOT_CVD_MIN_BINANCE = 1_200_000
MIN_IMB_RATIO        = 0.12
MIN_OI_CHG_PCT       = 0.10
MIN_DVOL_BURST       = 1.60
MAX_FUNDING_ABS      = 0.0003

# Set safely inside Render -> Environment Variables
TELEGRAM_BOT_TOKEN   = os.environ.get("TELEGRAM_BOT_TOKEN", "")
TELEGRAM_CHAT_ID     = os.environ.get("TELEGRAM_CHAT_ID", "")

LOG_CSV_PATH         = "ETH_SmartMoney_PaperLog.csv"
IST                  = timezone(timedelta(hours=5, minutes=30))
HEALTH_STATUS        = {"text": "ETH Smart-Money Radar v2 Starting..."}


def now_ist():
    return datetime.now(IST).strftime("%Y-%m-%d %H:%M:%S IST")


def send_telegram(msg):
    if not TELEGRAM_BOT_TOKEN or not TELEGRAM_CHAT_ID:
        return
    try:
        url = f"https://api.telegram.org/bot{TELEGRAM_BOT_TOKEN}/sendMessage"
        requests.post(url, json={"chat_id": TELEGRAM_CHAT_ID, "text": msg}, timeout=5)
    except Exception:
        pass


# ===================== RENDER KEEP-ALIVE HTTP SERVER =====================
class HealthHandler(BaseHTTPRequestHandler):
    def do_GET(self):
        # Keep response minimal (< 1 KB) so cron-job.org never aborts with "output too large"
        if self.path in ("/", "/health", "/ping"):
            body = b"OK"
            self.send_response(200)
            self.send_header("Content-Type", "text/plain; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
        else:
            body = b"Not Found"
            self.send_response(404)
            self.send_header("Content-Type", "text/plain; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

    def log_message(self, format, *args):
        return


def start_keepalive():
    port = int(os.environ.get("PORT", 10000))
    server = HTTPServer(("0.0.0.0", port), HealthHandler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    print(f"🌐 Keep-Alive HTTP server listening on port {port}", flush=True)
    return server


def detect_exchange():
    try:
        r = requests.get("https://fapi.binance.com/fapi/v1/ping", timeout=4)
        if r.status_code == 200:
            r2 = requests.get("https://api.binance.com/api/v3/ping", timeout=4)
            if r2.status_code == 200:
                return "BINANCE"
    except Exception:
        pass
    return "OKX"


class SmartMoneyEngine:
    def __init__(self, source):
        self.source = source
        self.spot_cvd_min = SPOT_CVD_MIN_BINANCE if source == "BINANCE" else SPOT_CVD_MIN_OKX

        self.spot_price = 0.0
        self.perp_price = 0.0
        self.delta_mark = 0.0
        self.funding_8h = 0.0

        self.spot_ticks = deque()
        self.perp_ticks = deque()
        self.liq_ticks  = deque()
        self.oi_hist    = deque()

        self.vwap_session = 0.0
        self.hi12_5m = 0.0
        self.lo12_5m = 0.0
        self.atr_5m  = 0.0
        self.avg_dvol_5m = 1.0

        self.capital = INITIAL_CAPITAL_INR
        self.pos_dir = 0
        self.entry_price = 0.0
        self.entry_ts = 0.0
        self.init_sl = 0.0
        self.trail_sl = 0.0
        self.risk_dist = 0.0
        self.trail_dist = 0.0
        self.peak_price = 0.0
        self.last_exit_ts = 0.0
        self.trade_count = 0
        self.wins = 0
        self.total_net_r = 0.0

    def prune_deques(self, now_ts):
        cut_5m = now_ts - 300.0
        while self.spot_ticks and self.spot_ticks[0][0] < cut_5m:
            self.spot_ticks.popleft()
        while self.perp_ticks and self.perp_ticks[0][0] < cut_5m:
            self.perp_ticks.popleft()
        while self.liq_ticks and self.liq_ticks[0][0] < cut_5m:
            self.liq_ticks.popleft()
        cut_20m = now_ts - 1200.0
        while self.oi_hist and self.oi_hist[0][0] < cut_20m:
            self.oi_hist.popleft()

    def add_spot_tick(self, ts, price, qty_eth, is_buy):
        self.spot_price = price
        usd = price * qty_eth
        self.spot_ticks.append((ts, usd if is_buy else -usd, usd))

    def add_perp_tick(self, ts, price, qty_eth, is_buy):
        self.perp_price = price
        usd = price * qty_eth
        self.perp_ticks.append((ts, usd if is_buy else -usd, usd))
        if self.pos_dir != 0:
            self.update_open_position(price, ts)

    def add_liq(self, ts, side_str, usd_val):
        self.liq_ticks.append((ts, side_str, usd_val))

    def get_metrics(self, now_ts):
        self.prune_deques(now_ts)
        s_cvd  = sum(x[1] for x in self.spot_ticks)
        s_dvol = sum(x[2] for x in self.spot_ticks)
        p_cvd  = sum(x[1] for x in self.perp_ticks)
        p_dvol = sum(x[2] for x in self.perp_ticks)

        s_imb = (s_cvd / s_dvol) if s_dvol > 0 else 0.0
        p_imb = (p_cvd / p_dvol) if p_dvol > 0 else 0.0
        dvol_burst = (p_dvol / self.avg_dvol_5m) if self.avg_dvol_5m > 0 else 0.0
        basis_pct = ((self.perp_price - self.spot_price) / self.spot_price * 100.0) if self.spot_price > 0 else 0.0

        oi_chg_pct = 0.0
        if len(self.oi_hist) >= 2 and self.oi_hist[0][1] > 0:
            oi_chg_pct = (self.oi_hist[-1][1] - self.oi_hist[0][1]) / self.oi_hist[0][1] * 100.0

        liq_long  = sum(x[2] for x in self.liq_ticks if x[1] == "LONG_LIQ")
        liq_short = sum(x[2] for x in self.liq_ticks if x[1] == "SHORT_LIQ")

        return {
            "spot_cvd": s_cvd, "spot_dvol": s_dvol, "spot_imb": s_imb,
            "perp_cvd": p_cvd, "perp_dvol": p_dvol, "perp_imb": p_imb,
            "dvol_burst": dvol_burst, "basis_pct": basis_pct,
            "oi_chg_pct": oi_chg_pct, "liq_long": liq_long, "liq_short": liq_short,
        }

    def evaluate_signal(self, now_ts):
        if self.pos_dir != 0 or self.perp_price <= 0 or self.atr_5m <= 0:
            return 0, "", None
        if (now_ts - self.last_exit_ts) < COOLDOWN_MINS * 60:
            return 0, "COOLDOWN", None

        m = self.get_metrics(now_ts)
        px = self.perp_price

        l_p1 = (m["spot_cvd"] >= self.spot_cvd_min) and (m["spot_imb"] >= MIN_IMB_RATIO) and (m["perp_imb"] >= MIN_IMB_RATIO)
        l_p2 = (m["oi_chg_pct"] >= MIN_OI_CHG_PCT)
        l_p3 = (self.funding_8h <= MAX_FUNDING_ABS) and (m["basis_pct"] <= 0.15)
        l_p4 = (px > self.vwap_session) and (px > self.hi12_5m) and (m["dvol_burst"] >= MIN_DVOL_BURST)

        if l_p1 and l_p4 and (l_p2 or l_p3):
            score = int(l_p1) + int(l_p2) + int(l_p3) + int(l_p4)
            if score >= 3:
                return 1, f"LONG ({score}/4 Pillars | SpotCVD +${m['spot_cvd']/1e3:.0f}k | Burst {m['dvol_burst']:.1f}x | OI {m['oi_chg_pct']:+.2f}%)", m

        s_p1 = (m["spot_cvd"] <= -self.spot_cvd_min) and (m["spot_imb"] <= -MIN_IMB_RATIO) and (m["perp_imb"] <= -MIN_IMB_RATIO)
        s_p2 = (m["oi_chg_pct"] >= MIN_OI_CHG_PCT)
        s_p3 = (self.funding_8h >= -MAX_FUNDING_ABS) and (m["basis_pct"] >= -0.15)
        s_p4 = (px < self.vwap_session) and (px < self.lo12_5m) and (m["dvol_burst"] >= MIN_DVOL_BURST)

        if s_p1 and s_p4 and (s_p2 or s_p3):
            score = int(s_p1) + int(s_p2) + int(s_p3) + int(s_p4)
            if score >= 3:
                return -1, f"SHORT ({score}/4 Pillars | SpotCVD ${m['spot_cvd']/1e3:+.0f}k | Burst {m['dvol_burst']:.1f}x | OI {m['oi_chg_pct']:+.2f}%)", m

        return 0, "", m

    def open_paper_trade(self, side, reason, now_ts):
        ep = self.perp_price
        rd = max(3.0 * self.atr_5m, MIN_SL_PCT * ep)
        td = TRAIL_MULT_OF_SL * rd

        self.pos_dir = side
        self.entry_price = ep
        self.entry_ts = now_ts
        self.risk_dist = rd
        self.trail_dist = td
        self.peak_price = ep
        self.init_sl = (ep - rd) if side == 1 else (ep + rd)
        self.trail_sl = self.init_sl

        sl_pct = rd / ep * 100.0
        risk_inr = self.capital * RISK_PCT_PER_TRADE
        pos_val_inr = risk_inr / (rd / ep)
        eff_lev = pos_val_inr / self.capital

        tag = "🟢 SMART-MONEY LONG" if side == 1 else "🔴 SMART-MONEY SHORT"
        alert = (
            f"\n{'='*64}\n"
            f"{tag} | {now_ist()}\n"
            f"Reason:   {reason}\n"
            f"Entry:    ${ep:,.2f} (Delta India Mark: ${self.delta_mark:,.2f})\n"
            f"Init SL:  ${self.init_sl:,.2f} ({sl_pct:.2f}%) | Trail Gap: ${td:,.2f}\n"
            f"Sizing:   Risk ₹{risk_inr:,.0f} ({RISK_PCT_PER_TRADE*100:.1f}%) -> Pos ₹{pos_val_inr:,.0f} ({eff_lev:.2f}x Lev)\n"
            f"{'='*64}"
        )
        print(alert, flush=True)
        send_telegram(alert)

    def update_open_position(self, px, now_ts):
        if self.pos_dir == 1:
            if px > self.peak_price:
                self.peak_price = px
                self.trail_sl = max(self.init_sl, self.peak_price - self.trail_dist)
            if px <= self.trail_sl:
                self.close_paper_trade(self.trail_sl, "TRAILING_SL", now_ts)
                return
        elif self.pos_dir == -1:
            if px < self.peak_price:
                self.peak_price = px
                self.trail_sl = min(self.init_sl, self.peak_price + self.trail_dist)
            if px >= self.trail_sl:
                self.close_paper_trade(self.trail_sl, "TRAILING_SL", now_ts)
                return

        if (now_ts - self.entry_ts) >= MAX_HOLD_HOURS * 3600.0:
            self.close_paper_trade(px, "TIME_EXIT_8H", now_ts)

    def close_paper_trade(self, exit_p, exit_reason, now_ts):
        side = self.pos_dir
        raw_r = ((exit_p - self.entry_price) * side) / self.risk_dist
        fee_r = (FEE_RT_PCT * self.entry_price) / self.risk_dist
        net_r = raw_r - fee_r

        pnl_inr = self.capital * RISK_PCT_PER_TRADE * net_r
        self.capital = max(0.0, self.capital + pnl_inr)
        self.trade_count += 1
        if net_r > 0:
            self.wins += 1
        self.total_net_r += net_r
        hold_mins = (now_ts - self.entry_ts) / 60.0

        row = {
            "entry_time_ist": datetime.fromtimestamp(self.entry_ts, IST).strftime("%Y-%m-%d %H:%M:%S"),
            "exit_time_ist": datetime.fromtimestamp(now_ts, IST).strftime("%Y-%m-%d %H:%M:%S"),
            "side": "LONG" if side == 1 else "SHORT",
            "entry_price": round(self.entry_price, 2),
            "exit_price": round(exit_p, 2),
            "sl_pct": round(self.risk_dist / self.entry_price * 100.0, 2),
            "hold_mins": round(hold_mins, 1),
            "exit_reason": exit_reason,
            "net_r": round(net_r, 3),
            "pnl_inr": round(pnl_inr, 2),
            "equity_inr": round(self.capital, 2),
        }
        pd.DataFrame([row]).to_csv(LOG_CSV_PATH, mode="a", header=not os.path.exists(LOG_CSV_PATH), index=False)

        wr = self.wins / self.trade_count * 100.0
        msg = (
            f"\n{'-'*64}\n"
            f"🏁 EXIT ({exit_reason}) | {row['side']} | {now_ist()}\n"
            f"Entry: ${self.entry_price:,.2f} -> Exit: ${exit_p:,.2f} | Hold: {hold_mins:.0f}m\n"
            f"Result: {net_r:+.2f}R ({pnl_inr:+,.0f} ₹) | Equity: ₹{self.capital:,.0f}\n"
            f"Stats: {self.trade_count} Trades | Win%: {wr:.1f}% | Cum R: {self.total_net_r:+.2f}R\n"
            f"{'-'*64}"
        )
        print(msg, flush=True)
        send_telegram(msg)

        self.pos_dir = 0
        self.last_exit_ts = now_ts


def refresh_market_structure(eng):
    try:
        if eng.source == "BINANCE":
            kl = requests.get("https://fapi.binance.com/fapi/v1/klines?symbol=ETHUSDT&interval=5m&limit=100", timeout=6).json()
            df = pd.DataFrame(kl, columns=["t","o","h","l","c","v","ct","qv","n","tbv","tbq","ig"])
            for col in ("o","h","l","c","v","qv"):
                df[col] = df[col].astype(float)
            df["dvol"] = df["qv"]
            oi_r = requests.get("https://fapi.binance.com/fapi/v1/openInterest?symbol=ETHUSDT", timeout=5).json()
            oi_eth = float(oi_r["openInterest"])
            pr_r = requests.get("https://fapi.binance.com/fapi/v1/premiumIndex?symbol=ETHUSDT", timeout=5).json()
            eng.funding_8h = float(pr_r["lastFundingRate"])
        else:
            kl = requests.get("https://www.okx.com/api/v5/market/candles?instId=ETH-USDT-SWAP&bar=5m&limit=100", timeout=6).json()["data"]
            kl = list(reversed(kl))
            df = pd.DataFrame(kl, columns=["t","o","h","l","c","vol","volCcy","qv","confirm"])
            for col in ("o","h","l","c","qv"):
                df[col] = df[col].astype(float)
            df["v"] = df["volCcy"].astype(float)
            df["dvol"] = df["qv"]
            oi_r = requests.get("https://www.okx.com/api/v5/public/open-interest?instType=SWAP&instId=ETH-USDT-SWAP", timeout=5).json()["data"][0]
            oi_eth = float(oi_r["oiCcy"])
            fr_r = requests.get("https://www.okx.com/api/v5/public/funding-rate?instId=ETH-USDT-SWAP", timeout=5).json()["data"][0]
            eng.funding_8h = float(fr_r["fundingRate"])

        if eng.perp_price == 0.0:
            eng.perp_price = float(df["c"].iloc[-1])
        if eng.spot_price == 0.0:
            eng.spot_price = eng.perp_price

        closed = df.iloc[:-1].copy()
        tr = pd.concat([
            closed["h"] - closed["l"],
            (closed["h"] - closed["c"].shift(1)).abs(),
            (closed["l"] - closed["c"].shift(1)).abs(),
        ], axis=1).max(axis=1)
        eng.atr_5m = float(tr.rolling(14).mean().iloc[-1])
        eng.hi12_5m = float(closed["h"].tail(12).max())
        eng.lo12_5m = float(closed["l"].tail(12).min())
        eng.avg_dvol_5m = float(closed["dvol"].tail(20).mean())

        typ = (closed["h"] + closed["l"] + closed["c"]) / 3.0
        eng.vwap_session = float((typ * closed["v"]).tail(96).sum() / max(closed["v"].tail(96).sum(), 1e-9))
        eng.oi_hist.append((time.time(), oi_eth))
    except Exception as e:
        print(f"[REST Warn] {e}", flush=True)

    try:
        dr = requests.get("https://api.india.delta.exchange/v2/tickers/ETHUSD", timeout=4).json()
        if "result" in dr and "mark_price" in dr["result"]:
            eng.delta_mark = float(dr["result"]["mark_price"])
    except Exception:
        pass


async def stream_binance_spot(eng):
    url = "wss://stream.binance.com:9443/ws/ethusdt@aggTrade"
    while True:
        try:
            async with websockets.connect(url, ping_interval=20) as ws:
                async for raw in ws:
                    d = json.loads(raw)
                    eng.add_spot_tick(time.time(), float(d["p"]), float(d["q"]), is_buy=(not d["m"]))
        except Exception:
            await asyncio.sleep(3)


async def stream_binance_perp(eng):
    url = "wss://fstream.binance.com/stream?streams=ethusdt@aggTrade/ethusdt@forceOrder"
    while True:
        try:
            async with websockets.connect(url, ping_interval=20) as ws:
                async for raw in ws:
                    msg = json.loads(raw)
                    st, d = msg.get("stream", ""), msg.get("data", {})
                    if "aggTrade" in st:
                        eng.add_perp_tick(time.time(), float(d["p"]), float(d["q"]), is_buy=(not d["m"]))
                    elif "forceOrder" in st:
                        o = d.get("o", {})
                        usd = float(o.get("p", 0)) * float(o.get("q", 0))
                        side_s = "LONG_LIQ" if o.get("S") == "SELL" else "SHORT_LIQ"
                        eng.add_liq(time.time(), side_s, usd)
        except Exception:
            await asyncio.sleep(3)


async def stream_okx(eng):
    url = "wss://ws.okx.com:8443/ws/v5/public"
    sub = {
        "op": "subscribe",
        "args": [
            {"channel": "trades", "instId": "ETH-USDT"},
            {"channel": "trades", "instId": "ETH-USDT-SWAP"},
            {"channel": "liquidation-orders", "instType": "SWAP"},
        ]
    }
    while True:
        try:
            async with websockets.connect(url, ping_interval=20) as ws:
                await ws.send(json.dumps(sub))
                async for raw in ws:
                    msg = json.loads(raw)
                    arg = msg.get("arg", {})
                    ch, inst = arg.get("channel"), arg.get("instId")
                    for d in msg.get("data", []):
                        if ch == "trades" and inst == "ETH-USDT":
                            eng.add_spot_tick(time.time(), float(d["px"]), float(d["sz"]), is_buy=(d["side"] == "buy"))
                        elif ch == "trades" and inst == "ETH-USDT-SWAP":
                            eng.add_perp_tick(time.time(), float(d["px"]), float(d["sz"]) * 0.1, is_buy=(d["side"] == "buy"))
                        elif ch == "liquidation-orders" and d.get("instId") == "ETH-USDT-SWAP":
                            for det in d.get("details", []):
                                usd = float(det.get("bkPx", 0)) * float(det.get("sz", 0)) * 0.1
                                side_s = "LONG_LIQ" if det.get("side") == "sell" else "SHORT_LIQ"
                                eng.add_liq(time.time(), side_s, usd)
        except Exception:
            await asyncio.sleep(3)


async def monitor_loop(eng):
    loop = asyncio.get_running_loop()
    last_rest = 0.0
    startup_msg = f"🚀 CLOUD RADAR v2 LIVE [{eng.source}] | SpotCVD Trigger: ${eng.spot_cvd_min/1e3:.0f}k | Equity: ₹{eng.capital:,.0f}"
    print(startup_msg, flush=True)
    send_telegram(startup_msg)

    start_ts = time.time()
    while True:
        now_ts = time.time()
        elapsed = now_ts - start_ts
        if (now_ts - last_rest) >= 30.0:
            await loop.run_in_executor(None, refresh_market_structure, eng)
            last_rest = now_ts

        m = eng.get_metrics(now_ts)
        if eng.pos_dir != 0:
            cur_r = ((eng.perp_price - eng.entry_price) * eng.pos_dir) / eng.risk_dist
            pos_str = f"{'LONG' if eng.pos_dir==1 else 'SHORT'} {cur_r:+.2f}R (SL ${eng.trail_sl:,.1f})"
        elif elapsed < WARMUP_SECS:
            pos_str = f"WARMUP {int(elapsed)}/{WARMUP_SECS}s"
        else:
            pos_str = "SCANNING"

        line = (
            f"[{datetime.now(IST).strftime('%H:%M:%S')}] "
            f"ETH ${eng.perp_price:7.2f} (ΔIndia ${eng.delta_mark:7.2f}) | "
            f"SpotCVD {m['spot_cvd']/1e3:+6.0f}k ({m['spot_imb']*100:+4.0f}%) | "
            f"PerpCVD {m['perp_cvd']/1e6:+6.2f}M ({m['perp_imb']*100:+4.0f}%) | "
            f"Burst {m['dvol_burst']:4.1f}x | OI {m['oi_chg_pct']:+5.2f}% | "
            f"Fund {eng.funding_8h*100:+.3f}% | Liqs L:${m['liq_long']/1e3:4.0f}k S:${m['liq_short']/1e3:4.0f}k | {pos_str}"
        )
        HEALTH_STATUS["text"] = f"ETH Radar v2 Alive [{eng.source}]\n{line}\nEquity: ₹{eng.capital:,.0f} | Trades: {eng.trade_count}"
        print(line, flush=True)

        if elapsed >= WARMUP_SECS:
            side, reason, _ = eng.evaluate_signal(now_ts)
            if side != 0:
                eng.open_paper_trade(side, reason, now_ts)

        await asyncio.sleep(5)


async def main():
    start_keepalive()
    source = await asyncio.get_running_loop().run_in_executor(None, detect_exchange)
    eng = SmartMoneyEngine(source)
    await asyncio.get_running_loop().run_in_executor(None, refresh_market_structure, eng)

    tasks = [asyncio.create_task(monitor_loop(eng))]
    if source == "BINANCE":
        tasks.append(asyncio.create_task(stream_binance_spot(eng)))
        tasks.append(asyncio.create_task(stream_binance_perp(eng)))
    else:
        tasks.append(asyncio.create_task(stream_okx(eng)))

    await asyncio.gather(*tasks)


if __name__ == "__main__":
    asyncio.run(main())
