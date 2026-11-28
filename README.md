# CoinSwitch Futures V2 - PAPER Trading Bot

Virtual paisa se strategy test karne wala bot. Real order bhejne ka code is file mein hai hi nahi.

## Files (repo ke root mein)
| File | Kaam |
|---|---|
| `bot_paper.py` | poora bot + dashboard |
| `requirements.txt` | Python libraries |
| `render.yaml` | Render Blueprint (optional, auto-setup) |
| `render.env` | copy-paste ke liye clean environment variables |
| `env_variables.txt` | har variable ka matlab |

## Render par manual setup (Dashboard se)
1. New + > Web Service > apni GitHub repo chunein.
2. Runtime: Python 3
3. Build Command:
   `pip install -r requirements.txt`
4. Start Command:
   `gunicorn bot_paper:app --workers 1 --threads 4 --timeout 60 --bind 0.0.0.0:$PORT`
5. Health Check Path: `/healthz`
6. Environment > "Add from .env" mein `render.env` paste karein (3 CHANGE_ME values pehle badlein). Har value sirf value ho, koi comment ya bracket nahi.
7. Create / Deploy. Agar pehle `cryptography` ka error aaya tha to: Manual Deploy > Clear build cache & deploy.

`render.yaml` use karna ho to: New + > Blueprint > repo chunein. Secret values (`sync: false` wali) Render dashboard mein khud bharni padti hain.

## Git commands (pehli baar / update)
```
git add bot_paper.py requirements.txt render.yaml README.md
git commit -m "paper trading bot"
git push origin main
```
Render har push par auto-deploy karta hai (agar Auto-Deploy on hai).

## Deploy ke baad check
```
curl https://<your-service>.onrender.com/healthz
curl -u admin:<DASHBOARD_PASSWORD> https://<your-service>.onrender.com/api/paper
```
`/healthz` mein `"bot_running": true` aur `"market_data_client": true` hona chahiye.
Browser mein URL kholein, username `admin` aur apna `DASHBOARD_PASSWORD` daalein. AUTO ko "ON (Paper)" karein.

## Local chalana (test ke liye)
```
pip install -r requirements.txt
export DASHBOARD_PASSWORD=test123
export COINSWITCH_API_KEY=...
export COINSWITCH_SECRET_KEY=...
python bot_paper.py            # http://localhost:10000
```

## Troubleshooting
| Dikkat | Wajah / Fix |
|---|---|
| `No module named 'cryptography'` | `requirements.txt` repo ke root mein nahi hai ya Build Command galat hai |
| Page par "Login required" / 503 | `DASHBOARD_PASSWORD` set nahi hai |
| gunicorn `invalid literal for int()` | koi env value mein comment/bracket copy ho gaya (khaas kar `WEB_CONCURRENCY` sirf `1` ho) |
| `bot_running: false` / dashboard par "Background bot band hai" | `/healthz` kholein, `bot_status` mein exact wajah likhi hoti hai (API keys ya `DASHBOARD_PASSWORD` missing) |
| Price / candles nahi aa rahe | API key/secret galat, ya CoinSwitch API error (dashboard ki error line dekhein) |
| Redeploy ke baad paper trades gayab | Free plan par `/tmp` mit jata hai; Render Disk + `PAPER_STATE_FILE=/data/paper_state.json` |
| Free plan par bot so jata hai | Free service idle hone par sleep hoti hai, tab auto trading bhi ruk jati hai. Paid plan lein |
