#!/usr/bin/env bash
# Caches weather + air quality every 20 min for the panel. Location comes
# from config.json (editable via config.html) so changing it doesn't need a
# script edit. wttr.in gives current condition/temp plus today's forecast
# (high/low, rain chance); Open-Meteo's free no-key air-quality API gives US
# AQI - separate providers since wttr.in doesn't do pollution data.
set -u
CACHE="$HOME/.cache/jungle-leopard/weather.json"
WEBDIR="$HOME/Projects/jungle-leopard/webpanel"

while true; do
	python3 -c "
import json, os, urllib.parse, urllib.request

webdir, cache = '$WEBDIR', '$CACHE'

try:
    cfg = json.load(open(webdir + '/config.json'))
except Exception:
    cfg = {}
location = cfg.get('weather_location', 'Ogden,Calgary')
lat = cfg.get('weather_lat', 51.0447)
lon = cfg.get('weather_lon', -114.0719)

def fetch(url):
    with urllib.request.urlopen(url, timeout=8) as r:
        return json.load(r)

def aqi_label(aqi):
    if aqi is None: return None
    if aqi <= 50: return 'Good'
    if aqi <= 100: return 'Moderate'
    if aqi <= 150: return 'Unhealthy (Sensitive)'
    if aqi <= 200: return 'Unhealthy'
    if aqi <= 300: return 'Very Unhealthy'
    return 'Hazardous'

out = {}
try:
    wx = fetch('https://wttr.in/' + urllib.parse.quote(location) + '?format=j1')
    cur = wx['current_condition'][0]
    today = wx['weather'][0]
    out['condition'] = cur['weatherDesc'][0]['value'].strip()
    out['temp_c'] = int(cur['temp_C'])
    out['high_c'] = int(today['maxtempC'])
    out['low_c'] = int(today['mintempC'])
    out['rain_chance'] = max(int(h.get('chanceofrain', 0)) for h in today.get('hourly', []))
except Exception:
    pass

try:
    aq = fetch(f'https://air-quality-api.open-meteo.com/v1/air-quality?latitude={lat}&longitude={lon}&current=us_aqi')
    aqi = aq['current']['us_aqi']
    out['aqi'] = aqi
    out['aqi_label'] = aqi_label(aqi)
except Exception:
    pass

if out:
    tmp = cache + '.tmp'
    json.dump(out, open(tmp, 'w'))
    os.replace(tmp, cache)
"
	sleep 1200
done
