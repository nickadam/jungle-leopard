#!/usr/bin/env bash
# Assembles data.json for panel.html every ~2s: local CPU/GPU/RAM, cached
# serverbox stats, cached weather, and current track info (if any).
set -u
CACHE_DIR="$HOME/.cache/jungle-leopard"
WEBDIR="$HOME/Projects/jungle-leopard/webpanel"
OUT="$WEBDIR/data.json"

cpu_pct() {
	read -r _ u1 n1 s1 i1 _ < /proc/stat
	sleep 0.3
	read -r _ u2 n2 s2 i2 _ < /proc/stat
	local used=$(( (u2 + n2 + s2) - (u1 + n1 + s1) ))
	local total=$(( used + (i2 - i1) ))
	(( total <= 0 )) && { echo 0; return; }
	echo $(( used * 100 / total ))
}

while true; do
	cpu=$(cpu_pct)
	cputemp=$(sensors -u k10temp-pci-00c3 2>/dev/null | awk '/Tctl:/{f=1} f&&/temp1_input/{printf "%.0f", $2; exit}')
	gputemp=$(sensors -u amdgpu-pci-2d00 2>/dev/null | awk '/junction:/{f=1} f&&/temp2_input/{printf "%.0f", $2; exit}')
	gpubusy=$(cat /sys/class/drm/card1/device/gpu_busy_percent 2>/dev/null)
	read -r ramused ramtotal < <(free -m | awk '/^Mem:/{printf "%.1f %.1f", $3/1024, $2/1024}')
	python3 -c "
import json, sys

cpu, cputemp, gpubusy, gputemp, ramused, ramtotal, cache_dir, webdir, out = sys.argv[1:10]

d = {
    'cpu_pct': int(cpu or 0),
    'cpu_temp': int(cputemp) if cputemp else None,
    'gpu_pct': int(gpubusy) if gpubusy else None,
    'gpu_temp': int(gputemp) if gputemp else None,
    'ram_used': float(ramused or 0),
    'ram_total': float(ramtotal or 0),
}

try:
    wx = json.load(open(cache_dir + '/weather.json'))
    d['weather'] = wx.get('condition')
    d['weather_temp'] = wx.get('temp_c')
    d['weather_high'] = wx.get('high_c')
    d['weather_low'] = wx.get('low_c')
    d['weather_rain_chance'] = wx.get('rain_chance')
    d['aqi'] = wx.get('aqi')
    d['aqi_label'] = wx.get('aqi_label')
except Exception:
    pass

try:
    sb = json.load(open(cache_dir + '/serverbox.json'))
    d['srv_cpu_pct'] = sb.get('cpu_pct')
    d['srv_ram_used'] = sb.get('ram_used_gb')
    d['srv_ram_total'] = sb.get('ram_total_gb')
except Exception:
    pass

try:
    tr = json.load(open(webdir + '/track.json'))
    d['track_title'] = tr.get('title')
    d['track_artist'] = tr.get('artist')
    d['track_album'] = tr.get('album')
    d['track_id'] = tr.get('trackid')
    d['track_status'] = tr.get('status')
    d['track_position_ms'] = tr.get('position_ms')
    d['track_length_ms'] = tr.get('length_ms')
except Exception:
    pass

try:
    d['events'] = json.load(open(webdir + '/events.json'))
except Exception:
    d['events'] = []

try:
    d['categories'] = json.load(open(webdir + '/categories.json'))
except Exception:
    d['categories'] = {}

try:
    cfg = json.load(open(webdir + '/config.json'))
    d['hue'] = cfg.get('hue')
    d['warn_temp'] = cfg.get('warn_temp')
    d['hot_temp'] = cfg.get('hot_temp')
    d['marquee_speed'] = cfg.get('marquee_speed')
    d['theme'] = cfg.get('theme')
    d['orientation'] = cfg.get('orientation')
    d['margin'] = cfg.get('margin')
    d['font_scale_pct'] = cfg.get('font_scale_pct')
    d['warn_color'] = cfg.get('warn_color')
    d['hot_color'] = cfg.get('hot_color')
    d['accent_cyan'] = cfg.get('accent_cyan')
    d['accent_blue'] = cfg.get('accent_blue')
    d['accent_violet'] = cfg.get('accent_violet')
    d['art_style'] = cfg.get('art_style')
except Exception:
    pass

json.dump(d, open(out + '.tmp', 'w'))
" "$cpu" "$cputemp" "$gpubusy" "$gputemp" "$ramused" "$ramtotal" "$CACHE_DIR" "$WEBDIR" "$OUT"
	mv "$OUT.tmp" "$OUT"

	sleep 2
done
