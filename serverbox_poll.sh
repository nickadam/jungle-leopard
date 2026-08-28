#!/usr/bin/env bash
# Polls the LAN docker server (192.168.1.100) for CPU%/RAM every 30s and
# caches the result for panel_daemon.sh to read without blocking on SSH.
set -u
CACHE="$HOME/.cache/jungle-leopard/serverbox.json"
PREV_JIFFIES=""

while true; do
	new_jiffies=$(timeout 8 "$HOME/.local/bin/docker-remote-status.sh" 2>/dev/null \
		| python3 -c "
import json, sys, time

prev_jiffies_str = '''$PREV_JIFFIES'''
data = json.load(sys.stdin)
host = data['host']
jiffies = host['cpuJiffies']
mem_total_gb = host['memTotalKB'] / 1048576
mem_used_gb = (host['memTotalKB'] - host['memAvailKB']) / 1048576

cpu_pct = None
if prev_jiffies_str:
    prev = [int(x) for x in prev_jiffies_str.split(',')]
    cur = [int(x) for x in jiffies]
    idle_prev, idle_cur = prev[3] + prev[4], cur[3] + cur[4]
    dt = sum(cur) - sum(prev)
    if dt > 0:
        cpu_pct = round((dt - (idle_cur - idle_prev)) * 100 / dt)

with open('$CACHE', 'w') as f:
    json.dump({
        'cpu_pct': cpu_pct,
        'ram_used_gb': round(mem_used_gb, 1),
        'ram_total_gb': round(mem_total_gb, 1),
        'ts': time.time(),
    }, f)
print(','.join(str(x) for x in jiffies))
" 2>/dev/null)
	[ -n "$new_jiffies" ] && PREV_JIFFIES="$new_jiffies"
	sleep 30
done
