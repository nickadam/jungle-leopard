#!/usr/bin/env python3
"""Shared event-log storage for the jungle-leopard panel.

Run standalone to watch desktop notifications (via dbus-monitor) and log
them. Other sources (Home Assistant, Steam, etc.) can append events by
calling `python3 event_log.py "text" ["Source Name"]`.
"""
import colorsys
import json
import os
import re
import subprocess
import sys
import time

WEBDIR = os.path.expanduser("~/Projects/jungle-leopard/webpanel")
EVENTS_FILE = os.path.join(WEBDIR, "events.json")
CATEGORIES_FILE = os.path.join(WEBDIR, "categories.json")
MAX_EVENTS = 40


def load_categories():
    try:
        return json.load(open(CATEGORIES_FILE))
    except Exception:
        return {}


def save_categories(categories):
    tmp = CATEGORIES_FILE + ".tmp"
    json.dump(categories, open(tmp, "w"))
    os.replace(tmp, CATEGORIES_FILE)


def assign_color(index):
    # Golden-angle hue stepping: each new index lands far from all previous
    # ones on the color wheel, so categories stay visually distinct however
    # many accumulate.
    hue = (index * 137.508) % 360
    r, g, b = colorsys.hls_to_rgb(hue / 360, 0.65, 0.55)
    return "#%02x%02x%02x" % (round(r * 255), round(g * 255), round(b * 255))


def ensure_category(source):
    categories = load_categories()
    if source not in categories:
        categories[source] = assign_color(len(categories))
        save_categories(categories)


def load_events():
    try:
        return json.load(open(EVENTS_FILE))
    except Exception:
        return []


def save_events(events):
    events = events[-MAX_EVENTS:]
    tmp = EVENTS_FILE + ".tmp"
    json.dump(events, open(tmp, "w"))
    os.replace(tmp, EVENTS_FILE)


def add_event(text, source="SYSTEM"):
    ensure_category(source)
    events = load_events()
    events.append({"ts": int(time.time()), "source": source, "text": text})
    save_events(events)


def watch_notifications():
    proc = subprocess.Popen(
        ["stdbuf", "-oL", "dbus-monitor", "--session",
         "interface='org.freedesktop.Notifications',member='Notify'"],
        stdout=subprocess.PIPE, text=True, bufsize=1,
    )
    capturing = False
    strings = []
    for line in proc.stdout:
        if "member=Notify" in line:
            capturing = True
            strings = []
            continue
        if not capturing:
            continue
        m = re.match(r'\s+string "(.*)"', line)
        if m:
            strings.append(m.group(1))
        if len(strings) >= 4:
            app_name, _app_icon, summary, body = strings[:4]
            text = summary or body
            if body and body != summary:
                text = f"{summary}: {body}"
            if text.strip():
                add_event(text, source=app_name or "SYSTEM")
            capturing = False


if __name__ == "__main__":
    if len(sys.argv) > 1:
        text = sys.argv[1]
        source = sys.argv[2] if len(sys.argv) > 2 else "SYSTEM"
        add_event(text, source=source)
    else:
        watch_notifications()
