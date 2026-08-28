# CLAUDE.md

This file provides guidance to Claude Code when working in this repository.

## Context

Driver + display system for a small USB "mini display" panel (HONGTAI
D215-NOR-FL7707N, 9.16", 1920x462 native, physically portrait-mounted at
Craig's desk). `jl_tool` is a Go CLI forked from
[nickadam/jungle-leopard](https://github.com/nickadam/jungle-leopard) that
speaks the panel's serial protocol; everything else in this repo drives it to
show live system stats + Spotify "now playing" info in a cassette-futurism
aesthetic (amber/green CRT phosphor look, box-drawing headers, scanlines).

The panel content is a **real HTML/CSS/JS page** (`webpanel/panel.html`)
rendered by an actual headless Chromium instance and screenshot-streamed to
the device — not hand-drawn via ImageMagick. This gives full CSS fidelity
(gradients, animations, real fonts) at the cost of a ~4-5fps ceiling (bounded
by capture+encode overhead, not the 4M baud serial link).

## Architecture

```
jl_tool browser-stream  →  headless Chromium  →  webpanel/panel.html
                                                        ↓ fetch()
                                              webpanel_server.py (:8756)
                                                        ↓ serves
        data.json  ←  panel_data_poll.sh  ←  {serverbox,weather,track,events,config}.json
```

- **`jl_tool`** (`main.go`) — the device driver. Most of its CLI (`show-image`,
  `stream`, `ls`, `probe-key`, etc.) is general-purpose upstream surface for
  manually debugging the panel; **this deployment only uses `browser-stream`**
  (see `jungle-leopard-stream.service`).
- **`webpanel/panel.html`** — the actual UI. Polls `data.json` every 2s via
  `fetch()` and updates the DOM directly (no framework).
- **`webpanel/config.html`** — a settings page (hue/phosphor color, heat
  warning thresholds, weather location, marquee speed) that POSTs to
  `webpanel_server.py`'s `/config` endpoint to save `config.json`.
- **Poll scripts** (`*_poll.sh`, `event_log.py`) each own one JSON file in
  `webpanel/`; `panel_data_poll.sh` merges them all into `data.json`, which is
  the only file `panel.html` itself reads.
- **`webpanel_server.py`** — a ~40-line custom HTTP server (replaces
  `python3 -m http.server`) that serves `webpanel/` as static files and adds
  one `POST /config` handler so `config.html` can save settings.

## Systemd services

Everything runs as systemd `--user` services (native `Restart=always`
supervision — no hand-rolled bash process-monitoring loop). All are pulled in
by the `jungle-leopard.target`.

| Service | Runs | Role |
|---|---|---|
| `jungle-leopard-http` | `webpanel_server.py` | Serves `webpanel/`, saves config |
| `jungle-leopard-serverbox` | `serverbox_poll.sh` | Polls LAN docker server (192.168.1.100) via existing `docker-remote-status.sh` |
| `jungle-leopard-weather` | `weather_poll.sh` | wttr.in (condition/forecast) + Open-Meteo (AQI), no API keys |
| `jungle-leopard-art` | `spotify_art_poll.sh` | MPRIS metadata → album art + track.json (title/artist/album/position/status) |
| `jungle-leopard-data` | `panel_data_poll.sh` | Local CPU/GPU/RAM + merges all the above into `data.json` |
| `jungle-leopard-eventlog` | `event_log.py` (no args) | `dbus-monitor`-based desktop notification watcher |
| `jungle-leopard-stream` | `jl_tool ... browser-stream` | The actual headless Chromium → panel pipeline |

```bash
# Check everything at once
systemctl --user status jungle-leopard.target
for s in http serverbox weather art data eventlog stream; do
  echo "$s: $(systemctl --user is-active jungle-leopard-$s.service)"
done

# Logs for one component
journalctl --user -u jungle-leopard-stream.service -f
```

## Making changes

- **`panel.html` / `config.html` edits**: no rebuild needed (served straight
  from disk), but the running Chromium tab already has the old page loaded —
  restart the stream to force a reload:
  `systemctl --user restart jungle-leopard-stream.service`
- **Poll script (`.sh`/`.py`) edits**: `systemctl --user restart jungle-leopard-<name>.service`
- **`main.go` edits**: `go build -o jl_tool .` then restart the stream service
- **`config.json` field changes**: most (hue, heat thresholds, marquee speed)
  reach the panel within ~2s via the normal `data.json` refresh cycle; weather
  location takes up to 20 minutes (its poll interval)

## Known quirks

- **Chromium's CSS animation clock in this headless/CDP-screenshot-driven
  context only advances by a fixed ~16.67ms *per captured screenshot frame*,
  not by real wall-clock time.** At `jl_tool`'s ~4.5fps capture rate that's
  roughly a 20x slowdown versus what `animation-duration` nominally implies.
  Any CSS animation timing (see the marquee in `panel.html`) has to be
  calibrated against this, not tuned as if it were a normally-rendered page.
  The three `disable-*-backgrounding`/`disable-background-timer-throttling`
  Chromium flags in `cmdBrowserStream` are a *supporting* fix, not the fix —
  the real mitigation is the `CAPTURE_TIME_RATIO` calibration in
  `applyMarquee()`.
- **Go's `flag` package stops parsing at the first non-flag argument.** Global
  flags must come *before* the subcommand: `jl_tool -baud 4000000
  browser-stream ...`, not after — a flag placed after the subcommand is
  silently ignored (falls back to its default).
- **Orientation**: `-rotate=false` (vertical, current) vs `-rotate=true`
  (horizontal) only flips the device-side rotation. `panel.html`'s CSS layout
  is vertical-only — a horizontal composition was explicitly scoped out and
  never built. Flipping the flag alone would send a landscape-rotated frame
  of content still laid out for portrait.
- **The wire protocol is always 1920x462-shaped.** Sending a differently-
  proportioned buffer gets non-uniformly stretched by the device's own
  scaler — this is why the vertical path pre-rotates 90° before handing off
  to the shared `fitImage`/`rotate` pipeline rather than sending portrait
  content directly (see the comment on that branch in `cmdBrowserStream`).
- **`chromedp.EmulateViewport` is required**, not just `chromedp.WindowSize` —
  headless Chrome silently clamps very narrow requested window widths (observed
  462px → 500px), which breaks the wire aspect ratio. `EmulateViewport` sets
  the CSS viewport directly via CDP and bypasses that.

## Hardware / permissions

- Device: `/dev/ttyACM0` (USB CDC-ACM serial, HONGTAI D215-NOR-FL7707N,
  1920x462 native resolution, physically portrait-mounted)
- Requires the `craig` user to be in the `uucp` group for serial access
  (already configured on this machine)
- Baud: 4,000,000 — this is a virtual USB serial port, not a real UART, so
  the "baud" figure is negotiated rather than physically limiting
