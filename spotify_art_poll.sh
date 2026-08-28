#!/usr/bin/env bash
# Watches Spotify's MPRIS metadata (org.mpris.MediaPlayer2.spotify) and
# downloads album art on track change. No window capture, no screen
# capture, no popup window needed - works even with spotifyd (game mode).
# Writes track.json every cycle (not just on change) so position/status
# stay live for the progress bar and paused-state handling.
set -u
WEBDIR="$HOME/Projects/jungle-leopard/webpanel"
ART_FILE="$WEBDIR/album_art.jpg"
TRACK_FILE="$WEBDIR/track.json"
LAST_TRACK=""

get_prop() {
	dbus-send --session --print-reply --dest=org.mpris.MediaPlayer2.spotify \
		/org/mpris/MediaPlayer2 org.freedesktop.DBus.Properties.Get \
		string:'org.mpris.MediaPlayer2.Player' "string:$1" 2>/dev/null
}

while true; do
	status_raw=$(get_prop PlaybackStatus | grep -o '"[A-Za-z]*"' | tr -d '"')

	if [ "$status_raw" = "Playing" ] || [ "$status_raw" = "Paused" ]; then
		meta=$(dbus-send --session --print-reply --dest=org.mpris.MediaPlayer2.spotify \
			/org/mpris/MediaPlayer2 org.freedesktop.DBus.Properties.Get \
			string:'org.mpris.MediaPlayer2.Player' string:'Metadata' 2>/dev/null)
		position=$(get_prop Position | sed -n 's/.*int64 \([0-9]*\).*/\1/p')
		status="playing"
		[ "$status_raw" = "Paused" ] && status="paused"

		read -r trackid arturl < <(python3 -c "
import json, re, sys

meta, position, status, path = sys.argv[1:5]

def scalar(key):
    m = re.search(re.escape(key) + r'.*?string \"([^\"]*)\"', meta, re.S)
    return m.group(1) if m else ''

def int_val(key):
    m = re.search(re.escape(key) + r'.*?int64 (-?[0-9]+)', meta, re.S)
    return m.group(1) if m else ''

def first_array_string(key):
    m = re.search(re.escape(key) + r'.*?array \[(.*?)\]', meta, re.S)
    if not m:
        return ''
    m2 = re.search(r'string \"([^\"]*)\"', m.group(1))
    return m2.group(1) if m2 else ''

trackid = scalar('mpris:trackid')
arturl = scalar('mpris:artUrl')
length = int_val('mpris:length')

json.dump({
    'title': scalar('xesam:title'),
    'artist': first_array_string('xesam:artist'),
    'album': scalar('xesam:album'),
    'trackid': trackid,
    'length_ms': int(length or 0) // 1000,
    'position_ms': int(position or 0) // 1000,
    'status': status,
}, open(path, 'w'))
print(trackid, arturl)
" "$meta" "$position" "$status" "$TRACK_FILE.tmp")
		mv "$TRACK_FILE.tmp" "$TRACK_FILE"

		if [ "$trackid" != "$LAST_TRACK" ] && [ -n "$arturl" ]; then
			curl -s --max-time 8 "$arturl" -o "$ART_FILE.tmp" && mv "$ART_FILE.tmp" "$ART_FILE"
		fi
		LAST_TRACK="$trackid"
	else
		rm -f "$TRACK_FILE"
		LAST_TRACK=""
	fi

	sleep 2
done
