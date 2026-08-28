#!/usr/bin/env python3
"""Serves webpanel/ (same as `python3 -m http.server`) plus a POST /config
endpoint so config.html can save settings without a separate framework."""
import http.server
import json
import os

WEBDIR = os.path.expanduser("~/Projects/jungle-leopard/webpanel")
CONFIG_FILE = os.path.join(WEBDIR, "config.json")
PORT = 8756


class Handler(http.server.SimpleHTTPRequestHandler):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=WEBDIR, **kwargs)

    def do_POST(self):
        if self.path != "/config":
            self.send_error(404)
            return
        length = int(self.headers.get("Content-Length", 0))
        try:
            data = json.loads(self.rfile.read(length))
        except Exception:
            self.send_error(400, "invalid JSON")
            return
        tmp = CONFIG_FILE + ".tmp"
        json.dump(data, open(tmp, "w"))
        os.replace(tmp, CONFIG_FILE)
        self.send_response(200)
        self.send_header("Content-Type", "application/json")
        self.end_headers()
        self.wfile.write(b'{"ok": true}')

    def log_message(self, fmt, *args):
        pass  # keep journalctl quiet; data.json/config.json get polled every 2s


if __name__ == "__main__":
    http.server.ThreadingHTTPServer(("0.0.0.0", PORT), Handler).serve_forever()
