#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
python3 - <<'PY'
import json
import subprocess
import threading
from http.server import BaseHTTPRequestHandler, HTTPServer

class Node(BaseHTTPRequestHandler):
    def do_GET(self):
        if self.path == "/summary.json":
            reply = {"shredVersion": 42, "tipSlot": self.server.tip}
        elif self.path == "/nodes.json":
            reply = [{"identity": "1" * 32, "repair": "127.0.0.1:9", "shredVersion": 42}]
        else:
            self.send_error(404)
            return
        body = json.dumps(reply).encode()
        self.send_response(200)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *_):
        pass

with HTTPServer(("127.0.0.1", 0), Node) as node:
    threading.Thread(target=node.serve_forever, daemon=True).start()
    for tip in (0, 23):
        node.tip = tip
        result = subprocess.run(
            ["./build/leansol", "block", "--node", f"127.0.0.1:{node.server_port}"],
            capture_output=True, text=True, timeout=20)
        if result.returncode != 2 or f"cannot choose a block 24 slots behind tip {tip}:" not in result.stderr:
            raise SystemExit(f"tip {tip}: exit {result.returncode}\n{result.stdout}{result.stderr}")
    node.shutdown()
PY
