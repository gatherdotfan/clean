#!/bin/sh
# Run against a loopback entrypoint so successful startup reaches the supervisor.
set -eu
cd "$(dirname "$0")/.."
python3 - <<'PY'
from pathlib import Path
import socketserver
import subprocess
import tempfile
import threading


class Echo(socketserver.BaseRequestHandler):
    def handle(self):
        self.request.recv(64)
        self.request.sendall(bytes(8) + bytes([127, 0, 0, 1, 1, 1, 0]))


with socketserver.TCPServer(('127.0.0.1', 0), Echo) as server, tempfile.TemporaryDirectory() as temp:
    threading.Thread(target=server.serve_forever, daemon=True).start()
    endpoint = f'127.0.0.1:{server.server_address[1]}'

    def run(spool):
        return subprocess.run(['build/leansol', '--spool', str(spool), '--entrypoint', endpoint,
                               '--duration', '1', '--net', 'socket', '--tiles', '1', '--follow-tiles', '0',
                               '--fanout', '0', '--block-interval', '0', '--plain'],
                              capture_output=True, text=True, timeout=30)

    root = Path(temp)
    spool = root / 'blocks'
    result = run(spool)
    assert result.returncode == 0, result.stderr
    assert spool.is_dir(), 'node started but did not create its spool directory'
    marker = spool / 'existing.block'
    marker.write_bytes(b'keep')
    result = run(spool)
    assert result.returncode == 0, result.stderr
    assert marker.read_bytes() == b'keep'

    for bad_path, cause in [(marker, 'not a directory'), (root / 'missing' / 'blocks', 'errno 2')]:
        result = run(bad_path)
        assert result.returncode != 0, f'node started with unusable spool {bad_path}'
        assert str(bad_path) in result.stderr and cause in result.stderr, result.stderr
    assert marker.read_bytes() == b'keep'
PY
