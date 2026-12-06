#!/bin/sh
# Run one second on loopback. Test the final document on stdout and on disk.
set -eu
cd "$(dirname "$0")/.."
python3 - <<'PY'
import json
from pathlib import Path
import socket
import subprocess
import tempfile


def run(target):
    with socket.socket() as listener:
        listener.bind(('127.0.0.1', 0))
        listener.listen()
        listener.settimeout(10)
        endpoint = f'127.0.0.1:{listener.getsockname()[1]}'
        cmd = ['build/leansol', '--entrypoint', endpoint, '--net', 'socket',
               '--tiles', '1', '--follow-tiles', '0', '--block-interval', '0',
               '--duration', '1', '--json', '--json-file', str(target)]
        with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as node:
            try:
                connection, _ = listener.accept()
                with connection:
                    connection.settimeout(10)
                    connection.recv(64)
                    connection.sendall(bytes(8) + bytes([127, 0, 0, 1, 1, 1, 0]))
                stdout, stderr = node.communicate(timeout=20)
            finally:
                if node.poll() is None:
                    node.kill()
            return node.returncode, stdout, stderr.decode()


with tempfile.TemporaryDirectory(dir='build') as temp:
    directory = Path(temp)
    target = directory / 'status.json'
    code, stdout, stderr = run(target)
    assert code == 0, stderr
    assert json.loads(stdout) == json.loads(target.read_bytes())
    code, stdout, stderr = run(directory)
    assert json.loads(stdout)
    if code == 0:
        raise SystemExit('FAIL  writing the final document to a directory returned success')
    assert f'cannot write final JSON to {directory}' in stderr, stderr
PY
