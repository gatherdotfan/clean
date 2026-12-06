#!/bin/sh
# Run one second on loopback. Test the final document on stdout and on disk.
set -eu
cd "$(dirname "$0")/.."
python3 - <<'PY'
import json
import os
from pathlib import Path
import socket
import subprocess
import tempfile


def run(target, identity):
    with socket.socket() as listener:
        listener.bind(('127.0.0.1', 0))
        listener.listen()
        listener.settimeout(10)
        endpoint = f'127.0.0.1:{listener.getsockname()[1]}'
        cmd = ['build/leansol', '--entrypoint', endpoint, '--net', 'socket',
               '--tiles', '1', '--follow-tiles', '0', '--block-interval', '0',
               '--duration', '1', '--json', '--json-file', str(target), '--identity', str(identity)]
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
    key = directory / 'identity.key'
    # The kernel cannot assign these PIDs to another process during the test.
    pid_max = int(Path('/proc/sys/kernel/pid_max').read_text())
    orphan = directory / f'{key.name}.{pid_max + 1}.tmp'
    active = directory / f'{key.name}.{os.getpid()}.tmp'
    nearby = directory / f'other.key.{pid_max + 1}.tmp'
    link = directory / f'{key.name}.{pid_max + 2}.tmp'
    link.symlink_to(nearby.name)
    for temp in (orphan, active, nearby):
        temp.write_bytes(b'pending')
    code, stdout, stderr = run(target, key)
    assert code == 0, stderr
    assert json.loads(stdout) == json.loads(target.read_bytes())
    assert not orphan.exists(), 'abandoned identity temp survived startup'
    assert link.is_symlink() and active.read_bytes() == nearby.read_bytes() == b'pending'
    saved = key.read_bytes()
    orphan.write_bytes(b'pending')
    code, stdout, stderr = run(directory, key)
    assert not orphan.exists() and key.read_bytes() == saved
    assert json.loads(stdout)
    if code == 0:
        raise SystemExit('FAIL  writing the final document to a directory returned success')
    assert f'cannot write final JSON to {directory}' in stderr, stderr
PY
