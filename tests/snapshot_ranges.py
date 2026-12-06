"""Exercise the full snapshot command with independent HTTP servers on loopback."""

import base64
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import re
import subprocess
import tempfile
import threading
import time


ROOT = Path(__file__).resolve().parents[1]
SNAPSHOT = next((ROOT / 'tests/snapshots').glob('snapshot-444-*.tar.zst'))
MIB = 1024 * 1024


def skipped(byte, length):
    # A Zstandard skippable frame changes the compressed archive but not the tar or account hash.
    return b'\x50\x2a\x4d\x18' + length.to_bytes(4, 'little') + bytes([byte]) * length


def archive():
    tar = subprocess.check_output(['zstd', '-dc', SNAPSHOT])
    # The first portion includes the manifest. The account files extend into the last portion.
    cut = len(tar) // 2

    def compress(part):
        return subprocess.check_output(['zstd', '-qc'], input=part)

    frames = [skipped(i, MIB - 8) for i in range(5)]
    return compress(tar[:cut]) + b''.join(frames) + compress(tar[cut:]) + skipped(9, MIB + 128)


def digest(data):
    value = base64.b64encode(hashlib.sha256(data).digest()).decode('ascii')
    return 'sha-256=:' + value + ':'


class Peers:
    def __init__(self, data, store, roles, stream=False, corrupt=False):
        self.store = store
        self.stream = stream
        self.servers = []
        self.requests = []
        self.sent = threading.Event()
        self.out_of_order = False
        self.streamed = False
        expected = digest(data)
        changed = data[:-1] + bytes([data[-1] ^ 1])
        for role in roles:
            body = changed if corrupt or role == 'foreign' else data
            if role == 'longer':
                body += skipped(7, 64)
            value = digest(body) if role == 'foreign' else expected
            server = ThreadingHTTPServer(('127.0.0.1', 0), self.handler(role, body, value))
            threading.Thread(target=server.serve_forever, daemon=True).start()
            self.servers.append(server)

    def handler(self, role, data, value):
        peers = self

        class Handler(BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_GET(self):
                if self.path != '/' + SNAPSHOT.name:
                    self.send_error(404)
                    return
                match = re.fullmatch(r'bytes=(\d+)-(\d+)', self.headers.get('Range', ''))
                if self.headers.get('Range') and not match:
                    self.send_error(416)
                    return
                partial = match is not None and role != 'plain'
                first, last = map(int, match.groups()) if partial else (0, len(data) - 1)
                if not 0 <= first <= last < len(data):
                    self.send_error(416)
                    return
                if partial:
                    kind = 'probe' if first == last == 0 else 'range'
                else:
                    kind = 'ignored' if match else 'full'
                peers.requests.append((role, kind, first, last))
                self.send_response(206 if partial else 200)
                if partial:
                    self.send_header('Content-Range', f'bytes {first}-{last}/{len(data)}')
                if role not in ('plain', 'unsigned'):
                    self.send_header('Repr-Digest', value)
                self.send_header('Content-Length', str(last - first + 1))
                self.end_headers()
                if kind == 'range' and role == 'broken':
                    # Keep the declared length but close the socket partway through this range.
                    last = first + (last - first) // 2
                if kind == 'range' and role == 'slow' and first == 0 and peers.stream:
                    peers.out_of_order = peers.sent.wait(8)
                if kind == 'range' and last + 1 == len(data) and peers.stream:
                    # The last bytes stay on the server until the unpacker consumes an earlier range.
                    deadline = time.monotonic() + 10
                    while time.monotonic() < deadline:
                        if (peers.store / 'manifest.bin').is_file():
                            peers.streamed = True
                            break
                        time.sleep(0.01)
                try:
                    self.wfile.write(data[first:last + 1])
                    if kind == 'range' and role == 'good' and first > 0:
                        peers.sent.set()
                except OSError:
                    pass  # The client closes probes it rules out without consuming the entire body.

        return Handler

    def load(self, *options):
        command = [str(ROOT / 'build/leansol'), 'snapshot', '--nodes', '127.0.0.1:9',
                   '--accounts', str(self.store), '--workers', '2', *options]
        for server in self.servers:
            command.extend(['--url', f'http://127.0.0.1:{server.server_port}/{SNAPSHOT.name}'])
        try:
            return subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  text=True, timeout=90)
        finally:
            for server in self.servers:
                server.shutdown()
                server.server_close()


def verify(result):
    assert result.returncode == 0 and 'result       verified' in result.stdout, result.stdout


def main():
    data = archive()
    with tempfile.TemporaryDirectory() as work:
        store = Path(work) / 'store'
        peers = Peers(data, store, ['slow', 'broken', 'good', 'foreign'], stream=True)
        result = peers.load()
        verify(result)
        requests = peers.requests
        ranges = [(role, start, end) for role, kind, start, end in requests if kind == 'range']
        assert ranges, 'the snapshot loaded without requesting any byte ranges'
        assert 'from 3 matching range sources' in result.stdout, result.stdout
        assert {role for role, kind, _, _ in requests if kind == 'probe'} == {
            'slow', 'broken', 'good', 'foreign'}, requests
        assert all(role != 'foreign' for role, _, _ in ranges), requests
        failed = [(start, end) for role, start, end in ranges if role == 'broken']
        assert failed and all(any(role != 'broken' and (lo, hi) == piece for role, lo, hi in ranges)
                              for piece in failed), requests
        assert peers.out_of_order, 'another source did not complete a later range while the first was held'
        assert peers.streamed, 'the manifest was not unpacked while the final range was held'
        print('ok  overlapping downloads, out-of-order arrival, retry on another peer and in-order unpacking')

        marker = store / 'state.json'
        original = marker.read_bytes()
        for options in [(), ('--one-process',)]:
            peers = Peers(data, store, ['primary', 'good', 'longer'], corrupt=True)
            result = peers.load('--replace', *options)
            assert result.returncode == 1 and 'digest' in result.stdout.lower(), result.stdout
            assert ('longer', 'probe', 0, 0) in peers.requests, peers.requests
            assert not any(role == 'longer' and kind == 'range' for role, kind, _, _ in peers.requests), peers.requests
            assert marker.read_bytes() == original, 'a digest failure replaced the published store'
        print('ok  size mismatch excluded and bad compressed digest rejected before replacement in both modes')

        for primary, other in [('plain', 'good'), ('unsigned', 'good'), ('good', 'foreign')]:
            peers = Peers(data, store, [primary, other])
            verify(peers.load('--replace'))
            assert any(role == primary and kind == 'full' for role, kind, _, _ in peers.requests), peers.requests
            assert not any(kind == 'range' for _, kind, _, _ in peers.requests), peers.requests
        print('ok  no ranges, no digest or no matching peer falls back to the primary source')


if __name__ == '__main__':
    main()
