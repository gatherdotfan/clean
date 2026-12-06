#!/bin/sh
# A server that sends the archive in HTTP chunks (Transfer-Encoding: chunked) sends the chunks' lengths among its
# bytes. The download passed them on to Zstandard as the archive's, which then failed, or worse, on bytes that
# were never in the archive. Agave's RPC sends an archive as it is, its length said; one sent otherwise is
# refused, saying why. The same archive sent as Agave sends it loads.
#
#   tests/snapshot_chunked.sh      (needs build/leansol and python3)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/snapshot-chunked
NAME=snapshot-1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs.tar.zst
mkdir -p $W
rm -f $W/port
pass=0
fail=0

# /chunked/NAME in chunks of 4 KiB, /plain/NAME with its length
python3 - tests/snapshots/$NAME $W/port <<'EOF' &
import sys, http.server, socketserver
archive = open(sys.argv[1], 'rb').read()
name = sys.argv[1].rsplit('/', 1)[1]
class Server(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True
class H(http.server.BaseHTTPRequestHandler):
    protocol_version = 'HTTP/1.1'
    def log_message(self, *a): pass
    def do_GET(self):
        try:
            if self.path == '/chunked/' + name:
                self.send_response(200); self.send_header('Transfer-Encoding', 'chunked'); self.send_header('Connection', 'close'); self.end_headers()
                for o in range(0, len(archive), 4096):
                    piece = archive[o:o + 4096]
                    self.wfile.write(b'%x\r\n' % len(piece) + piece + b'\r\n')
                self.wfile.write(b'0\r\n\r\n')
            elif self.path in ('/resume206/' + name, '/resume200/' + name):
                offset = 8
                if 'Range' not in self.headers:
                    self.send_response(200)
                    self.send_header('Content-Length', str(len(archive)))
                    self.end_headers()
                    self.wfile.write(archive[:offset])
                elif self.path not in self.server.resumed:
                    self.server.resumed.add(self.path)
                    partial = self.path.startswith('/resume206/')
                    body = archive[offset:] if partial else archive
                    self.send_response(206 if partial else 200)
                    if partial:
                        self.send_header('Content-Range', 'bytes %d-%d/%d' % (offset, len(archive) - 1, len(archive)))
                    self.send_header('Transfer-Encoding', 'chunked')
                    self.end_headers()
                    self.wfile.write(b'%x\r\n' % len(body) + body + b'\r\n0\r\n\r\n')
                else:
                    # An ordinary full response on any later retry makes the baseline finish promptly.
                    self.send_response(200)
                    self.send_header('Content-Length', str(len(archive)))
                    self.end_headers()
                    self.wfile.write(archive)
            elif self.path == '/plain/' + name:
                self.send_response(200); self.send_header('Content-Length', str(len(archive))); self.send_header('Connection', 'close'); self.end_headers()
                self.wfile.write(archive)
            else:
                self.send_response(404); self.send_header('Content-Length', '0'); self.send_header('Connection', 'close'); self.end_headers()
        except OSError:
            pass
        self.close_connection = True
s = Server(('127.0.0.1', 0), H)
s.resumed = set()
open(sys.argv[2], 'w').write('%d\n' % s.server_address[1])
s.serve_forever()
EOF
PY=$!
trap 'kill $PY 2>/dev/null' EXIT
for _ in $(seq 50); do [ -s $W/port ] && break; sleep 0.1; done
read P < $W/port || { echo "FAIL  the test server did not start"; exit 1; }
# check NAME WANT_EXIT PATTERN ARGS...: `leansol snapshot ARGS` must exit WANT_EXIT and print a line matching PATTERN
check() {
  name=$1; want=$2; pattern=$3; shift 3
  $B snapshot "$@" --nodes 127.0.0.1:9 > $W/out.txt 2>&1
  code=$?
  if [ $code -eq "$want" ] && grep -qE -- "$pattern" $W/out.txt; then
    echo "ok    $name"; pass=$((pass + 1))
  else
    echo "FAIL  $name (exit $code, wanted $want and /$pattern/)"; tail -3 $W/out.txt; fail=$((fail + 1))
  fi
}

check "sent in chunks: refused, saying why" 1 "sends /chunked/$NAME with Transfer-Encoding: chunked, which this client does not undo" \
  --url http://127.0.0.1:$P/chunked/$NAME --peek
check "  loading too" 1 "Transfer-Encoding: chunked" \
  --url http://127.0.0.1:$P/chunked/$NAME --accounts $W/store --workers 2 --replace
check "sent as it is: loads, verified" 0 "^result       verified" \
  --url http://127.0.0.1:$P/plain/$NAME --accounts $W/store --workers 2 --replace

for response in 206 200; do
  check "coded $response response on resume: refused" 1 "Transfer-Encoding: chunked, which this client does not undo" \
    --url http://127.0.0.1:$P/resume$response/$NAME --peek
done

echo "snapshot_chunked: $pass passed, $fail failed"
[ $fail -eq 0 ]
