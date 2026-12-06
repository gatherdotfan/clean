#!/bin/sh
# `leansol snapshot --find`: which of the full snapshots validators announce in gossip it lists. Two validators
# announcing two hashes for the same slot (one of them not the chain's) must both be listed, each with the
# source that serves it: which is the chain's is not for gossip to say, and the finder listed one and dropped
# the other.
#
#   tests/snapshot_find.sh      (needs build/leansol and python3)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/snapshot-find
NAME=snapshot-1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs.tar.zst
OTHER=snapshot-1200-11111111111111111111111111111111.tar.zst
mkdir -p $W
rm -f $W/ports
pass=0
fail=0

# Validators' RPC ports, as Agave answers for snapshots: the generic name redirects to the archive's, which
# HEAD serves. One serves the archive of the test snapshot, one another hash for the same slot. A node's
# nodes.json has each announce its own.
python3 - tests/snapshots/$NAME $OTHER $W/ports <<'EOF' &
import sys, time, threading, http.server, socketserver
archive = open(sys.argv[1], 'rb').read()
name, other = sys.argv[1].rsplit('/', 1)[1], sys.argv[2]
class Server(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True
def rpc(serves):
    class H(http.server.BaseHTTPRequestHandler):
        def log_message(self, *a): pass
        def do_HEAD(self):
            if self.path == '/snapshot.tar.bz2':
                self.send_response(303); self.send_header('Location', '/' + serves); self.send_header('Content-Length', '0'); self.end_headers()
            elif self.path == '/' + serves:
                self.send_response(200); self.send_header('Content-Length', str(len(archive))); self.end_headers()
            else:
                self.send_response(404); self.send_header('Content-Length', '0'); self.end_headers()
    return Server(('127.0.0.1', 0), H)
def line(port, full):
    return '    {"identity": "x", "rpc": "127.0.0.1:%d", "fullSnapshot": "%s", "incrementalSnapshot": null, "snapshotSlot": null}' % (port, full)
def nodes(lines):
    body = ('{\n  "tipSlot": 1300,\n  "nodes": [\n' + ',\n'.join(lines) + '\n  ]\n}\n').encode()
    class H(http.server.BaseHTTPRequestHandler):
        def log_message(self, *a): pass
        def do_GET(self):
            self.send_response(200); self.send_header('Content-Length', str(len(body))); self.end_headers(); self.wfile.write(body)
    return Server(('127.0.0.1', 0), H)
a, b = rpc(name), rpc(other)
ap, bp = a.server_address[1], b.server_address[1]
part = lambda n: n[len('snapshot-'):-len('.tar.zst')]
same = nodes([line(ap, part(name)), line(bp, part(other))])
servers = [a, b, same]
for s in servers:
    threading.Thread(target=s.serve_forever, daemon=True).start()
open(sys.argv[3], 'w').write('%d %d %d\n' % (ap, bp, same.server_address[1]))
time.sleep(120)
EOF
PY=$!
trap 'kill $PY 2>/dev/null' EXIT
for _ in $(seq 50); do [ -s $W/ports ] && break; sleep 0.1; done
read A OTHERP SAME < $W/ports || { echo "FAIL  the test servers did not start"; exit 1; }
ok() { echo "ok    $1"; pass=$((pass + 1)); }
no() { echo "FAIL  $1"; sed 's/^/      /' "$2"; fail=$((fail + 1)); }

# two hashes for slot 1200, each served by its own validator
$B snapshot --find --private --nodes 127.0.0.1:$SAME > $W/same.txt 2>&1
grep -q "^slot 1200 .* · hash 9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs · " $W/same.txt &&
  grep -q "^slot 1200 .* · hash 11111111111111111111111111111111 · " $W/same.txt &&
  ok "two hashes for one slot: both listed" || no "two hashes for one slot: both listed" $W/same.txt
grep -q "leansol snapshot --url http://127.0.0.1:$A/$NAME$" $W/same.txt &&
  grep -q "leansol snapshot --url http://127.0.0.1:$OTHERP/$OTHER$" $W/same.txt &&
  ok "  each with the source that serves it" || no "  each with its source" $W/same.txt

echo "snapshot_find: $pass passed, $fail failed"
[ $fail -eq 0 ]
