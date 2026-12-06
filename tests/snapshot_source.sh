#!/bin/sh
# `leansol snapshot --find` lists the fastest source of a snapshot first, and the load (deploy/ec2/step2-follow.sh
# snapshot) takes the first it lists. On mainnet run 3 the first a validator listed sent 20 MiB/s and took
# 5,860 s for the 116.9 GiB; another serving the same snapshot was never tried. Here two servers on this
# machine serve the same archive, the one gossip lists first slowly (4 KiB every 50 ms, about 80 KiB/s):
# the fast one must be listed first, and the snapshot must load from it, verified. With one source, or
# with --base (asked while a full snapshot loads), nothing is read: the list is as gossip has it.
#
#   tests/snapshot_source.sh      (needs build/leansol and python3)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/snapshot-source
NAME=snapshot-1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs.tar.zst
mkdir -p $W
rm -f $W/ports
pass=0
fail=0

# A node's nodes.json and two validators' RPC ports, as Agave answers for snapshots: the generic name
# redirects to the archive's, which HEAD and GET serve. The node list is served at three addresses: both
# sources, the slow one alone, and both again for --base.
python3 - tests/snapshots/$NAME $W/ports <<'EOF' &
import sys, time, threading, http.server, socketserver
archive = open(sys.argv[1], 'rb').read()
name = sys.argv[1].rsplit('/', 1)[1]
class Server(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True
def rpc(slow):
    class H(http.server.BaseHTTPRequestHandler):
        def log_message(self, *a): pass
        def answer(self, body):
            if self.path == '/snapshot.tar.bz2':
                self.send_response(303); self.send_header('Location', '/' + name); self.send_header('Content-Length', '0'); self.end_headers()
            elif self.path == '/' + name:
                self.send_response(200); self.send_header('Content-Length', str(len(archive))); self.end_headers()
                if not body: return
                try:
                    if slow:
                        for o in range(0, len(archive), 4096):
                            self.wfile.write(archive[o:o + 4096]); self.wfile.flush(); time.sleep(0.05)
                    else:
                        self.wfile.write(archive)
                except OSError:
                    pass
            else:
                self.send_response(404); self.send_header('Content-Length', '0'); self.end_headers()
        def do_HEAD(self): self.answer(False)
        def do_GET(self): self.answer(True)
    return Server(('127.0.0.1', 0), H)
slow, fast = rpc(True), rpc(False)
def line(port):
    return '    {"identity": "x", "rpc": "127.0.0.1:%d", "fullSnapshot": "1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs", "incrementalSnapshot": null, "snapshotSlot": null}' % port
def nodes(ports):
    body = ('{\n  "tipSlot": 1300,\n  "nodes": [\n' + ',\n'.join(line(p) for p in ports) + '\n  ]\n}\n').encode()
    class H(http.server.BaseHTTPRequestHandler):
        def log_message(self, *a): pass
        def do_GET(self):
            self.send_response(200); self.send_header('Content-Length', str(len(body))); self.end_headers(); self.wfile.write(body)
    return Server(('127.0.0.1', 0), H)
sp, fp = slow.server_address[1], fast.server_address[1]
both, one = nodes([sp, fp]), nodes([sp])
servers = [slow, fast, both, one]
for s in servers:
    threading.Thread(target=s.serve_forever, daemon=True).start()
open(sys.argv[2], 'w').write('%d %d %d %d\n' % (sp, fp, both.server_address[1], one.server_address[1]))
time.sleep(120)
EOF
PY=$!
trap 'kill $PY 2>/dev/null' EXIT
for _ in $(seq 50); do [ -s $W/ports ] && break; sleep 0.1; done
read SLOW FAST BOTH ONE < $W/ports || { echo "FAIL  the test servers did not start"; exit 1; }
first() { awk '$1 == "leansol" && $2 == "snapshot" && $3 == "--url" {print $4; exit}' "$1"; }
ok() { echo "ok    $1"; pass=$((pass + 1)); }
no() { echo "FAIL  $1"; sed 's/^/      /' "$2"; fail=$((fail + 1)); }

# two sources, the slow one first in gossip
$B snapshot --find --private --nodes 127.0.0.1:$BOTH > $W/both.txt 2>&1
url=$(first $W/both.txt)
[ "$url" = "http://127.0.0.1:$FAST/$NAME" ] && ok "two sources: the fast one first" || no "two sources: the first is $url, not the fast one (127.0.0.1:$FAST)" $W/both.txt
grep -A2 -E "^    read from each that serves it for 3 s" $W/both.txt | tail -2 > $W/probes.txt
head -1 $W/probes.txt | grep -qE "^      127\.0\.0\.1:$FAST .* in [0-9.]+ s, .*/s$" && tail -1 $W/probes.txt | grep -qE "^      127\.0\.0\.1:$SLOW " &&
  ok "  what each sent is printed, fastest first" || no "  the probe lines" $W/both.txt
combined=$(awk '$1 == "leansol" && $2 == "snapshot" && $3 == "--url" {print $4, $5, $6; exit}' "$W/both.txt")
[ "$combined" = "http://127.0.0.1:$FAST/$NAME --url http://127.0.0.1:$SLOW/$NAME" ] &&
  grep -c "leansol snapshot --url" "$W/both.txt" | grep -qx 3 &&
  ok "  combined command in ranked order, followed by both individual sources" || no "  ranked source commands" "$W/both.txt"

# and it loads from there, verified as before
$B snapshot --url "$url" --accounts $W/store --workers 4 --replace --nodes 127.0.0.1:$BOTH > $W/load.txt 2>&1
grep -q "· from 127.0.0.1:$FAST$" $W/load.txt && grep -q "^result       verified" $W/load.txt &&
  ok "the load from the fast one verifies" || no "the load from the fast one" $W/load.txt

# one source: nothing read, the list as before
$B snapshot --find --private --nodes 127.0.0.1:$ONE > $W/one.txt 2>&1
[ "$(first $W/one.txt)" = "http://127.0.0.1:$SLOW/$NAME" ] && ! grep -q "read from each" $W/one.txt &&
  ok "one source: listed, nothing read" || no "one source" $W/one.txt

# --base: nothing read (a full snapshot may be downloading), the order gossip gives
$B snapshot --find --base 1200 --private --nodes 127.0.0.1:$BOTH > $W/base.txt 2>&1
[ "$(first $W/base.txt)" = "http://127.0.0.1:$SLOW/$NAME" ] && ! grep -q "read from each" $W/base.txt &&
  ok "--base: nothing read, gossip's order" || no "--base" $W/base.txt

# A mistyped base must stop discovery before it can suggest an unrelated snapshot.
$B snapshot --find --base 12OO --private --nodes 127.0.0.1:$ONE > $W/bad-base.txt 2>&1
rc=$?
if [ "$rc" = 1 ] && grep -Fq -- '--base needs a decimal slot' $W/bad-base.txt && [ -z "$(first $W/bad-base.txt)" ]; then
  ok "a mistyped base is rejected"
else
  no "a mistyped base was accepted or produced a snapshot suggestion" $W/bad-base.txt
fi

$B snapshot --find --base 0 --private --nodes 127.0.0.1:$ONE > "$W/zero-base.txt" 2>&1
rc=$?
if [ "$rc" = 1 ] && grep -Fq -- '--base needs a positive slot' "$W/zero-base.txt" && [ -z "$(first "$W/zero-base.txt")" ]; then
  ok "an explicit zero base is rejected"
else
  no "an explicit zero base is rejected (exit $rc)" "$W/zero-base.txt"
fi

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
