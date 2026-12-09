#!/bin/sh
# `leansol snapshot --find --base SLOT`, asked while the full snapshot of SLOT loads: which incremental snapshots on
# it the validators serve. The load (deploy/ec2/step2-follow.sh snapshot) tries the --incremental-url lines in
# the order listed, and the copy it keeps meanwhile takes the first. They were listed in the order the sources
# were asked: one serving an older incremental, asked first, came first for as long as it served it. Now they are
# listed the newest first, each with every source that serves it.
#
# And a source is listed when its archive's URL has a query: the name was compared with the query on it
# (`snapshot-...tar.zst?download=1` is not the name announced), and a redirect to a query alone (`?download=1`)
# was taken relative to the directory, not the path asked for.
#
# Three validators announce the full snapshot of slot 520 (tests/snapshots/incremental), in this order:
#   old    serves it, and the incremental of slot 736 on it;
#   query  redirects to the archives with ?download=1 after their names; the incremental is that of slot 956;
#   hop    redirects to the archives' names, which redirect to ?download=1; the incremental of slot 956 too.
#
#   tests/snapshot_find_incremental.sh      (needs build/leansol and python3)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
A=tests/snapshots/incremental
FULL=snapshot-520-85ZeUv724kuiJ2fWVh3fJD7a6i9W558f31EMNLXsZTX4.tar.zst
I736=incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst
I956=incremental-snapshot-520-956-suncZf88F2irzKwHEfphuJELrre4xw6qHZbyDdsJbpe.tar.zst
W=build/tests/snapshot-find-incremental
rm -rf $W
mkdir -p $W
pass=0
fail=0

python3 - $A $FULL $I736 $I956 $W/ports <<'EOF' &
import sys, time, threading, http.server, socketserver
folder, full, i736, i956, out = sys.argv[1:6]
data = {n: open(folder + '/' + n, 'rb').read() for n in (full, i736, i956)}
class Server(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True
def rpc(kind):
    incr = i736 if kind == 'old' else i956
    q = '' if kind == 'old' else '?download=1'
    # what each path answers: (status, Location or archive)
    paths = {
        '/snapshot.tar.bz2': (303, '/' + full + (q if kind == 'query' else '')),
        '/incremental-snapshot.tar.bz2': (303, '/' + incr + (q if kind == 'query' else '')),
        '/' + full + q: (200, full),
        '/' + incr + q: (200, incr),
    }
    if kind == 'hop':
        paths['/' + full] = (302, '?download=1')
        paths['/' + incr] = (302, '?download=1')
    class H(http.server.BaseHTTPRequestHandler):
        def log_message(self, *a): pass
        def answer(self, body):
            status, what = paths.get(self.path, (404, ''))
            if status == 200:
                self.send_response(200); self.send_header('Content-Length', str(len(data[what]))); self.end_headers()
                if body:
                    try:
                        self.wfile.write(data[what])
                    except OSError:
                        pass
            elif status == 404:
                self.send_response(404); self.send_header('Content-Length', '0'); self.end_headers()
            else:
                self.send_response(status); self.send_header('Location', what); self.send_header('Content-Length', '0'); self.end_headers()
        def do_HEAD(self): self.answer(False)
        def do_GET(self): self.answer(True)
    return Server(('127.0.0.1', 0), H)
rpcs = [rpc('old'), rpc('query'), rpc('hop')]
def line(s, incr):
    return ('    {"identity": "x", "rpc": "127.0.0.1:%d", "fullSnapshot": "%s", "incrementalSnapshot": "%s", "snapshotSlot": null}'
            % (s.server_address[1], full[len('snapshot-'):-len('.tar.zst')], incr[len('incremental-snapshot-'):-len('.tar.zst')]))
body = ('{\n  "tipSlot": 1000,\n  "nodes": [\n' + ',\n'.join(line(s, i) for s, i in zip(rpcs, (i736, i956, i956))) + '\n  ]\n}\n').encode()
class N(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def do_GET(self):
        self.send_response(200); self.send_header('Content-Length', str(len(body))); self.end_headers(); self.wfile.write(body)
nodes = Server(('127.0.0.1', 0), N)
servers = rpcs + [nodes]
for s in servers:
    threading.Thread(target=s.serve_forever, daemon=True).start()
open(out, 'w').write(' '.join(str(s.server_address[1]) for s in servers) + '\n')
time.sleep(120)
EOF
PY=$!
trap 'kill $PY 2>/dev/null' EXIT
for _ in $(seq 50); do [ -s $W/ports ] && break; sleep 0.1; done
read OLD QUERY HOP NODES < $W/ports || { echo "FAIL  the test servers did not start"; exit 1; }
ok() { echo "ok    $1"; pass=$((pass + 1)); }
no() { echo "FAIL  $1"; sed 's/^/      /' "$2"; fail=$((fail + 1)); }
urls() { awk -v flag="$2" '$1 == "leansol" && $2 == "snapshot" && $3 == flag {print $4}' "$1"; }

$B snapshot --find --base 520 --private --nodes 127.0.0.1:$NODES > $W/find.txt 2>&1
# every source serves the full snapshot, at the URL that answers it (the query kept)
printf '%s\n' "http://127.0.0.1:$OLD/$FULL" "http://127.0.0.1:$QUERY/$FULL?download=1" "http://127.0.0.1:$HOP/$FULL?download=1" > $W/want-full.txt
urls $W/find.txt --url > $W/full.txt
cmp -s $W/want-full.txt $W/full.txt && ok "the three sources serve the full snapshot, two of them with a query" ||
  no "the full snapshot's sources" $W/find.txt
# the incrementals: 956 first, from both that serve it, then 736
printf '%s\n' "http://127.0.0.1:$QUERY/$I956?download=1" "http://127.0.0.1:$HOP/$I956?download=1" "http://127.0.0.1:$OLD/$I736" > $W/want-incr.txt
urls $W/find.txt --incremental-url > $W/incr.txt
cmp -s $W/want-incr.txt $W/incr.txt && ok "the incrementals: the newest first, each from every source of it" ||
  no "the incrementals' order" $W/find.txt
grep -E '^    slot [0-9]+ ' $W/find.txt | awk '{print $2}' | tr '\n' ' ' | grep -qx '956 736 ' &&
  ok "  each slot said once, before its sources" || no "the slots' lines" $W/find.txt
grep -q "^    127.0.0.1:$OLD serves it, .*" $W/find.txt && grep -q "^    and the incremental of slot 736 on it" $W/find.txt &&
  ok "  what each source serves is still said" || no "the sources' notes" $W/find.txt

# the first one listed applies, its URL as listed
$B snapshot --file $A/$FULL --accounts $W/store --workers 2 --nodes 127.0.0.1:9 > $W/load.txt 2>&1
first=$(head -1 $W/incr.txt)
$B snapshot --incremental-url "$first" --accounts $W/store --nodes 127.0.0.1:$NODES > $W/apply.txt 2>&1
grep -q "^snapshot     $I956 " $W/apply.txt && grep -q "^result       applied, verified" $W/apply.txt &&
  ok "the first listed applies" || no "the first listed ($first)" $W/apply.txt

echo "snapshot_find_incremental: $pass passed, $fail failed"
[ $fail -eq 0 ]
