#!/bin/sh
# `leansol snapshot --url URL` and `--incremental-url URL`: the archive's name is the last component of the URL's
# path, not of what follows it. A query with a slash in it (?source=/beta) made the name of an incremental
# snapshot "beta", which is not named as one is, and the archive was refused. A fragment (#book) is not sent to
# the server at all: it was sent as part of the archive's path, which the server does not serve.
#
#   tests/snapshot_url.sh      (needs build/leansol and python3)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/snapshot-url
FULL=snapshot-1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs.tar.zst
INCR=incremental-snapshot-520-736-CbgZFJQGyeq8FpEcARXCN6Fh4aRi7s57jKdobkUUZt3B.tar.zst
mkdir -p $W
rm -f $W/port
pass=0
fail=0

# A server that serves each archive at the paths it is listed under here, exactly as asked for, and answers 404
# to anything else.
python3 - tests/snapshots/$FULL tests/snapshots/incremental/$INCR $W/port <<'EOF' &
import sys, time, http.server, socketserver
full, incr = open(sys.argv[1], 'rb').read(), open(sys.argv[2], 'rb').read()
fname, iname = sys.argv[1].rsplit('/', 1)[1], sys.argv[2].rsplit('/', 1)[1]
paths = {'/' + fname: full, '/' + iname + '?source=/beta': incr, '/' + fname + '?source=/beta': full}
class Server(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True
class H(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def do_GET(self):
        body = paths.get(self.path)
        if body is None:
            self.send_response(404); self.send_header('Content-Length', '0'); self.end_headers(); return
        self.send_response(200); self.send_header('Content-Length', str(len(body))); self.end_headers()
        try:
            self.wfile.write(body)
        except OSError:
            pass
s = Server(('127.0.0.1', 0), H)
open(sys.argv[3], 'w').write('%d\n' % s.server_address[1])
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

check "an incremental with a query that holds a slash" 0 "^result       manifest read" \
  --incremental-url "http://127.0.0.1:$P/$INCR?source=/beta" --peek
check "  named as its path names it" 0 "^snapshot     $INCR · " \
  --incremental-url "http://127.0.0.1:$P/$INCR?source=/beta" --peek
check "a full snapshot with one: named as its path names it" 0 "^snapshot     $FULL · " \
  --url "http://127.0.0.1:$P/$FULL?source=/beta" --peek
check "a fragment: not asked for" 0 "^result       manifest read" --url "http://127.0.0.1:$P/$FULL#book" --peek
check "  and not in the name" 0 "^snapshot     $FULL · " --url "http://127.0.0.1:$P/$FULL#book" --peek
check "a query and a fragment" 0 "^result       manifest read" \
  --incremental-url "http://127.0.0.1:$P/$INCR?source=/beta#book" --peek
check "  loaded, and held to the hash in that name" 0 "^             = the hash the snapshot is named after" \
  --url "http://127.0.0.1:$P/$FULL?source=/beta" --accounts $W/store --workers 2 --replace

echo "snapshot_url: $pass passed, $fail failed"
[ $fail -eq 0 ]
