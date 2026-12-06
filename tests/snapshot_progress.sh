#!/bin/sh
# The progress a load prints every two seconds says how fast the archive is read: the bytes read over the time
# gone by. The time was taken in whole seconds and one added, so that two seconds counted as three and the
# rate came out a third lower than it was. Here a server sends the archive at a steady pace, and the first
# line (printed just after two seconds) must give a rate that, with the bytes read, makes 2 to 2.9 seconds.
#
#   tests/snapshot_progress.sh      (needs build/leansol and python3)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/snapshot-progress
NAME=snapshot-1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs.tar.zst
mkdir -p $W
rm -f $W/port
pass=0
fail=0

# the archive, 4 KiB every 50 ms (about 80 KiB/s: about 5 s for the whole)
python3 - tests/snapshots/$NAME $W/port <<'EOF' &
import sys, time, http.server, socketserver
archive = open(sys.argv[1], 'rb').read()
name = sys.argv[1].rsplit('/', 1)[1]
class Server(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True
class H(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def do_GET(self):
        if self.path != '/' + name:
            self.send_response(404); self.send_header('Content-Length', '0'); self.end_headers(); return
        self.send_response(200); self.send_header('Content-Length', str(len(archive))); self.end_headers()
        try:
            for o in range(0, len(archive), 4096):
                self.wfile.write(archive[o:o + 4096]); self.wfile.flush(); time.sleep(0.05)
        except OSError:
            pass
s = Server(('127.0.0.1', 0), H)
open(sys.argv[2], 'w').write('%d\n' % s.server_address[1])
s.serve_forever()
EOF
PY=$!
trap 'kill $PY 2>/dev/null' EXIT
for _ in $(seq 50); do [ -s $W/port ] && break; sleep 0.1; done
read P < $W/port || { echo "FAIL  the test server did not start"; exit 1; }

# (in one process, so that each piece that arrives is read at once, and the line comes as two seconds pass)
$B snapshot --url http://127.0.0.1:$P/$NAME --one-process --accounts $W/store --workers 2 --replace --nodes 127.0.0.1:9 > $W/out.txt 2>&1
code=$?
grep -q "^result       verified" $W/out.txt && [ $code -eq 0 ] &&
  { echo "ok    the slow load verifies"; pass=$((pass + 1)); } || { echo "FAIL  the slow load (exit $code)"; tail -3 $W/out.txt; fail=$((fail + 1)); }
# "read 167,936 bytes of 386,729 bytes (43%) · 83,968 bytes/s · ...": the bytes read over the rate
line=$(grep -m1 "^read " $W/out.txt)
seconds=$(echo "$line" | tr -d , | awk '{for (i = 1; i < NF; i++) if ($(i + 1) == "bytes/s") r = $i; if (r > 0) printf "%.2f", $2 / r}')
if [ -n "$seconds" ] && awk -v s="$seconds" 'BEGIN { exit !(s >= 2.0 && s <= 2.9) }'; then
  echo "ok    the first line's rate is of the time gone by ($seconds s)"; pass=$((pass + 1))
else
  echo "FAIL  the first line's rate gives ${seconds:-no} seconds, not 2 to 2.9: $line"; fail=$((fail + 1))
fi

echo "snapshot_progress: $pass passed, $fail failed"
[ $fail -eq 0 ]
