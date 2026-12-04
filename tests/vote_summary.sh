#!/bin/sh
# The node's summary (what the dashboard reads) and `leansol vote`'s STATE/vote.json. The vote service
# rewrites that file every ten seconds while it runs; when it stops, the file stays. A summary that
# hands the file on must let a reader tell a record written days ago from a live one: it must leave
# the vote out, or say when the record was written (or how old it is, or that it is stale).
#
#   tests/vote_summary.sh      (needs build/leansol and python3; talks only to 127.0.0.1)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/votesummary.$$
mkdir -p $W
pass=0
fail=0
# a small store for the node to start from
if ! $B snapshot --file tests/snapshots/snapshot-444-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst \
    --accounts $W/state --workers 2 --nodes 127.0.0.1:9 > $W/snapshot.out 2>&1; then
  echo "FAIL  the store could not be made"; tail -3 $W/snapshot.out; exit 1
fi
# what `leansol vote` writes while sending, left behind by a run that ended days ago
printf '%s' '{"root": 455, "sending": true, "shadow": false, "peers": 1000, "connected": 900, "inward": 50, "cast": 10, "heard": 100, "agreed": 8, "other": 1, "skipped": 1, "forMs": 600000}' > $W/state/vote.json
touch -d '3 days ago' $W/state/vote.json
# an entrypoint on this machine that answers the IP echo request (our address, shred version 50093)
PORT=$((20000 + $$ % 20000))
python3 - $PORT > $W/echo.out 2>&1 <<'EOF' &
import socket, struct, sys
s = socket.socket(); s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
s.bind(("127.0.0.1", int(sys.argv[1]))); s.listen(4)
while True:
    c, _ = s.accept()
    try:
        c.recv(64)
        c.sendall(b"\0\0\0\0" + struct.pack("<I", 0) + bytes([127, 0, 0, 1]) + b"\x01" + struct.pack("<H", 50093))
    finally:
        c.close()
EOF
ECHO=$!
sleep 1
# summary FILE: the node's summary, after 3 seconds
summary() {
  $B --state $W/state --duration 3 --json --entrypoint 127.0.0.1:$PORT > $1 2> $W/node.err
  code=$?
  if [ $code -ne 0 ]; then
    kill $ECHO 2>/dev/null
    echo "FAIL  the node did not run (exit $code)"; tail -3 $W/node.err; exit 1
  fi
}
summary $W/summary.json
vote=$(grep '"vote":' $W/summary.json)
if [ -z "$vote" ] || echo "$vote" | grep -qE '"(at|atMs|writtenMs|timestampMs|heartbeatMs|ageMs|age|stale)"'; then
  pass=$((pass + 1))
else
  echo "FAIL  a vote record three days old is in the summary with nothing to say how old it is:"
  echo "      $vote"
  fail=$((fail + 1))
fi
# and one the service has just written (with the wall-clock time, in milliseconds) is passed on
printf '%s' '{"root": 455, "sending": true, "shadow": false, "peers": 1000, "connected": 900, "inward": 50, "cast": 10, "heard": 100, "agreed": 8, "other": 1, "skipped": 1, "forMs": 600000, "at": '"$(date +%s%3N)"'}' > $W/state/vote.json
summary $W/summary-fresh.json
kill $ECHO 2>/dev/null
if grep -q '"vote": {"root": 455, "sending": true' $W/summary-fresh.json; then
  pass=$((pass + 1))
else
  echo "FAIL  a vote record written just now is not in the summary"
  fail=$((fail + 1))
fi

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
