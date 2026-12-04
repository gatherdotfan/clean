#!/bin/sh
# A node that receives blocks (--tvu-port) must have processes to assemble them (--follow-tiles): with none,
# valid shreds have nowhere to go. It must either refuse to start, or take valid shreds as valid: never count
# them as bad (badshreds), which makes a setting look like a network fault.
#
# Sends the 32 data shreds of tests/blocks/mainnet-set-474338900-416.shreds (all valid) to the node's shred port
# on 127.0.0.1, with --follow-tiles 6 (the default) and with --follow-tiles 0, and reads its status lines.
#
#   tests/follow_tiles.sh        after make
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build
W=$(mktemp -d build/follow-tiles.XXXXXX)
pass=0
fail=0
# an entrypoint's IP echo service on 127.0.0.1:18099 (TCP), as the node asks at start: it answers 127.0.0.1 and
# mainnet's shred version (the node needs no more of the cluster for this)
python3 - <<'EOF' &
import socket, struct
s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
s.bind(('127.0.0.1', 18099))
s.listen(4)
s.settimeout(30)
for _ in range(2):
    c, _ = s.accept()
    c.recv(64)
    c.sendall(bytes(4) + struct.pack('<I', 0) + bytes([127, 0, 0, 1]) + b'\x01' + struct.pack('<H', 50093))
    c.close()
EOF
echo_pid=$!
sleep 1

for tiles in 6 0; do
  port=$((18100 + tiles * 2))
  tvu=$((port + 1))
  $B --plain --net socket --entrypoint 127.0.0.1:18099 --port $port --tvu-port $tvu --follow-tiles $tiles \
    --block-interval 0 --duration 6 > $W/$tiles.out 2> $W/$tiles.err &
  pid=$!
  sleep 2
  if ! kill -0 $pid 2>/dev/null; then
    wait $pid
    code=$?
    if [ $tiles -eq 0 ] && [ $code -ne 0 ]; then
      echo "ok    --follow-tiles $tiles (refuses to start: $(tail -1 $W/$tiles.err))"; pass=$((pass + 1))
    else
      echo "FAIL  --follow-tiles $tiles (stopped at once, exit $code)"; tail -3 $W/$tiles.err; fail=$((fail + 1))
    fi
    continue
  fi
  python3 - $tvu <<'EOF'
import socket, sys
f = open('tests/blocks/mainnet-set-474338900-416.shreds', 'rb').read()
s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
for i in range(32):
    s.sendto(f[1203 * i:1203 * i + 1203], ('127.0.0.1', int(sys.argv[1])))
EOF
  wait $pid
  line=$(grep ' badshreds=' $W/$tiles.out | tail -1)
  shreds=$(echo "$line" | sed -n 's/.* shreds=\([0-9]*\) .*/\1/p')
  data=$(echo "$line" | sed -n 's/.* data=\([0-9]*\) .*/\1/p')
  bad=$(echo "$line" | sed -n 's/.* badshreds=\([0-9]*\) .*/\1/p')
  if [ "$shreds" = 32 ] && [ "$bad" = 0 ]; then
    echo "ok    --follow-tiles $tiles (32 shreds taken, $data data, 0 bad)"; pass=$((pass + 1))
  else
    echo "FAIL  --follow-tiles $tiles (of 32 valid shreds sent: shreds=$shreds data=$data badshreds=$bad)"; fail=$((fail + 1))
  fi
done
kill $echo_pid 2>/dev/null

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
