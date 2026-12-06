#!/bin/sh
set -eu
. "$(dirname "$0")/step2_fixture.sh"
mkdir -p "$DATA/state/live"
echo '{"slot": 478158801}' > "$DATA/state/state.json"
cat > "$DATA/step2/replay.log" <<'LOG'
state        saved at slot 478190000, bank hash 11111111111111111111111111111111
state        saved at slot 478206520, bank hash 11111111111111111111111111111112
slot 478206525: 20 blocks executed in 5 s
LOG
for cmd in 'copy-state pre' status; do
  "$step2" $cmd > "$tmp/out"
  grep -F 'saved at slot 478206520, bank hash 11111111111111111111111111111112' "$tmp/out" >/dev/null ||
    { echo "$cmd did not report the last executor save"; cat "$tmp/out"; exit 1; }
done
cmp "$DATA/state/state.json" "$DATA/state-pre/state.json"

# A periodic checkpoint logs the slot, but omits its hash. The checkpoint on
# disk contains both and must take precedence over a previous stop's log line.
echo 'state        saved at slot 478206900: 8 accounts were held, the log is 0 bytes' >> "$DATA/step2/replay.log"
python3 - "$DATA/state/live/bank.bin" <<'PY'
from pathlib import Path
import sys
bank = bytearray(2168)
bank[:8] = b'LSBANK02'
bank[8:16] = (478206900).to_bytes(8, 'little')
bank[55] = 2
Path(sys.argv[1]).write_bytes(bank)
PY
for cmd in 'copy-state post' status; do
  "$step2" $cmd > "$tmp/out"
  grep -F 'saved at slot 478206900, bank hash 11111111111111111111111111111113' "$tmp/out" >/dev/null
done
cmp "$DATA/state/live/bank.bin" "$DATA/state-post/live/bank.bin"
rm "$DATA/state/live/bank.bin" "$DATA/step2/replay.log"
"$step2" status > "$tmp/out"
grep -F 'no executor save recorded' "$tmp/out" >/dev/null
echo 'shell checks passed'
