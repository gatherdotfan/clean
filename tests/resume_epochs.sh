#!/bin/sh
# A run of `leansol replay --live` that goes on from a saved state must have the stakes of the epoch it is in
# and of the one after: each epoch's turn writes the next one's to STATE/live/stakes-EPOCH.bin, and the snapshot's
# manifest only knows those of the epochs around its own slot. However many epochs have turned since the
# snapshot (8, 9, 10 here), and whether or not an earlier, no longer needed file is missing, a restart must either
# have the validators of the epoch it resumes in, and of the next, or refuse to start (as it must when the next
# epoch's file is the one missing).
#
# The stakes of the epoch the run is in, and those after it, are what replay tells the vote service
# (STATE/replay/signers-EPOCH.bin), so each case looks for those files.
#
# The state is made from tests/snapshots/snapshot-444 (epoch 3, stakes of epochs 3 and 4): saved once at its
# slot, then its bank.bin is moved to a slot of a later epoch, as if the epochs between had turned, and the
# stakes files those turns write are put beside it (the validators of epoch 4, again in each epoch).
#
#   tests/resume_epochs.sh        after make
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build
pass=0
fail=0

# case NAME TURNS MISSING: the state of a run TURNS epochs past the snapshot's (in epoch 3 + TURNS), whose
# turns wrote stakes-5.bin .. stakes-(4 + TURNS).bin, without stakes-MISSING.bin (0 for none)
case_() {
  name=$1 turns=$2 missing=$3
  W=$(mktemp -d build/resume-epochs.XXXXXX)
  mkdir $W/blocks
  $B snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts $W/store --one-process --workers 1 \
    --nodes 127.0.0.1:9 > $W/load.out 2>&1 || { echo "FAIL  $name (the snapshot does not load)"; fail=$((fail + 1)); return; }
  $B replay --state $W/store --blocks $W/blocks --live --fetchers 0 --until 1 --node 127.0.0.1:9 --votes 9 \
    > $W/first.out 2>&1 || { echo "FAIL  $name (the first run does not save)"; fail=$((fail + 1)); return; }
  epoch=$((3 + turns))
  slot=$(python3 - "$W/store" "$epoch" "$turns" "$missing" <<'EOF'
import struct, sys, shutil
store, epoch, turns, missing = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
per, first_normal_epoch, first_normal_slot = struct.unpack('<QQQ', open(f'{store}/replay/epochs.bin', 'rb').read())
def first(e):
    if e <= first_normal_epoch:
        return (2 ** e - 1) * 32
    return first_normal_slot + (e - first_normal_epoch) * per
signers = open(f'{store}/replay/signers-4.bin', 'rb').read()
voters = [signers[k:k + 120] for k in range(0, len(signers), 120)]
for e in range(5, 5 + turns):
    if e == missing:
        continue
    b = struct.pack('<QQ', e, sum(struct.unpack('<Q', v[112:120])[0] for v in voters))
    for v in voters:
        b += v[0:32] + v[32:64] + v[112:120] + struct.pack('<Q', 0) + v[64:112] + v[32:64]
    open(f'{store}/live/stakes-{e}.bin', 'wb').write(b)
slot = first(epoch) + 10
bank = bytearray(open(f'{store}/live/bank.bin', 'rb').read())
old = struct.unpack('<Q', bank[8:16])[0]
bank[8:16] = struct.pack('<Q', slot)
open(f'{store}/live/bank.bin', 'wb').write(bank)
shutil.copy(f'{store}/live/processed-{old}.bin', f'{store}/live/processed-{slot}.bin')
print(slot)
EOF
)
  $B replay --state $W/store --blocks $W/blocks --live --fetchers 0 --until 1 --node 127.0.0.1:9 --votes 9 \
    > $W/again.out 2>&1
  code=$?
  have=""
  for e in $epoch $((epoch + 1)); do
    [ -s $W/store/replay/signers-$e.bin ] && have="$have $e"
  done
  if [ $code -ne 0 ]; then
    if [ $missing -ne 0 ]; then
      echo "ok    $name (refuses to start: $(tail -1 $W/again.out))"; pass=$((pass + 1))
    else
      echo "FAIL  $name (exit $code with every file there)"; tail -3 $W/again.out; fail=$((fail + 1))
    fi
  elif [ "$have" = " $epoch $((epoch + 1))" ]; then
    echo "ok    $name (slot $slot, epoch $epoch: the validators of epochs$have)"; pass=$((pass + 1))
  else
    echo "FAIL  $name (slot $slot, epoch $epoch: started with the validators of epochs${have:- none} of $epoch and $((epoch + 1)); signers files: $(cd $W/store/replay && ls signers-* | tr '\n' ' '))"
    fail=$((fail + 1))
  fi
}

case_ "8 turns" 8 0
case_ "9 turns" 9 0
case_ "10 turns" 10 0
case_ "8 turns, stakes-6.bin gone" 8 6
case_ "8 turns, stakes-12.bin gone" 8 12

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
