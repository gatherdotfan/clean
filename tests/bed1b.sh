#!/bin/sh
# deploy/ec2/bed1b.py against a stub leansol: the chain of blocks up to a hole, the passes of every kind (primed,
# interleaved rounds, once, restart with SIGTERM and --live, long), the files a priming pass leaves, a restart's
# stops and starts, and a mismatch that stops its cell and no other. No AWS, no Solana node.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/state/live" "$tmp/blocks" "$tmp/bin"
echo '{"slot": 90}' > "$tmp/state/state.json"
python3 - "$tmp" <<'PY'
import struct, sys
tmp = sys.argv[1]
open(f"{tmp}/state/live/bank.bin", "wb").write(b"bank0001" + struct.pack("<Q", 100) + bytes(40))
def block(slot, parent):
    shred = bytearray(1228)
    struct.pack_into("<Q", shred, 65, slot)
    struct.pack_into("<H", shred, 83, slot - parent)
    open(f"{tmp}/blocks/{slot}.block", "wb").write(b"LSBLOCK1" + bytes(96) + shred)
prev = 100
for slot in [*range(101, 131), *range(132, 141)]:  # 131 skipped
    block(slot, prev)
    prev = slot
block(131, 129)  # a fork's block, passed over
block(142, 141)  # a hole: 141 executed, not kept
block(143, 142)
PY
cat > "$tmp/bin/leansol" <<'PY'
#!/usr/bin/env python3
import os, re, signal, socket, struct, sys, time
from pathlib import Path
assert [n for _, n in socket.if_nameindex()] == ["lo"]
here = Path(__file__).parent
args = sys.argv[1:]
if args == ["replay", "--help"]:
    for f in ["--state DIR", "--blocks DIR", "--count N", "--live", "--resume", "--fetchers N", "--node A:P",
              "--workers N", "--worker-spin-us N", "--blake3 native", "--store-hints", "--timing", "--critical-path",
              "--main-program-stubs", "--verified-record", "--shared-code", "--warm-programs", "--warm-programs-fork", "--warm-code",
              "--dispatch N", "--save-every N", "--give-back MB", "--stakes-cache", "--token-native MODE", "--conflicts"]:
        print(f"  {f}   text")
    sys.exit(0)
with (here / "runs").open("a") as f:
    print(" ".join(args), file=f)
state, blocks = Path(args[args.index("--state") + 1]), Path(args[args.index("--blocks") + 1])
live = "--live" in args
start = struct.unpack_from("<Q", (state / "live/bank.bin").read_bytes(), 8)[0] if (live or "--resume" in args) else 90
files = sorted(int(m[1]) for p in blocks.iterdir() if (m := re.fullmatch(r"(\d+)\.block", p.name)) and int(m[1]) > start)
slots, tip = [], start
for s in files:
    if s - struct.unpack_from("<H", (blocks / f"{s}.block").read_bytes(), 104 + 83)[0] == tip:
        slots.append(s)
        tip = s
assert live or not (state / "touched").exists(), "a state copy used twice (a restart's segments share one)"
(state / "touched").touch()
replay = state / "replay"
replay.mkdir(exist_ok=True)
if "--warm-programs" in args and (replay / "warm-programs.bin").exists():
    print("programs     warmed 3 programs of 3 (1 MB of code) on 6 workers in 5 ms")
if "--warm-code" in args and (state / ("live" if live else "replay") / "warm-code.bin").exists():
    print("programs     code to translate ahead for 3 programs of 3: 40 runs, shared out to 8 workers, which check them and translate them as they start and between their work; read in 1 ms")
print(f"state        slot {start}, bank hash h{start}", flush=True)
done = []
stop = []
signal.signal(signal.SIGTERM, lambda *_: stop.append(1))
def save():
    final = done[-2] if len(done) > 1 else start
    (state / "live/bank.bin").write_bytes(b"bank0001" + struct.pack("<Q", final) + bytes(40))
    if "--warm-programs" in args:
        (state / "live/warm-programs.bin").write_bytes(b"warm")
    if "--warm-code" in args:
        (state / "live/warm-code.bin").write_bytes(b"code")
    print(f"state        saved at slot {final}, bank hash h{final}", flush=True)
    sys.exit(0)
count = int(args[args.index("--count") + 1]) if "--count" in args else 10**9
for slot in slots[:count]:
    if stop:
        save()
    differs = (here / "mismatch").read_text().strip() in args and len(done) == 2
    if live:
        print(f"timing: slot {slot}: 5 transactions (0 failed), 6 signatures, 1 compute units, 2 accounts changed (0 vote accounts by the footer), fees 0 · {slot % 7 + 1} ms", flush=True)
    else:
        print(f"timing: slot {slot}: critical path: 100 us over 3 transactions (1 via main, 0 sent ahead, 2 on worker, of them 1 it did not wait for, 20 us): worker 1")
        if "--conflicts" in args:
            print(f"conflicts: slot {slot} after {slot - 1}: 10 transactions; 6 use what it changed (1 a vote account, 2 another account, 3 only their fee payer, 0 only sysvars; 0 only reading it), 2 more wait on those in the block; 2 free")
        print(f"slot {slot}: 5 transactions (0 failed), 6 signatures, 1 compute units, 2 accounts changed (0 vote accounts by the footer), fees 0 · {slot % 7 + 1} ms")
        print(f"  bank hash  {'x' if differs else 'h'}{slot}")
        print(f"  the block's h{slot}  {'(differs)' if differs else 'MATCH'}", flush=True)
    done.append(slot)
    time.sleep(0.02)
if "--shared-code" in args:
    print("mem          shared machine code: 7 MB in its memory file, 5 MB of runs made of 4096 MB new programs may bring; 3 programs' code shared")
if live:
    while not stop:
        time.sleep(0.05)
    save()
if "--verified-record" in args:
    (replay / "verified.bin").write_bytes(b"record")
if "--warm-programs" in args:
    (replay / "warm-programs.bin").write_bytes(b"warm")
if "--warm-code" in args:
    (replay / "warm-code.bin").write_bytes(b"code")
PY
chmod +x "$tmp/bin/leansol"
echo "nothing" > "$tmp/bin/mismatch"
fail=0
check() { if eval "$2"; then echo "ok    $1"; else echo "FAIL  $1"; fail=1; fi; }
B="$tmp/bin/leansol"
python3 deploy/ec2/bed1b.py --state "$tmp/state" --blocks "$tmp/blocks" --binary-a "$B" --binary-b "$B" \
  --out "$tmp/out" --count 10 --rounds 2 --restart-count 20 --kills 5,10,15 --sample-every 0.1 \
  --allow-slow-copy > "$tmp/run.log" 2>&1 && code=0 || code=$?
R="$tmp/out/results.tsv"
check "every cell passes (exit $code)" '[ $code = 0 ] && grep -q "every pass MATCH" "$tmp/run.log"'
check "the chain: 39 blocks to the hole at 142" 'grep -q "39 blocks on its chain without a hole (1 fork files passed over; hole at slot 142, built on 141)" "$tmp/run.log"'
check "11 compare cells x 2 rounds, 7 primes, 2 once, 16 segments, 2 long: 49 rows" '[ $(($(wc -l < "$R") - 1)) = 49 ]'
check "every row ok" '[ "$(cut -f6 "$R" | sort -u | tr "\n" " ")" = "ok status " ]'
check "a measured pass is 10 blocks, all MATCH" '[ "$(awk -F"\t" "\$4==\"measured\" {print \$7 \$8}" "$R" | sort -u)" = "1010" ]'
check "the long passes are the whole chain" '[ "$(awk -F"\t" "\$4==\"long\" {print \$7, \$10}" "$R" | sort -u)" = "39 140" ]'
check "a primed pass starts with the warm programs its prime wrote" 'grep -q "programs     warmed" "$tmp/out/5/round-1/replay.log" && ! grep -q "programs     warmed" "$tmp/out/1/round-1/replay.log"'
check "the restart cells: 4 segments each, each started from the last saved" '[ $(grep -c "segment-" "$R") = 16 ] && grep -q "8A: every block of 20 executed across 4 segments" "$tmp/run.log"'
check "segment 2 started where segment 1 saved" 'grep -q "state        slot $(awk -F"\t" "\$1==\"8A\" && \$4==\"segment-1\" {split(\$33,a,\" \"); print a[1]}" "$R")," "$tmp/out/8A/segment-2/replay.log"'
check "every pass under timeout, with replay-cpu" 'grep -c "" "$tmp/out/1/round-1/cpu.tsv" > /dev/null && [ -s "$tmp/out/9-6/long/mem.tsv" ]'
check "critical path, conflicts and shared code columns" '[ "$(awk -F"\t" "\$1==\"14\" {print \$31, \$32}" "$R")" = "20.0 20.0" ] && [ "$(awk -F"\t" "\$1==\"4\" && \$3==1 {print \$29}" "$R")" = 7 ]'
check "summary: one row per cell" '[ $(($(wc -l < "$tmp/out/summary.tsv") - 1)) = 19 ]'
check "cell 7 is primed with a warm-code record and starts with it; cell 6 has none" '[ -s "$tmp/out/7/prime/files/warm-code.bin" ] && grep -q "code to translate ahead" "$tmp/out/7/round-1/replay.log" && ! grep -q "code to translate ahead" "$tmp/out/6/round-1/replay.log" && [ ! -e "$tmp/out/6/prime/files/warm-code.bin" ]'
check "8AW and 8BW: segment 1 starts with no warm-code record, segments 2-4 with the one the segment before wrote" '(for c in 8AW 8BW; do ! grep -q "code to translate ahead" "$tmp/out/$c/segment-1/replay.log" || exit 1; for k in 2 3 4; do grep -q "code to translate ahead" "$tmp/out/$c/segment-$k/replay.log" || exit 1; done; done) && grep -q "8BW: every block of 20 executed across 4 segments" "$tmp/run.log"'
check "the state and blocks given are untouched" '[ ! -e "$tmp/state/touched" ] && [ ! -e "$tmp/state/replay" ] && [ $(ls "$tmp/blocks" | wc -l) = 42 ]'

echo "--dispatch" > "$tmp/bin/mismatch"
python3 deploy/ec2/bed1b.py --state "$tmp/state" --blocks "$tmp/blocks" --binary-a "$B" --binary-b "$B" \
  --out "$tmp/out2" --cells 1,10,12 --count 10 --rounds 2 --allow-slow-copy > "$tmp/run2.log" 2>&1 && code=0 || code=$?
check "a mismatch stops its cell (exit $code)" '[ $code = 1 ] && grep -q "10 measured round 1: MISMATCH" "$tmp/run2.log"'
check "and no other: cells 1 and 12 run both rounds, cell 10 not again" '[ $(grep -c "^1	" "$tmp/out2/results.tsv") = 2 ] && [ $(grep -c "^12	" "$tmp/out2/results.tsv") = 2 ] && [ $(grep -c "^10	" "$tmp/out2/results.tsv") = 1 ]'
[ $fail = 0 ] || { cat "$tmp/run.log" "$tmp/run2.log"; exit 1; }
