#!/bin/sh
# deploy/ec2/h2h.py against stub leansols, one as upstream (reads only an LSBANK01 bank.bin, knows only its own
# flags) and two as ours (LSBANK02): each pass's state copy in the bank format of its build and the original left
# as it was, the note on the conversion, every cell and round with the order rotated, the priming pass and its three
# records, startup, a worked bank hash that differs between builds stopping that build's cells and no other, and a
# flag a build does not have stopping the run before it starts. No AWS, no Solana node.
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/state/live" "$tmp/blocks" "$tmp/bin/up" "$tmp/bin/a" "$tmp/bin/b"
echo '{"slot": 90}' > "$tmp/state/state.json"
python3 - "$tmp" <<'PY'
import struct, sys
tmp = sys.argv[1]
# (ours: LSBANK02, slot 100, a 2168-byte head with its two counters at 2152, and two recent blockhashes)
head = bytearray(2168)
head[0:8] = b"LSBANK02"
struct.pack_into("<Q", head, 8, 100)
struct.pack_into("<QQ", head, 2152, 5000, 77)
open(f"{tmp}/state/live/bank.bin", "wb").write(bytes(head) + b"\x11" * 32 + b"\x22" * 32)
def block(slot, parent):
    shred = bytearray(1228)
    struct.pack_into("<Q", shred, 65, slot)
    struct.pack_into("<H", shred, 83, slot - parent)
    open(f"{tmp}/blocks/{slot}.block", "wb").write(b"LSBLOCK1" + bytes(96) + shred)
prev = 100
for slot in range(101, 121):
    block(slot, prev)
    prev = slot
PY
cat > "$tmp/bin/up/leansol" <<'PY'
#!/usr/bin/env python3
import re, socket, struct, sys, time
from pathlib import Path
assert [n for _, n in socket.if_nameindex()] == ["lo"]
here = Path(__file__).parent
kind = here.name  # up, a or b
args = sys.argv[1:]
if args == ["replay", "--help"]:
    flags = ["--state DIR", "--blocks DIR", "--count N", "--resume", "--workers N", "--timing", "--signatures N"]
    if kind != "up":
        flags += ["--worker-spin-us N", "--blake3 native", "--store-hints", "--main-program-stubs", "--verified-record",
                  "--shared-code", "--warm-programs", "--warm-programs-fork"]
        if not (here.parent / "no-warm-code").exists():
            flags.append("--warm-code")
    for f in flags:
        print(f"  {f}   text")
    sys.exit(0)
state, blocks = Path(args[args.index("--state") + 1]), Path(args[args.index("--blocks") + 1])
bank = (state / "live/bank.bin").read_bytes()
want, head = (b"LSBANK01", 2152) if kind == "up" else (b"LSBANK02", 2168)
if bank[:8] != want or len(bank) < head or (len(bank) - head) % 32:
    print(f"leansol replay: bank.bin is not {want.decode()}")
    sys.exit(3)
if kind == "up":
    # (what the conversion must keep: everything but ours' two counters)
    assert bank[2152:] == b"\x11" * 32 + b"\x22" * 32, "the recent blockhashes moved"
replay = state / "replay"
records = sorted(p.name for p in replay.iterdir()) if replay.exists() else []
with (here.parent / "runs").open("a") as f:
    print(kind, " ".join(a for a in args if a.startswith("--") and a not in ("--state", "--blocks", "--count")),
          "records:" + ",".join(records), file=f)
start = struct.unpack_from("<Q", bank, 8)[0]
time.sleep(0.3)
print(f"state        slot {start}, bank hash h{start}", flush=True)
files = sorted(int(m[1]) for p in blocks.iterdir() if (m := re.fullmatch(r"(\d+)\.block", p.name)) and int(m[1]) > start)
other = (here.parent / "differs").read_text().strip() == kind
count = int(args[args.index("--count") + 1])
for k, slot in enumerate(files[:count]):
    print(f"slot {slot}: 5 transactions (0 failed), 6 signatures, 1 compute units, 2 accounts changed (0 vote accounts by the footer), fees 0 · {slot % 7 + 1} ms")
    print(f"  bank hash  {'x' if other and k == 2 else 'h'}{slot}")
    print(f"  the block's h{slot}  MATCH", flush=True)
    time.sleep(0.01)
if "--warm-code" in args:
    replay.mkdir(exist_ok=True)
    for name in ("verified.bin", "warm-programs.bin", "warm-code.bin"):
        (replay / name).write_bytes(b"record")
PY
chmod +x "$tmp/bin/up/leansol"
cp "$tmp/bin/up/leansol" "$tmp/bin/a/leansol"
cp "$tmp/bin/up/leansol" "$tmp/bin/b/leansol"
echo nobody > "$tmp/bin/differs"
fail=0
check() { if eval "$2"; then echo "ok    $1"; else echo "FAIL  $1"; fail=1; fi; }
run() {
  python3 deploy/ec2/h2h.py --state "$tmp/state" --blocks "$tmp/blocks" --binary-u "$tmp/bin/up/leansol" \
    --binary-a "$tmp/bin/a/leansol" --binary-b "$tmp/bin/b/leansol" --count 6 --rounds 2 --sample-every 0.1 \
    --allow-slow-copy "$@"
}
run --out "$tmp/out" > "$tmp/run.log" 2>&1 && code=0 || code=$?
R="$tmp/out/results.tsv"
check "every cell passes (exit $code)" '[ $code = 0 ] && grep -q "every pass MATCH" "$tmp/run.log"'
check "1 prime and 7 cells x 2 rounds: 15 rows, every one ok, 6 blocks all MATCH" '[ $(($(wc -l < "$R") - 1)) = 15 ] && [ "$(cut -f6,7,8 "$R" | sed 1d | sort -u)" = "ok	6	6" ]'
check "upstream read LSBANK01 copies, ours LSBANK02 (each would have stopped otherwise)" '[ $(grep -c "^up " "$tmp/bin/runs") = 4 ] && [ $(grep -c "^[ab] " "$tmp/bin/runs") = 11 ]'
check "the state given is untouched: still LSBANK02, 2232 bytes, no replay/" '[ "$(head -c 8 "$tmp/state/live/bank.bin")" = LSBANK02 ] && [ $(wc -c < "$tmp/state/live/bank.bin") = 2232 ] && [ ! -e "$tmp/state/replay" ]'
check "the conversion and its two effects are said at the start and the end, and kept" '[ $(grep -c "^bank.bin: .*5000 lamports a signature.*empty status cache" "$tmp/run.log") = 2 ] && grep -q "empty status cache" "$tmp/out/bank-note.txt"'
check "the order is rotated: round 1 starts with U0, round 2 with U7" '[ "$(awk -F"\t" "\$4==\"measured\" && !s[\$3]++ {print \$1}" "$R" | tr "\n" " ")" = "U0 U7 " ]'
check "BP starts with the three records its prime wrote, BC with none" '[ $(grep -c "warm-code records:verified.bin,warm-code.bin,warm-programs.bin$" "$tmp/bin/runs") = 2 ] && [ $(grep -c "warm-code records:$" "$tmp/bin/runs") = 3 ]'
check "upstream gets only its own flags" '! grep "^up " "$tmp/bin/runs" | grep -q -- "--worker-spin-us\|--store-hints"'
check "startup: at least the stub'\''s 0.3 s before block 1, in every row" '[ "$(awk -F"\t" "NR>1 && \$36 < 0.3" "$R" | wc -l)" = 0 ] && [ "$(awk -F"\t" "NR>1 && \$36 == \"\"" "$R" | wc -l)" = 0 ]'
check "rest: blocks 7- empty with 6 blocks, sum of block times kept" '[ "$(awk -F"\t" "NR>1 {print (\$37 == \"\" && \$40 > 0)}" "$R" | sort -u)" = 1 ]'
check "summary: one row per cell, 2 passes each" '[ $(($(wc -l < "$tmp/out/summary.tsv") - 1)) = 7 ] && [ "$(cut -f4 "$tmp/out/summary.tsv" | sed 1d | sort -u)" = 2 ]'

echo a > "$tmp/bin/differs"; : > "$tmp/bin/runs"
run --out "$tmp/out2" --cells U0,A0,A7,BC > "$tmp/run2.log" 2>&1 && code=0 || code=$?
check "a worked bank hash differing from upstream's stops build A's cells (exit $code)" '[ $code = 1 ] && grep -q "A0 measured round 1: MISMATCH with the reference at slot 103" "$tmp/run2.log" && grep -q "A7 measured round 1: MISMATCH with the reference" "$tmp/run2.log"'
check "and no other: U0 and BC run both rounds, A0 and A7 not again" '[ $(grep -c "^U0	" "$tmp/out2/results.tsv") = 2 ] && [ $(grep -c "^BC	" "$tmp/out2/results.tsv") = 2 ] && [ $(grep -c "^A0	" "$tmp/out2/results.tsv") = 1 ] && [ $(grep -c "^A7	" "$tmp/out2/results.tsv") = 1 ]'

echo nobody > "$tmp/bin/differs"; touch "$tmp/bin/no-warm-code"
run --out "$tmp/out3" > "$tmp/run3.log" 2>&1 && code=0 || code=$?
check "a build without --warm-code stops the run before any pass (exit $code)" '[ $code != 0 ] && grep -q "does not advertise --warm-code" "$tmp/run3.log" && [ ! -e "$tmp/out3/results.tsv" ]'
[ $fail = 0 ] || { cat "$tmp/run.log" "$tmp/run2.log" "$tmp/run3.log"; exit 1; }
