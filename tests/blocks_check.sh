#!/bin/sh
# deploy/ec2/blocks-check.py: whether a live run kept every block it executed. A replay.log made here, as
# `replay --live` writes it (a start, `blocks executed` lines counted from it, saves, a restart), and the block
# files kept:
#
#   1. every block executed kept (slots without a block between them, as leaders skip): passes;
#   2. the blocks of a run of slots ending at a save gone (as run 4 lost 9,786 slots, before --keep-blocks):
#      fails, and says the hole;
#   3. only the saved state's block gone, after the last `blocks executed` line before a restart: fails;
#   4. the same check from a listing of keys (as S3 gives them), not a directory: passes, then fails;
#   5. a log with nothing executed: exit 2;
#   6. a window's last block (the one the line names) gone, the count made up by another file: fails;
#   7. with --timing's lines (each block's slot), a block made final gone while a fork's block that lost is kept
#      for another slot of the window: fails, naming it; without them it passes, saying it went by count only;
#   8. with --timing's lines, a block after the last count and before the state saved gone: fails;
#   9. with --timing's lines, all kept: passes, by slot;
#  10. a run that stopped before its first count, its saved state's block gone: fails; kept: passes;
#  11. two starts from the snapshot's slot and nothing executed: exit 2 (the snapshot's slot is no block).
#
#   tests/blocks_check.sh      (needs python3)
set -u
cd "$(dirname "$0")/.."
mkdir -p build
W=$(mktemp -d build/blocks-check.XXXXXX)
trap 'rm -rf "$W"' EXIT
pass=0
fail=0
ok() { echo "ok    $1"; pass=$((pass + 1)); }
bad() { echo "FAIL  $1"; fail=$((fail + 1)); }
C="python3 -I deploy/ec2/blocks-check.py"

# slots 101..160 have blocks but 113, 114 and 150 (skipped); the run starts at 100, saves at 130, stops at 140
# (its last line at 138), and goes on from 140 to 160
cat > $W/replay.log <<'EOF'
state        slot 100, bank hash 11111111111111111111111111111111
slot 100: 0 blocks made final in the last 6 s, none now · 30 slots behind
slot 112: 12 blocks executed, every bank hash matching · 30 ms a block · 20 slots behind
slot 125: 23 blocks executed, every bank hash matching · 30 ms a block · 10 slots behind
state        saved at slot 130: 1000 accounts were held, the log is 1,000 bytes · 5 ms
slot 138: 36 blocks executed, every bank hash matching · 30 ms a block · 2 slots behind
state        saved at slot 140, bank hash 22222222222222222222222222222222
state        slot 140, bank hash 22222222222222222222222222222222
slot 152: 11 blocks executed, every bank hash matching · 30 ms a block · 2 slots behind
slot 160: 19 blocks executed, every bank hash matching · 30 ms a block · 0 slots behind
EOF
fill() {  # fill DIR: a file for every slot with a block
  mkdir -p $1
  for s in $(seq 101 160); do
    case $s in 113|114|150) ;; *) : > $1/$s.block ;; esac
  done
}

# 1. all kept
fill $W/all
out=$($C --log $W/replay.log --dir $W/all); code=$?
if [ $code -eq 0 ] && echo "$out" | grep -q "^blocks-check: every one of the 55 blocks executed in slots 101-160 is kept"; then
  ok "every block executed kept: passes ($(echo "$out" | tail -n 1))"
else
  bad "every block executed kept (exit $code): $out"
fi

# 2. a run ending at the save at 130 gone (121..130)
fill $W/hole
for s in $(seq 121 130); do rm $W/hole/$s.block; done
out=$($C --log $W/replay.log --dir $W/hole); code=$?
if [ $code -eq 1 ] && echo "$out" | grep -q "^blocks-check: MISSING 10 of the 55 blocks" && echo "$out" | grep -q "121-130)"; then
  ok "blocks of slots 121-130, up to the save, gone: fails and says so ($(echo "$out" | head -n 1))"
else
  bad "a hole up to the save (exit $code): $out"
fi

# 3. the saved state's block alone gone, executed after the last line before the restart (139, 140)
fill $W/stop
rm $W/stop/140.block
out=$($C --log $W/replay.log --dir $W/stop); code=$?
if [ $code -eq 1 ] && echo "$out" | grep -q "no file for 140)"; then
  ok "the block of the state saved at the stop gone: fails"
else
  bad "the saved state's block (exit $code): $out"
fi

# 4. from a listing of keys
ls $W/all | sed 's#^#run/step2/blocks/#; s#$#\t1000#' > $W/keys.txt
ls $W/hole | sed 's#^#run/step2/blocks/#' > $W/keys-hole.txt
$C --log $W/replay.log --keys $W/keys.txt > $W/k1.out; k1=$?
$C --log $W/replay.log --keys $W/keys-hole.txt > $W/k2.out; k2=$?
if [ $k1 -eq 0 ] && [ $k2 -eq 1 ]; then
  ok "from a listing of keys: the same (exit $k1, then $k2)"
else
  bad "from a listing of keys (exit $k1, then $k2)"; cat $W/k1.out $W/k2.out
fi

# 5. nothing executed
head -n 2 $W/replay.log > $W/none.log
$C --log $W/none.log --dir $W/all > $W/none.out; code=$?
if [ $code -eq 2 ]; then
  ok "a log with nothing executed: exit 2"
else
  bad "a log with nothing executed (exit $code)"; cat $W/none.out
fi


# 6. a window's last block gone, another file making up the count: 101 -> 102 made final, 103 kept (a fork's)
mkdir -p $W/end
: > $W/end/101.block; : > $W/end/102.block
printf '%s\n' 'state        slot 100, bank hash P' 'slot 103: 2 blocks executed, every bank hash matching · 0 slots behind' > $W/end.log
out=$($C --log $W/end.log --dir $W/end); code=$?
if [ $code -eq 1 ] && echo "$out" | grep -q "no file for 103)"; then
  ok "a window's last block gone, the count made up: fails"
else
  bad "a window's last block gone (exit $code): $out"
fi

# 7. 100 -> 101 -> 103 made final; 102 a fork's block, executed and dropped, kept; 101 gone
mkdir -p $W/fork
: > $W/fork/102.block; : > $W/fork/103.block
printf '%s\n' 'state        slot 100, bank hash X' 'slot 103: 2 blocks executed, every bank hash matching' > $W/fork.log
out=$($C --log $W/fork.log --dir $W/fork); code=$?
if [ $code -eq 0 ] && echo "$out" | grep -q "by count only"; then
  ok "a fork's block standing in, no timing lines: passes, saying it went by count only"
else
  bad "a fork's block standing in, no timing lines (exit $code): $out"
fi
printf '%s\n' 'state        slot 100, bank hash X' 'timing: slot 101: new bank 1 ms' 'timing: slot 102: new bank 1 ms' \
  'slot 102: executed, but not on the chain made final: dropped' 'timing: slot 103: new bank 1 ms' \
  'slot 103: 2 blocks executed, every bank hash matching' > $W/fork-t.log
out=$($C --log $W/fork-t.log --dir $W/fork); code=$?
if [ $code -eq 1 ] && echo "$out" | grep -q "no file for 101)"; then
  ok "a fork's block standing in, with timing lines: fails, naming 101"
else
  bad "a fork's block standing in, with timing lines (exit $code): $out"
fi

# 8. 101 counted, then 102 and 103 executed before the save at 103: 102 gone
mkdir -p $W/tail
: > $W/tail/101.block; : > $W/tail/103.block
printf '%s\n' 'state        slot 100, bank hash X' 'timing: slot 101: new bank 1 ms' \
  'slot 101: 1 blocks executed, every bank hash matching' 'timing: slot 102: new bank 1 ms' 'timing: slot 103: new bank 1 ms' \
  'state        saved at slot 103, bank hash Y' > $W/tail.log
out=$($C --log $W/tail.log --dir $W/tail); code=$?
if [ $code -eq 1 ] && echo "$out" | grep -q "no file for 102)"; then
  ok "a block after the last count, before the save, gone: fails"
else
  bad "a block after the last count (exit $code): $out"
fi

# 9. timing lines for every block, all kept
: > $W/tail/102.block
out=$($C --log $W/tail.log --dir $W/tail); code=$?
if [ $code -eq 0 ] && echo "$out" | grep -q "1 of them by slot"; then
  ok "timing lines, all kept: passes, by slot ($(echo "$out" | tail -n 1))"
else
  bad "timing lines, all kept (exit $code): $out"
fi

# 10. a short run: 101 executed and saved before any count was said; nothing kept fails, 101 kept passes
mkdir -p $W/short
printf '%s\n' 'state        slot 100, bank hash X' 'timing: slot 101: new bank 1 ms' \
  'state        saved at slot 101, bank hash Y' > $W/short.log
out=$($C --log $W/short.log --dir $W/short); code=$?
if [ $code -eq 1 ] && echo "$out" | grep -q "no file for 101)"; then
  ok "a block saved before any count, not kept: fails"
else
  bad "a block saved before any count, not kept (exit $code): $out"
fi
: > $W/short/101.block
out=$($C --log $W/short.log --dir $W/short); code=$?
if [ $code -eq 0 ] && echo "$out" | grep -q "every one of the 1 blocks executed in slots 101-101 is kept"; then
  ok "a block saved before any count, kept: passes"
else
  bad "a block saved before any count, kept (exit $code): $out"
fi

# 11. two starts from the snapshot's slot, nothing executed between: still nothing to check (the snapshot's slot
# is no block executed)
printf '%s\n' 'state        slot 100, bank hash X' 'state        slot 100, bank hash X' > $W/again.log
$C --log $W/again.log --dir $W/short > $W/again.out; code=$?
if [ $code -eq 2 ]; then
  ok "started twice from the snapshot, nothing executed: exit 2"
else
  bad "started twice from the snapshot (exit $code)"; cat $W/again.out
fi

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
