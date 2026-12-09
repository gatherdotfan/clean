#!/bin/sh
# `leansol replay --live` going on from STATE/live cuts the log of changes back to the length bank.bin counts
# (`Accounts.Shard.reopen`): what lies after it is a save killed between its write to the log and its bank.bin. The
# log is written at its end, so if the cut fails the next records go after those bytes while the index points at
# them, and the restart after reads them as records: the run must stop instead.
#
#   1. tests/reopen_cut.lean: a log reopened to be filled reads as counted, and as written after, reopened again;
#   2. the same with every ftruncate failing (EIO; tests/fail_syscall.py): the reopen fails;
#   3. leansol: a state saved after 8 blocks, its log with bytes after what bank.bin counts, gone on from with
#      --live: cut back to bank.bin's length; and with every ftruncate failing, refused, saying why.
#
#   tests/reopen_cut.sh     after make (needs python3; x86-64 Linux, not under Rosetta: seccomp)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build/tests
W=$(mktemp -d build/tests/reopen-cut.XXXXXX)
pass=0
fail=0
ok() { echo "ok    $1"; pass=$((pass + 1)); }
bad() { echo "FAIL  $1"; fail=$((fail + 1)); }
FAIL_TRUNCATE="python3 -I tests/fail_syscall.py 77 5"

build/leanc -I rt -I lib -o $W/reopen_cut tests/reopen_cut.lean 2> $W/leanc.err || { echo "FAIL  tests/reopen_cut.lean does not compile"; cat $W/leanc.err; exit 1; }

# 1.
rm -rf build/tests/reopen-cut
$W/reopen_cut > $W/one.out 2>&1
if grep -q "^after a record of c: a: the record counted; c: as written" $W/one.out && grep -q "^reopened again at [0-9]* bytes: a: the record counted; c: as written" $W/one.out; then
  ok "a log reopened to be filled is cut back: it reads as counted, and as written after, reopened again"
else
  bad "a log reopened to be filled:"; cat $W/one.out
fi

# 2.
rm -rf build/tests/reopen-cut
$FAIL_TRUNCATE $W/reopen_cut > $W/two.out 2>&1
if grep -q "^reopened to be filled: FAILED" $W/two.out; then
  ok "with every ftruncate failing, the reopen fails"
else
  bad "with every ftruncate failing, the reopen does not fail:"; cat $W/two.out
fi

# 3.
build/leanc -I rt -I lib -o $W/gen tests/transfers/gen.lean 2> $W/gen.err || { echo "FAIL  the blocks could not be made"; cat $W/gen.err; exit 1; }
$B snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts $W/store --one-process --workers 1 \
  --nodes 127.0.0.1:9 > $W/load.out 2>&1 || { echo "FAIL  the snapshot does not load"; tail -3 $W/load.out; exit 1; }
mkdir $W/blocks
$W/gen $W/store $W/blocks 8 20 > $W/gen.out || { echo "FAIL  the blocks could not be made"; cat $W/gen.out; exit 1; }
$B replay --state $W/store --blocks $W/blocks --count 8 --signatures 0 --save-every 4 > $W/saved.out 2>&1 \
  || { echo "FAIL  the state is not saved"; tail -3 $W/saved.out; exit 1; }
mv $W/store/replay $W/store/live
counted=$(python3 -c 'import struct, sys; print(struct.unpack_from("<Q", open(sys.argv[1], "rb").read(), 16)[0])' $W/store/live/bank.bin)
# (the bytes after: the log's own last 4,000 again, as a killed save's write leaves records after what is counted)
tail -c 4000 $W/store/live/accounts-00.bin > $W/tail.bin
cat $W/tail.bin >> $W/store/live/accounts-00.bin
cp -r $W/store $W/store-fault
mkdir $W/b1 $W/b2
live() {
  $2 $B replay --state $1 --blocks $3 --live --until 1 --fetchers 0 --node 127.0.0.1:9 --signatures 0 > $1.out 2>&1
}
live $W/store "" $W/b1
code=$?
size=$(wc -c < $W/store/live/accounts-00.bin)
if [ $code -eq 0 ] && [ "$size" = "$counted" ]; then
  ok "leansol --live cuts the log back to the $counted bytes bank.bin counts"
else
  bad "leansol --live: exit $code, the log $size bytes, bank.bin counts $counted"; tail -3 $W/store.out
fi
live $W/store-fault "$FAIL_TRUNCATE" $W/b2
code=$?
if [ $code -ne 0 ] && grep -q "cannot open the log of changes" $W/store-fault.out; then
  ok "with every ftruncate failing, leansol --live refuses: $(grep 'cannot open the log' $W/store-fault.out)"
else
  bad "with every ftruncate failing, leansol --live goes on over the bytes it could not cut (exit $code)"; tail -3 $W/store-fault.out
fi

echo "reopen_cut: $pass passed, $fail failed"
[ $fail -eq 0 ] && rm -rf $W
[ $fail -eq 0 ]
