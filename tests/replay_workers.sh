#!/bin/sh
# `leansol replay --workers N` says, after each `phases` line, how the workers spent the interval: the
# `workers` line (`RunReplay.Phase.workersLine`). Here it must be there, read as it should, and agree with the
# `phases` line before it, on a replay of blocks of transfers made below on top of tests/snapshots/snapshot-444:
#  - the first block: the store's last leader (who has lamports) funds 64 accounts made up here, one after
#    another (each transfer waits for the one before);
#  - then blocks of transfers among those accounts, a quarter of them to one of four busy accounts, so that
#    some wait for others and some are sent ahead to the worker those went to.
# Run again with `--worker-spin-us 0` (workers that sleep between transactions), and with `--dispatch 15` (every
# way of picking what to send next: `Parallel.choose`): the hashes must be the same.
# No signature is made (`--signatures 0`). With three workers every transaction is answered once, and was
# sent either behind others or to an empty worker: the answers add up to what `phases` says ran on the
# workers. The bank hashes must be those of the same blocks executed with no workers.
#
#   tests/replay_workers.sh      (needs build/leanc and build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build/tests
W=$(mktemp -d build/tests/replay-workers.XXXXXX)
BLOCKS=6
fail=0
pass=0
if ! build/leanc -I rt -I lib -o $W/gen tests/transfers/gen.lean 2> $W/gen.err; then
  echo "FAIL  the blocks could not be made"; cat $W/gen.err; exit 1
fi
$B snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts $W/store --one-process --workers 1 \
  --nodes 127.0.0.1:9 > $W/load.out 2>&1 || { echo "FAIL  the snapshot does not load"; cat $W/load.out; exit 1; }
mkdir $W/blocks
$W/gen $W/store $W/blocks $BLOCKS 200 > $W/gen.out || { echo "FAIL  the blocks could not be made"; cat $W/gen.out; exit 1; }
# (a `mem` line an earlier process's worker 0 left: this run's must not show it as its own)
mkdir -p $W/store/replay && printf 'sample-from-an-earlier-process' > $W/store/replay/programs-0.mem
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --workers 3 --timing --signatures 0 > $W/w3.out 2>&1
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --timing --signatures 0 > $W/w0.out 2>&1
# (and with workers that sleep as soon as they have nothing to do: each transaction wakes its worker)
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --workers 3 --worker-spin-us 0 --signatures 0 > $W/w3s.out 2>&1
# (and with every way of picking what to send next turned on: `--dispatch 15`)
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --workers 3 --dispatch 15 --timing --signatures 0 > $W/w3d.out 2>&1
# (and with where each block's critical path went said: `--critical-path`, `RunReplay.CritPath`)
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --workers 3 --critical-path --signatures 0 > $W/w3c.out 2>&1
# (and with what the block before stood in the way of counted: `--conflicts`, `RunReplay.Conflicts`, with workers and without)
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --workers 3 --conflicts --signatures 0 > $W/w3x.out 2>&1
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --conflicts --signatures 0 > $W/w0x.out 2>&1
# (and with the workers' record of the programs that passed the verifier: `--verified-record`, `Verified`; twice, the
# second run starting with what the first wrote)
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --workers 3 --verified-record --signatures 0 > $W/w3v.out 2>&1
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --workers 3 --verified-record --signatures 0 > $W/w3v2.out 2>&1
# (and with the programs sent to workers registered here only as versions: `--main-program-stubs`, `Bank.withProgramStubs`)
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --workers 3 --main-program-stubs --signatures 0 > $W/w3p.out 2>&1
# (and with the programs' machine code shared by the processes: `--shared-code`, `Sbpf.Program.translatedAs`)
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --workers 3 --shared-code --signatures 0 > $W/w3s.out 2>&1
# (and with the programs the workers hold written down at the end and registered on each at the next start:
# `--warm-programs`, `RunReplay.warmPrograms`; twice, the second run starting with what the first wrote)
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --workers 3 --warm-programs --signatures 0 > $W/w3w.out 2>&1
timeout 300 $B replay --state $W/store --blocks $W/blocks --count $BLOCKS --workers 3 --warm-programs --signatures 0 > $W/w3w2.out 2>&1

# check NAME CONDITION...: passes if the condition (a shell test) holds
check() {
  name=$1; shift
  if "$@"; then pass=$((pass + 1)); else echo "FAIL  $name"; fail=$((fail + 1)); fi
}
hashes() { grep '^  bank hash' "$1"; }
check "the blocks are executed, none failing (with workers: $(grep -c '^slot' $W/w3.out), without: $(grep -c '^slot' $W/w0.out))" \
  [ "$(grep -cE '^slot [0-9]+: [0-9]+ transactions \(0 failed\)' $W/w3.out)" = $BLOCKS ]
check "each worker's mem line is this run's, not an earlier process's: $(grep '^mem          worker 0:' $W/w3.out)" \
  sh -c "grep -q '^mem          worker 0: ' $W/w3.out && ! grep -q 'sample-from-an-earlier-process' $W/w3.out"
check "the bank hashes with workers are those without" [ -n "$(hashes $W/w0.out)" -a "$(hashes $W/w3.out)" = "$(hashes $W/w0.out)" ]
check "and so are those with workers that sleep at once (--worker-spin-us 0)" [ "$(hashes $W/w3s.out)" = "$(hashes $W/w0.out)" ]
check "and those with --dispatch 15" [ "$(hashes $W/w3d.out)" = "$(hashes $W/w0.out)" ]
check "and those with --critical-path" [ "$(hashes $W/w3c.out)" = "$(hashes $W/w0.out)" ]
check "and those with --conflicts, with workers and without" \
  [ "$(hashes $W/w3x.out)" = "$(hashes $W/w0.out)" -a "$(hashes $W/w0x.out)" = "$(hashes $W/w0.out)" ]
# --conflicts: a line for each block but the first (the state it starts from changed nothing it knows of), the
# same with workers as without; in each the kinds add up to those in the way, and those in the way, those waiting
# on them and those free to all; after the first block, which funded every account the transfers use, none is free
X='^conflicts: slot [0-9]+ after [0-9]+: ([0-9]+) transactions; ([0-9]+) use what it changed \(([0-9]+) a vote account, ([0-9]+) another account, ([0-9]+) only their fee payer, ([0-9]+) only sysvars; ([0-9]+) only reading it\), ([0-9]+) more wait on those in the block; ([0-9]+) free$'
sums=$(sed -nE "s/$X/\\1 \\2 \\3 \\4 \\5 \\6 \\7 \\8 \\9/p" $W/w0x.out | awk '$2 == $3 + $4 + $5 + $6 && $1 == $2 + $8 + $9 && $7 <= $2 { n++ } END { print n + 0 }')
check "with --conflicts, a line for each block but the first ($(grep -c '^conflicts:' $W/w0x.out) of $BLOCKS)" \
  [ "$(grep -cE "$X" $W/w0x.out)" = $((BLOCKS - 1)) ]
check "the same with workers as without" [ "$(grep '^conflicts:' $W/w3x.out)" = "$(grep '^conflicts:' $W/w0x.out)" ]
check "in each the parts add up ($sums of $((BLOCKS - 1)))" [ "$sums" = $((BLOCKS - 1)) ]
check "after the block that funded every account, none is free: $(grep -m1 '^conflicts:' $W/w0x.out)" \
  sh -c "grep -m1 '^conflicts:' $W/w0x.out | grep -qE '; 0 free$'"
check "and those with --verified-record, twice" [ "$(hashes $W/w3v.out)" = "$(hashes $W/w0.out)" -a "$(hashes $W/w3v2.out)" = "$(hashes $W/w0.out)" ]
check "its record begins as one: $(head -c 16 $W/store/replay/verified.bin | od -An -c | tr -s ' ')" \
  [ "$(head -c 8 $W/store/replay/verified.bin)" = "LSVERIF1" ]
check "and those with --main-program-stubs" [ "$(hashes $W/w3p.out)" = "$(hashes $W/w0.out)" ]
check "and those with --shared-code" [ "$(hashes $W/w3s.out)" = "$(hashes $W/w0.out)" ]
check "which did not say it could not share" sh -c "! grep -q 'cannot share machine code' $W/w3s.out"
check "and those with --warm-programs, twice" [ "$(hashes $W/w3w.out)" = "$(hashes $W/w0.out)" -a "$(hashes $W/w3w2.out)" = "$(hashes $W/w0.out)" ]
check "its file begins as one: $(head -c 8 $W/store/replay/warm-programs.bin)" [ "$(head -c 8 $W/store/replay/warm-programs.bin)" = warmprg1 ]
check "with --timing, each block says its longest run of transactions waiting one on another" \
  [ "$(grep -cE '^timing: slot [0-9]+: dispatch 15: the longest run of transactions that wait one on another is [0-9]+ of [0-9]+$' $W/w3d.out)" = $BLOCKS ]
phases=$(grep '^phases ' $W/w3.out | tail -n 1)
workers=$(grep '^workers ' $W/w3.out | tail -n 1)
F='[0-9]+\.[0-9]'
N='[0-9]+'
LINE="^workers      at ($N) waits for an answer, on average: ($F) empty, ($F) ready, ($F) blocked \(by the time waited: ($F), ($F), ($F)\); sent behind others ($N), waited ($N) us \(most ($N)\); sent to an empty worker ($N), waited ($N) us \(most ($N)\); by worker, answers: after answering us/most, next already there: count, answer to start us/most:(( w$N $N: $N/$N, $N: $N/$N)+)$"
check "the workers line reads as it should: $workers" sh -c 'printf "%s\n" "$1" | grep -qE "$2"' _ "$workers" "$LINE"
onWorkers=$(printf '%s\n' "$phases" | sed -nE 's/.* ([0-9]+) on the workers, who took .*/\1/p')
field() { printf '%s\n' "$workers" | sed -nE "s/$1/\\1/p"; }
waits=$(field "^workers +at ($N) waits.*")
behind=$(field ".*; sent behind others ($N), .*")
empty=$(field ".*; sent to an empty worker ($N), .*")
answers=$(printf '%s\n' "$workers" | sed -E 's/.*start us\/most://' | grep -oE "w$N $N:" | awk '{s += $2} END {print s + 0}')
check "transactions ran on the workers ($onWorkers), with waits for them ($waits)" [ "${onWorkers:-0}" -gt 0 -a "${waits:-0}" -gt 0 ]
check "every transaction run on a worker was answered once ($answers answers, $onWorkers run)" [ "$answers" = "$onWorkers" ]
check "and sent behind others ($behind) or to an empty worker ($empty), some each way" \
  [ "$((behind + empty))" = "$onWorkers" -a "${behind:-0}" -gt 0 -a "${empty:-0}" -gt 0 ]
# with workers, each block says where its "accounts read" went (`RunReplay.Reads.line`), after the line that gives it
K='([1-9A-HJ-NP-Za-km-z]{32,44}|-)'
READS="^timing: slot $N: accounts read: plan $F ms, sending $F ms \(accounts looked up $F ms; $N programs loaded here in $F ms, the slowest $F ms: $K, $N bytes\), waiting $F ms \(of it the footer worked out ahead $F ms, the next block $F ms\), read here $F ms; on the workers: $N programs loaded in $F ms \(the largest $K, $N bytes\), machine code grew in $N transactions taking $F ms \(most $K, $N bytes; $N bytes in all, about $F ms translating them\), the longest transaction $F ms \(#$N\); every program forgotten $N times \(last by $K\), $N forgotten for the bound$"
reads=$(grep -cE "$READS" $W/w3.out)
check "every block executed with workers says where its accounts read went ($reads of $(grep -c '^slot' $W/w3.out))" \
  [ "$reads" -gt 0 -a "$reads" = "$(grep -c '^slot' $W/w3.out)" -a "$(grep -c ': accounts read: ' $W/w3.out)" = "$reads" ]
check "and not without workers" [ "$(grep -c ': accounts read: ' $W/w0.out)" = 0 ]
# and whether its footer was worked out ahead, and if not, why (`RunReplay.Footer.whyNot`)
WHY="(not tried: [^()]+(\\([^()]*\\))?|not begun: the block's loop never waited for an answer|not begun: of the block's $N waits for an answer, $N found one there at once, $N had a transaction to run here first|(a vote account|the vote reward account|the genesis certificate) it read changed in the block \\([^()]*(\\([^()]*\\)[^()]*)*\\), $K)"
AHEAD="^timing: slot $N: footer worked out ahead (yes|no: $WHY) \($N of its $N accounts sent to be hashed then\), $N hashed at the end$"
ahead=$(grep -cE "$AHEAD" $W/w3.out)
check "every block says whether its footer was worked out ahead, and if not why ($ahead of $(grep -c ': footer worked out ahead ' $W/w3.out); $(grep -c 'worked out ahead no' $W/w3.out) not)" \
  [ "$ahead" -gt 0 -a "$ahead" = "$(grep -c ': footer worked out ahead ' $W/w3.out)" -a "$ahead" = "$(grep -c '^slot' $W/w3.out)" ]
# with --critical-path, each block splits its critical path, the parts adding up to the whole (nothing left over)
CRIT="^timing: slot $N: critical path: ($N) us over $N transactions \($N via main, $N sent ahead, $N on worker, of them $N it did not wait for, $N us\): worker ($N) \(of it registering programs $N, in transactions whose machine code grew $N\), after previous ($N), to start ($N), unread idle ($N), unread busy ($N), behind answers ($N), keep ($N), send ($N), chosen idle ($N), chosen busy ($N), other 0, over 0; longest chain by workers' time $N us, all $N us over 3 workers $N us; sent $N messages, $N bytes; waited $N us$"
crit=$(grep -cE "$CRIT" $W/w3c.out)
check "with --critical-path every block splits its critical path, the parts adding up ($crit of $(grep -c '^slot' $W/w3c.out))" \
  [ "$crit" = $BLOCKS -a "$(grep -c ': critical path: ' $W/w3c.out)" = $BLOCKS ]
span=$(grep -E "$CRIT" $W/w3c.out | tail -n 1 | sed -E "s/$CRIT/\1/")
check "and a block's critical path takes time ($span us)" [ "${span:-0}" -gt 0 ]
check "and without it, no such line" [ "$(grep -c ': critical path: ' $W/w3.out)" = 0 ]
# without workers there is no such line
check "no workers line without workers" [ "$(grep -c '^workers ' $W/w0.out)" = 0 ]
# a value these options do not take is refused, before anything is read
refused() { ! timeout 60 $B replay --state $W/no-such-store --blocks $W/blocks "$@" > $W/refused.out 2>&1 && grep -q -- "$1 takes" $W/refused.out; }
check "--dispatch 16 is refused" refused --dispatch 16
check "--dispatch x is refused" refused --dispatch x
check "--worker-spin-us abc is refused" refused --worker-spin-us abc

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
