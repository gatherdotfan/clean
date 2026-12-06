#!/bin/sh
# An epoch's turn with its stake accounts read cold from the store, timed: two builds, A (main) and B (the one
# tried), each working out the same turn (`RunReplay.turn`, by deploy/ec2/bench/epoch_turn.lean) on the same
# store, whose stake accounts lie each in a page of its own as mainnet's do (`ledger stakes ... SPREAD`), with
# the page cache dropped before each run; then the same warm. Every run must write the same turn.bin, byte for
# byte: the supply, the accounts written, the stake rewards by block, where each block's begin, the next stakes.
#
#   deploy/ec2/bench/epoch-reads.sh A_TREE B_TREE WORK [STAKES [SPREAD [ROUNDS]]]
#
# A_TREE and B_TREE are checkouts with their build made (B_TREE's ledger tool makes the store). WORK is a new
# directory, on the disk to be measured (the store is made there). Defaults: 300,000 stake accounts over 646
# validators, 4,000 bytes between them, 5 rounds (A B A B ...: cold, then warm). From the environment: CPUS
# (default 1-3) that the runs are held to, DEVICE (e.g. nvme0n1: its reads a second, wait and queue are noted,
# by iostat), BALLAST (MB of memory the process holds first, default 0), A_WORKERS and B_WORKERS (processes that
# work out each build's turn, as `replay --reward-workers`; default 0: the turn's own process, with 32 reading ahead;
# each build's own epoch_turn.lean, which takes it from this branch on). Dropping the page cache needs
# `sudo -n` (each cold run says if it could not). Run it with no network, e.g. on the dev box:
#   ~/off.sh sh -c 'cd ~/w/b && DEVICE=nvme0n1 sh deploy/ec2/bench/epoch-reads.sh ~/w/a ~/w/b ~/scratch/reads'
#
# Out, in WORK: summary.txt (each run's turn time, and with DEVICE the disk's reads a second, their wait and the
# queue's depth; turn.bin compared), each run's output in runs/. The last line of summary.txt is EPOCH-READS-END.
set -u
A=$1 B=$2 W=$3
S=${4:-300000} SPREAD=${5:-4000} ROUNDS=${6:-5}
CPUS=${CPUS:-1-3} DEVICE=${DEVICE:-} BALLAST=${BALLAST:-0} A_WORKERS=${A_WORKERS:-0} B_WORKERS=${B_WORKERS:-0}
mkdir -p "$W/runs" || exit 1
SUM=$W/summary.txt
: > "$SUM"
say() { echo "$*" | tee -a "$SUM"; }
end() { say "$*"; say EPOCH-READS-END; exit 1; }
BENCH=$(cd "$B" && pwd)/deploy/ec2/bench
BENCH_A=$(cd "$A" && pwd)/deploy/ec2/bench

# ---- the tools: the ledger tool (B's), and the turn by each build
if [ ! -x "$W/ledger" ]; then
  (cd "$B" && taskset -c "$CPUS" build/leanc -I rt -I lib -I client -o "$W/ledger" "$BENCH/ledger.lean") > "$W/ledger.build.log" 2>&1 \
    || end "the ledger tool does not build: $(tail -3 "$W/ledger.build.log")"
fi
for t in A B; do
  tree=$A bench=$BENCH_A; [ $t = B ] && tree=$B bench=$BENCH
  (cd "$tree" && taskset -c "$CPUS" build/leanc -I rt -I lib -I client -o "$W/turn-$t" "$bench/epoch_turn.lean") > "$W/turn-$t.build.log" 2>&1 \
    || end "epoch_turn does not build against $tree: $(tail -3 "$W/turn-$t.build.log")"
done
# ---- the store: snapshot-444's, and the stake accounts
if [ ! -f "$W/store.done" ]; then
  (cd "$B" && taskset -c "$CPUS" build/leansol snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts "$W/store" \
    --one-process --workers 1 --nodes 127.0.0.1:9) > "$W/store.out" 2>&1 || end "the snapshot does not load: $(tail -3 "$W/store.out")"
  taskset -c "$CPUS" "$W/ledger" stakes "$W/store" 646 "$S" 8192 "$SPREAD" > "$W/stakes.out" 2>&1 || end "ledger stakes failed: $(tail -3 "$W/stakes.out")"
  grep -q "the turn at slot" "$W/stakes.out" || end "ledger stakes: $(tail -3 "$W/stakes.out")"
  say "store: $S stake accounts, $SPREAD bytes apart, $(du -sm "$W/store" | cut -f1) MB"
  touch "$W/store.done"
fi

# ---- the runs
run() {  # run NAME BUILD cold|warm
  name=$1 build=$2 temp=$3
  out=$W/runs/$name
  dropped=""
  if [ "$temp" = cold ]; then
    sudo -n sh -c 'sync; echo 3 > /proc/sys/vm/drop_caches' 2>/dev/null || dropped=" (the page cache could NOT be dropped)"
  fi
  [ -n "$DEVICE" ] && { iostat -x -y -d "$DEVICE" 1 > "$out.iostat" 2>&1 & ip=$!; }
  workers=$A_WORKERS; [ "$build" = B ] && workers=$B_WORKERS
  taskset -c "$CPUS" "$W/turn-$build" "$W/store" "$out.d" turn "$BALLAST" "$workers" > "$out.out" 2>&1
  code=$?
  [ -n "$DEVICE" ] && kill "$ip"
  disk=""
  [ -n "$DEVICE" ] && disk=$(awk -v d="$DEVICE" '$1 == d { if ($2 > 100) { n++; r += $2; aw += $6; q += $(NF-1) } }
    END { if (n) printf "; disk: %.0f reads/s, r_await %.2f ms, queue %.1f (%d s)", r/n, aw/n, q/n, n }' "$out.iostat")
  say "$name: exit $code, $(sed -n 's/^turn: epoch [0-9]*: //p' "$out.out")$disk$dropped"
  grep '^timing: ' "$out.out" | sed 's/^/    /' | tee -a "$SUM"
}
r=1
while [ "$r" -le "$ROUNDS" ]; do
  run "cold-A$r" A cold
  run "cold-B$r" B cold
  r=$((r + 1))
done
r=1
while [ "$r" -le "$ROUNDS" ]; do
  run "warm-A$r" A warm
  run "warm-B$r" B warm
  r=$((r + 1))
done
# (every run must have written one: a run that wrote none, or another, fails)
bad=0
for t in cold warm; do
  for b in A B; do
    r=1
    while [ "$r" -le "$ROUNDS" ]; do
      f=$W/runs/$t-$b$r.d/turn.bin
      if [ ! -s "$W/runs/cold-A1.d/turn.bin" ] || [ ! -f "$f" ]; then
        say "turn.bin: $t-$b$r MISSING (or cold-A1's is)"; bad=1
      elif cmp -s "$W/runs/cold-A1.d/turn.bin" "$f"; then
        say "turn.bin: $t-$b$r identical to cold-A1's ($(wc -c < "$f") bytes)"
      else
        say "turn.bin: $t-$b$r DIFFERS from cold-A1's"; bad=1
      fi
      r=$((r + 1))
    done
  done
done
[ "$bad" = 0 ] && say "turn.bin: all $((4 * ROUNDS)) runs identical" || say "turn.bin: NOT all identical"
say EPOCH-READS-END
