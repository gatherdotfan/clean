#!/bin/sh
# The turn of an epoch at mainnet's scale, timed: replay over a ledger that crosses an epoch boundary on a store
# with about as many stake accounts and validators as mainnet's (`ledger stakes`, deploy/ec2/bench/ledger.lean),
# by two builds, A (main) and B (this branch, which only adds `timing:` lines around `turn` and `pay`).
#
#   deploy/ec2/bench/epoch-scale.sh A_TREE B_TREE WORK [VALIDATORS [STAKES [TRANSACTIONS [ROUNDS]]]]
#
# A_TREE and B_TREE are checkouts with build/leansol built (B_TREE is this branch: its build/leanc compiles the
# ledger tool). WORK is a new directory. Defaults: 1,300 validators, 1,200,000 stake accounts, 50 transactions a
# block, 1 round (A then B; ROUNDS 2 is A B A B). CPUS (default 1-4) and WORKERS (default 2) from the environment.
# Run it with no network, e.g. on the dev box:
#   ~/off.sh sh -c 'cd ~/w/epoch && CPUS=1-4 sh deploy/ec2/bench/epoch-scale.sh ~/w/epoch-main ~/w/epoch ~/scratch/epoch'
# It never starts a node: every leansol run is `snapshot --file` or `replay --blocks` on files.
#
# Out, in WORK: summary.txt (turn time, main-process peak memory, payout blocks, ms a block while paying and
# after, bank hashes compared), and each run's output (run-A1.out, ...). The last line of summary.txt is
# EPOCH-SCALE-END.
set -u
A=$1 B=$2 W=$3
V=${4:-1300} S=${5:-1200000} T=${6:-50} ROUNDS=${7:-1}
CPUS=${CPUS:-1-4} WORKERS=${WORKERS:-2}
mkdir -p "$W" || exit 1
SUM=$W/summary.txt
: > "$SUM"
say() { echo "$*" | tee -a "$SUM"; }
end() { say "$*"; say EPOCH-SCALE-END; exit 1; }
now() { date +%s%N | cut -c1-13; }
# watched OUT CMD...: runs CMD (its output to OUT), polling its peak memory (VmHWM) until it exits: sets peak (KB), code
watched() {
  out=$1; shift
  "$@" > "$out" 2>&1 &
  pid=$!
  peak=0 anon=0 file=0
  while kill -0 "$pid" 2>/dev/null; do
    st=$(cat "/proc/$pid/status" 2>/dev/null)
    p=$(echo "$st" | sed -n 's/^VmHWM:[[:space:]]*\([0-9]*\) kB/\1/p')
    a=$(echo "$st" | sed -n 's/^RssAnon:[[:space:]]*\([0-9]*\) kB/\1/p')
    f=$(echo "$st" | sed -n 's/^RssFile:[[:space:]]*\([0-9]*\) kB/\1/p')
    [ -n "$p" ] && [ "$p" -gt "$peak" ] && peak=$p
    [ -n "$a" ] && [ "$a" -gt "$anon" ] && anon=$a
    [ -n "$f" ] && [ "$f" -gt "$file" ] && file=$f
    sleep 0.2
  done
  wait "$pid"
  code=$?
}

# ---- the ledger tool, the store and the ledger
if [ ! -x "$W/ledger" ]; then
  (cd "$B" && taskset -c "$CPUS" build/leanc -I rt -I lib -I client -o "$W/ledger" deploy/ec2/bench/ledger.lean) > "$W/ledger.build.log" 2>&1 \
    || end "the ledger tool does not build: $(tail -3 "$W/ledger.build.log")"
fi
if [ ! -f "$W/store.done" ]; then
  (cd "$B" && taskset -c "$CPUS" build/leansol snapshot --file tests/snapshots/snapshot-444-*.tar.zst --accounts "$W/store" \
    --one-process --workers 1 --nodes 127.0.0.1:9) > "$W/store.out" 2>&1 || end "the snapshot does not load: $(tail -3 "$W/store.out")"
  t0=$(now)
  taskset -c "$CPUS" "$W/ledger" stakes "$W/store" "$V" "$S" > "$W/stakes.out" 2>&1 || end "ledger stakes failed: $(tail -3 "$W/stakes.out")"
  grep -q "the turn at slot" "$W/stakes.out" || end "ledger stakes: $(tail -3 "$W/stakes.out")"
  say "store: $(tail -2 "$W/stakes.out" | tr '\n' ' ')· made in $(( $(now) - t0 )) ms, $(du -sm "$W/store" | cut -f1) MB"
  touch "$W/store.done"
fi
first=$(sed -n 's/.*the turn at slot \([0-9]*\), \([0-9]*\) slots after.*/\1 \2/p' "$W/stakes.out")
turn=${first% *}
before=${first#* }
# (the turn, every block of the payout (2,048 rewards a block at the fewest: `Epoch.rewardsPerBlock`; snapshot-444's
# regime pays 2,048), and 12 after)
BLOCKS=$((before + S / 2048 + 2 + 12))
if [ ! -f "$W/ledger.done" ]; then
  t0=$(now)
  watched "$W/L.out" taskset -c "$CPUS" "$W/ledger" "$W/store" "$W/L" "$BLOCKS" "$T" 0
  [ "$code" = 0 ] || end "the ledger was not made: $(tail -3 "$W/L.out")"
  [ "$(grep -c '^slot [0-9]*: .* bank hash' "$W/L.out")" = "$BLOCKS" ] || end "the ledger has $(grep -c '^slot [0-9]*: .* bank hash' "$W/L.out") of $BLOCKS blocks: $(grep -v '^slot' "$W/L.out" | tail -3)"
  say "ledger: $BLOCKS blocks of $T transactions from slot $((turn - before + 1)), the turn at slot $turn · made in $(( $(now) - t0 )) ms, its maker's peak $peak KB"
  touch "$W/ledger.done"
fi

# ---- the runs: each on a fresh copy of the store, the main process's peak memory polled until it exits
run() {  # run NAME TREE
  name=$1 tree=$2
  rm -rf "$W/state-$name"
  cp -a "$W/store" "$W/state-$name"
  sync
  t0=$(now)
  watched "$W/run-$name.out" taskset -c "$CPUS" "$tree/build/leansol" replay --state "$W/state-$name" --blocks "$W/L" --count "$BLOCKS" --signatures 0 --timing --workers "$WORKERS"
  wall=$(( $(now) - t0 ))
  # (each block's slot, ms and bank hash, in order)
  awk '/^slot [0-9]+: [0-9]+ transactions/ { s = $2; sub(":", "", s); ms = $(NF - 1) } /^  bank hash / { print s, ms, $3 } ' "$W/run-$name.out" > "$W/hashes-$name.txt"
  match=$(grep -c ' MATCH' "$W/run-$name.out")
  tturn=$(sed -n 's/^timing: epoch [0-9]* turned in \([0-9]*\) ms.*/\1/p' "$W/run-$name.out")
  rows=$(sed -n 's/^timing: epoch [0-9]* turned in [0-9]* ms: \([0-9]*\) stake rewards over \([0-9]*\) blocks.*/\1 rewards, \2 blocks/p' "$W/run-$name.out")
  # (how many blocks pay: from `turn`'s own line, which every build prints, "... over N blocks; the epoch's budget ...")
  payout=$(sed -n 's/^epoch [0-9]*: .* over \([0-9]*\) blocks; the epoch.s budget.*/\1/p' "$W/run-$name.out")
  # ms a block: the turn's block, the payout's (the blocks after it), and the blocks after the payout and before the turn
  stats=$(awk -v turn="$turn" -v pay="${payout:-0}" '
    function med(a, n,   i, j, t) { for (i = 1; i <= n; i++) for (j = i + 1; j <= n; j++) if (a[j] < a[i]) { t = a[i]; a[i] = a[j]; a[j] = t }; return n ? a[int((n + 1) / 2)] : -1 }
    { k++; if ($1 + 0 == turn) { tb = $2; at = k } else if (at && k > at && k <= at + pay) { p[++np] = $2 } else if (k > 1) { q[++nq] = $2 } }
    END { mx = 0; for (i = 1; i <= np; i++) if (p[i] + 0 > mx) mx = p[i] + 0; printf "turn block %s ms; paying blocks median %s ms, slowest %s ms (%d); other blocks median %s ms (%d)", tb, med(p, np), mx, np, med(q, nq), nq }' "$W/hashes-$name.txt")
  say "run $name ($tree): exit $code, $wall ms, $(wc -l < "$W/hashes-$name.txt") blocks, $match MATCH; main process peak $peak KB (largest own/anonymous $anon KB, file-backed $file KB); turn ${tturn:-?} ms (${rows:-?}); $payout payout blocks; $stats"
  grep '^timing: rewards block ' "$W/run-$name.out" | awk '{ s += $(NF-1) + 0 } END { if (NR) printf "    pay: %d blocks, %.1f ms each on average\n", NR, s / NR }' | tee -a "$SUM"
}
r=1
while [ "$r" -le "$ROUNDS" ]; do
  run "A$r" "$A"
  run "B$r" "$B"
  r=$((r + 1))
done

# ---- the bank hashes, block by block: every run must give the same
cut -d' ' -f1,3 "$W/hashes-A1.txt" > "$W/ref.cmp"
for f in "$W"/hashes-*.txt; do
  cut -d' ' -f1,3 "$f" > "$W/this.cmp"
  if cmp -s "$W/ref.cmp" "$W/this.cmp"; then
    say "bank hashes: $(basename "$f") identical to hashes-A1.txt ($(wc -l < "$f") blocks)"
  else
    say "bank hashes: $(basename "$f") DIFFERS from hashes-A1.txt: $(diff "$W/ref.cmp" "$W/this.cmp" | head -3 | tr '\n' ' ')"
  fi
done
rm -f "$W/ref.cmp" "$W/this.cmp"
say EPOCH-SCALE-END
