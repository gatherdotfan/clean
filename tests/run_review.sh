#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
fixture=tests/run_review
review=deploy/ec2/run-review.sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# The default directory follows DATA. A large older block and a quiet progress
# line distinguish the timing window from whole-run lag and footer counts.
DATA="$fixture" "$review" --blocks 6 --baseline "$fixture/baseline.txt" > "$tmp/report"
diff -u "$fixture/expected.txt" "$tmp/report"
"$review" "$fixture/step2" > "$tmp/all"
grep -Fx '  total: p50=51 p90=1001 p99=1001 max=1001' "$tmp/all"
grep -Fx 'slot N: N blocks executed, every bank hash ma' "$tmp/all"

# Q045: rows as replay writes them now, unchanged (tests/run_review/current: four blocks, seven workers, --timing),
# their times to a tenth of a ms; the fixture above has the whole ms of older logs.
"$review" "$fixture/current" > "$tmp/current"
grep -Fx 'Account-read breakdown: 4 of 4 retained blocks have details (slowest five by accounts-read time)' "$tmp/current"
grep -Fx '  slot 445: accounts read 113 ms, plan 13.0 ms, sending 16.5 ms, waiting 77.2 ms, read here 1.6 ms' "$tmp/current"
grep -Fx '    workers: 0 programs loaded in 0.0 ms, code grew in 0 transactions taking 0.0 ms, longest 29.5 ms, 0 full flushes, 0 evictions' "$tmp/current"

# A live run can have files without a complete sample. Ignore the partial
# writes and report missing distributions explicitly for older clients.
mkdir "$tmp/empty"
printf %s 'frames       3 Zstandard frames, the largest unpacked to 12.0 MiB' > "$tmp/empty/snapshot-load.txt"
printf %s 'timing: slot 10: found 7 ms after its file was written, named by the watch' > "$tmp/empty/replay.log"
"$review" "$tmp/empty" > "$tmp/empty-report"
sed -n '/^Snapshot and replay measurements/,/^$/p' "$tmp/empty-report" > "$tmp/empty-timing"
cat > "$tmp/no-timing" <<'REPORT'
Snapshot and replay measurements (whole run)
  Zstandard frames per archive: not present
  Largest unpacked frame per archive: not present
  Block-file discovery latency (ms): not present
  Lattice hash per block (ms): not present
  Lattice per reporting interval (ms): not present
  Checkpoint save stall (ms): not present

REPORT
diff -u "$tmp/no-timing" "$tmp/empty-timing"

# Appended runs can revisit the same slot. Bound recent lag by log order, and
# count stalls after the newest timing even when no further block completes.
mkdir "$tmp/restarted"
cp "$fixture/step2/replay.log" "$tmp/restarted/replay.log"
cat >> "$tmp/restarted/replay.log" <<'LOG'
timing: slot 90: new bank 1 ms, accounts read 2 ms, transactions run 3 ms, changes kept 0 ms, footer and closing 0 ms, lattice hash 0 ms
slot 90: 0 blocks made final in the last 5 s, none now · 43 slots behind
slot 90: 1 blocks executed, every bank hash matching, 0 of them before they were final, 0 certificates checked · 8 ms a block · 7 slots behind
LOG
"$review" --blocks 1 "$tmp/restarted" > "$tmp/restart-report"
grep -Fx 'Maximum slots behind: 899' "$tmp/restart-report"
grep -Fx 'Maximum slots behind since the oldest retained timing: 43' "$tmp/restart-report"
grep -Fx 'Account-read breakdown: 0 of 1 retained blocks have details (slowest five by accounts-read time)' "$tmp/restart-report"

# A running collector can have as few as one partially written file.
mkdir "$tmp/partial"
printf '%s\n' 'timing: slot 10: new bank 9 ms, accounts read 9 ms, transactions run 2 ms, changes kept 0 ms, footer and closing 0 ms, lattice hash 0 ms' > "$tmp/partial/replay.log"
printf '%s' 'timing: slot 77: new bank 7' >> "$tmp/partial/replay.log"
"$review" "$tmp/partial" > "$tmp/sparse"
grep -Fx '  10 11 n/a n/a n/a' "$tmp/sparse"
grep -Fx 'Maximum slots behind: n/a' "$tmp/sparse"
grep -Fx 'Egress (MB): n/a' "$tmp/sparse"
grep -Fx '  n/a (no cause counters in metrics.prom)' "$tmp/sparse"
# An older scrape has only accepted records. A scrape with cause counters all at zero records a measured zero.
printf '%s\n' 'leansol_records_total{type="contact"} 5' > "$tmp/partial/metrics.prom"
"$review" "$tmp/partial" > "$tmp/old"
grep -Fx '  n/a (no cause counters in metrics.prom)' "$tmp/old"
printf '%s\n' 'leansol_records_malformed_by_cause_total{cause="retired_tag_8"} 0' >> "$tmp/partial/metrics.prom"
"$review" "$tmp/partial" > "$tmp/zero"
grep -Fx '  none' "$tmp/zero"
# Until stop writes its final egress reading, use the last watcher sample.
sed '/stopped\. egress this run:/d' "$fixture/step2/watch.log" > "$tmp/partial/watch.log"
"$review" "$tmp/partial" > "$tmp/running"
grep -Fx 'Egress (MB): 345' "$tmp/running"
if "$review" --blocks 0 "$fixture/step2" > /dev/null 2>&1; then exit 1; fi

# Whole-log alerts include the threshold, even with a one-block timing window.
mkdir "$tmp/monitor"
for ms in 299 300 301; do
  printf 'timing: slot %s: new bank 0 ms, accounts read %s ms, transactions run 0 ms, changes kept 0 ms, footer and closing 0 ms, lattice hash 0 ms\n' "$ms" "$ms"
done > "$tmp/monitor/replay.log"
echo 'timing: slot 301: footer worked out ahead yes (0 of its 0 accounts sent to be hashed then)' >> "$tmp/monitor/replay.log"
cat > "$tmp/monitor/procs.log" <<'LOG'
2026-12-06T08:00:00Z w0 40 0 0 0 0 400 0
2026-12-06T08:00:00Z f0 41 0 0 0 0 200 0
2026-12-06T08:00:00Z hash 42 0 0 0 0 800 0
2026-12-06T08:10:00Z w0 40 0 0 0 0 401 0
2026-12-06T08:10:00Z f0 41 0 0 0 0 200 0
2026-12-06T08:10:00Z hash 43 0 0 0 0 100 0
2026-12-06T08:16:00Z f0 41 0 0 0 0 202 0
2026-12-06T08:19:00Z hash 43 0 0 0 0 109 0
2026-12-06T08:20:00Z w0 40 0 0 0 0 401 0 0 380
2026-12-06T08:20:00Z f0 41 0 0 0 0 200 0 0 200
LOG
"$review" --blocks 1 "$tmp/monitor" > "$tmp/detail"
grep -Fx 'Accounts read >= 300 ms: 2 of 3 timed blocks [FLAG]' "$tmp/detail"
grep -Fx 'Footer worked out ahead no: 0 of 1 reported [OK]' "$tmp/detail"
grep -Fx '  w0 40 +3.0 yes 2026-12-06T08:00:00Z=400 2026-12-06T08:10:00Z=401 2026-12-06T08:20:00Z=401' "$tmp/detail"
# A two-MB excursion between printed samples still prevents a plateau.
grep -Fx '  f0 41 +0.0 no 2026-12-06T08:00:00Z=200 2026-12-06T08:10:00Z=200 2026-12-06T08:20:00Z=200' "$tmp/detail"
grep -Fx '  hash 42 n/a n/a 2026-12-06T08:00:00Z=800' "$tmp/detail"
grep -Fx '  hash 43 +60.0 n/a 2026-12-06T08:10:00Z=100 2026-12-06T08:19:00Z=109' "$tmp/detail"
for waits in 3 8; do
  echo "timing: slot 302: footer worked out ahead no: not begun: of the block's $waits waits for an answer, $waits found one there at once, 0 had a transaction to run here first (0 of its 1 accounts sent to be hashed then), 1 hashed at the end"
done >> "$tmp/monitor/replay.log"
echo '2026-12-06T08:01:00Z w0 40 0 0 0 0 80 0' >> "$tmp/monitor/procs.log"
"$review" "$tmp/monitor" > "$tmp/reset"
grep -Fx 'Footer worked out ahead no: 2 of 3 reported [FLAG]' "$tmp/reset"
grep -Fx "  2  not begun: of the block's N waits for an answer, N found one there at once, N had a transaction to run here first" "$tmp/reset"
grep -Fx '  w0 40 n/a n/a 2026-12-06T08:01:00Z=80' "$tmp/reset"
echo '2026-12-06T08:00:00Z workers(9) - 0 0 0 - 4000 -' > "$tmp/monitor/procs.log"
"$review" "$tmp/monitor" > "$tmp/aggregate"
grep -Fx '  n/a (no per-process RSS samples)' "$tmp/aggregate"
grep -Fx 'Accounts read >= 300 ms: 0 of 1 timed blocks [OK]' "$tmp/sparse"
grep -Fx 'Footer worked out ahead no: n/a' "$tmp/sparse"

# Run the actual sampler with a local curl stub, including a failed scrape with a partial response.
(
  . tests/step2_fixture.sh
  run="$DATA/step2"
  date +%s > "$run/t0"
  echo 0 > "$run/tx0"
  : > "$run/replay.log"
  export SAMPLE="$repo/$fixture/step2/metrics.prom" CALLS="$tmp/calls"
  cat > "$tmp/bin/curl" <<'STUB'
#!/bin/sh
echo call >> "$CALLS"
if [ -n "${SHORT:-}" ]; then echo partial; exit 18; fi
cat "$SAMPLE"
STUB
  printf '%s\n' '#!/bin/sh' 'echo "default dev lo"' > "$tmp/bin/ip"
  chmod +x "$tmp/bin/ip"
  "$step2" status > "$tmp/status"
  cmp "$SAMPLE" "$run/metrics.prom"
  [ "$(wc -l < "$CALLS")" -eq 1 ]
  grep -F 'blocks verified 4, invalid 3, bad signatures 1, repairs served 21' "$tmp/status"
  SHORT=1 "$step2" status > "$tmp/failed"
  cmp "$SAMPLE" "$run/metrics.prom"
  grep -F 'tip ?' "$tmp/failed"
)
