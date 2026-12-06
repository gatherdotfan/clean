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

# A running collector can have as few as one partially written file.
mkdir "$tmp/partial"
printf '%s\n' 'timing: slot 10: new bank 9 ms, accounts read 9 ms, transactions run 2 ms, changes kept 0 ms, footer and closing 0 ms, lattice hash 0 ms' > "$tmp/partial/replay.log"
printf '%s' 'timing: slot 77: new bank 7' >> "$tmp/partial/replay.log"
"$review" "$tmp/partial" > "$tmp/sparse"
grep -Fx '  10 11 n/a n/a n/a' "$tmp/sparse"
grep -Fx 'Maximum slots behind: n/a' "$tmp/sparse"
grep -Fx 'Egress (MB): n/a' "$tmp/sparse"
# Until stop writes its final egress reading, use the last watcher sample.
sed '/stopped\. egress this run:/d' "$fixture/step2/watch.log" > "$tmp/partial/watch.log"
"$review" "$tmp/partial" > "$tmp/running"
grep -Fx 'Egress (MB): 345' "$tmp/running"
if "$review" --blocks 0 "$fixture/step2" > /dev/null 2>&1; then exit 1; fi
