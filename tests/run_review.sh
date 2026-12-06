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
grep -Fx '  total: p50=45 p90=1000 p99=1000 max=1000' "$tmp/all"
grep -Fx 'slot N: N blocks executed, every bank hash ma' "$tmp/all"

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
