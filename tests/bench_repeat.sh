#!/bin/sh
# deploy/ec2/bench.py run twice with the same work directory, as a second benchmark on the same machine is: the
# second must time loads, not the refusal to load over the store the first left (it recorded rc=1 for every
# snapshot run, and no median).
#
#   tests/bench_repeat.sh      (needs build/leansol and python3)
set -u
cd "$(dirname "$0")/.."
W=build/tests/bench-repeat
rm -rf $W
mkdir -p $W
pass=0
fail=0
for round in 1 2; do
  python3 deploy/ec2/bench.py 1 $W/bench.jsonl $W/work > $W/out$round.txt 2>&1
  code=$?
  # every workload's run ok, the snapshot loads among them
  if [ $code -eq 0 ] && [ "$(grep -c ' ok=True$' $W/out$round.txt)" -eq 7 ] && ! grep -q "none ok" $W/out$round.txt; then
    echo "ok    run $round: every workload ok"; pass=$((pass + 1))
  else
    echo "FAIL  run $round (exit $code)"; grep -E "ok=|none ok" $W/out$round.txt | sed 's/^/      /'; fail=$((fail + 1))
  fi
done
echo "bench_repeat: $pass passed, $fail failed"
[ $fail -eq 0 ]
