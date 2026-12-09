#!/bin/sh
# `leansol replay --live` writes down each process it starts and keeps, as it starts it, in STATE/replay/children:
# a first line `main PID`, then `PID ROLE`, in the order they were started: s0... the signature checkers, w0... the
# workers and hash the one hashing accounts aside, prover the one checking certificates (--certs-aside), f0...
# the fetchers. deploy/ec2/step2-follow.sh samples and profiles them by these roles (it guessed them from the
# order they started in, taking the signature checkers, started first, for workers).
#
# The slot 444 test snapshot, saved at once (`--until 444`, no blocks), with 2 workers, 2 fetchers, and the
# certificates checked aside; then without workers.
#
#   tests/replay_children.sh      (needs build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
mkdir -p build/tests
W=$(mktemp -d build/tests/replay-children.XXXXXX)
trap 'rm -rf "$W"' EXIT
F=tests/snapshots/snapshot-444-CFJEVKJdfZAFvBh57ZeCE3KD8LvuWbL753ScyFwGvvio.tar.zst
pass=0
fail=0
$B snapshot --file $F --accounts $W/store --workers 1 --nodes 127.0.0.1:9 > $W/load.out 2>&1 || { echo "FAIL  cannot load $F"; cat $W/load.out; exit 1; }
mkdir $W/blocks
# check NAME ROLES OPTIONS...: a run with OPTIONS writes down its own pid, then ROLES, each with a pid of its own
check() {
  name=$1; roles=$2; shift 2
  rm -f $W/store/replay/children
  $B replay --state $W/store --blocks $W/blocks --live --until 444 --node 127.0.0.1:9 "$@" > $W/$name.out 2>&1 &
  pid=$!
  wait $pid
  code=$?
  got=$(awk 'NR > 1 {print $2}' $W/store/replay/children 2>/dev/null | paste -sd ' ' -)
  pids=$(awk 'NR > 1 {print $1}' $W/store/replay/children 2>/dev/null | sort -u | grep -c '^[1-9][0-9]*$')
  if [ $code -eq 0 ] && [ "$(head -n 1 $W/store/replay/children 2>/dev/null)" = "main $pid" ] && [ "$got" = "$roles" ] \
      && [ "$pids" = "$(echo "$roles" | wc -w | tr -dc 0-9)" ]; then
    echo "ok    $name: main $pid, then $roles"; pass=$((pass + 1))
  else
    echo "FAIL  $name (exit $code): wanted main $pid, then $roles; got:"; cat $W/store/replay/children 2>/dev/null; tail -3 $W/$name.out
    fail=$((fail + 1))
  fi
}
check "2 workers, 2 fetchers, certificates aside" "s0 s1 s2 w0 w1 hash prover f0 f1" --workers 2 --fetchers 2 --certs-aside
check "no workers, 1 fetcher" "s0 s1 s2 f0" --fetchers 1

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
