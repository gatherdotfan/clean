#!/bin/sh
# A control for tests/snapshot_load.sh: that test must fail when the loads it compares fail. It is run here in
# a tree of its own (its script, the test snapshots, and a build/leansol that only exits 1), and must exit
# other than 0; likewise with no snapshots to load at all.
#
#   tests/snapshot_load_control.sh      (needs nothing built)
set -u
cd "$(dirname "$0")/.."
W=$PWD/build/tests/load-control-$$
pass=0
fail=0
# tree DIR: a copy of the test, with a client that always fails
tree() {
  mkdir -p $1/tests/snapshots $1/build
  cp tests/snapshot_load.sh $1/tests/
  printf '#!/bin/sh\nexit 1\n' > $1/build/leansol
  chmod +x $1/build/leansol
}
tree $W/failing
for f in tests/snapshots/*.tar.zst; do ln -s "$PWD/$f" $W/failing/tests/snapshots/; done
tree $W/empty

for t in failing empty; do
  sh $W/$t/tests/snapshot_load.sh > $W/$t.txt 2>&1
  code=$?
  if [ $code -ne 0 ]; then
    echo "ok    snapshot_load.sh fails with a client that always fails ($t: exit $code)"; pass=$((pass + 1))
  else
    echo "FAIL  snapshot_load.sh passes with a client that always fails ($t): $(tail -1 $W/$t.txt)"; fail=$((fail + 1))
  fi
done

echo "snapshot_load_control: $pass passed, $fail failed"
[ $fail -eq 0 ]
