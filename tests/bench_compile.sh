#!/bin/sh
# Every benchmark in deploy/ec2/bench/*.lean must compile with leanc, as the machines that run them build them
# (deploy/ec2/testbed/epoch-cells.py builds epoch_turn at run time): compiled only, none is run. A change to
# what the client's code takes (a structure's fields, a function's arguments) fails here, not on a test bed.
#
#   tests/bench_compile.sh      (needs build/leanc)
set -u
cd "$(dirname "$0")/.."
mkdir -p build/tests
W=$(mktemp -d build/tests/bench-compile.XXXXXX)
trap 'rm -rf "$W"' EXIT
pass=0
fail=0
for src in deploy/ec2/bench/*.lean; do
  name=$(basename "$src" .lean)
  if build/leanc -I rt -I lib -I client -o "$W/$name" "$src" > "$W/$name.err" 2>&1; then
    echo "ok    $src"
    pass=$((pass + 1))
  else
    echo "FAIL  $src does not compile:"
    sed 's/^/        /' "$W/$name.err" | head -20
    fail=$((fail + 1))
  fi
done
echo "$pass compiled, $fail failed"
[ "$fail" = 0 ]
