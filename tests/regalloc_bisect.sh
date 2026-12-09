#!/bin/sh
# Finds the function whose code from the register-allocating backend changes a program's output: compiles
# FILE.lean with --regalloc-only LO:HI over halving ranges of the work list, each run compared with the run
# of gen.c's code alone. Prints the position that makes the difference; `leanc -m` names it.
#
#   tests/regalloc_bisect.sh FILE.lean [leanc options...]
#   LEANC, RUN: as in tests/regalloc_diff.sh
set -u
cd "$(dirname "$0")/.."
LEANC=${LEANC:-build/leanc}
RUN=${RUN:-}
src=$1; shift
D=build/regalloc-bisect
mkdir -p $D
out() { # out NAME [options]: the program's stdout, stderr and exit status, in $D/NAME.all
  n=$1; shift
  $RUN $LEANC "$@" -I rt -I lib -I client -o $D/$n "$src" 2> $D/$n.err || { echo "compile failed" > $D/$n.all; return; }
  $RUN $D/$n > $D/$n.all 2>&1
  echo "exit $?" >> $D/$n.all
}
out old "$@"
out all --regalloc "$@"
if cmp -s $D/old.all $D/all.all; then echo "no difference with every supported function on --regalloc"; exit 0; fi
lo=0; hi=1000000
while [ $((hi - lo)) -gt 1 ]; do
  mid=$(((lo + hi) / 2))
  out half --regalloc-only $lo:$mid "$@"
  if cmp -s $D/old.all $D/half.all; then lo=$mid; else hi=$mid; fi
done
out one --regalloc-only $lo:$hi -v "$@"
if cmp -s $D/old.all $D/one.all; then
  echo "no single function makes the difference (it takes several together)"
  exit 1
fi
grep "^leanc: --regalloc compiled" $D/one.err
echo "that function makes the difference (--regalloc-only $lo:$hi); the output:"
diff $D/old.all $D/one.all | head -10
