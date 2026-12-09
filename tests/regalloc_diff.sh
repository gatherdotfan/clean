#!/bin/sh
# The register-allocating backend (leanc --regalloc) against gen.c alone: every tests/*.lean (or the tests
# named) is compiled both ways and run both ways, and the two runs must print the same stdout and stderr and
# exit the same way. They must also match tests/expected/, as tests/run.sh requires. A difference is a bug in
# one backend: tests/regalloc_bisect.sh finds the function whose new code makes it.
#
#   tests/regalloc_diff.sh [TEST...]
#   LEANC=build/leanc-c   the compiler (default build/leanc)
#   RUN="setarch -R"      a prefix for every compile and run
#   LOCK="flock /tmp/x"   a prefix for each test's compiles and runs (to share a machine)
#   RAFLAGS="--regalloc-inline-eq"  the new side's flags (default --regalloc)
set -u
cd "$(dirname "$0")/.."
LEANC=${LEANC:-build/leanc}
RUN=${RUN:-}
LOCK=${LOCK:-}
RAFLAGS=${RAFLAGS:---regalloc}
PROVEN="--proven Voter. --proven VoteGuard. --proven VoteService. --proven BlsCalls. --kernel KernelTest."
D=build/regalloc
mkdir -p $D/old $D/new
if [ $# -gt 0 ]; then names="$*"; else names=$(for s in tests/*.lean; do basename "$s" .lean; done); fi
same=0; differ=0; funcs=0; bytes=0
for name in $names; do
  $LOCK sh -c '
    LEANC=$1; RUN=$2; D=$3; name=$4; RAFLAGS=$5; shift 5
    for side in old new; do
      if [ $side = new ]; then flags="$RAFLAGS -v"; else flags=""; fi
      if ! $RUN $LEANC $flags "$@" -I rt -I lib -I client -o $D/$side/$name tests/$name.lean 2> $D/$side/$name.err; then
        echo "compile failed" > $D/$side/$name.out; : > $D/$side/$name.stderr; echo 255 > $D/$side/$name.code; continue
      fi
      $RUN $D/$side/$name > $D/$side/$name.out 2> $D/$side/$name.stderr
      echo $? > $D/$side/$name.code
    done' sh "$LEANC" "$RUN" "$D" "$name" "$RAFLAGS" $PROVEN
  cov=$(sed -n 's/^leanc: register-allocating backend: \([0-9]*\) functions, \([0-9]*\) bytes.*/\1 \2/p' $D/new/$name.err)
  set -- $cov
  f=${1:-0}; b=${2:-0}
  funcs=$((funcs + f)); bytes=$((bytes + b))
  expected=""
  if [ -f tests/expected/$name.txt ] && ! cmp -s $D/old/$name.out tests/expected/$name.txt; then expected=" (gen.c alone does not match tests/expected either)"; fi
  # (what differs from run to run on stderr: process ids, in scratch directories' names and in messages, and
  # how many times a reader got round while writers ran)
  for side in old new; do
    sed -e 's|-[0-9][0-9][0-9]*\([/:]\)|-PID\1|g' -e 's/pid [0-9][0-9]*/pid PID/g' -e 's/reads [0-9][0-9]*,/reads N,/g' \
      $D/$side/$name.stderr > $D/$side/$name.stderr.n
  done
  if cmp -s $D/old/$name.out $D/new/$name.out && cmp -s $D/old/$name.stderr.n $D/new/$name.stderr.n &&
     cmp -s $D/old/$name.code $D/new/$name.code; then
    echo "same    $name ($f functions by --regalloc)$expected"; same=$((same + 1))
  else
    echo "DIFFERS $name (exit $(cat $D/old/$name.code) vs $(cat $D/new/$name.code); $f functions by --regalloc)$expected"
    diff $D/old/$name.out $D/new/$name.out | head -5
    diff $D/old/$name.stderr.n $D/new/$name.stderr.n | head -5
    differ=$((differ + 1))
  fi
done
echo "$same same, $differ differ; --regalloc compiled $funcs functions ($bytes bytes) over all of them"
[ $differ -eq 0 ]
