#!/bin/sh
# Compiles every tests/*.lean with leanc, runs it, and compares the output
# with tests/expected/. The expected files were produced by the official
# Lean toolchain, so a pass means leanc agrees with the reference
# implementation on that program.
#
#   tests/run.sh            run the suite (needs only build/leanc)
#   tests/run.sh --oracle   additionally re-run each test under the official
#                           toolchain (needs `lake` on PATH) and compare
#   SHARD=I/N tests/run.sh  only every Nth test, from the Ith (0 <= I < N): CI splits
#                           the slow --oracle run over N jobs this way
set -u
cd "$(dirname "$0")/.."
LEANC=build/leanc
ORACLE=0
[ "${1:-}" = "--oracle" ] && ORACLE=1
SHARD_I=0
SHARD_N=1
if [ -n "${SHARD:-}" ]; then
  SHARD_I=${SHARD%/*}
  SHARD_N=${SHARD#*/}
  case "$SHARD_I$SHARD_N" in ''|*[!0-9]*) echo "SHARD must be I/N, two whole numbers"; exit 2 ;; esac
  [ "$SHARD_N" -ge 1 ] && [ "$SHARD_I" -lt "$SHARD_N" ] || { echo "SHARD must be I/N with 0 <= I < N"; exit 2; }
fi
index=0
# Tests that use raw syscalls only exist as machine code: the official
# interpreter has no implementation of the leanc_* intrinsics.
NATIVE_ONLY="ipc net_out panic inplace store store_update identity_file send_deadline vote_record_file led_file resume_file stakes_file stop_signals follow_stakes_retry free_space read_file fetch_deadline follow_repair fetch_asking clocks inplace_tracker inplace_links worker_exit spool_unwritable store_read_error save_unreadable_log spool_writers"
# Code in which leanc must prove every runtime check away (the compile fails otherwise).
PROVEN="--proven Voter. --proven VoteGuard. --proven VoteService. --proven BlsCalls. --kernel KernelTest."
mkdir -p build/tests
pass=0
fail=0

for src in tests/*.lean; do
  index=$((index + 1))
  [ $(((index - 1) % SHARD_N)) -eq "$SHARD_I" ] || continue
  name=$(basename "$src" .lean)
  bin=build/tests/$name
  if ! $LEANC $PROVEN -I rt -I lib -I client -o "$bin" "$src" 2> build/tests/$name.err; then
    echo "FAIL  $name (does not compile)"; cat build/tests/$name.err; fail=$((fail + 1)); continue
  fi
  "$bin" > build/tests/$name.out 2> build/tests/$name.stderr
  code=$?
  # A test with tests/expected/NAME.panic must stop with that panic (exit 101), having printed NAME.txt.
  if [ -f tests/expected/$name.panic ]; then
    want=$(cat tests/expected/$name.panic)
    if [ $code -eq 101 ] && grep -qF "$want" build/tests/$name.stderr &&
       cmp -s build/tests/$name.out tests/expected/$name.txt; then
      echo "ok    $name (stopped with a panic, as it must)"; pass=$((pass + 1))
    else
      echo "FAIL  $name (expected exit 101 and \"$want\", got exit $code)"; fail=$((fail + 1))
    fi
    continue
  fi
  if [ $code -ne 0 ] || ! cmp -s build/tests/$name.out tests/expected/$name.txt; then
    echo "FAIL  $name (exit $code)"; diff build/tests/$name.out tests/expected/$name.txt | head -10
    fail=$((fail + 1)); continue
  fi
  note=""
  if [ $ORACLE -eq 1 ]; then
    case " $NATIVE_ONLY " in
    *" $name "*) note=" (native only)" ;;
    *)
      lake env lean --run "$src" > "$bin.oracle.out" 2>/dev/null
      code=$?
      if [ "$code" -ne 0 ]; then
        echo "FAIL  $name (official Lean exited $code)"
        fail=$((fail + 1)); continue
      fi
      if cmp -s "$bin.oracle.out" "tests/expected/$name.txt"; then
        note=" (official Lean agrees)"
      else
        echo "FAIL  $name (official Lean output differs from tests/expected/$name.txt)"
        fail=$((fail + 1)); continue
      fi ;;
    esac
  fi
  echo "ok    $name$note"; pass=$((pass + 1))
done

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
