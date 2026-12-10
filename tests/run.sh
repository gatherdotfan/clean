#!/bin/sh
# Compiles every tests/*.lean with leanc, runs it, and compares the output
# with tests/expected/. The expected files were produced by the official
# Lean toolchain, so a pass means leanc agrees with the reference
# implementation on that program.
#
#   tests/run.sh            run the suite (needs only build/leanc)
#   tests/run.sh --oracle   additionally re-run each test under the official
#                           toolchain (needs `lake` on PATH) and compare
#   SHARD=I/N tests/run.sh  only the Ith of N parts of equal time (0 <= I < N): CI splits
#                           the slow --oracle run over N jobs this way
#   LEANC_FLAGS=--regalloc tests/run.sh   compile every test with these leanc options too
set -u
cd "$(dirname "$0")/.."
LEANC=${LEANC:-build/leanc}
LEANC_FLAGS=${LEANC_FLAGS:-}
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
# The tests of this shard: each test, the slowest first, goes to the shard with the least time so far, by the
# seconds tests/oracle_seconds.txt gives it under --oracle (20 for one it does not list), so that no shard waits
# on two slow tests while another has none.
SHARD_TESTS=$(for src in tests/*.lean; do basename "$src" .lean; done |
  LC_ALL=C awk 'NR == FNR { s[$1] = $2; next } { print (($1 in s) ? s[$1] : 20), $1 }' tests/oracle_seconds.txt - |
  LC_ALL=C sort -k1,1nr -k2,2 |
  awk -v n="$SHARD_N" -v i="$SHARD_I" '{ b = 0; for (k = 1; k < n; k++) if (load[k] < load[b]) b = k; load[b] += $1; if (b == i) print $2 }')
# Tests that use raw syscalls only exist as machine code: the official
# interpreter has no implementation of the leanc_* intrinsics.
NATIVE_ONLY="ipc save_slices log_grow store_record_bound store_find block_sampler net_out panic inplace store store_update identity_file send_deadline vote_record_file led_file resume_file stakes_file stop_signals follow_stakes_retry free_space read_file fetch_deadline follow_repair fetch_asking clocks inplace_tracker inplace_links worker_exit spool_unwritable store_read_error save_unreadable_log spool_writers fetch_range fetch_tail fetch_responders block_http block_sample repair_responder repair_highest follow_delayed_parent follow_link_generation gossip_malformed_metrics block_identity_fields worker_loads worker_missing turn_read_ahead account_cache hash_message_direct alloc_classes give_back field6 wake certs_aside fe25519 ed25519_points zstd_native recent_layers turn_workers stakes_cache epoch_turn_rules blake3_native ring_hostile snapshot_status_line drop_block_keep reopen_cut shared_code warm_programs warm_code"
# Code in which leanc must prove every runtime check away (the compile fails otherwise).
PROVEN="--proven Voter. --proven VoteGuard. --proven VoteService. --proven BlsCalls. --kernel KernelTest."
# If the program's expected output is an exact suffix, check whether everything before it
# is a Lean warning, including its indented details, hints and notes. Return the line count.
warning_prefix() {
  lines=$(( $(wc -l < "$1") - $(wc -l < "$2") ))
  [ "$lines" -gt 0 ] || return 1
  tail -n +"$((lines + 1))" "$1" | cmp -s - "$2" || return 1
  head -n "$lines" "$1" | awk '
    /^.*\.lean:[0-9]+:[0-9]+(-[0-9]+:[0-9]+)?: warning(\([^)]*\))?:/ { seen=1; next }
    seen && (/^$/ || /^[[:space:]]/ || /^(Hint|Note): /) { next }
    { bad=1 }
    END { exit !(seen && !bad) }' || return 1
  echo "$lines"
}

mkdir -p build/tests
pass=0
fail=0

for src in tests/*.lean; do
  name=$(basename "$src" .lean)
  case " $(echo $SHARD_TESTS) " in *" $name "*) ;; *) continue ;; esac
  bin=build/tests/$name
  if ! $LEANC $LEANC_FLAGS $PROVEN -I rt -I lib -I client -o "$bin" "$src" 2> build/tests/$name.err; then
    echo "FAIL  $name (does not compile)"; cat build/tests/$name.err; fail=$((fail + 1)); continue
  fi
  # `lean --run` prints official Lean's warnings with the program's output, so a test must have none: leanc
  # gives the unused variables linter's (tests/leanc_checks.sh)
  if grep -q "^$src:[0-9]*:[0-9]*: warning:" build/tests/$name.err; then
    echo "FAIL  $name (leanc warns about it, and official Lean would print the warning with the output)"
    grep "^$src:" build/tests/$name.err; fail=$((fail + 1)); continue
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
      lake env lean --run "$src" > "$bin.oracle.out" 2> "$bin.oracle.stderr"
      code=$?
      if [ "$code" -ne 0 ]; then
        echo "FAIL  $name (official Lean exited $code)"
        # Compiler diagnostics can be on stdout, process errors on stderr.
        cat "$bin.oracle.stderr" "$bin.oracle.out" | head -n 20
        fail=$((fail + 1)); continue
      fi
      if cmp -s "$bin.oracle.out" "tests/expected/$name.txt"; then
        note=" (official Lean agrees)"
      else
        if lines=$(warning_prefix "$bin.oracle.out" "tests/expected/$name.txt"); then
          echo "FAIL  $name (official Lean printed warnings)"
          head -n "$lines" "$bin.oracle.out"
        else
          echo "FAIL  $name (official Lean output differs from tests/expected/$name.txt)"
        fi
        fail=$((fail + 1)); continue
      fi ;;
    esac
  fi
  echo "ok    $name$note"; pass=$((pass + 1))
done

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
