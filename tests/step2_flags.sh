#!/bin/sh
# REPLAY_FLAGS and SNAPSHOT_FLAGS reach the executor's and every snapshot load's command line, are recorded
# in the run's directory, and when empty leave the command lines as they were.
set -eu
. "$(dirname "$0")/step2_fixture.sh"
export STUB_LOG="$tmp/calls"
real_sleep=$(command -v sleep)
cat > "$tmp/bin/sleep" <<STUB
#!/bin/sh
# Skip the startup waits; end the incremental-copy watcher (60 s) at once; the watcher's own interval sleeps.
case "\$1" in 20|180) exit 0 ;; 60) exit 1 ;; esac
exec $real_sleep "\$@"
STUB
# setsid: the node is a process that lives a few seconds; the executor only says how it was started.
cat > "$tmp/bin/setsid" <<STUB
#!/bin/sh
if [ "\$2" = replay ]; then shift; echo "REPLAY \$*" >> "\$STUB_LOG"; printf '<%s>' "\$@" >> "\$STUB_LOG.args"; echo >> "\$STUB_LOG.args"; exit 0; fi
echo "NODE" >> "\$STUB_LOG"
exec $real_sleep 5
STUB
cat > "$tree/build/leansol" <<'STUB'
#!/bin/sh
set -eu
case "$2" in
  --find)
    if [ "$3" = --base ]; then echo 'leansol snapshot --incremental-url http://fresh.invalid/incr'
    else echo 'leansol snapshot --url http://full.invalid/snapshot-100-hash.tar.zst'; fi ;;
  --url)
    shift; echo "LOAD $*" >> "$STUB_LOG"
    mkdir -p "$DATA/state"; echo '{"slot":100}' > "$DATA/state/state.json" ;;
  --incremental-url|--incremental-file)
    shift; echo "INCR $*" >> "$STUB_LOG"
    # (the full snapshot's source and the fresh one fail, so that all three kinds of line are seen)
    [ "$1" = --incremental-file ] || exit 1
    echo '{"slot":150}' > "$DATA/state/state.json" ;;
  *) exit 99 ;;
esac
STUB
# (the egress counter reads the interface of the default route; a test may run where there is none)
printf '%s\n' '#!/bin/sh' 'echo "default via 127.0.0.1 dev lo"' > "$tmp/bin/ip"
# (the node's metrics: none, rather than the fixture's complaint)
printf '%s\n' '#!/bin/sh' 'exit 7' > "$tmp/bin/curl"
chmod +x "$tmp/bin/sleep" "$tmp/bin/setsid" "$tmp/bin/ip" "$tmp/bin/curl" "$tree/build/leansol"
export ARCHIVE=0 EVERY=1

# ---- snapshot: the flags end each load's line (the full one and the three incremental ones), or nothing does
for flags in '--zstd libzstd --decoders 16' ''; do
  rm -rf "$DATA/state" "$DATA/step2"
  mkdir -p "$DATA/step2/incremental"
  touch "$DATA/step2/incremental/incremental-snapshot-100-120-hash.tar.zst"
  : > "$STUB_LOG"
  SNAPSHOT_FLAGS="$flags" "$step2" snapshot > "$tmp/out" 2>&1 || { echo "snapshot failed with '$flags'"; cat "$tmp/out"; exit 1; }
  grep -F 'done; the store is at slot 150' "$tmp/out" >/dev/null
  [ "$(cat "$DATA/step2/snapshot-flags")" = "$flags" ] || { echo "snapshot-flags is not '$flags'"; exit 1; }
  want_load="LOAD --url http://full.invalid/snapshot-100-hash.tar.zst --accounts $DATA/state --workers 16 --nodes 127.0.0.1:9184${flags:+ $flags}"
  [ "$(grep '^LOAD ' "$STUB_LOG")" = "$want_load" ] || { echo "full load: $(grep '^LOAD ' "$STUB_LOG")"; exit 1; }
  [ "$(grep -c '^INCR ' "$STUB_LOG")" = 3 ] || { echo "not three incremental loads"; cat "$STUB_LOG"; exit 1; }
  grep '^INCR ' "$STUB_LOG" | while IFS= read -r line; do
    case "$line" in
      *"--nodes 127.0.0.1:9184${flags:+ $flags}") ;;
      *) echo "incremental load: $line"; exit 1 ;;
    esac
  done
  if [ -n "$flags" ]; then grep -F "with $flags" "$DATA/step2/watch.log" >/dev/null; fi
done

# ---- run: the flags end the executor's line, after the script's own, and are recorded
for flags in '--worker-spin-us 0 --blake3 native --store-hints' ''; do
  rm -rf "$DATA/step2"
  mkdir -p "$DATA/step2"
  : > "$STUB_LOG"
  rc=0; WORKERS=7 REPLAY_FLAGS="$flags" "$step2" run > "$tmp/out" 2>&1 || rc=$?
  # (the stub executor exits at once, so the watcher stops at its first sample)
  [ "$rc" = 2 ] || { echo "run returned $rc with '$flags'"; cat "$tmp/out"; exit 1; }
  want="REPLAY replay --state $DATA/state --blocks $DATA/spool --live --node 127.0.0.1:9184 --workers 7 --timing${flags:+ $flags}"
  [ "$(grep '^REPLAY ' "$STUB_LOG")" = "$want" ] || { echo "executor: $(grep '^REPLAY ' "$STUB_LOG")"; exit 1; }
  [ "$(cat "$DATA/step2/replay-flags")" = "$flags" ] || { echo "replay-flags is not '$flags'"; exit 1; }
  [ "$(cat "$DATA/step2/workers")" = 7 ]
  if [ -n "$flags" ]; then grep -F "executor with 7 workers, TIMING=1, $flags" "$DATA/step2/watch.log" >/dev/null; fi
done

# ---- D006: flags over several lines all reach the executor, each line's words checked; Q050: the archive's
# directory, under a $DATA holding spaces, is one argument
rm -rf "$DATA/step2"
mkdir -p "$DATA/step2"
: > "$STUB_LOG"; : > "$STUB_LOG.args"
rc=0; ARCHIVE=1 FETCHERS=96 REPLAY_FLAGS='--store-hints
--lattice-deltas' "$step2" run > "$tmp/out" 2>&1 || rc=$?
[ "$rc" = 2 ] || { echo "run returned $rc with flags over two lines"; cat "$tmp/out"; exit 1; }
want="<replay><--state><$DATA/state><--blocks><$DATA/spool><--live><--node><127.0.0.1:9184><--workers><8><--fetchers><96><--timing><--keep-blocks><$DATA/step2/blocks><--store-hints><--lattice-deltas>"
[ "$(cat "$STUB_LOG.args")" = "$want" ] || { echo "executor's arguments:"; cat "$STUB_LOG.args"; echo "wanted:"; echo "$want"; exit 1; }
rm -rf "$DATA/step2"; mkdir -p "$DATA/step2"; : > "$STUB_LOG"
if REPLAY_FLAGS='--store-hints
--workers 3' "$step2" run > "$tmp/out" 2>&1; then echo "run accepted --workers on a second line"; exit 1; fi
grep -F 'REPLAY_FLAGS may not give --workers' "$tmp/out" >/dev/null && [ ! -s "$STUB_LOG" ] || { cat "$tmp/out"; exit 1; }
echo "ok    D006, Q050: every line's flags, checked; the archive directory one argument"

# ---- what the script gives itself is refused, before anything starts; and so is what only a shell would make
# sense of (the flags are split at whitespace, nothing more): quotes, a backslash, a $ or a backtick
for bad in 'REPLAY_FLAGS=--workers 3' 'REPLAY_FLAGS=--blake3 native --state /elsewhere' 'SNAPSHOT_FLAGS=--accounts /elsewhere' \
    "REPLAY_FLAGS=--worker-spin-us '0'" 'REPLAY_FLAGS=--genesis "/a b/genesis.bin"' 'REPLAY_FLAGS=--genesis /a\ b/genesis.bin' \
    'REPLAY_FLAGS=--account-cache $GB' 'REPLAY_FLAGS=--warm `echo 5`' "SNAPSHOT_FLAGS=--zstd 'libzstd'" \
    'SNAPSHOT_FLAGS=--decoders "16"' 'SNAPSHOT_FLAGS=--decoders $N'; do
  rm -rf "$DATA/step2" "$DATA/state"
  mkdir -p "$DATA/step2" "$DATA/state"
  echo '{"slot":100}' > "$DATA/state/state.json"
  : > "$STUB_LOG"
  cmd=run
  case "$bad" in SNAPSHOT*) cmd=snapshot; rm -rf "$DATA/state" ;; esac
  if env "$bad" "$step2" $cmd > "$tmp/out" 2>&1; then echo "$cmd accepted $bad"; exit 1; fi
  case "$bad" in
    *[\'\"\\\$\`]*) want='may not hold quotes, backslashes, $ or backticks' ;;
    *) want='may not give' ;;
  esac
  grep -F "$want" "$tmp/out" >/dev/null || { echo "$cmd with $bad does not say '$want':"; cat "$tmp/out"; exit 1; }
  [ ! -s "$STUB_LOG" ] || { echo "$cmd started something with $bad"; cat "$STUB_LOG"; exit 1; }
done

# ---- a run whose own files cannot be written starts nothing: t0 (the watcher's start), then node.pid (a node
# that could be neither watched nor stopped)
for unwritable in t0 node.pid; do
  rm -rf "$DATA/step2" "$DATA/state"
  mkdir -p "$DATA/step2/$unwritable" "$DATA/state"
  echo '{"slot":100}' > "$DATA/state/state.json"
  : > "$STUB_LOG"
  if "$step2" run > "$tmp/out" 2>&1; then echo "run went on with $unwritable unwritable"; cat "$tmp/out"; exit 1; fi
  case $unwritable in
    t0) grep -F "cannot write the run's files" "$tmp/out" >/dev/null || { cat "$tmp/out"; exit 1; }
        [ ! -s "$STUB_LOG" ] || { echo "run started something with t0 unwritable"; cat "$STUB_LOG"; exit 1; } ;;
    node.pid) grep -F "cannot write $DATA/step2/node.pid: the node is stopped" "$tmp/out" >/dev/null || { cat "$tmp/out"; exit 1; }
        ! grep '^REPLAY ' "$STUB_LOG" || { echo "run started the executor with node.pid unwritable"; exit 1; } ;;
  esac
done

# ---- procs.log: each process's memory, its own, of files mapped, of shared memory (RssShmem) and its own shared
# out (Pss_Anon), for the executor's main process, each worker and the workers together (on Linux only: /proc)
# Q046: the roles are those the executor wrote down in STATE/replay/children (a signature checker first, as replay
# starts them), not guessed from the order its children started in; a list of another executor's is not used
if [ -r /proc/self/smaps_rollup ]; then
  $real_sleep 30 &
  checker=$!
  $real_sleep 30 &
  worker=$!
  RUN="$tmp/procs" STATE="$tmp/procs-state" KIDS="$checker $worker" REAL_SLEEP=$real_sleep bash -c '
    set -eu
    eval "$(sed -n "/^proc_raw() {/,/^}/p; /^child_roles() {/,/^}/p; /^machine_raw() {/,/^}/p; /^machine_sample() {/,/^}/p" "$1")"
    DEVICES="" CLK_TCK=100 OWN_REPLAY=$$
    running() { kill -0 "$1" 2>/dev/null; }
    pgrep() { printf "%s\n" $KIDS; }
    children_by_start() { printf "%s\n" $KIDS; }
    mkdir -p "$RUN" "$STATE/replay"
    set -- $KIDS
    printf "%s\n" "main $$" "$1 s0" "999999999 s1" "$2 w0" > "$STATE/replay/children"
    machine_sample; "$REAL_SLEEP" 1.2; machine_sample
    printf "%s\n" "main 1" "$1 w0" > "$STATE/replay/children"
    child_roles $$ > "$RUN/stale"' _ "$step2"
  kill "$checker" "$worker" 2>/dev/null || true
  procs="$tmp/procs/procs.log"
  [ "$(head -n 1 "$procs")" = "time role pid %cpu majflt/s %io_wait %runq_wait rss_own_MB rss_files_MB rss_shmem_MB pss_own_MB" ] \
    || { echo "procs.log header:"; head -n 1 "$procs"; exit 1; }
  for role in main s0 w0 'workers(1)' 'checkers(1)'; do
    awk -v r="$role" '$2 == r && NF == 11 && $10 ~ /^(-|[0-9]+)$/ && $11 ~ /^[0-9]+$/ {ok = 1} END {exit !ok}' "$procs" \
      || { echo "procs.log has no 11-column line for $role:"; cat "$procs"; exit 1; }
  done
  awk -v c="$checker" -v w="$worker" '($2 == "s0" && $3 != c) || ($2 == "w0" && $3 != w) || $2 == "s1" {bad = 1} END {exit bad}' "$procs" \
    || { echo "Q046: roles not as written down:"; cat "$procs"; exit 1; }
  grep -F 'busiest w0' "$tmp/procs/machine.last" >/dev/null && grep -F '1 signature checkers' "$tmp/procs/machine.last" >/dev/null \
    || { echo "Q046: machine.last:"; cat "$tmp/procs/machine.last"; exit 1; }
  [ "$(cat "$tmp/procs/stale")" = "$(printf '%s\n' "$checker c0" "$worker c1")" ] \
    || { echo "Q046: another executor's list was used:"; cat "$tmp/procs/stale"; exit 1; }
  echo "ok    Q046: processes sampled by the roles the executor wrote down"
else
  echo "(no /proc/self/smaps_rollup here: procs.log's memory columns not checked)"
fi
echo 'shell checks passed'
