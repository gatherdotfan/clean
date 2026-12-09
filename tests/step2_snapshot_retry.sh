#!/bin/sh
# step2 snapshot, when a load does not go through: files a stopped load left are written over (a store, or a run's
# saved state, still stops it).
set -eu
. "$(dirname "$0")/step2_fixture.sh"
export STUB_LOG="$tmp/calls"
real_sleep=$(command -v sleep)
cat > "$tmp/bin/sleep" <<STUB
#!/bin/sh
# Skip the startup wait; end the incremental-copy watcher (60 s) at once.
case "\$1" in 20|180) exit 0 ;; 60) exit 1 ;; esac
exec $real_sleep "\$@"
STUB
cat > "$tmp/bin/setsid" <<STUB
#!/bin/sh
echo NODE >> "\$STUB_LOG"
exec $real_sleep 5
STUB
cat > "$tree/build/leansol" <<'STUB'
#!/bin/sh
set -eu
case "$2" in
  --find)
    if [ "$3" = --base ]; then exit 0; fi
    printf '%s\n' "${SOURCES:-http://first.invalid/snapshot-100-hash.tar.zst}" | sed 's/^/leansol snapshot --url /' ;;
  --url)
    echo "LOAD $3" >> "$STUB_LOG"
    case "$3" in
      *fail2*) exit 2 ;;
      *fail*) mkdir -p "$DATA/state"; : > "$DATA/state/accounts-00.bin"; exit 1 ;;
    esac
    mkdir -p "$DATA/state"; echo '{"slot":100}' > "$DATA/state/state.json" ;;
  --incremental-url|--incremental-file) exit 1 ;;
  *) exit 99 ;;
esac
STUB
chmod +x "$tmp/bin/sleep" "$tmp/bin/setsid" "$tree/build/leansol"
fresh() { rm -rf "$DATA/state" "$DATA/step2"; mkdir -p "$DATA/step2"; : > "$STUB_LOG"; }

# ---- Q003: a stopped load's files (no state.json) are written over; a store or a run's saved state is not
fresh
mkdir -p "$DATA/state"
: > "$DATA/state/accounts-00.bin"
rc=0; "$step2" snapshot > "$tmp/out" 2>&1 || rc=$?
[ "$rc" = 0 ] || { echo "Q003: a load after a stopped one returned $rc"; cat "$tmp/out"; exit 1; }
grep -F 'holds files but no state.json' "$tmp/out" >/dev/null || { echo "Q003: the leftover files are not said"; cat "$tmp/out"; exit 1; }
grep -F 'done; the store is at slot 100' "$tmp/out" >/dev/null
echo "ok    Q003: the files a stopped load left are loaded over"
for what in state.json live/bank.bin; do
  fresh
  mkdir -p "$DATA/state/live"
  echo '{"slot":90}' > "$DATA/state/$what"
  if "$step2" snapshot > "$tmp/out" 2>&1; then echo "Q003: a load went over $what"; exit 1; fi
  [ ! -s "$STUB_LOG" ] || { echo "Q003: something started over $what"; cat "$STUB_LOG"; exit 1; }
done
echo "ok    Q003: a store (state.json) or a run's saved state (live/bank.bin) still stops a load"
echo 'shell checks passed'
