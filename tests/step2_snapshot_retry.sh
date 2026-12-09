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

# ---- Q004: a source that fails, the next is tried (each from its own slot); a store that cannot be put in
# place (exit 2) ends it at once; every source failing ends it with the last one's code
fresh
SOURCES="http://fail.invalid/snapshot-90-hash.tar.zst
http://good.invalid/snapshot-100-hash.tar.zst" "$step2" snapshot > "$tmp/out" 2>&1 || { echo "Q004: the second source was not tried"; cat "$tmp/out"; cat "$STUB_LOG"; exit 1; }
[ "$(grep -c '^LOAD ' "$STUB_LOG")" = 2 ] || { echo "Q004: not two loads"; cat "$STUB_LOG"; exit 1; }
grep -F 'the load from http://fail.invalid/snapshot-90-hash.tar.zst failed (exit code 1)' "$tmp/out" >/dev/null
grep -F 'done; the store is at slot 100' "$tmp/out" >/dev/null
echo "ok    Q004: the first source fails, the second loads"
fresh
rc=0; SOURCES="http://fail2.invalid/snapshot-100-hash.tar.zst
http://good.invalid/snapshot-100-hash.tar.zst" "$step2" snapshot > "$tmp/out" 2>&1 || rc=$?
[ "$rc" = 2 ] && [ "$(grep -c '^LOAD ' "$STUB_LOG")" = 1 ] || { echo "Q004: exit 2 went on to another source ($rc)"; cat "$STUB_LOG"; exit 1; }
fresh
rc=0; SOURCES="http://fail.invalid/a/snapshot-100-hash.tar.zst
http://fail.invalid/b/snapshot-100-hash.tar.zst" "$step2" snapshot > "$tmp/out" 2>&1 || rc=$?
[ "$rc" = 1 ] && [ "$(grep -c '^LOAD ' "$STUB_LOG")" = 2 ] || { echo "Q004: every source failing ($rc)"; cat "$STUB_LOG"; exit 1; }
! grep -E 'done; the store' "$tmp/out" >/dev/null
echo "ok    Q004: exit 2 ends the load at once; every source failing ends it with the last one's code"

# ---- Q013: while the full snapshot loads, only the newest copy of an incremental on its base is kept (three
# copies made one after another, and an older one of another base, which stays)
mkdir -p "$tmp/q013/incremental"
touch "$tmp/q013/incremental/incremental-snapshot-90-95-hash.tar.zst"
RUN="$tmp/q013" bash -c '
  set -u
  eval "$(sed -n "/^watch_incremental() {/,/^}/p; /^newest_copy() {/,/^}/p; /^incremental_copy() {/,/^}/p; /^offered_incrementals() {/,/^}/p" "$1")"
  BIN=fixture METRICS=offline INCR_COPY_EVERY=0 n=0
  sleep() { n=$((n + 1)); [ "$n" -le 3 ]; }
  fixture() { echo "leansol snapshot --incremental-url http://fixture.invalid/incremental-snapshot-100-$((100 + n))-hash.tar.zst"; }
  curl() { while [ "$1" != -o ]; do shift; done; printf "\050\265\057\375copy" > "$2"; }
  say() { :; }
  watch_incremental 100' _ "$step2"
kept=$(cd "$tmp/q013/incremental" && ls | paste -sd ' ' -)
[ "$kept" = "incremental-snapshot-100-103-hash.tar.zst incremental-snapshot-90-95-hash.tar.zst" ] \
  || { echo "Q013: kept $kept"; exit 1; }
echo "ok    Q013: three copies made, the newest kept (and another base's left alone)"

# ---- Q039: of the incrementals offered on the base, the newest is copied, whatever order they come in, and one
# no newer than the copy kept is not; if one source of it fails, the next. Q038: a redirect is followed (unfollowed,
# curl would exit 0 with its empty body), and a copy that is not a whole archive the loader reads (not Zstandard,
# or --peek failing) is not kept: the copy kept before stays until one is
mkdir -p "$tmp/q038/incremental"
printf '\050\265\057\375736' > "$tmp/q038/incremental/incremental-snapshot-520-736-A.tar.zst"
RUN="$tmp/q038" bash -c '
  set -u
  eval "$(sed -n "/^watch_incremental() {/,/^}/p; /^newest_copy() {/,/^}/p; /^incremental_copy() {/,/^}/p; /^offered_incrementals() {/,/^}/p" "$1")"
  BIN=fixture METRICS=offline INCR_COPY_EVERY=0 n=0
  sleep() { ls "$RUN/incremental" > "$RUN/after-$n"; n=$((n + 1)); [ "$n" -le 4 ]; }
  offer() { echo "leansol snapshot --incremental-url $1"; }
  fixture() {
    case "$2" in
      --find)
        case $n in
          1) offer http://a.invalid/incremental-snapshot-520-736-A.tar.zst
             offer http://b.invalid/r/incremental-snapshot-520-956-B.tar.zst
             offer http://c.invalid/incremental-snapshot-999-2000-C.tar.zst ;;
          2) offer http://a.invalid/incremental-snapshot-520-1200-D.tar.zst
             offer http://a.invalid/incremental-snapshot-520-736-A.tar.zst ;;
          3) offer http://a.invalid/incremental-snapshot-520-1300-E.tar.zst ;;
          4) offer http://dead.invalid/incremental-snapshot-520-1400-F.tar.zst
             offer "http://a.invalid/incremental-snapshot-520-1400-F.tar.zst?download=1" ;;
        esac ;;
      --incremental-file)
        case "$3" in *-1300-*) echo "result       FAILED: the archive has no version file"; return 1 ;; esac ;;
    esac
  }
  curl() {
    local o="" url="" follow=""
    while [ $# -gt 0 ]; do case "$1" in -o) o=$2; shift ;; -*L*) follow=1 ;; http*) url=$1 ;; esac; shift; done
    echo "$url" >> "$RUN/fetched"
    case "$url" in
      *dead*) return 22 ;;
      */r/*) if [ -z "$follow" ]; then : > "$o"; return 0; fi ;;
      *-1200-*) printf "<html>moved</html>" > "$o"; return 0 ;;
    esac
    s=${url##*/incremental-snapshot-520-}
    printf "\050\265\057\375%s" "${s%%-*}" > "$o"
  }
  say() { echo "$*" >> "$RUN/said"; }
  watch_incremental 520' _ "$step2"
q=$tmp/q038
fetched=$(sed 's|^http://||; s|/.*-520-\([0-9]*\)-.*|:\1|' "$q/fetched" | paste -sd ' ' -)
[ "$fetched" = "b.invalid:956 a.invalid:1200 a.invalid:1300 dead.invalid:1400 a.invalid:1400" ] \
  || { echo "Q039: fetched $fetched"; cat "$q/fetched"; exit 1; }
for after in 1 2 3; do
  [ "$(cat "$q/after-$after")" = incremental-snapshot-520-956-B.tar.zst ] || { echo "Q038: after poll $after: $(cat "$q/after-$after")"; exit 1; }
done
[ "$(ls "$q/incremental")" = incremental-snapshot-520-1400-F.tar.zst ] && [ "$(tail -c +5 "$q/incremental/incremental-snapshot-520-1400-F.tar.zst")" = 1400 ] \
  || { echo "Q038: kept at the end: $(ls -A "$q/incremental")"; exit 1; }
grep -F 'no copy of incremental-snapshot-520-1200-D.tar.zst' "$q/said" | grep -F 'not a Zstandard archive' >/dev/null &&
  grep -F 'no copy of incremental-snapshot-520-1300-E.tar.zst' "$q/said" | grep -F 'the loader cannot read it' >/dev/null \
  || { echo "Q038: what was said:"; cat "$q/said"; exit 1; }
echo "ok    Q039: the newest offered is copied, whatever the order, and the next source of it when one fails"
echo "ok    Q038: a redirect is followed; a copy not whole is not kept, and the one before stays until one is"

# ---- the same, from discovery as it says incrementals now: notes without a command line, then a block per hash of
# the base, the newest first and each archive's mirrors together, indented, a URL with a query; the copy is named
# without it. (And from the older lines, one a source, in the order the sources came: the Q039 case above.)
mkdir -p "$tmp/qnew/incremental"
RUN="$tmp/qnew" bash -c '
  set -u
  eval "$(sed -n "/^watch_incremental() {/,/^}/p; /^newest_copy() {/,/^}/p; /^incremental_copy() {/,/^}/p; /^offered_incrementals() {/,/^}/p" "$1")"
  BIN=fixture METRICS=offline INCR_COPY_EVERY=0 n=0
  sleep() { n=$((n + 1)); [ "$n" -le 1 ]; }
  fixture() {
    case "$2" in
      --find) cat <<"FIND"
snapshot 520 from 10.0.0.1:8899 (fastest)
    and the incremental of slot 956 on it (12 slots ago), 1.0 MiB
snapshot 520 from 10.0.0.2:8899
    and the incremental of slot 736 on it (232 slots ago), 1.0 MiB
incremental snapshots on it that these serve, the newest first, each from every source that serves it:
slot 956 (12 slots ago) · hash B · 1.0 MiB:
  leansol snapshot --incremental-url http://10.0.0.1:8899/incremental-snapshot-520-956-B.tar.zst?download=1
  leansol snapshot --incremental-url http://10.0.0.3:8899/incremental-snapshot-520-956-B.tar.zst
slot 736 (232 slots ago) · hash A · 1.0 MiB:
  leansol snapshot --incremental-url http://10.0.0.2:8899/incremental-snapshot-520-736-A.tar.zst
FIND
        ;;
    esac
  }
  curl() {
    local o="" url=""
    while [ $# -gt 0 ]; do case "$1" in -o) o=$2; shift ;; http*) url=$1 ;; esac; shift; done
    echo "$url" >> "$RUN/fetched"
    case "$url" in *10.0.0.1*) return 22 ;; esac
    printf "\050\265\057\375%s" "$url" > "$o"
  }
  say() { echo "$*" >> "$RUN/said"; }
  watch_incremental 520' _ "$step2"
q=$tmp/qnew
[ "$(cat "$q/fetched")" = "$(printf '%s\n' 'http://10.0.0.1:8899/incremental-snapshot-520-956-B.tar.zst?download=1' \
    'http://10.0.0.3:8899/incremental-snapshot-520-956-B.tar.zst')" ] || { echo "new format: fetched"; cat "$q/fetched"; exit 1; }
[ "$(ls -A "$q/incremental")" = incremental-snapshot-520-956-B.tar.zst ] || { echo "new format: kept $(ls -A "$q/incremental")"; exit 1; }
echo "ok    the newest incremental copied from discovery's blocks, a query-bearing URL's copy named without it"
echo 'shell checks passed'
