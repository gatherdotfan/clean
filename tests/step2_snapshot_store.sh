#!/bin/sh
set -eu
. "$(dirname "$0")/step2_fixture.sh"
export STUB_LOG="$tmp/calls"
cat > "$tmp/bin/sleep" <<'STUB'
#!/bin/sh
# Skip startup waits and end the background copy watcher without any request.
[ "$1" != 60 ]
STUB
cat > "$tmp/bin/setsid" <<'STUB'
#!/bin/sh
echo START >> "$STUB_LOG"
STUB
chmod +x "$tmp/bin/sleep"
cat > "$tree/build/leansol" <<'STUB'
#!/bin/sh
set -eu
case "$2" in
  --find)
    if [ "$3" = --base ]; then
      echo DISCOVER >> "$STUB_LOG"
      echo 'leansol snapshot --incremental-url http://fresh.invalid/incr'
    else
      echo 'slot 100'
      echo 'leansol snapshot --url http://full.invalid/snapshot-100-hash.tar.zst --url http://mirror.invalid/snapshot-100-hash.tar.zst'
      echo 'leansol snapshot --url http://full.invalid/snapshot-100-hash.tar.zst'
      echo 'leansol snapshot --url http://mirror.invalid/snapshot-100-hash.tar.zst'
      echo 'slot 99'
      echo 'leansol snapshot --url http://older.invalid/snapshot-99-hash.tar.zst'
    fi
    ;;
  --url)
    [ "$4" = --url ] && [ "$5" = http://mirror.invalid/snapshot-100-hash.tar.zst ] && [ "$6" = --accounts ] || exit 98
    mkdir -p "$DATA/state"
    case "$CASE" in
      missing) ;;
      empty) echo '{}' > "$DATA/state/state.json" ;;
      *) echo '{"slot":100}' > "$DATA/state/state.json" ;;
    esac
    ;;
  --incremental-*)
    if [ "$2" = --incremental-file ]; then source=copy
    elif [ "$3" = http://full.invalid ]; then source=full
    else source=fresh; fi
    echo "$source" >> "$STUB_LOG"
    case "$CASE" in
      "$source") rm -f "$DATA/state/state.json"; exit 2 ;;
      success-missing) rm -f "$DATA/state/state.json"; exit 0 ;;
      success-empty) echo '{}' > "$DATA/state/state.json"; exit 0 ;;
      success) echo '{"slot":150}' > "$DATA/state/state.json"; exit 0 ;;
      *) exit 1 ;;
    esac
    ;;
  *) exit 99 ;;
esac
STUB
for CASE in full fresh copy missing empty success-missing success-empty intact success; do
  export CASE
  rm -rf "$DATA/state"
  mkdir -p "$DATA/step2/incremental"
  touch "$DATA/step2/incremental/incremental-snapshot-100-120-hash.tar.zst" \
    "$DATA/step2/incremental/incremental-snapshot-100-110-hash.tar.zst"
  : > "$STUB_LOG"
  rc=0; "$step2" snapshot > "$tmp/out" 2>&1 || rc=$?
  case "$CASE" in
    full|fresh|copy)
      [ "$rc" = 2 ] || { echo "lost store at $CASE: snapshot returned $rc"; cat "$tmp/out"; exit 1; }
      actual=$(grep -E '^(full|DISCOVER|fresh|copy)$' "$STUB_LOG" | paste -sd ' ' -)
      case "$CASE" in full) want=full ;; fresh) want='full DISCOVER fresh' ;; copy) want='full DISCOVER fresh copy' ;; esac
      [ "$actual" = "$want" ] || { echo "tried another source after losing the store: $actual"; exit 1; }
      ;;
    missing|empty|success-missing|success-empty)
      [ "$rc" != 0 ] || { echo "snapshot reported success without a slot: $CASE"; cat "$tmp/out"; exit 1; }
      ;;
    intact)
      [ "$rc" = 0 ] && grep -F 'store stays at that full snapshot' "$tmp/out" >/dev/null
      grep -F 'done; the store is at slot 100' "$tmp/out" >/dev/null
      continue ;;
    success)
      [ "$rc" = 0 ] && grep -F 'done; the store is at slot 150' "$tmp/out" >/dev/null
      continue ;;
  esac
  if grep -Eq 'store stays at that full snapshot|done; the store is at slot' "$tmp/out"; then cat "$tmp/out"; exit 1; fi
done
rm -f "$DATA/state/state.json"
touch "$DATA/state/orphan"
: > "$STUB_LOG"
if "$step2" run > "$tmp/out" 2>&1; then echo 'run accepted a directory without state.json'; exit 1; fi
grep -F 'state.json' "$tmp/out" >/dev/null
[ ! -s "$STUB_LOG" ]
echo 'shell checks passed'
