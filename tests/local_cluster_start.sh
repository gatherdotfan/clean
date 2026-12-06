#!/usr/bin/env bash
# A launch that exits at once must not leave a PID file or a success message.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export AGAVE="$work/unused" AGAVE_SRC="$work/unused" DATA="$work/data"
mkdir "$work/bin"
cat > "$work/bin/setsid" <<'STUB'
#!/bin/sh
case "$LAUNCH" in
  fail) exit 17 ;;
  running) exec sleep 4 ;;
esac
STUB
chmod +x "$work/bin/setsid"
export PATH="$work/bin:$PATH"
if LAUNCH=fail deploy/local/cluster.sh replay >"$work/messages" 2>&1; then
  echo 'FAIL  replay reported success after its launcher exited 17'
  exit 1
else
  code=$?
fi
[[ $code == 17 && ! -e $DATA/run/replay.pid ]]
grep -q 'replay exited during startup' "$work/messages"
LAUNCH=running deploy/local/cluster.sh replay >"$work/messages" 2>&1
[[ -s $DATA/run/replay.pid ]]
grep -q 'replay started' "$work/messages"
echo 'shell checks passed'
