#!/usr/bin/env bash
# Run status against a local slot-query stand-in, with and without optional logs.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export AGAVE="$work/unused" AGAVE_SRC="$work/unused" DATA="$work/data"
source deploy/local/cluster.sh stop
in_ns() {
  [[ $1 == curl ]] || return 99
  case $reply in
    slot) echo '{"result":520}' ;;
    unavailable) return 7 ;;
    error) echo '{"error":{"code":1}}' ;;
  esac
}
reply=slot
if ! cmd_status >"$work/messages"; then
  echo 'FAIL  a successful slot query required an optional vote log'
  exit 1
fi
grep -q 'agave finalized slot: 520' "$work/messages"
echo 'root 500' > "$DATA/run/vote.log"
for reply in unavailable error; do
  if cmd_status >"$work/messages" 2>&1; then
    echo "FAIL  the vote log masked a failed slot query ($reply)"
    exit 1
  fi
  grep -q 'cannot read the finalized slot' "$work/messages"
  grep -q 'vote: root 500' "$work/messages"
done
echo 'shell checks passed'
