#!/usr/bin/env bash
# Stub every transfer. Exercise mixed and successful batches without a cluster or keys.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export AGAVE="$work/unused" AGAVE_SRC="$work/unused" DATA="$work/data"
source deploy/local/cluster.sh stop
pubkey() { echo local-recipient; }
in_ns() {
  [[ $1 == "$AGAVE/solana" && $4 == transfer ]] || return 99
  echo "${10}" >> "$work/calls"
  if [[ ${10} == 0.01 && $mode == mixed ]]; then
    echo 'Error: mock transfer failed'
    return 9
  fi
  echo 'Signature: mock success'
}
mode=mixed
if cmd_transfer >"$work/messages"; then
  echo 'FAIL  a successful fifth transfer masked the failed first transfer'
  exit 1
fi
[[ $(wc -l < "$work/calls") == 5 ]]
[[ $(grep -c 'Signature: mock success' "$work/messages") == 4 ]]
grep -q 'Error: mock transfer failed' "$work/messages"
mode=success
: > "$work/calls"
cmd_transfer >"$work/messages"
[[ $(wc -l < "$work/calls") == 5 ]]
[[ $(grep -c 'Signature: mock success' "$work/messages") == 5 ]]
echo 'shell checks passed'
