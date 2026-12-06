#!/usr/bin/env bash
# Exercise the local launcher's command builders with disposable data directories.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export AGAVE="$work/unused" AGAVE_SRC="$work/unused"
launcher="$PWD/deploy/local/cluster.sh"

ring_arg() (
  export DATA=$1
  # Load the launcher's functions. An empty run directory has nothing to stop.
  source "$launcher" stop
  started() {
    while (($# >= 2)); do
      if [[ $1 == --transactions ]]; then
        printf '%s\n' "$2"
        return
      fi
      shift
    done
    return 1
  }
  "cmd_$2"
)
first=$(ring_arg "$work/first cluster" node)
second=$(ring_arg "$work/second cluster" node)
[[ -n $first && -n $second && $first != "$second" ]] || { echo 'FAIL  independent DATA directories use the same transaction ring'; exit 1; }
[[ $(ring_arg "$work/first cluster" replay) == "$first" ]]
[[ $(ring_arg "$work/second cluster" replay) == "$second" ]]
trap 'rm -f -- "$first" "$second"; rm -rf "$work"' EXIT
printf 'first' > "$first"
printf 'second' > "$second"
DATA="$work/first cluster" bash "$launcher" stop
if [[ -e $first || $(cat "$second") != second ]]; then
  echo 'stop must remove only its own transaction ring'
  exit 1
fi
DATA="$work/first cluster" bash "$launcher" stop
echo 'shell checks passed'
