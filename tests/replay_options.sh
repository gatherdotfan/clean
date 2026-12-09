#!/bin/sh
# Keep the replay parser's exit status, stdout and stderr byte-for-byte compatible.
set -eu
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
expected=tests/expected/replay_options

capture() {
  name=$1
  shift
  code=0
  build/leansol replay "$@" >"$work/stdout" 2>"$work/stderr" || code=$?
  printf '%s exit %s\nstdout\n' "$name" "$code"
  cat "$work/stdout"
  printf 'stderr\n'
  cat "$work/stderr"
}
{
  capture help --help
  capture dispatch --dispatch 16
  capture spin --worker-spin-us invalid
  capture cache --program-cache invalid
  capture sharedmost --shared-code-most 0
  capture blake3 --blake3 invalid
  capture giveback --give-back invalid
  capture unknown --unknown value
  printf 'end\n'
} >"$work/actual"

# Help is also included in two of the diagnostics. Store its exact bytes once.
while IFS= read -r line; do
  case "$line" in
    @usage@) cat "$expected/help.txt" ;;
    *) printf '%s\n' "$line" ;;
  esac
done <"$expected/results.txt" >"$work/expected"
diff -u "$work/expected" "$work/actual"
