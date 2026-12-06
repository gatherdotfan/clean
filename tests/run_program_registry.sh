#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
noop=tests/programs/noop.so
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Every role uses the exact same file: only its registered address varies.
check_duplicate() {
  key=$1
  shift
  code=0
  ./build/leansol run "$noop" "$@" >"$tmp/out" 2>&1 || code=$?
  if [ "$code" -ne 2 ] || ! grep -Fq -- "--program address $key is already registered" "$tmp/out"; then
    cat "$tmp/out" >&2
    exit 1
  fi
}
check_duplicate program --program "program=$noop"
check_duplicate system --program "system=$noop"
vote=Vote111111111111111111111111111111111111111
check_duplicate "$vote" --program "$vote=$noop"
check_duplicate helper --program "helper=$noop" --program "helper=$noop"
./build/leansol run "$noop" --program "first=$noop" --program "second=$noop" >"$tmp/out"
grep -Fq 'result    success' "$tmp/out"
