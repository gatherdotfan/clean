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

# A bare account is a reference to a registered program, or to a runtime builtin.
code=0
./build/leansol run "$noop" --account missing >"$tmp/out" 2>&1 || code=$?
if [ "$code" -ne 2 ] || ! grep -Fq "account 'missing' must name a loaded program or runtime builtin" "$tmp/out"; then
  cat "$tmp/out" >&2
  exit 1
fi
./build/leansol run "$noop" --program "helper=$noop" --account helper --account program --account system >"$tmp/out"
grep -Fq 'result    success' "$tmp/out"

# Read the vote builtin as an account: its address, native owner and executable flag.
./build/leansol run tests/programs/sysvar_probe.so --data 01 --account "$vote" >"$tmp/out"
grep -Fq 'result    success' "$tmp/out"
grep -Fq "$vote" "$tmp/out"
grep -Fq 'NativeLoader1111111111111111111111111111111' "$tmp/out"
grep -Fq '1 lamports, 12 bytes, executable true' "$tmp/out"
