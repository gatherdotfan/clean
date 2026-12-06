#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# An invalid ID is an argument error even before the file can be read.
for id in system 11111111111111111111111111111111 program; do
  code=0
  ./build/leansol run "$tmp/missing.so" --program-id "$id" >"$tmp/out" 2>&1 || code=$?
  if [ "$code" -ne 2 ] || ! grep -Fq -- "--program-id $id must name an address" "$tmp/out"; then
    cat "$tmp/out" >&2
    exit 1
  fi
done
./build/leansol run tests/programs/noop.so --program-id local-demo >"$tmp/out"
grep -Fq 'result    success' "$tmp/out"
