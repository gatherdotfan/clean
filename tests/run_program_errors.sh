#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
# An unknown eight-byte Anchor instruction returns its ordinary fallback error.
program=7Ygt9ghxooFNu4aH8TbsNpvXVTZUxQx45Dm6dvYQHKYJ
code=0
out=$(./build/leansol run tests/programs/anchor_vault.so --program-id "$program" --data 0102030405060708 2>&1) || code=$?
if [ "$code" -ne 1 ] || ! printf '%s\n' "$out" | grep -Fxq 'result    Custom(101)'; then
  printf 'exit %s\n%s\n' "$code" "$out" >&2
  exit 1
fi
