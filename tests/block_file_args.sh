#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
block=tests/blocks/mainnet-474319150.block

check_error() {
  expected=$1
  shift
  code=0
  output=$(./build/leansol block "$@" 2>&1) || code=$?
  if [ "$code" -ne 2 ] || ! printf '%s\n' "$output" | grep -Fq -- "$expected"; then
    printf 'unexpected exit %s for %s\n%s\n' "$code" "$*" "$output" >&2
    exit 1
  fi
}
check_error "'--unused-option' is not a slot number" --file "$block" --unused-option
check_error "--peers needs a value" --file "$block" --peers
