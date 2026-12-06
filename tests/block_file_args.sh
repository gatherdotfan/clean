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

check_error "--file may only be specified once" --file "$block" --file "$block"
check_error "--file cannot be used with a slot" 1 --file "$block"
check_error "--file cannot be used with a slot" --file "$block" 1
check_error "--file cannot be used with --node" --node 127.0.0.1:9184 --file "$block"
check_error "--file cannot be used with --node" --file "$block" --node 127.0.0.1:9184
check_error "--file cannot be used with --save" --save '' --file "$block"
check_error "--file cannot be used with --save" --file "$block" --save ''
