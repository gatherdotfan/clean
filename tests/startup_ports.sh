#!/bin/sh
# Validate each option during argument parsing, before starting discovery.
set -eu
cd "$(dirname "$0")/.."
err=$(mktemp)
trap 'rm -f "$err"' EXIT

for port in 0 65535; do
  build/leansol --tvu-port "$port" --help >/dev/null
done
if build/leansol --tvu-port 65536 --help >/dev/null 2>"$err"; then
  echo 'FAIL  --tvu-port accepted 65536'
  exit 1
fi
grep -F -- '--tvu-port' "$err" >/dev/null
grep -F '65536' "$err" >/dev/null

for addr in 127.0.0.1 127.0.0.1:1 127.0.0.1:65535; do
  build/leansol --entrypoint "$addr" --help >/dev/null
done
for port in '' oops 0 65536 65545; do
  if build/leansol --entrypoint "127.0.0.1:$port" --help >/dev/null 2>"$err"; then
    echo "FAIL  --entrypoint accepted port '$port'"
    exit 1
  fi
  grep -F -- '--entrypoint port' "$err" >/dev/null
done
