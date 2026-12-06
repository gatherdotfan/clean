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
