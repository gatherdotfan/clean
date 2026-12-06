#!/bin/sh
# A fixture that cannot be opened or read has no Agave result to compare.
set -eu
cd "$(dirname "$0")/.."
make -s build/conformance
work=$(mktemp -d build/conformance-read.XXXXXX)
trap 'rm -rf "$work"' EXIT
: > "$work/features"
mkdir "$work/directory.fix"

for path in "$work/missing.fix" "$work/directory.fix"; do
  printf '%s\n' "$path" > "$work/list"
  status=0
  build/conformance "$work/list" "$work/features" > "$work/out" 2> "$work/err" || status=$?
  if [ "$status" -eq 0 ] || ! grep -Fq "cannot read fixture $path" "$work/err" || grep -q '^DIFFERS' "$work/out"; then
    echo "FAIL  unreadable fixture $path (exit $status)"
    cat "$work/err" "$work/out"
    exit 1
  fi
done

# A readable fixture expecting failure from an unavailable program still matches.
python3 - "$work/valid.fix" <<'PY'
from pathlib import Path
import sys
Path(sys.argv[1]).write_bytes(bytes.fromhex("12220a20" + "01" * 32 + "1a020801"))
PY
printf '%s\n' "$work/valid.fix" > "$work/list"
build/conformance "$work/list" "$work/features" > "$work/out"
grep -Eq '^all +1 / 0 +0 / 0 +0 / 0$' "$work/out" || { cat "$work/out"; exit 1; }
echo "ok    conformance distinguishes fixture read errors from Agave results"
