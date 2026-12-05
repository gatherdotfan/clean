#!/bin/sh
# A matching instruction fixture passes make conformance. Adding a current-rules
# mismatch must fail the target after it reports both fixtures in the totals.
set -eu
cd "$(dirname "$0")/.."
mkdir -p build
work=$(mktemp -d build/conformance-exit.XXXXXX)
trap 'rm -rf "$work"' EXIT
fixtures="$work/instr/fixtures"
mkdir -p "$fixtures"
: > "$work/features"
python3 - "$work" <<'PY'
from pathlib import Path
import sys

work = Path(sys.argv[1])
# Both fixtures invoke an unavailable program. The first expects failure and
# the second expects success (protobuf fields InstrFixture.input and .output).
input_field = bytes.fromhex("12220a20") + bytes([1]) * 32
(work / "instr/fixtures/match.fix").write_bytes(input_field + bytes.fromhex("1a020801"))
(work / "mismatch.fix").write_bytes(input_field + bytes.fromhex("1a00"))
PY

run() {
  make conformance VECTORS="$work" FEATURES="$work/features" > "$work/output" 2>&1
}

run || { cat "$work/output"; exit 1; }
grep -Eq '^all +1 / 0 +0 / 0 +0 / 0$' "$work/output" || { cat "$work/output"; exit 1; }
mv "$work/mismatch.fix" "$fixtures/"
status=0
run || status=$?
grep -Eq '^all +1 / 1 +0 / 0 +0 / 0$' "$work/output" || { cat "$work/output"; exit 1; }
if [ "$status" -eq 0 ]; then
  echo "FAIL: make conformance reported one current-rules difference and exited 0"
  exit 1
fi
echo "ok    make conformance passes a match and fails a current-rules difference"
