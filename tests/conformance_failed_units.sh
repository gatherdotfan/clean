#!/bin/sh
# Compare two fixtures for the same failed instruction with different expected
# remaining compute units. Exactly one must agree with the execution model.
set -eu
cd "$(dirname "$0")/.."
make build/conformance
work=$(mktemp -d build/conformance-failed-units.XXXXXX)
trap 'rm -rf "$work"' EXIT
mkdir "$work/fixtures"
python3 - "$work/fixtures" <<'PY'
from pathlib import Path
import sys

directory = Path(sys.argv[1])
# The unavailable program fails without consuming its 100-unit budget.
instruction = bytes.fromhex("12240a20") + bytes([1]) * 32 + bytes.fromhex("3064")
for name, remaining in [("match", 100), ("mismatch", 0)]:
    effects = bytes([0x1a, 4, 0x08, 1, 0x20, remaining])
    (directory / (name + ".fix")).write_bytes(instruction + effects)
PY
printf '%s\n' "$work/fixtures/match.fix" "$work/fixtures/mismatch.fix" > "$work/list"
: > "$work/features"
build/conformance "$work/list" "$work/features" > "$work/output" || [ "$?" -eq 1 ]
if ! grep -Fxq 'DIFFERS fixtures/mismatch.fix: 100 units left where Agave had 0' "$work/output" ||
   ! grep -Eq '^all +1 / 1 +0 / 0 +0 / 0$' "$work/output"; then
  cat "$work/output"
  exit 1
fi
echo "ok    failed instructions compare remaining compute units"
