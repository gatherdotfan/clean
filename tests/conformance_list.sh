#!/bin/sh
# The runner needs a readable list with at least one path. A failed search
# must also fail the Make target, even when find produced a partial list.
set -eu
cd "$(dirname "$0")/.."
make -s build/conformance
work=$(mktemp -d build/conformance-list.XXXXXX)
trap 'rm -rf "$work"' EXIT
: > "$work/features"
: > "$work/empty"
failed=0
reject() {
  label=$1
  shift
  if "$@" > "$work/output" 2>&1; then
    echo "FAIL  $label exited 0"
    cat "$work/output"
    failed=1
  fi
}

reject "missing fixture list" build/conformance "$work/missing" "$work/features"
reject "unreadable fixture list" build/conformance "$work" "$work/features"
reject "empty fixture list" build/conformance "$work/empty" "$work/features"
reject "missing fixture directory" make -s conformance VECTORS="$work" FEATURES="$work/features"

mkdir -p "$work/instr/fixtures"
# A fixture expecting failure from an unavailable program.
python3 - "$work/instr/fixtures/one.fix" <<'PY'
from pathlib import Path
import sys
Path(sys.argv[1]).write_bytes(bytes.fromhex("12220a20" + "01" * 32 + "1a020801"))
PY
make -s conformance VECTORS="$work" FEATURES="$work/features" > "$work/output"
grep -Eq '^all +1 / 0 +0 / 0 +0 / 0$' "$work/output" || { cat "$work/output"; exit 1; }

mkdir "$work/bin"
cat > "$work/bin/find" <<'SH'
#!/bin/sh
echo "$1/one.fix"
exit 1
SH
chmod +x "$work/bin/find"
reject "failed search that listed one fixture" env PATH="$PWD/$work/bin:$PATH" make -s conformance VECTORS="$work" FEATURES="$work/features"
[ "$failed" -eq 0 ]
echo "ok    conformance requires a complete search and a readable nonempty fixture list"
