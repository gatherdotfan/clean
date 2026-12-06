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
  expected=$2
  shift 2
  if "$@" > "$work/output" 2>&1; then
    echo "FAIL  $label exited 0"
  elif grep -Fq -- "$expected" "$work/output"; then
    return 0
  else
    echo "FAIL  $label did not report '$expected'"
  fi
  cat "$work/output"
  return 1
}

# A command that fails for an unrelated reason must not satisfy a rejection case.
if (reject control 'expected diagnostic' sh -c 'echo unrelated >&2; exit 1') > "$work/control" 2>&1; then
  echo 'FAIL  reject accepted an unrelated diagnostic'
  exit 1
fi
reject "missing fixture list" "cannot read fixture list $work/missing (error 2)" \
  build/conformance "$work/missing" "$work/features" || failed=1
reject "unreadable fixture list" "cannot read fixture list $work (error 21)" \
  build/conformance "$work" "$work/features" || failed=1
reject "empty fixture list" "fixture list $work/empty contains no paths" \
  build/conformance "$work/empty" "$work/features" || failed=1
reject "missing fixture directory" "No such file or directory" \
  env LC_ALL=C make -s conformance VECTORS="$work" FEATURES="$work/features" || failed=1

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
echo "could not finish the fixture search" >&2
exit 1
SH
chmod +x "$work/bin/find"
reject "failed search that listed one fixture" "could not finish the fixture search" \
  env PATH="$PWD/$work/bin:$PATH" make -s conformance VECTORS="$work" FEATURES="$work/features" || failed=1
[ "$failed" -eq 0 ]
echo "ok    conformance requires a complete search and a readable nonempty fixture list"
