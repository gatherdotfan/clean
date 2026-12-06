#!/bin/sh
# Exercise run.sh with one passing native test and a lake whose output and exit we control.
set -eu
unset SHARD
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/tests/expected" "$work/build/tests"
cp tests/run.sh "$work/tests/"
if [ -f tests/oracle_seconds.txt ]; then cp tests/oracle_seconds.txt "$work/tests/"; fi
touch "$work/tests/sample.lean"
printf 'sample\n' > "$work/tests/expected/sample.txt"
# Supply the native executable in advance so the compiler stub only has to succeed.
printf '#!/bin/sh\nexit 0\n' > "$work/build/leanc"
printf '#!/bin/sh\necho sample\n' > "$work/build/tests/sample"
cat > "$work/build/lake" <<'EOF'
#!/bin/sh
printf '%s\n' "$ORACLE_OUTPUT"
if [ -n "${ORACLE_ERROR:-}" ]; then printf '%s\n' "$ORACLE_ERROR" >&2; fi
exit "$ORACLE_EXIT"
EOF
chmod +x "$work/build/leanc" "$work/build/tests/sample" "$work/build/lake"
PATH=$work/build:$PATH
export PATH

check() {
  code=0
  ORACLE_OUTPUT=$1 ORACLE_EXIT=$2 sh "$work/tests/run.sh" --oracle > "$work/log" || code=$?
  if [ "$code" -ne "$3" ] || ! grep -Fxq "$4" "$work/log"; then
    cat "$work/log"
    echo "FAIL  oracle output '$1', exit $2: expected suite exit $3 and '$4', got exit $code"
    exit 1
  fi
  echo "ok    oracle output '$1', exit $2: suite exit $code"
}

check sample 0 0 'ok    sample (official Lean agrees)'
check different 0 1 'FAIL  sample (official Lean output differs from tests/expected/sample.txt)'
check sample 7 1 'FAIL  sample (official Lean exited 7)'

# A process error is retained independently of its stdout and shown in the failure report.
ORACLE_ERROR='oracle process failed' check sample 7 1 'FAIL  sample (official Lean exited 7)'
grep -Fxq 'oracle process failed' "$work/build/tests/sample.oracle.stderr"
grep -Fxq 'oracle process failed' "$work/log"

# A compiler warning followed by incorrect program output must still report an output difference.
check 'tests/sample.lean:1:0: warning: fixture warning
unexpected program output
sample' 0 1 'FAIL  sample (official Lean output differs from tests/expected/sample.txt)'

if [ "${1:-}" = --diagnostics ]; then
  # Only the native executables are stubs here. Let the official compiler read the two fixtures.
  rm "$work/build/lake" "$work/tests/sample.lean"
  cp lean-toolchain "$work/"
  printf 'name = "oracle_fixture"\n' > "$work/lakefile.toml"
  for name in parse_error warning_only; do
    cp "tests/oracle-diagnostics/$name.lean" "$work/tests/"
    cp "$work/build/tests/sample" "$work/build/tests/$name"
    cp "$work/tests/expected/sample.txt" "$work/tests/expected/$name.txt"
  done
  code=0
  sh "$work/tests/run.sh" --oracle > "$work/log" || code=$?
  if [ "$code" -ne 1 ] || ! grep -Fxq '0 passed, 2 failed' "$work/log" ||
      ! grep -Fxq 'FAIL  parse_error (official Lean exited 1)' "$work/log" ||
      ! grep -Eq 'parse_error\.lean:[0-9:.-]+: error(\([^)]*\))?: .*unexpected' "$work/log" ||
      ! grep -Fxq 'FAIL  warning_only (official Lean printed warnings)' "$work/log" ||
      ! grep -Eq 'warning_only\.lean:[0-9:.-]+: warning: .*unused' "$work/log"; then
    cat "$work/log"
    echo 'FAIL  the official parse error and unused-variable warning must each be reported'
    exit 1
  fi
  cat "$work/log"
  echo 'ok    both expected failures include the official compiler diagnostic'
fi
