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
