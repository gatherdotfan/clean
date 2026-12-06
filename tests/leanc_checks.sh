#!/bin/sh
# Two checks leanc makes so that code it accepts is code official Lean accepts and runs the same:
#  - a structure instance's fields must start at or right of the first field's column (official Lean parses
#    them with `sepByIndent`), in `{ p with f := .., ... }` and `{ f := .., ... }` alike: leanc stops with an
#    error at the field that does not (tests/struct_layout.lean has the layouts that are right);
#  - a variable nothing refers to gets the warning official Lean's unused variables linter gives (a name that
#    starts with `_` does not); tests/run.sh fails a test that has one, since `lean --run` prints the warning
#    with the program's output.
#
#   tests/leanc_checks.sh      (needs build/leanc)
set -u
cd "$(dirname "$0")/.."
mkdir -p build/tests
W=$(mktemp -d build/tests/leanc-checks.XXXXXX)
trap 'rm -rf "$W"' EXIT
pass=0
fail=0
ok() { echo "ok    $1"; pass=$((pass + 1)); }
bad() { echo "FAIL  $1"; fail=$((fail + 1)); }

# compile FILE: leanc's exit code in $code, what it wrote to stderr in $W/err
compile() {
  code=0
  build/leanc -I rt -I lib -I client -o "$W/a.out" "$1" 2> "$W/err" || code=$?
}

# ---- structure instance layout
cat > "$W/with_left.lean" <<'EOF'
structure P where
  x : Nat
  y : Nat

def main : IO Unit := do
  let p : P := { x := 1, y := 2 }
  let q := { p with x := 3,
    y := 4 }
  IO.println s!"{q.x}"
EOF
compile "$W/with_left.lean"
want="$W/with_left.lean:8:4: error: this field starts at column 4, left of the first field's (column 20, line 7)"
if [ $code -ne 0 ] && grep -qF "$want" "$W/err"; then ok "a later field left of the first one in { p with .. } is an error"
else bad "{ p with .. } with a field left of the first: exit $code, wanted the error '$want'"; cat "$W/err"; fi

cat > "$W/plain_left.lean" <<'EOF'
structure P where
  x : Nat
  y : Nat

def main : IO Unit := do
  let p : P := { x := 1,
                y := 2 }
  IO.println s!"{p.x}"
EOF
compile "$W/plain_left.lean"
want="$W/plain_left.lean:7:16: error: this field starts at column 16, left of the first field's (column 17, line 6)"
if [ $code -ne 0 ] && grep -qF "$want" "$W/err"; then ok "a later field left of the first one in { f := .. } is an error"
else bad "{ f := .. } with a field left of the first: exit $code, wanted the error '$want'"; cat "$W/err"; fi

compile tests/struct_layout.lean
if [ $code -eq 0 ] && [ ! -s "$W/err" ]; then ok "the layouts official Lean accepts compile, with nothing to say"
else bad "tests/struct_layout.lean: exit $code"; cat "$W/err"; fi

# ---- unused variables
cat > "$W/unused.lean" <<'EOF'
def keep (x : Nat) (_y : Nat) : Nat := 0

def sum (xs : Array Nat) : Nat := Id.run do
  let mut s := 0
  let extra := 1
  let _z := 3
  for i in xs do
    s := s + 1
  return s

def withIndex (xs : Array Nat) (i : Nat) (h : i < xs.size) : Nat := Id.run do
  let spare := 2
  return xs[i]

def main : IO Unit := do
  IO.println s!"{keep 1 2} {sum #[1, 2]} {withIndex #[5] 0 (by decide)}"
EOF
compile "$W/unused.lean"
cat > "$W/want" <<EOF
$W/unused.lean:1:10: warning: Variable name \`x\` is not explicitly referenced. (Official Lean's unused variables linter warns about it too; name it \`_x\` if it is meant to be unused.)
$W/unused.lean:5:6: warning: Variable name \`extra\` is not explicitly referenced. (Official Lean's unused variables linter warns about it too; name it \`_extra\` if it is meant to be unused.)
$W/unused.lean:7:6: warning: Variable name \`i\` is not explicitly referenced. (Official Lean's unused variables linter warns about it too; name it \`_i\` if it is meant to be unused.)
EOF
# (`spare` and `h`: `xs[i]` has official Lean prove the index by a tactic, and then it lints neither)
if [ $code -eq 0 ] && cmp -s "$W/err" "$W/want"; then ok "unused parameters and variables get official Lean's warning, and only those"
else bad "unused variables: exit $code, the warnings differ (got, then wanted):"; cat "$W/err" "$W/want"; fi

# ---- tests/run.sh fails a test leanc warns about
mkdir -p "$W/tree/tests/expected" "$W/tree/build"
cp tests/run.sh "$W/tree/tests/"
[ -f tests/oracle_seconds.txt ] && cp tests/oracle_seconds.txt "$W/tree/tests/"
for d in rt lib client; do ln -s "$PWD/$d" "$W/tree/$d"; done
ln -s "$PWD/build/leanc" "$W/tree/build/leanc"
printf 'def main : IO Unit := do\n  let x := 5\n  IO.println "hi"\n' > "$W/tree/tests/warns.lean"
printf 'hi\n' > "$W/tree/tests/expected/warns.txt"
code=0
sh "$W/tree/tests/run.sh" > "$W/log" 2>&1 || code=$?
if [ $code -ne 0 ] && grep -q "^FAIL  warns (leanc warns" "$W/log" &&
   grep -qF 'tests/warns.lean:2:6: warning: Variable name `x`' "$W/log"; then ok "tests/run.sh fails a test leanc warns about"
else bad "tests/run.sh on a test with an unused variable: exit $code"; cat "$W/log"; fi

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
