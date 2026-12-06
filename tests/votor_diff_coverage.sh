#!/bin/sh
# Run the voting comparator on short local traces. "end N" records how many
# steps the generator finished, and "expect N" is the requested scenario count.
set -eu
cd "$(dirname "$0")/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
build/leanc --proven Voter. -I rt -I lib -o "$work/compare" tests/votor_diff.lean
cd "$work"
mkdir -p tests/votor
trace=tests/votor/agave.txt

scenario() {
  printf 'S example\nstart 1000 300\n=\nend 1\n'
}
reject() {
  if ./compare > report; then
    echo "FAIL  comparator accepted $1"
    cat report
    exit 1
  fi
  grep -qxF "$2" report || { cat report; exit 1; }
}

{ scenario; scenario; echo 'expect 2'; } > "$trace"
./compare > report
grep -qx 'steps compared: 2' report
grep -qx 'scenarios that differ: 0' report

echo 'S just_a_header' > "$trace"
reject 'a header without a comparison' 'incomplete voting trace: scenarios with comparisons 0 of 1'

{ scenario; scenario; echo 'S truncated'; echo 'start 1000 300'; echo '='; echo 'expect 3'; } > "$trace"
reject 'an unfinished third scenario' 'incomplete voting trace: completed 2 of 3 requested scenarios'

{ scenario; echo 'expect 2'; } > "$trace"
reject 'fewer complete scenarios than requested' 'incomplete voting trace: completed 1 of 2 requested scenarios'

{ echo 'S short'; echo 'start 1000 300'; echo '='; echo 'end 2'; echo 'expect 1'; } > "$trace"
reject 'a missing comparison in a complete scenario' 'incomplete voting scenario short: steps compared 1, expected 2'

{ echo 'S no_event'; echo '='; echo 'end 1'; echo 'expect 1'; } > "$trace"
reject 'a comparison without an event' 'incomplete voting trace: comparison without an event'

{ echo 'S mismatch'; echo 'start 1000 300'; echo '= 2/1'; echo 'end 1'; echo 'expect 1'; } > "$trace"
./compare > report
grep -qx 'scenarios that differ: 1' report
grep -qF 'Agave [2/1], Voter []' report

echo 'ok    voting agreement requires all requested scenarios and steps'
