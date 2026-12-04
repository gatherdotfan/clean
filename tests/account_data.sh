#!/bin/sh
# `leansol account ADDRESS --data FILE`: writes the account's data to FILE. A FILE it cannot write (its
# directory missing, a directory in its place) must fail the command, not exit 0 with no file written.
#
#   tests/account_data.sh      (needs build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/account-data-$$
FULL=tests/snapshots/snapshot-1200-9r67SHZcBSFAZhBiAw2cgPsB5TsArx9nHqasU2regDhs.tar.zst
TOKEN=TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA
mkdir -p $W
pass=0
fail=0
# check NAME WANT_EXIT PATTERN CMD...: runs CMD, which must exit WANT_EXIT (nz: any but 0) and print a line
# matching PATTERN
check() {
  name=$1; want=$2; pattern=$3; shift 3
  "$@" > $W/out.txt 2>&1
  code=$?
  if { [ "$want" = nz ] && [ $code -ne 0 ] || [ $code -eq "$want" ] 2>/dev/null; } && grep -qE -- "$pattern" $W/out.txt; then
    echo "ok    $name"; pass=$((pass + 1))
  else
    echo "FAIL  $name (exit $code, wanted $want and /$pattern/)"; tail -3 $W/out.txt; fail=$((fail + 1))
  fi
}

check "load slot 1200" 0 "^result       verified" $B snapshot --file $FULL --accounts $W/store --workers 1 --nodes 127.0.0.1:9
check "the data, to a file in a directory there is" 0 "^data         36 bytes" $B account $TOKEN --accounts $W/store --data $W/token.bin
want=$(grep -oE "sha256 [0-9a-f]+" $W/out.txt | cut -d' ' -f2)
[ -f $W/token.bin ] && [ "$(sha256sum $W/token.bin | cut -d' ' -f1)" = "$want" ] &&
  { echo "ok    the file holds the data printed"; pass=$((pass + 1)); } || { echo "FAIL  the file is not the data printed"; fail=$((fail + 1)); }
check "the data, to a directory that is not there: fails" nz "." $B account $TOKEN --accounts $W/store --data $W/none/token.bin
mkdir -p $W/dir
check "the data, to a directory's name: fails" nz "." $B account $TOKEN --accounts $W/store --data $W/dir

echo "account_data: $pass passed, $fail failed"
[ $fail -eq 0 ]
