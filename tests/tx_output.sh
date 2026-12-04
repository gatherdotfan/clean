#!/bin/sh
# `leansol tx`: what it prints for the same transfer in each transaction format. A payer sends 1.5 SOL to a
# recipient as a legacy transaction, as a version 0 transaction that takes the recipient from an address
# lookup table, and as a v1 transaction (its compute budget in the message). Each must name its own format
# and show the recipient's balance change, whichever way the recipient's address reached the message.
#
#   tests/tx_output.sh      (needs build/leanc and build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/txout
mkdir -p $W
# the three transactions, signed here; Ed25519 signatures are deterministic, so the bytes are always the same
cat > $W/gen.lean <<'EOF'
import Solana.Bank
import Encoding.Hex

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def main : IO Unit := do
  let payer := Ed25519.publicKey (key "payer")
  let dest := Ed25519.publicKey (key "recipient")
  let table := key "table"
  let blockhash := key "blockhash"
  let data := Wire.putU64 (Wire.putU32 ByteArray.empty 2) 1500000000
  let transfer : Tx.Instruction := ⟨Sbpf.systemProgram, #[⟨payer, true, true⟩, ⟨dest, false, true⟩], data⟩
  -- legacy: the recipient is one of the message's own keys
  let legacy := Tx.sign (Tx.compile payer #[transfer] blockhash) #[key "payer"]
  -- version 0: keys payer and System Program; the recipient is entry 0 of the table, writable
  let lookup : Tx.Lookup := ⟨table, ByteArray.empty.push 0, ByteArray.empty⟩
  let ix : Tx.Compiled := ⟨1, (ByteArray.empty.push 0).push 2, data⟩
  let v0 := Tx.sign ⟨true, 1, 0, 1, #[payer, Sbpf.systemProgram], blockhash, #[ix], #[lookup], false, ByteArray.empty⟩ #[key "payer"]
  -- v1: a unit limit of 20,000 and 1 MiB of accounts to load, in the message
  let m := Tx.compile payer #[transfer] blockhash
  let mut b := (((ByteArray.empty.push 0x81).push m.signers.toUInt8).push m.readonlySigned.toUInt8).push m.readonlyUnsigned.toUInt8
  b := ((Wire.putU32 b 12 ++ m.blockhash).push m.instructions.size.toUInt8).push m.keys.size.toUInt8
  for k in m.keys do
    b := b ++ k
  b := Wire.putU32 (Wire.putU32 b 20000) 1048576
  for c in m.instructions do
    b := Wire.putU16 ((b.push c.program.toUInt8).push c.accounts.size.toUInt8) c.data.size.toUInt64
  for c in m.instructions do
    b := b ++ c.accounts ++ c.data
  let v1 := b ++ Ed25519.sign (key "payer") payer b
  -- a table never deactivated, last extended at slot 0, holding the recipient
  let tableData := Sbpf.zeros (Wire.putU64 (Wire.putU32 ByteArray.empty 1) 0xFFFFFFFFFFFFFFFF) 44 ++ dest
  IO.println (Base64.encode legacy.serialize)
  IO.println (Base64.encode v0.serialize)
  IO.println (Base64.encode v1)
  IO.println s!"{Base58.encode payer}:system:5000000000:"
  IO.println s!"{Base58.encode table}:{Base58.encode Bank.lookupTableProgram}:1000000:{Hex.encode tableData}"
  IO.println (Base58.encode dest)
EOF
if ! build/leanc -I rt -I lib -o $W/gen $W/gen.lean 2> $W/gen.err; then
  echo "FAIL  the transactions could not be made"; cat $W/gen.err; exit 1
fi
$W/gen > $W/gen.txt
LEGACY=$(sed -n 1p $W/gen.txt)
V0=$(sed -n 2p $W/gen.txt)
V1=$(sed -n 3p $W/gen.txt)
PAYER=$(sed -n 4p $W/gen.txt)
TABLE=$(sed -n 5p $W/gen.txt)
DEST=$(sed -n 6p $W/gen.txt)
pass=0
fail=0
# check NAME PATTERN: the last `leansol tx` printed a line matching PATTERN
check() {
  if grep -qE -- "$2" $W/out.txt; then
    pass=$((pass + 1))
  else
    echo "FAIL  $1 (no line matching /$2/)"; fail=$((fail + 1))
  fi
}
# each: the transfer succeeds, costs one signature, leaves the payer 3,499,995,000 and credits the recipient
transfer() {
  check "$1: succeeds" "^result       success$"
  check "$1: one signature's fee" "^fee          5,000 lamports$"
  check "$1: the payer's change" "5,000,000,000 → +3,499,995,000 lamports"
  check "$1: the recipient's change" "^account      $DEST +0 → +1,500,000,000 lamports   \(created\)$"
}

$B tx "$LEGACY" --account "$PAYER" --slot 5 > $W/out.txt 2>&1
check "legacy: named" "^ +legacy · 1 signature"
transfer legacy
$B tx "$V0" --account "$PAYER" --account "$TABLE" --slot 5 > $W/out.txt 2>&1
check "version 0: named" "^ +version 0 · 1 signature"
transfer "version 0"
cp $W/out.txt $W/out-v0.txt
$B tx "$V1" --account "$PAYER" --slot 5 > $W/out.txt 2>&1
check "v1: named" "^ +(v1|version 1) · 1 signature"
transfer v1
cp $W/out.txt $W/out-v1.txt

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
