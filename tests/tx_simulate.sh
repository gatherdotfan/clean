#!/bin/sh
# `leansol tx`: the bank context it builds from what it is given.
# - A durable nonce can be initialized: the RecentBlockhashes account given sets the blockhash the nonce
#   stores and the fee rate it records, those of its first entry (the newest). Without one, the same
#   transaction fails as Agave fails it with no recent blockhash (NonceNoRecentBlockhashes, custom error 6).
# - Each program that ran is listed with its depth and units, a builtin such as the System Program too.
# - A program given with --program runs; its program data account is at the derived address.
#
#   tests/tx_simulate.sh      (needs build/leanc and build/leansol)
set -u
cd "$(dirname "$0")/.."
B=build/leansol
W=build/tests/txsim
mkdir -p $W
cat > $W/gen.lean <<'EOF'
import Solana.Bank
import Encoding.Hex

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def main : IO Unit := do
  let payer := Ed25519.publicKey (key "payer")
  let nonce := key "nonce account"
  let dest := key "recipient"
  let blockhash := key "blockhash"
  let newest := key "newest block"
  let older := key "older block"
  let recent := Bank.recentBlockhashesSysvar
  -- two entries, newest first: (newest, 5,000 lamports a signature), (older, 7,000)
  let entries := Wire.putU64 (Wire.putU64 (Wire.putU64 ByteArray.empty 2 ++ newest) 5000 ++ older) 7000
  let recentData := (Bank.sysvarAccount recent entries 6008).data
  let init : Tx.Instruction := ⟨Sbpf.systemProgram, #[⟨nonce, false, true⟩, ⟨recent, false, false⟩, ⟨Sbpf.rentSysvar, false, false⟩],
    Wire.putU32 ByteArray.empty 6 ++ payer⟩
  let move : Tx.Instruction := ⟨Sbpf.systemProgram, #[⟨payer, true, true⟩, ⟨dest, false, true⟩], Wire.putU64 (Wire.putU32 ByteArray.empty 2) 1⟩
  let program := key "deployed program"
  let call : Tx.Instruction := ⟨program, #[], ByteArray.empty⟩
  IO.println (Base64.encode (Tx.sign (Tx.compile payer #[init] blockhash) #[key "payer"]).serialize)
  IO.println (Base64.encode (Tx.sign (Tx.compile payer #[move] blockhash) #[key "payer"]).serialize)
  IO.println (Base64.encode (Tx.sign (Tx.compile payer #[call] blockhash) #[key "payer"]).serialize)
  IO.println s!"{Base58.encode payer}:system:10000000:"
  IO.println s!"{Base58.encode nonce}:system:2000000:{Hex.encode (Sbpf.zeros ByteArray.empty 80)}"
  IO.println s!"{Base58.encode recent}:{Base58.encode Sbpf.sysvarOwner}:1:{Hex.encode recentData}"
  -- what the nonce account must hold: initialized, the payer its authority, the newest blockhash's durable nonce
  IO.println (Hex.encode (Sbpf.nonceState payer (Sbpf.durableNonce newest) 5000))
  IO.println (Base58.encode program)
  IO.println (Base58.encode nonce)
  IO.println s!"{Base58.encode dest}:system:2000000:"
EOF
if ! build/leanc -I rt -I lib -o $W/gen $W/gen.lean 2> $W/gen.err; then
  echo "FAIL  the transactions could not be made"; cat $W/gen.err; exit 1
fi
$W/gen > $W/gen.txt
INIT=$(sed -n 1p $W/gen.txt)
MOVE=$(sed -n 2p $W/gen.txt)
CALL=$(sed -n 3p $W/gen.txt)
PAYER=$(sed -n 4p $W/gen.txt)
NONCE=$(sed -n 5p $W/gen.txt)
RECENT=$(sed -n 6p $W/gen.txt)
STATE=$(sed -n 7p $W/gen.txt)
PROGRAM=$(sed -n 8p $W/gen.txt)
NONCEKEY=$(sed -n 9p $W/gen.txt)
DEST=$(sed -n 10p $W/gen.txt)
pass=0
fail=0
# check NAME PATTERN: the last `leansol tx` printed a line matching PATTERN
check() {
  if grep -qE -- "$2" $W/out.txt; then
    pass=$((pass + 1))
  else
    echo "FAIL  $1 (no line matching /$2/)"; cat $W/out.txt; fail=$((fail + 1))
  fi
}

$B tx "$INIT" --account "$PAYER" --account "$NONCE" --account "$RECENT" --slot 7 --full > $W/out.txt 2>&1
check "nonce: initialized" "^result       success$"
check "nonce: the newest blockhash and its fee rate stored" "^ +data $STATE$"
check "nonce: the account changed" "^account      $NONCEKEY +2,000,000 → +2,000,000 lamports   \(changed\)$"
check "nonce: the System Program ran" "^call         11111111111111111111111111111111 \[1\] · 150 units$"

$B tx "$INIT" --account "$PAYER" --account "$NONCE" --slot 7 > $W/out.txt 2>&1
check "nonce without recent blockhashes: refused" "^result       InstructionError\(0, Custom\(6\)\)$"

$B tx "$MOVE" --account "$PAYER" --account "$DEST" --slot 7 > $W/out.txt 2>&1
check "transfer: succeeds" "^result       success$"
check "transfer: the System Program ran" "^call         11111111111111111111111111111111 \[1\] · 150 units$"

$B tx "$CALL" --account "$PAYER" --program "$PROGRAM=tests/programs/noop.so" --slot 7 > $W/out.txt 2>&1
check "program: runs" "^result       success$"
check "program: listed" "^call         $PROGRAM \[1\] · [0-9,]+ units$"

echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
