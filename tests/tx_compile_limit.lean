import Solana.Transaction
import Crypto.Sha256

/-! An instruction names its accounts by position, one byte each, so a legacy message reaches at most
256 accounts. `Tx.compile` must not wrap a position past 255 round to a small one, which would name
another account (Agave's compiler fails with `AccountIndexOverflow` there: solana-message 4.6.0,
src/account_keys.rs:131-133), and `Tx.sign` must not write a message it cannot. Here a payer and one
program name 254 accounts, then 299, and each message is signed and read back. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def check (label : String) (count : Nat) : IO Unit := do
  let payer := Ed25519.publicKey (key "payer")
  let program := key "program"
  let mut accounts : Array Tx.Key := Array.emptyWithCapacity count
  for i in [0:count] do
    accounts := accounts.push ⟨key s!"account {i}", false, i % 2 == 0⟩
  let m := Tx.compile payer #[⟨program, accounts, ByteArray.empty.push 7⟩] (key "blockhash")
  -- does every position the message holds name the account the instruction named?
  let mut right := 0
  for ix in m.instructions do
    for i in [0:ix.accounts.size] do
      let at_ := ix.accounts[i]!.toNat
      if at_ < m.keys.size && i < accounts.size && m.keys[at_]! == accounts[i]!.key then
        right := right + 1
  IO.println s!"{label}: {m.keys.size} accounts, {m.instructions.size} instructions, {right} of {count} positions name the right account"
  let tx := Tx.sign m #[key "payer"]
  if tx.error != "" then
    IO.println s!"  signing: {tx.error}"
  else
    let back := Tx.parse tx.serialize
    IO.println s!"  signed and read back: {if back.error != "" then back.error else if back.verify then "verifies" else "does not verify"}, {back.message.keys.size} accounts"

def main : IO Unit := do
  check "254 accounts" 254
  check "299 accounts" 299
