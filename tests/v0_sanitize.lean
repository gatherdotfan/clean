import Solana.Leader

/-! What makes a version 0 message malformed, asked of the bank and of a leader's intake (`Leader.admissible`),
which must agree. Agave sanitizes a message before it loads anything (`VersionedMessage::sanitize`,
solana-message 4.5 src/versions/v0/mod.rs:126-201, used by Agave 4.3 and 4.4); a transaction that fails is
refused as `SanitizeFailure`, before its tables are looked up:

- every address table it names must give at least one account (lines 148-151);
- a program must be among the message's own keys, not one taken from a table, so that what a transaction
  runs can be known without loading anything (lines 180-193), and it cannot be the payer (195-196).

The bank used to resolve a program against all the keys, those from tables too, and to accept a table that
gives nothing. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def report (label : String) (bank : Bank.Bank) (msg : Tx.Message) : IO Unit := do
  let tx := Tx.sign msg #[key "payer"]
  let r := bank.process (Tx.parse tx.serialize) true
  IO.println s!"{label}: bank {if r.error == "" then "success" else r.error}, charged {r.charged}; intake admits it: {Leader.admissible tx.serialize}"

def main : IO Unit := do
  let payer := Ed25519.publicKey (key "payer")
  let alice := Ed25519.publicKey (key "alice")
  let blockhash := key "blockhash"
  let mut bank := ((Bank.create ⟨5, 0, 0, 0, 0⟩).withBlockhash blockhash).set ⟨payer, Sbpf.systemProgram, 5000000000, ByteArray.empty, false⟩
  -- a table holding alice and the system program (its header: its type, "never deactivated", then when it was
  -- last extended)
  let table := key "table"
  let tableData := Sbpf.zeros (Wire.putU64 (Wire.putU32 ByteArray.empty 1) 0xFFFFFFFFFFFFFFFF) 44 ++ alice ++ Sbpf.systemProgram
  bank := bank.set ⟨table, Bank.lookupTableProgram, 1000000, tableData, false⟩
  let transfer := Wire.putU64 (Wire.putU32 ByteArray.empty 2) 1000000000
  -- well formed: alice from the table, the program among the message's own keys
  let ok : Tx.Message := ⟨true, 1, 0, 1, #[payer, Sbpf.systemProgram], blockhash,
    #[⟨1, (ByteArray.empty.push 0).push 2, transfer⟩], #[⟨table, ByteArray.empty.push 0, ByteArray.empty⟩], false, ByteArray.empty⟩
  report "the program among its own keys" bank ok
  -- the program taken from the table (keys: the payer, then alice and the system program from the table)
  let fromTable : Tx.Message := ⟨true, 1, 0, 0, #[payer], blockhash,
    #[⟨2, (ByteArray.empty.push 0).push 1, transfer⟩], #[⟨table, ByteArray.empty.push 0, ByteArray.empty.push 1⟩], false, ByteArray.empty⟩
  report "the program taken from a table" bank fromTable
  -- a table that gives nothing, there and not there
  let unused : Tx.Message := ⟨true, 1, 0, 1, #[payer, alice, Sbpf.systemProgram], blockhash,
    #[⟨2, (ByteArray.empty.push 0).push 1, transfer⟩], #[⟨table, ByteArray.empty, ByteArray.empty⟩], false, ByteArray.empty⟩
  report "a table that gives nothing" bank unused
  let unusedMissing : Tx.Message := { unused with lookups := #[⟨key "no table", ByteArray.empty, ByteArray.empty⟩] }
  report "a table that gives nothing and is not there" bank unusedMissing
  -- the program taken from a table that is not there
  let fromMissing : Tx.Message := { fromTable with lookups := #[⟨key "no table", ByteArray.empty.push 0, ByteArray.empty.push 1⟩] }
  report "the program taken from a table that is not there" bank fromMissing
