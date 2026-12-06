import Solana.Bank

/-! An address lookup table a version 0 message takes accounts from must be laid out as one. Agave reads it
with `AddressLookupTable::deserialize` (solana-address-lookup-table-interface 3.2.0, src/state.rs:242-270,
called from accounts-db/src/accounts.rs:118-121 in Agave 4.3), and a table it cannot read refuses the
transaction as `InvalidAddressLookupTableData`: data shorter than the 56-byte header, a table that is not
initialized (type 0, or no type at all), an authority neither absent (0) nor present (1), addresses that are
not whole (32 bytes each), or more addresses extended before the current slot than it holds
(`lookup_iter`, src/state.rs:219-222). A table owned by another program is `InvalidAddressLookupTableOwner`.

Each transaction pays alice 1,000,000,000 lamports through entry 0 of a table at slot 5. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

/-- A table's header: its type, when it was deactivated (never), when it was last extended and from which
entry, its authority (absent), and padding: 56 bytes. -/
def header (kind : UInt64) (extended : UInt64) (start : UInt8) (authority : UInt8) : ByteArray :=
  Sbpf.zeros (((Wire.putU64 (Wire.putU64 (Wire.putU32 ByteArray.empty kind) 0xFFFFFFFFFFFFFFFF) extended).push start).push authority) 34

def main : IO Unit := do
  let payer := Ed25519.publicKey (key "payer")
  let alice := Ed25519.publicKey (key "alice")
  let carol := Ed25519.publicKey (key "carol")
  let blockhash := key "blockhash"
  let bank := ((Bank.create ⟨5, 0, 0, 0, 0⟩).withBlockhash blockhash).set ⟨payer, Sbpf.systemProgram, 5000000000, ByteArray.empty, false⟩
  let table := key "table"
  let transfer := Wire.putU64 (Wire.putU32 ByteArray.empty 2) 1000000000
  let msg : Tx.Message := ⟨true, 1, 0, 1, #[payer, Sbpf.systemProgram], blockhash,
    #[⟨1, (ByteArray.empty.push 0).push 2, transfer⟩], #[⟨table, ByteArray.empty.push 0, ByteArray.empty⟩], false, ByteArray.empty⟩
  let tx := Tx.parse (Tx.sign msg #[key "payer"]).serialize
  let cases : Array (String × ByteArray × ByteArray) := #[
    ("a table", Bank.lookupTableProgram, header 1 0 0 0 ++ alice ++ carol),
    ("with its authority present", Bank.lookupTableProgram, header 1 0 0 1 ++ alice ++ carol),
    ("not initialized", Bank.lookupTableProgram, header 0 0 0 0 ++ alice ++ carol),
    ("of no type", Bank.lookupTableProgram, header 2 0 0 0 ++ alice ++ carol),
    ("an authority neither absent nor present", Bank.lookupTableProgram, header 1 0 0 2 ++ alice ++ carol),
    ("five bytes after its addresses", Bank.lookupTableProgram, header 1 0 0 0 ++ alice ++ carol ++ Sbpf.zeros ByteArray.empty 5),
    ("shorter than a header", Bank.lookupTableProgram, (header 1 0 0 0).extract 0 40),
    ("extended in this slot from entry 3, of 2", Bank.lookupTableProgram, header 1 5 3 0 ++ alice ++ carol),
    ("extended in this slot from entry 1, of 2", Bank.lookupTableProgram, header 1 5 1 0 ++ alice ++ carol),
    ("owned by the system program", Sbpf.systemProgram, header 1 0 0 0 ++ alice ++ carol)]
  for c in cases do
    let r := (bank.set ⟨table, c.2.1, 1000000, c.2.2, false⟩).process tx true
    IO.println s!"{c.1}: {if r.error == "" then "success" else r.error}, charged {r.charged}, alice {(r.bank.get alice).lamports}"
