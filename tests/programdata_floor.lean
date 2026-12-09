import Solana.Bank

/-! The bytes a transaction loads, for a program kept by the upgradeable loader whose program data account the
transaction does not name: 64 bytes and that account's data, at least the 45 bytes of its header, even if the
program was closed and the account is gone (Agave's `loaderv3_programdata_size_floor`, on on mainnet). Before
it, a closed program's missing account counted nothing. Each transaction here is a transfer that also names a
program account, read-only. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def main : IO Unit := do
  let system := Sbpf.systemProgram
  let payer := Ed25519.publicKey (key "payer")
  let alice := Ed25519.publicKey (key "alice")
  let mut bank := (Bank.create ⟨0, 0, 0, 0, 0⟩).withBlockhash (Sha256.hash "programdata floor".toUTF8)
  bank := bank.set ⟨payer, system, 10000000000, ByteArray.empty, false⟩
  bank := bank.set ⟨alice, system, 2000000000, ByteArray.empty, false⟩
  -- a program account (state 2: Program, then where its program data is), its program data account gone
  let closed := key "closed program"
  let gone := key "closed program's data"
  bank := bank.set ⟨closed, Sbpf.loaderId, 1141440, Wire.putU32 ByteArray.empty 2 ++ gone, false⟩
  -- and one whose program data account is there: its header and 100 bytes
  let live := key "live program"
  let data := key "live program's data"
  bank := bank.set ⟨live, Sbpf.loaderId, 1141440, Wire.putU32 ByteArray.empty 2 ++ data, false⟩
  bank := bank.set ⟨data, Sbpf.loaderId, 2000000, Fast.zeroed 145 145, false⟩
  let cases : Array (String × Array Tx.Key) := #[
    ("no program", #[]),
    ("a closed program", #[⟨closed, false, false⟩]),
    ("a closed program and its missing data account", #[⟨closed, false, false⟩, ⟨gone, false, false⟩]),
    ("a live program", #[⟨live, false, false⟩]),
    ("a live program and its data account", #[⟨live, false, false⟩, ⟨data, false, false⟩])]
  let mut base : UInt64 := 0
  for c in cases do
    let mut named : Array Tx.Key := #[⟨payer, true, true⟩, ⟨alice, false, true⟩]
    for k in c.2 do
      named := named.push k
    let ix : Tx.Instruction := ⟨system, named, Wire.putU64 (Wire.putU32 ByteArray.empty 2) 1⟩
    let tx := Tx.sign (Tx.compile payer #[ix] bank.blockhash) #[key "payer"]
    let r := bank.process (Tx.parse tx.serialize) true
    if c.1 == "no program" then
      base := r.loaded
    IO.println s!"{c.1}: {if r.error == "" then "success" else r.error}, {r.loaded - base} bytes more than with none"
