import Solana.Transaction
import Crypto.Sha256

/-! Signing a "v1" message writes the v1 layout, so what `Tx.sign` produces can be read back by
`Tx.parse` and checks out. The message is written as Agave writes it (solana-message 4.6.0,
src/versions/v1/message.rs:566-615, the 0x81 prefix from src/versions/mod.rs:435): the prefix, the
header, the settings mask, the blockhash, the counts of instructions and of addresses, the addresses,
the settings, a header for each instruction, then each instruction's accounts and data. Each message
here is built byte by byte, read, signed again by `Tx.sign`, written out and read once more. -/

def key (name : String) : ByteArray := Sha256.hash name.toUTF8

def u32le (v : UInt64) : ByteArray := Wire.putU32 (ByteArray.emptyWithCapacity 4) v

/-- A v1 message, the payer the one signer: `mask` says which `settings` follow. -/
def message (mask : UInt64) (settings : ByteArray) : ByteArray := Id.run do
  let payer := Ed25519.publicKey (key "payer")
  let alice := Ed25519.publicKey (key "alice")
  let system := Fast.pushZeros ByteArray.empty 32
  let m := Tx.compile payer #[⟨system, #[⟨payer, true, true⟩, ⟨alice, false, true⟩], u32le 2 ++ Wire.putU64 ByteArray.empty 1000⟩,
    ⟨system, #[], ByteArray.empty⟩] (key "blockhash")
  let mut b := (((ByteArray.empty.push 0x81).push m.signers.toUInt8).push m.readonlySigned.toUInt8).push m.readonlyUnsigned.toUInt8
  b := ((Wire.putU32 b mask ++ m.blockhash).push m.instructions.size.toUInt8).push m.keys.size.toUInt8
  for k in m.keys do
    b := b ++ k
  b := b ++ settings
  for ix in m.instructions do
    b := Wire.putU16 ((b.push ix.program.toUInt8).push ix.accounts.size.toUInt8) ix.data.size.toUInt64
  for ix in m.instructions do
    b := b ++ ix.accounts ++ ix.data
  return b

def check (label : String) (mask : UInt64) (settings : ByteArray) : IO Unit := do
  let b := message mask settings
  let payer := Ed25519.publicKey (key "payer")
  let first := Tx.parse (b ++ Ed25519.sign (key "payer") payer b)
  IO.println s!"{label}: read: {if first.error != "" then s!"an error: {first.error}" else if first.verify then "verifies" else "does not verify"}"
  let again := Tx.sign first.message #[key "payer"]
  let bytes := again.serialize
  let back := Tx.parse bytes
  IO.println s!"  signed again: the same bytes {bytes == b ++ Ed25519.sign (key "payer") payer b}, read back: {if back.error != "" then s!"an error: {back.error}" else if back.verify then "verifies" else "does not verify"}"
  IO.println s!"  read back: v1 {back.message.v1}, {back.message.keys.size} addresses, {back.message.instructions.size} instructions, settings the same {back.message.config == first.message.config}"

def main : IO Unit := do
  check "no settings" 0 ByteArray.empty
  check "a unit limit and a limit on loaded data" 12 (u32le 300000 ++ u32le 67108864)
  check "every setting" 31 (Wire.putU64 ByteArray.empty 2500 ++ u32le 300000 ++ u32le 67108864 ++ u32le 65536)
