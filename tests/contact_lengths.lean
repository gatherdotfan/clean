import Solana.Crds
import Crypto.Ed25519

open Wire

/-- Unsigned ContactInfo data with one distinct socket key per entry. Every
address is referenced. Future extensions are opaque to the reader. -/
def contactData (addresses sockets extensions : Nat) : ByteArray := Id.run do
  let mut b := putU32 ByteArray.empty Crds.kindContactInfo.toUInt64
  b := b ++ "a contact record owner for tests".toUTF8
  b := putVarint b 1000
  b := putU64 b 1
  b := putU16 b 42
  b := ((b.push 4).push 3).push 2
  b := putU32 (putU32 b 0) 0
  b := putVarint b 3
  b := putVarint b addresses.toUInt64
  for i in [0:addresses] do
    b := ((((putU32 b 0).push 192).push 0).push 2).push (i + 1).toUInt8
  b := putVarint b sockets.toUInt64
  for i in [0:sockets] do
    b := (b.push i.toUInt8).push (i % addresses).toUInt8
    b := putVarint b (if i == 0 then 8001 else 1)
  b := putVarint b extensions.toUInt64
  for i in [0:extensions] do
    let data := if i == 0 then Fast.zeroed 130 130 else "v1".toUTF8
    b := putVarint (b.push i.toUInt8) data.size.toUInt64 ++ data
  return b

def boundaries (addresses sockets extensions : Nat) : Bool :=
  let first := contactData addresses sockets extensions
  let following := contactData 1 1 0
  let data := first ++ following
  let record := Crds.scan data 0
  let second := Crds.scan data record.stop
  let contact := Crds.parseContact data record.body
  record.kind == Crds.kindContactInfo && record.origin == 4 && record.stop == first.size &&
    contact.gossipIp == 0xc0000201 && contact.gossipPort == 8001 &&
    second.kind == Crds.kindContactInfo && second.origin == first.size + 4 && second.stop == data.size

/-- A separate fixture key signs the original byte strings. Verify against the
three slices the scanner finds in their concatenation. -/
def detachedSpans : Bool := Id.run do
  let seed := Fast.zeroed 32 32
  let key := Ed25519.publicKey seed
  let records := #[contactData 1 1 0, contactData 1 1 128, contactData 1 2 0]
  let mut signatures : Array ByteArray := Array.emptyWithCapacity records.size
  let mut data := ByteArray.empty
  for record in records do
    signatures := signatures.push (Ed25519.sign seed key record)
    data := data ++ record
  let mut start := 0
  for signature in signatures do
    let stop := (Crds.scan data start).stop
    if stop > data.size || !Ed25519.verify key signature (data.extract start stop) then
      return false
    start := stop
  return start == data.size

def main : IO Unit := do
  IO.println s!"ordinary contact: {boundaries 1 1 1}"
  IO.println s!"17 referenced addresses: {boundaries 17 17 0}"
  IO.println s!"33 socket keys: {boundaries 1 33 0}"
  IO.println s!"33 opaque extensions: {boundaries 1 1 33}"
  IO.println s!"three detached signatures verify across the extension record: {detachedSpans}"
  let record := contactData 1 1 1
  let incomplete := record.extract 0 (record.size - 1)
  IO.println s!"incomplete extension is rejected: {(Crds.scan incomplete 0).stop == bad}"
