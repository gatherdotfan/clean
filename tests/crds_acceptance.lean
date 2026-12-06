import Solana.Crds

open Wire

/-! Unsigned data values for the same field-level checks as Agave 4.3.2. -/

def ipv4 (last : UInt8) : ByteArray :=
  ((((putU32 ByteArray.empty 0).push 192).push 0).push 2).push last

def socket (key index : UInt8) (offset : UInt64) : ByteArray :=
  putVarint ((ByteArray.empty.push key).push index) offset

structure ContactFields where
  wall : ByteArray := ByteArray.empty.push 1
  major : ByteArray := ByteArray.empty.push 4
  minor : ByteArray := ByteArray.empty.push 3
  patch : ByteArray := ByteArray.empty.push 2
  client : ByteArray := ByteArray.empty.push 0

def contactWith (addresses sockets : Array ByteArray) (fields : ContactFields) : ByteArray := Id.run do
  let header := putU32 ByteArray.empty 11 ++ Fast.zeroed 32 32 ++ fields.wall
  let version := putU16 (putU64 header 1) 42 ++ fields.major ++ fields.minor ++ fields.patch
  let mut b := putU32 (putU32 version 0) 0 ++ fields.client
  b := putVarint b addresses.size.toUInt64
  for ip in addresses do b := b ++ ip
  b := putVarint b sockets.size.toUInt64
  for entry in sockets do b := b ++ entry
  return b.push 0

def contact (addresses sockets : Array ByteArray) : ByteArray :=
  contactWith addresses sockets {}

def accepted (value : ByteArray) : Bool :=
  let info := Crds.scan value 0
  info.stop <= value.size && info.rejection == 0 && info.origin + 32 <= info.stop

def hasReason (reason : UInt64) (value : ByteArray) : Bool :=
  let info := Crds.scan value 0
  info.stop <= value.size && info.rejection &&& reason != 0

def main : IO Unit := do
  let a := #[ipv4 1]
  let s := #[socket 0 0 8001]
  let padded := (ByteArray.empty.push 0x81).push 0
  let retired : Array UInt64 := #[0, 3, 4, 6, 7, 8]
  for tag in retired do
    let value := putU32 ByteArray.empty tag ++ Fast.zeroed 192 192
    let info := Crds.scan value 0
    IO.println s!"retired {tag}: skipped {info.stop <= value.size && info.rejection == Crds.Reject.retired tag.toNat && !accepted value}"
  let invalid := contact a #[socket 1 0 1, socket 1 0 1]
  let adjacent := invalid ++ contact a s
  let first := Crds.scan adjacent 0
  let next := Crds.scan adjacent first.stop
  IO.println s!"next contact remains readable: {first.rejection == Crds.Reject.duplicateKey && first.stop == invalid.size && next.origin == first.stop + 4 && next.stop == adjacent.size}"
  IO.println s!"valid contact: {accepted (contact a s)}"
  IO.println s!"shared address and equal port: {accepted (contact a #[socket 0 0 65535, socket 255 0 0])}"
  IO.println s!"duplicate key rejected: {hasReason Crds.Reject.duplicateKey (contact a #[socket 1 0 8001, socket 1 0 1])}"
  IO.println s!"unused address rejected: {hasReason Crds.Reject.unusedAddress (contact #[ipv4 1, ipv4 2] s)}"
  IO.println s!"absent address index rejected: {hasReason Crds.Reject.missingAddress (contact a #[socket 0 1 1])}"
  IO.println s!"duplicate address rejected: {hasReason Crds.Reject.duplicateAddress (contact #[ipv4 1, ipv4 1] #[socket 0 0 1, socket 1 1 1])}"
  IO.println s!"IPv6 rejected: {hasReason Crds.Reject.ipv6 (contact #[putU32 ByteArray.empty 1 ++ Fast.zeroed 16 16] s)}"
  IO.println s!"port sum overflow rejected: {hasReason Crds.Reject.portOverflow (contact a #[socket 0 0 65535, socket 1 0 1])}"
  IO.println s!"padded wallclock rejected: {hasReason Crds.Reject.wallclock (contactWith a s { wall := padded })}"
  IO.println s!"padded major rejected: {hasReason Crds.Reject.version (contactWith a s { major := padded })}"
  IO.println s!"padded packed minor rejected: {hasReason Crds.Reject.version (contactWith a s { minor := padded })}"
  IO.println s!"padded patch rejected: {hasReason Crds.Reject.version (contactWith a s { patch := padded })}"
  IO.println s!"padded client rejected: {hasReason Crds.Reject.version (contactWith a s { client := padded })}"
  IO.println s!"padded socket offset rejected: {hasReason Crds.Reject.socketOffset (contact a #[putU16 ByteArray.empty 0 ++ padded])}"
  IO.println s!"overwide version rejected: {hasReason Crds.Reject.version (contactWith a s { major := putVarint ByteArray.empty 65536 })}"
  let wideWall := (putVarint ByteArray.empty 0x8000000000000000).set! 9 2
  IO.println s!"overwide wallclock rejected: {hasReason Crds.Reject.wallclock (contactWith a s { wall := wideWall })}"
