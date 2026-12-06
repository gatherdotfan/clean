import RunBlock

/-! A repair fetch already has the penultimate shred when its peer announces the end of the slot.
Both shreds come unchanged from the bundled block. -/
def shred (file : ByteArray) (i : Nat) : ByteArray :=
  file.extract (104 + i * Shred.dataPayload) (104 + (i + 1) * Shred.dataPayload)

def main : IO Unit := do
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  let count := (file.size - 104) / Shred.dataPayload
  let last := count - 1
  let cached := (Array.replicate (last - 1) ByteArray.empty).push (shred file (last - 1))
  let leader := file.extract 8 40
  let slot := (Shred.parse (shred file last)).slot
  let seed := Sha256.hash "fetch tail".toUTF8
  let pubkey := Ed25519.publicKey seed
  let ip : UInt32 := 0x7f000001
  let fd ← Sys.udpSocket
  let sock ← Sys.udpSocket
  if Sys.isErr (← Sys.bind fd ip 0) || Sys.isErr (← Sys.bind sock ip 0) then
    IO.println "could not bind loopback"
    return
  let peer : RunBlock.Peer := ⟨pubkey, ip, (← Sys.localPort fd), 1⟩
  let port ← Udp.over sock 5 0 Xdp.Port.off false
  let _ ← Sys.sendTo fd ip (← Sys.localPort sock) (shred file last ++ Fast.push32 ByteArray.empty 0)
  let (found, _) ← RunBlock.fetchFrom port seed pubkey #[peer] slot 2 500 cached Shred.maxData leader
  IO.println s!"newly learned end: {found.have_}/{found.wanted}, complete {found.complete}"
  let (resumed, _) ← RunBlock.fetchFrom port seed pubkey #[] slot 2 0 (cached.push (shred file last)) last leader
  IO.println s!"already known end: {resumed.have_}/{resumed.wanted}, complete {resumed.complete}"
  Sys.close fd
  Sys.close sock
