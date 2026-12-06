import RunBlock

/-! Two repair peers have replied before. The first request for each of two missing positions
should go to a different one. Both peers listen on loopback. -/
def requestNonce (fd slot : UInt64) : IO UInt64 := do
  for _ in [0:8] do
    let d ← Sys.recvFrom fd 2048
    if d.data.size == 0 then return 0
    if d.data.size == 160 && Wire.u64 d.data 144 == slot then return Wire.u32 d.data 140
  return 0

def main : IO Unit := do
  let ip : UInt32 := 0x7f000001
  let fd1 ← Sys.udpSocket
  let fd2 ← Sys.udpSocket
  let silent ← Sys.udpSocket
  let fd ← Sys.udpSocket
  if Sys.isErr (← Sys.bind fd1 ip 0) || Sys.isErr (← Sys.bind fd2 ip 0) ||
      Sys.isErr (← Sys.bind silent ip 0) || Sys.isErr (← Sys.bind fd ip 0) then
    IO.println "could not bind loopback"
    return
  let port ← Udp.over fd 5 0 Xdp.Port.off false
  let seed := Sha256.hash "fetch responders".toUTF8
  let pubkey := Ed25519.publicKey seed
  let peers : Array RunBlock.Peer := #[⟨pubkey, ip, (← Sys.localPort fd1), 1⟩, ⟨pubkey, ip, (← Sys.localPort fd2), 1⟩]
  let _ ← RunBlock.fetchFrom port seed pubkey peers 1 0 120 #[] 1 ByteArray.empty
  Sys.setTimeout fd1 20 20
  Sys.setTimeout fd2 20 20
  Sys.setTimeout silent 20 20
  let a ← Sys.recvFrom fd1 2048
  let b ← Sys.recvFrom fd2 2048
  IO.println s!"both responders got a request: {a.data.size != 0 && b.data.size != 0}"
  -- Only one peer has replied in this fetch. Give that peer the first chance at one position;
  -- when it stays silent, the other candidate can still receive a retry for the same position.
  let retryPeers : Array RunBlock.Peer := #[⟨pubkey, ip, (← Sys.localPort fd1), 1⟩, ⟨pubkey, ip, (← Sys.localPort fd2), 2⟩, ⟨pubkey, ip, (← Sys.localPort silent), 2⟩]
  let _ ← RunBlock.fetchFrom port seed pubkey retryPeers 2 0 850 #[] 0 ByteArray.empty
  let retried ← requestNonce fd2 2
  IO.println s!"another candidate got the retry: {retried != 0}"
  let lastCandidate ← requestNonce silent 2
  IO.println s!"last candidate also got a retry with one responder: {lastCandidate != 0}"
  -- The carried-over responders lack this position. The first new candidate also
  -- lacks it; the second holds the authentic last shred from the bundled block.
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  let index := (file.size - 104) / Shred.dataPayload - 1
  let shred := file.extract (104 + index * Shred.dataPayload) (104 + (index + 1) * Shred.dataPayload)
  let slot := (Shred.parse shred).slot
  let serving ← Sys.udpSocket
  if Sys.isErr (← Sys.bind serving ip 0) then
    IO.println "could not bind fresh peer"
    return
  let candidates := (peers.push ⟨pubkey, ip, (← Sys.localPort silent), 0⟩).push
    ⟨pubkey, ip, (← Sys.localPort serving), 0⟩
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    let d ← Sys.recvFrom serving 2048
    if d.data.size == 160 && Wire.u32 d.data 0 == Repair.windowIndex &&
        Wire.u64 d.data 144 == slot && Wire.u64 d.data 152 == index.toUInt64 then
      let _ ← Sys.sendTo serving d.ip d.port (shred ++ d.data.extract 140 144)
      pure ()
    Sys.exit 0
  if Sys.isErr pid then
    IO.println "could not start fresh peer"
    return
  let (found, _) ← RunBlock.fetchFrom port seed pubkey candidates slot 1 2000 #[] index (file.extract 8 40)
  Sys.kill pid 9
  let _ ← Sys.waitChild
  let first ← requestNonce fd1 slot
  let second ← requestNonce fd2 slot
  let probe ← requestNonce silent slot
  IO.println s!"both responders tried before a new peer: {first != 0 && second != 0 && first < probe && second < probe}"
  let nextResponder ← requestNonce (if first < second then fd1 else fd2) slot
  IO.println s!"preferred rotation continued after probing: {probe != 0 && nextResponder > probe}"
  IO.println s!"later new peer completed the fetch: {found.complete && found.shreds[index]! == shred}"
  Sys.close serving
  Sys.close silent
  Sys.close fd
  Sys.close fd1
  Sys.close fd2
