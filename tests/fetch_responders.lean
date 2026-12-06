import RunBlock

/-! Two repair peers have replied before. The first request for each of two missing positions
should go to a different one. Both peers listen on loopback. -/
def gotRequest (fd slot : UInt64) : IO Bool := do
  for _ in [0:8] do
    let d ← Sys.recvFrom fd 2048
    if d.data.size == 0 then return false
    if d.data.size == 160 && Wire.u64 d.data 144 == slot then return true
  return false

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
  let retried ← gotRequest fd2 2
  IO.println s!"another candidate got the retry: {retried}"
  let lastCandidate ← gotRequest silent 2
  IO.println s!"last candidate also got a retry with one responder: {lastCandidate}"
  -- Order: two known responders, then a silent candidate. The retry must wrap to the
  -- other responder without spending a request on the silent one.
  let mixed := peers.push ⟨pubkey, ip, (← Sys.localPort silent), 2⟩
  let _ ← RunBlock.fetchFrom port seed pubkey mixed 3 0 650 #[] 0 ByteArray.empty
  let first ← gotRequest fd1 3
  let second ← gotRequest fd2 3
  let skipped ← gotRequest silent 3
  IO.println s!"both responders asked: {first && second}, silent peer asked: {skipped}"
  Sys.close silent
  Sys.close fd
  Sys.close fd1
  Sys.close fd2
