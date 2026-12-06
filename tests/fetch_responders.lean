import RunBlock

/-! Two repair peers have replied before. The first request for each of two missing positions
should go to a different one. Both peers listen on loopback. -/
def main : IO Unit := do
  let ip : UInt32 := 0x7f000001
  let fd1 ← Sys.udpSocket
  let fd2 ← Sys.udpSocket
  let fd ← Sys.udpSocket
  if Sys.isErr (← Sys.bind fd1 ip 0) || Sys.isErr (← Sys.bind fd2 ip 0) || Sys.isErr (← Sys.bind fd ip 0) then
    IO.println "could not bind loopback"
    return
  let port ← Udp.over fd 5 0 Xdp.Port.off false
  let seed := Sha256.hash "fetch responders".toUTF8
  let pubkey := Ed25519.publicKey seed
  let peers : Array RunBlock.Peer := #[⟨pubkey, ip, (← Sys.localPort fd1), 1⟩, ⟨pubkey, ip, (← Sys.localPort fd2), 1⟩]
  let _ ← RunBlock.fetchFrom port seed pubkey peers 1 0 120 #[] 1 ByteArray.empty
  Sys.setTimeout fd1 20 20
  Sys.setTimeout fd2 20 20
  let a ← Sys.recvFrom fd1 2048
  let b ← Sys.recvFrom fd2 2048
  IO.println s!"both responders got a request: {a.data.size != 0 && b.data.size != 0}"
  -- Only one peer has replied in this fetch. Give that peer the first chance at one position;
  -- when it stays silent, the other candidate can still receive a retry for the same position.
  let retryPeers : Array RunBlock.Peer := #[⟨pubkey, ip, (← Sys.localPort fd1), 1⟩, ⟨pubkey, ip, (← Sys.localPort fd2), 2⟩]
  let _ ← RunBlock.fetchFrom port seed pubkey retryPeers 2 0 600 #[] 0 ByteArray.empty
  let mut retried := false
  for _ in [0:4] do
    let d ← Sys.recvFrom fd2 2048
    if d.data.size == 160 && Wire.u64 d.data 144 == 2 then
      retried := true
  IO.println s!"another candidate got the retry: {retried}"
  Sys.close fd
  Sys.close fd1
  Sys.close fd2
