import FollowTile

/-! The schedule already covers this slot, but the executor has not yet published its epoch's
stakes. The real follow tile should resume forwarding when the file appears, in that same slot.
One staked node (ours) and one unstaked child on loopback give every shred the same route. -/

def oneStaked (epoch : UInt64) (node : ByteArray) : Snapshot.EpochStakes :=
  ⟨epoch, 1, #[⟨node, node, 1, Fast.zeroed 48 48, node, 0⟩]⟩

def shred (file : ByteArray) (index : Nat) : ByteArray :=
  file.extract (104 + index * Shred.dataPayload) (104 + (index + 1) * Shred.dataPayload)

def main : IO Unit := do
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  let leader := file.extract 8 40
  let first := shred file 0
  let header := Shred.parse first
  let seed := Sha256.hash "follow_stakes_retry".toUTF8
  let me := Ed25519.publicKey seed
  let epoch : UInt64 := 1100
  let schedule := LeaderSchedule.entry (oneStaked epoch leader) header.slot 4 0
  let dir := s!"build/tests/follow-stakes-{← Sys.getpid}"
  Sys.mkdir dir
  Sys.mkdir s!"{dir}/live"
  let path := s!"{dir}/live/stakes-{epoch}.bin"
  Sys.unlink path

  let loopback : UInt32 := 0x7f000001
  let fd ← Sys.udpSocket
  if Sys.isErr (← Sys.bind fd loopback 0) then
    IO.println "loopback child socket unavailable"
    return
  let directory ← Directory.create
  let nodes := (Nodes.create 1).insert (Sha256.hash "child".toUTF8) 0
  Directory.write directory ((nodes.set 0 Nodes.fShred header.version).set 0 Nodes.fTvu (packAddr loopback (← Sys.localPort fd)))
  let waiter ← Ipc.Waiter.create
  let ring ← Ipc.Ring.create 128 1536 waiter
  let sh : Shared := {
    metrics := (← Ipc.Metrics.create), sock := noFd, toVerify := #[], toGossip := #[],
    toNet := (← Outbound.create 2 1536 waiter), gossipWaiter := waiter, directory := directory, httpFd := noFd,
    tvuSock := noFd, toBlocks := #[ring], toRepair := (← Ipc.Ring.create 2 256 waiter),
    seenBase := (← Sys.mmapShared (256 * 256)), xdp := Xdp.Port.off, ring := false }
  let cfg : Config := {
    seed := seed, pubkey := me, publicIp := loopback, port := 0, shredVersion := header.version,
    entrypoints := #[], outsetUs := 1, fanout := 0, cluster := "test", httpAddr := 0, blockInterval := 0,
    tvuPort := 0, votePort := 0, followTiles := 1, schedule := schedule, staked := ByteArray.empty,
    stakedNext := 0, epochStakes := #[], stateDir := dir, net := "socket", spool := "", spoolMinFree := 0,
    tpuPort := 0, transactions := "" }
  let pid ← Sys.fork
  if pid == 0 then
    followTile sh cfg ring 0
    Sys.exit 0
  if Sys.isErr pid then
    IO.println "could not start follow tile"
    return
  routeShred sh first
  for _ in [0:500] do
    if (← sh.metrics.get M.shredTip) == header.slot then
      break
    IO.sleep 10
  let started := (← sh.metrics.get M.shredTip) == header.slot
  let before ← sh.metrics.get M.shredsRetransmitted
  let written ← Sys.writeFileAtomic path (oneStaked epoch me).toBytes
  Sys.setTimeout fd 20 100
  let mut forwarded := false
  for i in [1:51] do
    let p := shred file i
    routeShred sh p
    let d ← Sys.recvFrom fd 1536
    if d.data.size == Shred.dataPayload && (Shred.parse d.data).slot == header.slot && d.data == shred file (Shred.parse d.data).index.toNat then
      forwarded := true
      break
  Sys.kill pid 9
  let _ ← Sys.waitChild
  Sys.close fd
  Sys.unlink path
  IO.println s!"before stakes: accepted {started}, forwarded {before}; after publishing: written {written}, forwarded {forwarded}"
