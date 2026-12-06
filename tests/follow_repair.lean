import FollowTile

/-! A slot starts with its next-to-last shred over Turbine. A loopback repair peer serves only
the last shred. The rest of the bundled block can then arrive only over Turbine. -/

def waitFor (m : Ipc.Metrics) (counter : Nat) : IO Bool := do
  for _ in [0:1000] do
    if (← m.get counter) != 0 then
      return true
    IO.sleep 10
  return false

def shred (file : ByteArray) (i : Nat) : ByteArray :=
  file.extract (104 + i * Shred.dataPayload) (104 + (i + 1) * Shred.dataPayload)

def main : IO Unit := do
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  let count := (file.size - 104) / Shred.dataPayload
  let last := shred file (count - 1)
  let version := (Shred.parse last).version
  let loopback : UInt32 := 0x7f000001
  let fd ← Sys.udpSocket
  if Sys.isErr (← Sys.bind fd loopback 0) then
    IO.println "loopback repair socket unavailable"
    return
  let peer := packAddr loopback (← Sys.localPort fd)
  let directory ← Directory.create
  -- Two of 61 directory rows have a repair address. The socket receives requests for both keys.
  let mut nodes := (Nodes.create 64).insert file 8
  for i in [1:61] do
    nodes := nodes.insert (Sha256.hash (Wire.putU64 ByteArray.empty i.toUInt64)) 0
  for i in #[1, 6] do
    nodes := (nodes.set i Nodes.fRepair peer).set i Nodes.fShred version
  Directory.write directory nodes
  let waiter ← Ipc.Waiter.create
  let ring ← Ipc.Ring.create 512 1536 waiter
  let sh : Shared := {
    metrics := (← Ipc.Metrics.create), sock := noFd, toVerify := #[], toGossip := #[],
    toNet := (← Outbound.create 2 1536 waiter), gossipWaiter := waiter, directory := directory, httpFd := noFd,
    tvuSock := noFd, toBlocks := #[ring], toRepair := (← Ipc.Ring.create 2 256 waiter),
    seenBase := (← Sys.mmapShared (256 * 256)), xdp := Xdp.Port.off, ring := false }
  let seed := Sha256.hash "follow_repair".toUTF8
  let cfg : Config := {
    seed := seed, pubkey := Ed25519.publicKey seed, publicIp := loopback, port := 0, shredVersion := version,
    entrypoints := #[], outsetUs := 1, fanout := 0, cluster := "test", httpAddr := 0, blockInterval := 0,
    tvuPort := 0, votePort := 0, followTiles := 1, schedule := ByteArray.empty, staked := ByteArray.empty,
    stakedNext := 0, epochStakes := #[], stateDir := "", net := "socket", spool := "", spoolMinFree := 0,
    tpuPort := 0, transactions := "" }
  let pid ← Sys.fork
  if pid == 0 then
    followTile sh cfg ring 0
    Sys.exit 0
  if Sys.isErr pid then
    IO.println "could not start follow tile"
    return
  routeShred sh (shred file (count - 2))
  Sys.setTimeout fd 20 10000
  let request ← Sys.recvFrom fd 2048
  let second ← Sys.recvFrom fd 2048
  let firstKey := request.data.extract 100 132
  let secondKey := second.data.extract 100 132
  IO.println s!"first eligible row in a 61-row directory is 6: {firstKey == nodes.keys.extract (6 * 32) (7 * 32)}"
  IO.println s!"two eligible directory rows reached: {firstKey.size == 32 && secondKey.size == 32 && firstKey != secondKey}"
  if request.ip == loopback && request.data.size == 160 && Wire.u32 request.data 0 == Repair.highestWindowIndex then
    let _ ← Sys.sendTo fd loopback request.port (last ++ request.data.extract 140 144)
    pure ()
  let _ ← waitFor sh.metrics M.blockRequests
  -- The tile can recognize this repeat only if it has actually filed the repair reply.
  routeShred sh last
  let repaired ← waitFor sh.metrics M.shredsDuplicate
  if repaired then
    for i in [0:count - 2] do
      routeShred sh (shred file i)
    -- When all preceding messages have been processed, either the block is verified or the
    -- tile still holds the incomplete slot and recognizes one more duplicate.
    routeShred sh last
    for _ in [0:1500] do
      if (← sh.metrics.get M.blocksOk) != 0 || (← sh.metrics.get M.shredsDuplicate) > 1 then
        break
      IO.sleep 10
  Sys.kill pid 9
  let _ ← Sys.waitChild
  Sys.close fd
  IO.println s!"repair reply filed: {repaired}, mixed block verified: {(← sh.metrics.get M.blocksOk) == 1}"
