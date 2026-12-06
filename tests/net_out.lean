import GossipTile
import RepairTile

/-! Fill each outbound queue in turn. Repair keeps its own capacity and only counts replies
and challenges that enter its queue. -/

-- Keep the same queue-pressure test runnable against main's single-ring layout.
namespace SingleRing.Outbound
def create (slots size : UInt64) (waiter : Ipc.Waiter) : IO Ipc.Ring := Ipc.Ring.create slots size waiter
end SingleRing.Outbound

open SingleRing in
def main : IO Unit := do
  let waiter ← Ipc.Waiter.create
  let sh : Shared := {
    metrics := (← Ipc.Metrics.create), sock := noFd, toVerify := #[], toGossip := #[],
    toNet := (← Outbound.create 2 1536 waiter), gossipWaiter := waiter, directory := 0, httpFd := noFd,
    tvuSock := noFd, toBlocks := #[], toRepair := (← Ipc.Ring.create 8 256 (← Ipc.Waiter.create)),
    seenBase := 0, xdp := Xdp.Port.off, ring := false }
  let dir := "build/tests/net-out"
  Sys.mkdir dir
  let slot : UInt64 := 474319150
  let path := s!"{dir}/{slot}.block"
  let file ← IO.FS.readBinFile "tests/blocks/mainnet-474319150.block"
  let _ ← Sys.writeFileAtomic path file
  let seed := Sha256.hash "test node".toUTF8
  let cfg : Config := {
    seed := seed, pubkey := Ed25519.publicKey seed, publicIp := 0x7f000001, port := 8001,
    shredVersion := 1, entrypoints := #[packAddr 0x7f000001 8002], outsetUs := 1, fanout := 0,
    cluster := "test", httpAddr := 0, blockInterval := 0, tvuPort := 0, votePort := 0, followTiles := 0,
    schedule := ByteArray.empty, staked := ByteArray.empty, stakedNext := 0, epochStakes := #[],
    stateDir := "", net := "socket", spool := dir, spoolMinFree := 0, tpuPort := 0, transactions := "" }
  let st := State.create 2 (Nodes.create 2)
  let _ ← pullRound sh cfg st 1
  let _ ← pullRound sh cfg st 2
  IO.println s!"pulls queued across two rounds: {← sh.metrics.get M.pullsTx}"
  let before ← sh.toNet.dropped
  let pid ← Sys.fork
  if pid == 0 then
    repairTile sh cfg
    Sys.exit 0
  if Sys.isErr pid then
    IO.println "could not start repair"
    return
  let peer := Sha256.hash "test peer".toUTF8
  let key := Ed25519.publicKey peer
  let addr := packAddr 0xc0000201 8003
  let request := Repair.request Repair.windowIndex peer key cfg.pubkey (← Sys.nowMs) 1 slot 3
  -- A documentation address, used only as a queue tag. No socket is open.
  let _ ← sh.toRepair.push addr request
  for _ in [0:1000] do
    if (← sh.metrics.get M.repairPings) != 0 then
      break
    IO.sleep 10
  let pings ← sh.metrics.get M.repairPings
  let after ← sh.toNet.dropped
  IO.println s!"gossip drops: {before}, repair pings: {pings}, additional drops: {after - before}"
  match ← sh.toNet.repair.pop with
  | none => IO.println "missing initial repair ping"
  | some ping =>
    let _ ← sh.toRepair.push addr (Repair.pong peer key ping.data)
    let _ ← sh.toRepair.push addr request
    let _ ← sh.toRepair.push addr request
    for _ in [0:1000] do
      if (← sh.toNet.repair.depth) == 2 then
        break
      IO.sleep 10
    -- The known peer's third reply and a new peer's first challenge both find a full ring.
    let other := packAddr 0xc0000202 8004
    let _ ← sh.toRepair.push addr request
    let _ ← sh.toRepair.push other request
    for _ in [0:1000] do
      if (← sh.toNet.repair.dropped) >= 2 then
        break
      IO.sleep 10
    IO.println s!"full repair queue: dropped {← sh.toNet.repair.dropped}, replies counted {← sh.metrics.get M.repairsServed}, pings counted {← sh.metrics.get M.repairPings}"
    let _ ← sh.toNet.repair.pop
    let _ ← sh.toNet.repair.pop
    let _ ← sh.toRepair.push other request
    let _ ← sh.toRepair.push addr request
    let first ← sh.toNet.repair.recv 10000
    let retried := match first with
      | some msg => msg.tag == other && Repair.isPing msg.data
      | none => false
    IO.println s!"challenge retried after space became available: {retried}"
  Sys.kill pid 9
  let _ ← Sys.waitChild
  Sys.unlink path
