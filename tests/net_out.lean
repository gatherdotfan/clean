import GossipTile
import RepairTile

/-! Without starting a network sender, fill gossip's outbound queue, then let the repair tile
answer a request. A full gossip queue must leave the repair tile room for its ping. -/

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
    tvuSock := noFd, toBlocks := #[], toRepair := (← Ipc.Ring.create 2 256 (← Ipc.Waiter.create)),
    seenBase := 0, xdp := Xdp.Port.off, ring := false }
  let seed := Sha256.hash "test node".toUTF8
  let cfg : Config := {
    seed := seed, pubkey := Ed25519.publicKey seed, publicIp := 0x7f000001, port := 8001,
    shredVersion := 1, entrypoints := #[packAddr 0x7f000001 8002], outsetUs := 1, fanout := 0,
    cluster := "test", httpAddr := 0, blockInterval := 0, tvuPort := 0, votePort := 0, followTiles := 0,
    schedule := ByteArray.empty, staked := ByteArray.empty, stakedNext := 0, epochStakes := #[],
    stateDir := "", net := "socket", spool := "", spoolMinFree := 0, tpuPort := 0, transactions := "" }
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
  let request := Repair.request Repair.windowIndex peer (Ed25519.publicKey peer) cfg.pubkey (← Sys.nowMs) 1 2 3
  -- A documentation address, used only as a queue tag. No socket is open.
  let _ ← sh.toRepair.push (packAddr 0xc0000201 8003) request
  for _ in [0:1000] do
    if (← sh.metrics.get M.repairPings) != 0 then
      break
    IO.sleep 10
  let pings ← sh.metrics.get M.repairPings
  let after ← sh.toNet.dropped
  Sys.kill pid 9
  let _ ← Sys.waitChild
  IO.println s!"gossip drops: {before}, repair pings: {pings}, additional drops: {after - before}"
