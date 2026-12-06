#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Schedule the two observations of a generation while using the real HTTP tile and reader.
# Both banks hold completed publications. The moving sequence eventually settles on the empty
# bank, so this fixture also terminates if the reader has no retry budget.
cp -R client "$tmp/client"
python3 - "$tmp/client/Directory.lean" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
source = p.read_text()
start = source.index("def read (base : UInt64)")
end = source.index("\n/--", start)
reader = source[start:end]
assert reader.count("Mem.load64 base") == 2, "expected the two generation observations in Directory.read"
observe = """
def observeForTest (base : UInt64) : IO UInt64 := do
  if (← Mem.load64 (base + 40)) == 0 then return (← Mem.load64 base)
  let calls ← Mem.load64 (base + 32)
  Mem.store64 (base + 32) (calls + 1)
  return if calls < 32 then 2 * calls else 6

"""
p.write_text(source[:start] + observe +
             reader.replace("Mem.load64 base", "observeForTest base") + source[end:])
PY

cat > "$tmp/probe.lean" <<'LEAN'
import HttpTile

def hasText (body : ByteArray) (text : String) : Bool :=
  RunBlock.findAt body text.toUTF8 0 < body.size

def moving (dir : UInt64) : IO Unit := do
  Mem.store64 (dir + 32) 0
  Mem.store64 (dir + 40) 1

def main : IO Unit := do
  let ip : UInt32 := 0x7f000001
  let fd ← Sys.listenTcp ip 0
  if Sys.isErr fd then
    IO.println "loopback listener unavailable"
    return
  let port ← Sys.localPort fd
  let dir ← Directory.create
  let waiter ← Ipc.Waiter.create
  let ring ← Ipc.Ring.create 2 256 waiter
  let sh : Shared := {
    metrics := (← Ipc.Metrics.create), sock := noFd, toVerify := #[], toGossip := #[],
    toNet := (← Outbound.create 2 256 waiter), gossipWaiter := waiter, directory := dir,
    httpFd := fd, tvuSock := noFd, toBlocks := #[], toRepair := ring, seenBase := 0,
    xdp := Xdp.Port.off, ring := false }
  let key := Fast.zeroed 32 32
  let cfg : Config := {
    seed := ByteArray.empty, pubkey := key, publicIp := ip, port := 0,
    shredVersion := 0, entrypoints := #[], outsetUs := 0, fanout := 0, cluster := "test",
    httpAddr := 0, blockInterval := 0, tvuPort := 0, votePort := 0, followTiles := 0,
    schedule := ByteArray.empty, staked := ByteArray.empty, stakedNext := 0, epochStakes := #[],
    stateDir := "", net := "socket", spool := "", spoolMinFree := 0, tpuPort := 0, transactions := "" }
  let empty := Nodes.create 4
  Directory.write dir empty
  Directory.write dir ((empty.append key 0).set 0 Nodes.fClient 4)
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    httpTile sh cfg
    Sys.exit 0
  moving dir
  let cold ← RunBlock.httpGet ip port "/nodes.json"
  IO.println s!"busy before first snapshot: unavailable {cold.size == 0}"
  Mem.store64 (dir + 40) 0
  let warm ← RunBlock.httpGet ip port "/nodes.json"
  IO.println s!"completed node publication: {hasText warm "\"clientId\": 3"}"
  moving dir
  let retained ← RunBlock.httpGet ip port "/nodes.json"
  let reads ← Mem.load64 (dir + 32)
  IO.println s!"busy node list: retained {hasText retained "\"clientId\": 3"}, observations {reads}"
  moving dir
  let metrics ← RunBlock.httpGet ip port "/metrics"
  IO.println s!"busy metrics: retained {hasText metrics "leansol_nodes_by_client{client=\"Agave\"} 1"}"
  Mem.store64 (dir + 40) 0
  Directory.write dir empty
  let cleared ← RunBlock.httpGet ip port "/nodes.json"
  IO.println s!"published empty: accepted {cleared.size != 0 && !hasText cleared "\"clientId\""}"
  Sys.kill pid 9
  let _ ← Sys.waitChild
  Sys.close fd
LEAN

build/leanc -I rt -I lib -I "$tmp/client" -o "$tmp/probe" "$tmp/probe.lean"
"$tmp/probe" >"$tmp/out"
cat >"$tmp/expected" <<'WANT'
busy before first snapshot: unavailable true
completed node publication: true
busy node list: retained true, observations 8
busy metrics: retained true
published empty: accepted true
WANT
diff -u "$tmp/expected" "$tmp/out"
