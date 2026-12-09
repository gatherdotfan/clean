import Layout
import NetTiles
import VerifyTile
import GossipTile
import Dashboard
import HttpTile
import RunProgram
import RunTx
import RunBlock
import RunSnapshot
import RunReplay
import RunQuic
import RunVote
import RunLoad
import Solana.LeaderSchedule
import BlockTile
import TurbineTile
import FollowTile
import RepairTile
import TpuTile
import Net.Dns
import Net.Limits

/-!
# lean-solana-client

The supervisor: parse the command line, find the cluster, create the shared
memory, fork the tiles, then sit in a loop drawing the dashboard and making
sure every tile is still alive.
-/

def usage : String :=
  "lean-solana-client — a Solana gossip client written in Lean, compiled by leanc\n" ++
  "\n" ++
  "usage: leansol [options]\n" ++
  "  --cluster NAME      mainnet (default), testnet or devnet\n" ++
  "  --entrypoint HOST   gossip entrypoint to join through (host or host:port; repeatable)\n" ++
  "  --port N            UDP port to bind (default: chosen by the kernel)\n" ++
  "  --tiles N           number of signature-verification processes (default 4, max 16)\n" ++
  "  --fanout N          peers pulled from every 200 ms, besides entrypoints (default 12)\n" ++
  "  --tvu-port N        receive every block: advertise UDP port N for shreds and listen on it.\n" ++
  "                      Both it and --port must be reachable from the internet (validators ping the\n" ++
  "                      gossip port before they believe a node exists); they may be the same port.\n" ++
  "  --tpu-port N        take transactions over QUIC on UDP port N (named in gossip, for wallets and RPC\n" ++
  "                      nodes to send to the leaders ahead), and pass those valid on their own to the\n" ++
  "                      executor (--transactions), for the blocks this node leads\n" ++
  "  --transactions FILE pass them in a ring kept in FILE (best in /dev/shm), which\n" ++
  "                      `leansol replay --live --transactions FILE` takes them from\n" ++
  "  --vote-port N       tell validators, in gossip, to send their votes to UDP port N, where\n" ++
  "                      `leansol vote` takes them (it must be reachable from the internet)\n" ++
  "  --follow-tiles N    processes that assemble and verify the blocks received that way (default 6)\n" ++
  "  --net uring|socket|xdp  how the port's datagrams are moved: uring (the default) through io_uring,\n" ++
  "                      falling back to one system call a datagram (socket) where the kernel forbids it;\n" ++
  "                      xdp (experimental) takes them from the network card's queues with AF_XDP, for a\n" ++
  "                      card that carries nothing else that matters: it attaches a program to the card\n" ++
  "                      that carries the default route, and needs CAP_NET_RAW, CAP_NET_ADMIN, CAP_BPF and\n" ++
  "                      CAP_IPC_LOCK (dropped once it is set up). If nothing arrives for 5 s the program\n" ++
  "                      is taken off again. Zero-copy is not offered: on a ConnectX-6 Lx it starved the\n" ++
  "                      card's receive queues and cut the whole machine off the network\n" ++
  "  --state DIR         a store loaded by `leansol snapshot`: the stakes in its manifest give the\n" ++
  "                      leader schedule, and each block must then be signed by its slot's leader\n" ++
  "  --spool DIR         save every block verified that way in DIR, for `leansol replay --live` to execute\n" ++
  "  --spool-min-free GB keep this much free on the spool's disk: below it blocks are not saved (and the\n" ++
  "                      node says so), and replay fetches them from validators (default 40)\n" ++
  "  --trace-blocks      say when each block received was whole, verified and saved (monotonic µs), to\n" ++
  "                      measure what follows a block's last shred (off by default)\n" ++
  "  --block-interval S  fetch a recent block from validators and verify it every S seconds\n" ++
  "                      (default 5; 0 = never)\n" ++
  "  --duration SECONDS  exit after this long (default: run until interrupted)\n" ++
  "  --plain             one status line per second instead of the dashboard\n" ++
  "  --identity FILE     keep the node's key in FILE so its identity survives restarts\n" ++
  "                      (created on first use; default: a fresh identity every run)\n" ++
  "  --json              print everything learned as one JSON document on exit\n" ++
  "                      (status lines go to stderr; runs 30 s unless --duration is given)\n" ++
  "  --json-file PATH    rewrite PATH with that JSON document every 5 seconds\n" ++
  "  --metrics [IP:]PORT serve Prometheus metrics at /metrics and the JSON at /nodes.json\n" ++
  "                      (binds 127.0.0.1 unless an IP is given; 0.0.0.0 for all interfaces)\n" ++
  "  --help              this text\n" ++
  "\n" ++
  "       leansol run PROGRAM.so [options]   execute an on-chain program locally\n" ++
  "                                          (see `leansol run --help`)\n" ++
  "       leansol tx TRANSACTION [options]   apply a signed transaction to accounts, locally\n" ++
  "                                          (see `leansol tx --help`)\n" ++
  "       leansol block [SLOT] [options]     fetch a block from the cluster and verify it\n" ++
  "                                          (see `leansol block --help`)\n" ++
  "       leansol snapshot [options]         load the chain's state from a snapshot, verifying it\n" ++
  "       leansol account ADDRESS            look an account up in the loaded state\n" ++
  "                                          (see `leansol snapshot --help`)\n" ++
  "       leansol replay [options]           execute blocks against the loaded state and compare\n" ++
  "                                          bank hashes (see `leansol replay --help`)\n" ++
  "       leansol quic IP:PORT [PROTOCOL]    open the kind of connection validators vote over,\n" ++
  "                                          and say who answered\n" ++
  "       leansol vote [options]             vote on the blocks the executor reports, and exchange votes\n" ++
  "                                          with the other validators (see `leansol vote --help`)\n" ++
  "       leansol load [options]             transactions at a steady rate to this node's TPU, on loopback\n" ++
  "                                          only (the local cluster's load: `leansol load --help`)\n"

def die (msg : String) : IO Unit := do
  IO.eprintln s!"leansol: {msg}"
  Sys.exit 1

/-- True when `s` is a non-empty run of decimal digits short enough not to overflow. -/
def isNumber (s : String) : Bool := Id.run do
  let b := s.toUTF8
  if b.size == 0 || b.size > 9 then
    return false
  for c in b do
    if c < 48 || c > 57 then
      return false
  return true

/-- Says if the kernel gave socket `fd` (for `what`) less receive buffer than `asked` (`Limits`). -/
def warnShort (what : String) (fd asked : UInt64) : IO Unit := do
  let got ← Sys.recvBuffer fd
  if got < asked then
    let rmem := Limits.decimal (← Sys.readFile "/proc/sys/net/core/rmem_max" 64)
    IO.eprintln (Limits.warning what asked got rmem)

/-- What the kernel dropped for lack of room on the gossip and shred ports (`Limits.drops`). -/
def udpDrops (port tvuPort : UInt16) : IO UInt64 := do
  let v4 ← Sys.readFile "/proc/net/udp" 0x400000
  let v6 ← Sys.readFile "/proc/net/udp6" 0x400000
  let mut n := Limits.drops v4 port + Limits.drops v6 port
  if tvuPort != 0 && tvuPort != port then
    n := n + Limits.drops v4 tvuPort + Limits.drops v6 tvuPort
  return n

/-- The numeric value of option `name`, or exit with a message. -/
def numberArg (name value : String) : IO Nat := do
  if !(isNumber value) then
    die s!"{name} expects a number, got '{value}'"
  return value.toNat!

/-- Names that end up inside JSON and metric labels: keep them plain. -/
def isPlainName (s : String) : Bool := Id.run do
  let b := s.toUTF8
  if b.size == 0 || b.size > 32 then
    return false
  for c in b do
    let ok := (c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c == 45 || c == 95 || c == 46
    if !ok then
      return false
  return true

/-- Parses `PORT` or `IP:PORT` for a listening socket, packed as an address.
Without an IP the loopback interface is used. Returns 0 when malformed. -/
def parseListen (v : String) : UInt64 := Id.run do
  let b := v.toUTF8
  let mut colon := b.size
  for h : i in [0:b.size] do
    if b[i] == 58 then
      colon := i
  let portText := if colon >= b.size then v else String.fromUTF8! (b.extract (colon + 1) b.size)
  if !(isNumber portText) then
    return 0
  let port := portText.toNat!
  if port == 0 || port > 65535 then
    return 0
  if colon == b.size then
    return packAddr 0x7F000001 port.toUInt16
  let host := String.fromUTF8! (b.extract 0 colon)
  let ip := Ip.parse host
  if ip == 0 && host != "0.0.0.0" then
    return 0
  return packAddr ip port.toUInt16

/-- Parses an entrypoint. A host without an explicit port uses 8001. -/
def splitHostPort (s : String) : IO (String × UInt16) := do
  let b := s.toUTF8
  for h : i in [0:b.size] do
    if b[i] == 58 then
      let portText := String.fromUTF8! (b.extract (i + 1) b.size)
      let port ← numberArg "--entrypoint port" portText
      if port == 0 || port > 65535 then
        die s!"--entrypoint port must be between 1 and 65535, got '{portText}'"
      return (String.fromUTF8! (b.extract 0 i), port.toUInt16)
  return (s, 8001)

/-- Forks a child. Returns true in the child, after arranging for it to die with the supervisor. -/
def spawn (pids : Array UInt64) : IO (Array UInt64 × Bool) := do
  let pid ← Sys.fork
  if pid == 0 then
    Sys.dieWithParent
    return (pids, true)
  if Sys.isErr pid then
    die "fork failed"
  return (pids.push pid, false)

def killAll (pids : Array UInt64) : IO Unit := do
  for pid in pids do
    Sys.kill pid 9

def main : IO Unit := do
  -- ------------------------------------------------------------ command line
  let args ← RunProgram.args
  let command := RunProgram.part args 1
  if command == "run" then
    RunProgram.main
    return
  if command == "tx" then
    RunTx.main
    return
  if command == "block" then
    RunBlock.main
    return
  if command == "replay" then
    RunReplay.main
    return
  if command == "snapshot" then
    RunSnapshot.main
    return
  if command == "quic" then
    RunQuic.main
    return
  if command == "vote" then
    RunVote.main
    return
  if command == "load" then
    RunLoad.main
    return
  if command == "account" then
    RunSnapshot.account
    return
  let mut cluster := "mainnet"
  let mut hosts : Array (String × UInt16) := #[]
  let mut port : UInt16 := 0
  let mut tiles := 4
  let mut fanout := 12
  let mut blockInterval : UInt64 := 5
  let mut tvuPort : UInt16 := 0
  let mut votePort : UInt16 := 0
  let mut tpuPort : UInt16 := 0
  let mut transactions := ""
  let mut followTiles := 6
  let mut net := "uring"
  let mut spool := ""
  let mut spoolMinFree := Spool.defaultMinFree
  let mut traceBlocks := false
  let mut stateDir := ""
  let mut duration := 0
  let mut plain := !(← Sys.isTty 1)
  let mut jsonOut := false
  let mut jsonFile := ""
  let mut identityFile := ""
  let mut listen : UInt64 := 0
  let mut i := 1
  while i < args.size do
    let a := RunProgram.part args i
    let hasValue := i + 1 < args.size
    if a == "--help" || a == "-h" then
      IO.print usage
      return
    else if a == "--plain" then
      plain := true
      i := i + 1
    else if a == "--trace-blocks" then
      traceBlocks := true
      i := i + 1
    else if a == "--json" then
      jsonOut := true
      plain := true
      i := i + 1
    else if !hasValue then
      IO.eprint usage
      Sys.exit 2
    else
      let v := RunProgram.part args (i + 1)
      if a == "--cluster" then
        cluster := v
      else if a == "--entrypoint" then
        hosts := hosts.push (← splitHostPort v)
      else if a == "--port" then
        port := (← numberArg a v).toUInt16
      else if a == "--tiles" then
        tiles := ← numberArg a v
      else if a == "--fanout" then
        fanout := ← numberArg a v
      else if a == "--block-interval" then
        blockInterval := (← numberArg a v).toUInt64
      else if a == "--tvu-port" then
        let n ← numberArg a v
        if n > 65535 then
          die s!"{a} must be between 0 and 65535, got '{v}'"
        tvuPort := n.toUInt16
      else if a == "--tpu-port" then
        tpuPort := (← numberArg a v).toUInt16
      else if a == "--transactions" then
        transactions := v
      else if a == "--vote-port" then
        votePort := (← numberArg a v).toUInt16
      else if a == "--follow-tiles" then
        followTiles := ← numberArg a v
      else if a == "--net" then
        if v != "xdp" && v != "uring" && v != "socket" then
          die "--net takes xdp, uring or socket"
        net := v
      else if a == "--state" then
        stateDir := v
      else if a == "--spool" then
        spool := v
      else if a == "--spool-min-free" then
        spoolMinFree := (← numberArg a v).toUInt64 * 1000000000
      else if a == "--duration" then
        duration := ← numberArg a v
      else if a == "--json-file" then
        jsonFile := v
      else if a == "--identity" then
        identityFile := v
      else if a == "--metrics" then
        listen := parseListen v
        if listen == 0 then
          die s!"--metrics expects PORT or IP:PORT, got '{v}'"
      else
        IO.eprint usage
        Sys.exit 2
      i := i + 2
  if tiles == 0 || tiles > 16 then
    die "--tiles must be between 1 and 16"
  if tvuPort != 0 && followTiles == 0 then
    die "--follow-tiles must be at least 1 with --tvu-port: the shreds received would have no process to assemble them"
  if !(isPlainName cluster) then
    die "--cluster must be a plain name (letters, digits, '-', '_', '.')"
  if jsonOut && duration == 0 then
    duration := 30
  if hosts.size == 0 then
    let domain := if cluster == "mainnet" then "mainnet-beta.solana.com"
      else if cluster == "testnet" then "testnet.solana.com"
      else if cluster == "devnet" then "devnet.solana.com"
      else ""
    if domain == "" then
      die s!"unknown cluster '{cluster}' (expected mainnet, testnet or devnet)"
    for hostPrefix in #["entrypoint.", "entrypoint2.", "entrypoint3."] do
      hosts := hosts.push (hostPrefix ++ domain, 8001)

  if spool != "" then
    let result ← Sys.mkdirResult spool
    if Sys.isErr result then
      if Sys.errno result != 17 then -- EEXIST
        die s!"cannot create --spool directory {spool} (errno {Sys.errno result})"
      -- O_PATH | O_DIRECTORY checks the existing entry without requiring read access.
      let fd ← Sys.openFile spool 0x210000
      if Sys.isErr fd then
        let why := if Sys.errno fd == 20 then "not a directory" else s!"errno {Sys.errno fd}"
        die s!"cannot use --spool directory {spool} ({why})"
      Sys.close fd

  -- ------------------------------------------------- find the cluster and us
  let mut entrypoints : Array UInt64 := #[]
  let mut publicIp : UInt32 := 0
  let mut shredVersion : UInt64 := 0
  for endpoint in hosts do
    let (host, eport) := endpoint
    let ip ← Dns.resolve host
    if ip == 0 then
      IO.eprintln s!"leansol: cannot resolve {host}, skipping"
      continue
    entrypoints := entrypoints.push (packAddr ip eport)
    if shredVersion == 0 then
      -- the entrypoint tells us our public address and the cluster's shred version
      let echo ← Gossip.ipEcho ip eport
      if echo.shredVersion != 0 then
        publicIp := echo.ip
        shredVersion := echo.shredVersion
    IO.eprintln s!"leansol: entrypoint {host} is {Ip.toString ip}:{eport}"
  if entrypoints.size == 0 then
    die "no entrypoint could be resolved"
  if shredVersion == 0 then
    die "no entrypoint answered the IP echo request (is outbound TCP to the gossip port blocked?)"

  -- ------------------------------------------------------- identity & socket
  let mut seed ← IO.getRandomBytes 32
  if identityFile != "" then
    -- a new key is made only when there is no file: one that is there and cannot be read (its
    -- permissions, too many open files, ...) is the node's key all the same, and is never replaced
    let (why, saved) ← Sys.readFileOrWhy identityFile 64
    if why == 0 then
      if saved.size != 32 then
        die s!"{identityFile} is not an identity file (expected 32 bytes, found {saved.size})"
      seed := saved
    else if why != 2 then
      die s!"cannot read identity file {identityFile} (errno {why}); it is left as it is"
    else if !(← Sys.createFileNew identityFile seed 0x180) then
      -- 0600: the file is the node's secret key
      die s!"cannot create identity file {identityFile}"
    -- Once the key exists, a later startup will read it rather than stage another key.
    Sys.cleanIdentityTemps identityFile
  let pubkey := Ed25519.publicKey seed
  let sock ← Sys.udpSocket
  if Sys.isErr sock then
    die "cannot create a UDP socket"
  if Sys.isErr (← Sys.bind sock 0 port) then
    die s!"cannot bind UDP port {port}"
  Sys.setRecvBuffer sock 0x800000
  warnShort "gossip" sock 0x800000
  Sys.setTimeout sock 20 500
  let boundPort ← Sys.localPort sock
  -- how the port's datagrams move: the network card's queues if this process may set that up (then it
  -- needs no privileges any more), else io_uring, else a system call each
  let mut xdp := Xdp.Port.off
  if net == "xdp" then
    let (x, why) ← Xdp.setUp sock boundPort ""
    xdp := x
    if x.queues.size == 0 then
      IO.eprintln s!"leansol: AF_XDP is not used ({why}): io_uring instead"
  let _ ← Sys.dropCapabilities
  let probe ← Uring.Ring.create sock 0 1 0
  if probe.fd != 0 then
    Sys.close probe.fd
  let netMode := if xdp.queues.size != 0 then xdp.mode else if net != "socket" && probe.fd != 0 then "io_uring" else "system calls"
  IO.eprintln s!"leansol: UDP port {boundPort} by {netMode}"
  let outsetUs := (← Sys.nowMs) * 1000
  -- the leader schedule, if a snapshot has been loaded: computed once here, inherited by every tile
  let mut schedule := ByteArray.empty
  let mut epochSchedule := EpochSchedule.mainnet
  let mut staked := ByteArray.empty
  let mut stakedNext : UInt64 := 0
  let mut epochStakes : Array Snapshot.EpochStakes := Array.emptyWithCapacity 0
  if stateDir != "" then
    let fd ← Sys.openFile s!"{stateDir}/manifest.bin" 0
    if Sys.isErr fd then
      die s!"{stateDir} holds no snapshot manifest (load one with: leansol snapshot)"
    let bytes ← Sys.readAt fd 0 (← Sys.fileSize fd).toNat
    Sys.close fd
    let manifest := Snapshot.parse bytes
    if manifest.error != "" then
      die s!"{stateDir}/manifest.bin: {manifest.error}"
    epochSchedule := LeaderSchedule.epochsOf manifest
    let (extended, wrong) ← LeaderSchedule.extend epochSchedule (LeaderSchedule.table manifest 0) s!"{stateDir}/live" 0
    schedule := extended
    if wrong != "" then
      IO.eprintln s!"leansol: {stateDir}/live {wrong}: the leader schedule is not known past the epoch before it"
    -- (the stakes of those epochs, for the follow tiles' turbine trees; and the validators with stake in them,
    -- for the gossip tile)
    epochStakes := manifest.epochStakes
    for e in manifest.epochStakes do
      stakedNext := max stakedNext (e.epoch + 1)
      for v in e.voters do
        if v.stake != 0 && v.node.size == 32 then
          staked := staked ++ v.node
    let (low, high) := LeaderSchedule.covers schedule
    IO.eprintln s!"leansol: leader schedule for slots {low} to {high - 1}, from the stakes in the snapshot of slot {manifest.slot} and those the executor worked out since"
  let cfg : Config :=
    { seed := seed, pubkey := pubkey, publicIp := publicIp, port := boundPort, schedule := schedule, epochSchedule := epochSchedule, staked := staked, stakedNext := stakedNext, epochStakes := epochStakes,
      shredVersion := shredVersion, entrypoints := entrypoints, outsetUs := outsetUs, fanout := fanout.toUInt32,
      cluster := cluster, httpAddr := listen, blockInterval := blockInterval, tvuPort := tvuPort, votePort := votePort, followTiles := followTiles, spool := spool, spoolMinFree := spoolMinFree, traceBlocks := traceBlocks,
      stateDir := stateDir, net := netMode, tpuPort := tpuPort, transactions := transactions }
  -- the HTTP endpoint is opened here, before forking, so that a port that
  -- is already taken is reported instead of silently missing
  let mut httpFd := noFd
  if listen != 0 then
    httpFd ← Sys.listenTcp (addrIp listen) (addrPort listen)
    if Sys.isErr httpFd then
      die s!"cannot listen on {Ip.toString (addrIp listen)}:{addrPort listen} for --metrics"
    IO.eprintln s!"leansol: serving http://{Ip.toString (addrIp listen)}:{addrPort listen}/metrics and /nodes.json"
  IO.eprintln s!"leansol: we are {Ip.toString publicIp}:{boundPort}, identity {Base58.encode pubkey}, shred version {shredVersion}"

  -- ---------------------------------------------------------- shared memory
  let metrics ← Ipc.Metrics.create
  let gossipWaiter ← Ipc.Waiter.create
  let mut toVerify : Array Ipc.Ring := #[]
  let mut toGossip : Array Ipc.Ring := #[]
  for _ in [0:tiles] do
    toVerify := toVerify.push (← Ipc.Ring.create 4096 1536 (← Ipc.Waiter.create))
    toGossip := toGossip.push (← Ipc.Ring.create 4096 1536 gossipWaiter)
  let toNet ← Outbound.create 4096 1536 (← Ipc.Waiter.create)
  let directory ← Directory.create
  -- Generation zero is a complete empty directory before any tile can publish.
  let mut directorySnap ← Directory.read directory
  let mut tvuSock := noFd
  if tvuPort != 0 && tvuPort == port then
    -- one port for gossip and shreds: the receive tile tells them apart
    tvuSock := sock
  else if tvuPort != 0 then
    tvuSock ← Sys.udpSocket
    if Sys.isErr (← Sys.bind tvuSock 0 tvuPort) then
      die s!"cannot bind UDP port {tvuPort} for shreds"
    Sys.setRecvBuffer tvuSock 0x2000000
    warnShort "shred" tvuSock 0x2000000
  let mut toBlocks : Array Ipc.Ring := #[]
  for _ in [0:followTiles] do
    toBlocks := toBlocks.push (← Ipc.Ring.create 16384 1536 (← Ipc.Waiter.create))
  let seenBase ← Sys.mmapShared 65536
  let sh : Shared :=
    { metrics := metrics, sock := sock, toVerify := toVerify, toGossip := toGossip,
      toNet := toNet, gossipWaiter := gossipWaiter, directory := directory, httpFd := httpFd,
      tvuSock := tvuSock, toBlocks := toBlocks, toRepair := (← Ipc.Ring.create 1024 256 (← Ipc.Waiter.create)),
      seenBase := seenBase, xdp := xdp, ring := net != "socket" }
  let startMs ← IO.monoMsNow
  metrics.set M.startMs startMs.toUInt64

  -- ---------------------------------------------------------------- the tiles
  let mut pids : Array UInt64 := #[]
  let (p1, child1) ← spawn pids
  pids := p1
  if child1 then
    netRx sh
    return
  let (p2, child2) ← spawn pids
  pids := p2
  if child2 then
    netTx sh
    return
  for t in [0:tiles] do
    let (p, child) ← spawn pids
    pids := p
    if child then
      verifyTile sh t
      return
  let (p3, child3) ← spawn pids
  pids := p3
  if child3 then
    gossipTile sh cfg
    return
  if tvuSock != noFd && tvuSock != sock then
    let (p6, child6) ← spawn pids
    pids := p6
    if child6 then
      turbineTile sh
      return
  if tvuSock != noFd then
    for h : k in [0:sh.toBlocks.size] do
      let (p7, child7) ← spawn pids
      pids := p7
      if child7 then
        followTile sh cfg sh.toBlocks[k] k
        return
  if cfg.spool != "" then
    let (p8, child8) ← spawn pids
    pids := p8
    if child8 then
      repairTile sh cfg
      return
  if cfg.tpuPort != 0 then
    let (p9, child9) ← spawn pids
    pids := p9
    if child9 then
      tpuTile sh cfg
      return
  if cfg.blockInterval != 0 && tvuSock == noFd then
    let (p5, child5) ← spawn pids
    pids := p5
    if child5 then
      blockTile sh cfg
      return
  if httpFd != noFd then
    let (p4, child4) ← spawn pids
    pids := p4
    if child4 then
      httpTile sh cfg
      return

  -- ----------------------------------------------------------- the supervisor
  let mut prev ← Dash.sample sh
  let mut lastFile := 0
  let mut lastDrops := 0
  let mut fileWarned := false
  if !plain then
    IO.print "\x1b[2J"
  repeat
    IO.sleep (if plain then 1000 else 500)
    let dead ← Sys.reapChild
    if dead != 0 then
      killAll pids
      die s!"tile process {dead} exited unexpectedly"
    let cur ← Dash.sample sh
    if jsonOut then
      -- stdout is reserved for the document
      IO.eprintln (← Dash.logLine sh startMs prev cur)
    else if plain then
      IO.println (← Dash.logLine sh startMs prev cur)
    else
      IO.print (← Dash.frame sh cfg startMs prev cur)
    if jsonFile != "" && cur.ms - lastFile >= 5000 then
      lastFile := cur.ms
      directorySnap ← Directory.refresh directory directorySnap
      let ok ← Sys.writeFileAtomic jsonFile (← Export.json sh cfg true directorySnap).toUTF8
      if !ok && !fileWarned then
        fileWarned := true
        IO.eprintln s!"leansol: cannot write {jsonFile}"
    if cur.ms - lastDrops >= 5000 then
      lastDrops := cur.ms
      sh.metrics.set M.udpDrops (← udpDrops cfg.port cfg.tvuPort)
    prev := cur
    if duration != 0 && (cur.ms - startMs) / 1000 >= duration then
      break
  -- render while the tiles are still alive, so the shared pages are consistent
  directorySnap ← Directory.refresh directory directorySnap
  let document ← Export.json sh cfg true directorySnap
  killAll pids
  let fileOk ← if jsonFile == "" then pure true else Sys.writeFileAtomic jsonFile document.toUTF8
  let m := sh.metrics
  let summary := s!"nodes seen: {← m.get M.nodes}, signatures verified: {← m.get M.sigOk}, bad: {← m.get M.sigBad}, chain tip: {← m.get M.tipSlot}"
  if jsonOut then
    IO.print document
    IO.eprintln summary
  else
    IO.println summary
  if !fileOk then
    die s!"cannot write final JSON to {jsonFile}"
