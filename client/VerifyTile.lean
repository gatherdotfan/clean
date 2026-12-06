import Layout
import Crypto.Ed25519
import Solana.Crds

/-!
# verify

The only tiles that run Ed25519. Each takes raw datagrams from `net-rx`,
splits gossip messages into individual records, checks every signature, and
forwards only what verified. Nothing unsigned or malformed reaches the
gossip tile, so that tile can treat its input as authenticated.
-/

/-- Hands a message to the gossip tile, waiting briefly if its ring is full. -/
def forward (ring : Ipc.Ring) (tag : UInt64) (data : ByteArray) : IO Unit := do
  for _ in [0:200] do
    if (← ring.push tag data) then
      return
    IO.sleep 1

/-- Classifies a failed record scan. Only a complete CRDS discriminant identifies an unknown tag. -/
def noteUnscannableRecord (m : Ipc.Metrics) (b : ByteArray) (tagAt : Nat) : IO Unit := do
  if Wire.adv b tagAt 4 <= b.size then
    let tag := Wire.u32 b tagAt
    if tag.toNat >= Crds.kindCount then
      M.noteUnknownTag m tag.toUInt32
      return
  M.noteMalformed m M.recordCutShort

/-- Count a message once for each semantic cause it contained. A later structural
error may already have counted the same message in the overall total. -/
def noteCrdsRejections (m : Ipc.Metrics) (reasons : UInt64) (alreadyCounted : Bool) : IO Unit := do
  if reasons == 0 then return
  if !alreadyCounted then m.add M.malformed 1
  let labels := Crds.Reject.labels
  for h : i in [0:labels.size] do
    if reasons &&& (labels[i]'h.upper).1 != 0 then m.add (M.crdsRejectionCauses + i) 1

def verifyPacket (m : Ipc.Metrics) (out : Ipc.Ring) (tile : Nat) (msg : Ipc.Msg) : IO Unit := do
  let b := msg.data
  let kind := Wire.u32 b 0
  if kind == 4 then
    -- Ping { from, token, signature over the token }
    m.add M.pingsRx 1
    if b.size == 132 && Ed25519.verify (b.extract 4 36) (b.extract 68 132) (b.extract 36 68) then
      forward out ((kindPing <<< 48) ||| msg.tag) (b.extract 36 68)
    else
      m.add M.sigBad 1
  else if kind == 1 || kind == 2 then
    -- PullResponse / PushMessage: sender key, then a vector of CrdsValues
    m.add (if kind == 1 then M.pullRespRx else M.pushRx) 1
    if b.size < 44 then
      -- Only a complete message discriminant identifies the truncated vector header.
      if b.size >= 4 then M.noteMalformed m M.recordCutShort
      return
    let count := Wire.u64 b 36
    if count > 64 then
      M.noteMalformed m M.tooManyRecords
      return
    let mut o := 44
    let mut reasons : UInt64 := 0
    let mut alreadyCounted := false
    for _ in [0:count.toNat] do
      let tagAt := Wire.adv b o 64
      let info := Crds.scan b tagAt
      -- (a record cut short stops at `Wire.bad`; all of a whole one lies within the packet)
      let keyEnd := Wire.adv b info.origin 32
      if o > b.size || info.stop > b.size || keyEnd > info.stop then
        noteUnscannableRecord m b tagAt
        alreadyCounted := true
        break
      if info.rejection != 0 then
        reasons := reasons ||| info.rejection
        -- Retired or invalid field values with a known record boundary.
        o := info.stop
        continue
      let t0 ← IO.monoNanosNow
      let good := Ed25519.verify (b.extract info.origin keyEnd) (b.extract o tagAt)
        (b.extract tagAt info.stop)
      let t1 ← IO.monoNanosNow
      m.add (M.tileBusyUs + tile) ((t1 - t0) / 1000).toUInt64
      m.add (M.tileSigs + tile) 1
      if good then
        m.add M.sigOk 1
        forward out ((kindValue <<< 48) ||| msg.tag) (b.extract o info.stop)
      else
        m.add M.sigBad 1
      o := info.stop
    noteCrdsRejections m reasons alreadyCounted
  else if kind == 0 then
    -- someone pulling from us; this client only listens
    m.add M.pullReqRx 1
  else
    m.add M.otherRx 1

def verifyTile (sh : Shared) (tile : Nat) : IO Unit := do
  Tile.arena "verify" 64
  Tile.lock "verify"
  if h : tile < sh.toVerify.size ∧ tile < sh.toGossip.size then
    let ring := sh.toVerify[tile]
    let out := sh.toGossip[tile]
    repeat
      match (← ring.recv 500) with
      | none => pure ()
      | some msg => verifyPacket sh.metrics out tile msg
