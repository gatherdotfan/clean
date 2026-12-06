import Parallel

/-! The accounts a block changes are sent to a worker to be hashed (message 4) with no copy made on the way:
`Parallel.sendHashInputs` writes each account's `LtHash.accountInput` straight into the ring's slot, and
`Parallel.sendHashMessage` writes the inputs it is given there. What the worker gets must be byte for byte what
`Parallel.hashMessage` of the inputs, pushed, gave it before: here both ways, on two rings of the same size, for
accounts of every kind (no data, a few bytes, a vote account's 3,762, a megabyte; executable or not; an owner or
address that is not 32 bytes), and for every range of the inputs. Then the refusals: a ring that is full, and a
message that does not fit a slot, are refused alike, and counted alike. Native only: it maps shared memory. -/

/-- A byte array of `n` bytes, from `seed` on. -/
def bytesOf (n seed : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  for i in [0:n] do
    b := b.push ((seed * 31 + i * 7) % 251).toUInt8
  return b

def accounts : Array Sbpf.Account := Id.run do
  let sizes := #[0, 1, 7, 8, 16, 17, 165, 200, 3762, 10240, 1048576]
  let mut out : Array Sbpf.Account := Array.emptyWithCapacity 16
  for hk : k in [0:sizes.size] do
    out := out.push ⟨bytesOf 32 (100 + k), bytesOf 32 (200 + k), (k.toUInt64 + 1) * 0x0102030405060708, bytesOf sizes[k] k,
      k % 3 == 0⟩
  -- (an owner and an address of another length: the input holds them as they are)
  out := out.push ⟨bytesOf 5 300, bytesOf 0 301, 0xFFFFFFFFFFFFFFFF, bytesOf 40 302, true⟩
  return out

def inputsOf (xs : Array Sbpf.Account) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity xs.size
  for x in xs do
    out := out.push (LtHash.accountInput x.lamports x.data x.executable x.owner x.key)
  return out

/-- Those of `xs` with less than a megabyte of data. -/
def small (xs : Array Sbpf.Account) : Array Sbpf.Account := Id.run do
  let mut out : Array Sbpf.Account := Array.emptyWithCapacity xs.size
  for x in xs do
    if x.data.size < 1048576 then
      out := out.push x
  return out

/-- The next message of `r`, or empty. -/
def take (r : Ipc.Ring) : IO ByteArray := do
  match ← r.pop with
  | some m => return if m.tag == 0 then m.data else ByteArray.empty.push 0xEE
  | none => return ByteArray.empty

def main : IO Unit := do
  let w ← Ipc.Waiter.create
  -- (a slot holds the megabyte account and a little more: some ranges of the inputs do not fit)
  let a ← Ipc.Ring.create 4 (1048576 + 4096) w
  let b ← Ipc.Ring.create 4 (1048576 + 4096) w
  let xs := accounts
  let inputs := inputsOf xs
  -- every account alone, then all of them but the megabyte, then none
  let mut same := 0
  let mut differ := 0
  for k in [0:xs.size + 2] do
    let part := if h : k < xs.size then #[xs[k]] else if k == xs.size then small xs else #[]
    let sent ← Parallel.sendHashInputs a part
    let pushed ← b.push 0 (Parallel.hashMessage (inputsOf part) 0 part.size)
    let x ← take a
    let y ← take b
    if sent && pushed && x.size > 0 && x == y then same := same + 1 else differ := differ + 1
  IO.println s!"sendHashInputs, one account at a time and all together: {same} the same, {differ} not"
  -- `sendHashMessage` for every range of the inputs that fits a slot
  same := 0
  differ := 0
  let mut refusedAlike := 0
  for start in [0:inputs.size + 1] do
    for stop in [start:inputs.size + 1] do
      let message := Parallel.hashMessage inputs start stop
      let sent ← Parallel.sendHashMessage a inputs start stop
      let pushed ← b.push 0 message
      let x ← take a
      let y ← take b
      if sent != pushed then
        differ := differ + 1
      else if !sent then
        refusedAlike := refusedAlike + 1
      else if x == y && x == message then
        same := same + 1
      else
        differ := differ + 1
  IO.println s!"sendHashMessage, every range: {same} the same, {refusedAlike} too large for a slot either way, {differ} not"
  -- a full ring: four messages go, the fifth is refused and counted as a drop, by both
  let one := if h : 2 < xs.size then #[xs[2]] else #[]
  let mut goneA := 0
  let mut goneB := 0
  for _ in [0:5] do
    if ← Parallel.sendHashInputs a one then goneA := goneA + 1
    if ← b.push 0 (Parallel.hashMessage (inputsOf one) 0 1) then goneB := goneB + 1
  IO.println s!"into a ring of four slots, five sent: {goneA} went one way, {goneB} the other; drops counted {← Mem.load64 (a.base + 128)} and {← Mem.load64 (b.base + 128)}"
  let mut still := 0
  for _ in [0:4] do
    if (← take a) == (← take b) then still := still + 1
  IO.println s!"what went is the same: {still} of 4"
  -- a message of `messageMost` bytes or more is not sent, and is no drop: refused before the ring is asked, as
  -- `Aside.send` and `hashAll` refused it before pushing (on rings whose slots would hold it)
  let c ← Ipc.Ring.createLazy 2 (Parallel.messageMost + 4096) w
  let d ← Ipc.Ring.createLazy 2 (Parallel.messageMost + 4096) w
  let huge := Fast.zeroed (Parallel.messageMost.toNat - 32) (Parallel.messageMost.toNat - 32)
  let hugeAccount : Sbpf.Account := ⟨bytesOf 32 400, bytesOf 32 401, 1, huge, false⟩
  let old := Parallel.hashMessage (inputsOf #[hugeAccount]) 0 1
  let oldSent ← if old.size.toUInt64 + 64 < Parallel.messageMost then d.push 0 old else pure false
  let newSent ← Parallel.sendHashInputs c #[hugeAccount]
  let old2 := Parallel.hashMessage #[huge] 0 1
  let oldSent2 ← if old2.size.toUInt64 + 64 < Parallel.messageMost then d.push 0 old2 else pure false
  let newSent2 ← Parallel.sendHashMessage c #[huge] 0 1
  IO.println s!"a message of messageMost bytes or more: sent {newSent} and {newSent2} (before: {oldSent} and {oldSent2}); drops counted {← Mem.load64 (c.base + 128)} (before: {← Mem.load64 (d.base + 128)}); waiting {!(← c.isEmpty)}"
