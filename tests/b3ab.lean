import Parallel

/-! A/B only: the lattice inputs a replay wrote (`--b3-dump`), hashed block by block as `Parallel.hashes`
hashes them. `b3ab FILE MODE`: 0 only read, 1 Fast's path, 2 the C kernel, 3 upstream's assembly, 4 all three
compared, input by input. -/

def blocksOf (d : ByteArray) : Array (Array ByteArray) := Id.run do
  let mut blocks : Array (Array ByteArray) := #[]
  let mut cur : Array ByteArray := #[]
  let mut o := 0
  while o + 4 <= d.size do
    let n := (Fast.le32 d o).toNat
    o := o + 4
    if n == 0xFFFFFFFF then
      blocks := blocks.push cur
      cur := #[]
    else
      cur := cur.push (d.extract o (o + n))
      o := o + n
  return blocks

def fastHashes (part : Array ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (2048 * part.size)
  for r in Blake3.rootNodes part Fast.quick do
    out := r.bytesInto out 2048 Fast.quick
  return out

/-- Inputs `part` by the plain path (one block at a time), Fast's, and both kernels: how many differ. -/
def compareAll (c s : UInt64) (part : Array ByteArray) : Nat := Id.run do
  let f := fastHashes part
  let x := Parallel.kernelHashes c part 0
  let y := Parallel.kernelHashes s part 0
  let z := Parallel.kernelHashes s part 1
  let z2 := Parallel.kernelHashes s part 2
  let mut bad := if f.size != 2048 * part.size || x.size != f.size || y.size != f.size || z.size != f.size || z2.size != f.size then 1000000 else 0
  let mut k := 0
  for b in part do
    let r := (Blake3.rootNodeBy b false).bytes 2048
    if !(Fast.sameAt f (2048 * k) r 0 2048) || !(Fast.sameAt x (2048 * k) r 0 2048)
        || !(Fast.sameAt y (2048 * k) r 0 2048) || !(Fast.sameAt z (2048 * k) r 0 2048)
        || !(Fast.sameAt z2 (2048 * k) r 0 2048) then
      bad := bad + 1
    k := k + 1
  return bad

/-- Edge lengths, random inputs and a chain, all four ways. -/
def synthetic : IO Unit := do
  let c ← Parallel.kernelLoad 1
  let s ← Parallel.kernelLoad 2
  let pool ← IO.getRandomBytes 1100000
  -- every length from 0 to 3100, and those about chunk and tree boundaries, in groups of 1 to 40
  let mut lens : Array Nat := #[]
  for n in [0:3101] do
    lens := lens.push n
  for m in (#[4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257, 1023, 1024] : Array Nat) do
    lens := (((lens.push (1024 * m - 1)).push (1024 * m)).push (1024 * m + 1)).push (1024 * m + 64)
  let mut bad := 0
  let mut done := 0
  let mut i := 0
  let mut g := 1
  while i < lens.size do
    let mut part : Array ByteArray := #[]
    for k in [i:min lens.size (i + g)] do
      let n := lens[k]!
      part := part.push (pool.extract (k % 4096) (k % 4096 + n))
    bad := bad + compareAll c s part
    done := done + part.size
    i := i + g
    g := if g == 40 then 1 else g + 1
  IO.println s!"edge: {done} inputs, differ {bad}"
  -- random lengths (mostly short, as accounts are) and contents, in random group sizes
  bad := 0
  done := 0
  for _ in [0:2000] do
    let r ← IO.getRandomBytes 128
    let g := (Fast.le32 r 0).toNat % 64 + 1
    let mut part : Array ByteArray := #[]
    for k in [0:g] do
      let w := Fast.le32 r (4 + k % 30 * 4)
      let n := if w % 8 == 0 then (w >>> 3).toNat % 100000 else (w >>> 3).toNat % 1200
      let at_ := (Fast.le32 r (8 + k % 29 * 4)).toNat % 1000000
      part := part.push (pool.extract at_ (at_ + n))
    bad := bad + compareAll c s part
    done := done + part.size
  IO.println s!"random: {done} inputs, differ {bad}"
  -- a chain: each input made of the last output (its length from that output too)
  bad := 0
  let mut prev := pool.extract 0 2048
  for _ in [0:20000] do
    let n := (Fast.le32 prev 0).toNat % 2049
    let input := prev.extract 4 (4 + n)
    let x := Parallel.kernelHashes c #[input] 0
    let y := Parallel.kernelHashes s #[input] 0
    let z := Parallel.kernelHashes s #[input] 1
    let z2 := Parallel.kernelHashes s #[input] 2
    let f := fastHashes #[input]
    if !(Fast.sameAt x 0 f 0 2048) || !(Fast.sameAt y 0 f 0 2048) || !(Fast.sameAt z 0 f 0 2048) || !(Fast.sameAt z2 0 f 0 2048) then
      bad := bad + 1
    prev := x ++ y.extract 0 4
  let r := (Blake3.rootNodeBy prev false).bytes 2048
  IO.println s!"chain: 20000 steps, differ {bad}, end {Fast.le64 r 0}"

def argAt (i : Nat) : IO String := do
  if i < (← Sys.argc) then Sys.arg i else return ""

def main : IO Unit := do
  let path ← argAt 1
  if path == "synthetic" then
    synthetic
    return
  let mode := (← argAt 2).toNat!
  let blocks := blocksOf (← IO.FS.readBinFile path)
  let mut inputs := 0
  let mut bytes := 0
  for b in blocks do
    inputs := inputs + b.size
    for x in b do
      bytes := bytes + x.size
  IO.println s!"{blocks.size} blocks, {inputs} inputs, {bytes} bytes"
  let mut c := 0
  let mut s := 0
  if mode == 2 || mode == 4 then
    c ← Parallel.kernelLoad 1
  if mode == 3 || mode == 4 || mode == 5 || mode == 6 then
    s ← Parallel.kernelLoad 2
  let mut fold : UInt64 := 0
  let mut bad := 0
  let mut checked := 0
  for b in blocks do
    if mode == 1 then
      fold := fold + Fast.le64 (fastHashes b) 0
    else if mode == 2 then
      fold := fold + Fast.le64 (Parallel.kernelHashes c b 0) 0
    else if mode == 3 then
      fold := fold + Fast.le64 (Parallel.kernelHashes s b 0) 0
    else if mode == 5 then
      fold := fold + Fast.le64 (Parallel.kernelHashes s b 1) 0
    else if mode == 6 then
      fold := fold + Fast.le64 (Parallel.kernelHashes s b 2) 0
    else if mode == 4 then
      let f := fastHashes b
      let x := Parallel.kernelHashes c b 0
      let y := Parallel.kernelHashes s b 0
      let z := Parallel.kernelHashes s b 1
      let z2 := Parallel.kernelHashes s b 2
      for k in [0:b.size] do
        checked := checked + 1
        if !(Fast.sameAt f (2048 * k) x (2048 * k) 2048) || !(Fast.sameAt f (2048 * k) y (2048 * k) 2048)
            || !(Fast.sameAt f (2048 * k) z (2048 * k) 2048) || !(Fast.sameAt f (2048 * k) z2 (2048 * k) 2048) then
          bad := bad + 1
      if f.size != 2048 * b.size || x.size != f.size || y.size != f.size || z.size != f.size || z2.size != f.size then
        bad := bad + 1000000
  IO.println s!"mode {mode}: fold {fold}, checked {checked}, differ {bad}"
