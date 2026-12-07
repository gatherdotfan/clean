import Solana.Epoch

/-! The quick arithmetic of an epoch's turn gives what the slow one gave, to the bit.

* `Alpenglow.ratio` (`a × b / (c × d)`, by two word divisions when `c × d` fits 64 bits, else over `c` and then over
  `d`, `ratioWide`) against `ratioBits`, the long division a bit at a time that `ratio` was before: every
  `a, b, c, d` drawn from 16 edge values (0, 1, 2, 3, 7, 100, 10,000, 9,999, 2^32 - 1, 2^32, 2^32 + 1, 2^63 - 1, 2^63,
  2^64 - 2, 2^64 - 1, and 1,000,000,007), 65,536 quadruples: zero divisors, quotients that round, divisors of exactly 64
  bits and of more, quotients too large for 64 bits (their low 64 bits); then 5,000 pseudo-random quadruples of each
  of four shapes (any words; numerator below 2^96 with divisors below 2^64, as the rewards' are; a divisor just
  below 2^64; a numerator just below the divisor times 2^64), and the rewards' own: points of a stake over its
  validator's, and the staker's share of them by commission; then 5,000 whose divisor needs more than 64 bits, half
  as a block's certificate rewards (the slots of an epoch times the total stake), half with both divisors large.
* `SipHash.hash13Of64` and `Epoch.partitionAt` (the 64 bytes hashed in place) against `hash13` and `partition` of
  the bytes put together: 2,000 pseudo-random blockhashes and addresses, at every offset 0 to 7 in a larger array,
  over 1 to 43,200 blocks; and an address that does not lie whole in the array (`partitionAt` hashes it as
  `partition` does), and a seed that is not 32 bytes.

Each prints how many differ (0) and a checksum of the results. -/

/-- SplitMix64: the next state and its output. -/
def mix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (s, z ^^^ (z >>> 31))

def edges : Array UInt64 := #[0, 1, 2, 3, 7, 100, 10000, 9999, 0xFFFFFFFF, 0x100000000, 0x100000001,
  0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF, 1000000007]

/-- The slow `ratio`, as it was. -/
def slow (a b c d : UInt64) : UInt64 :=
  let (nh, nl) := LeaderSchedule.wide a b
  let (dh, dl) := LeaderSchedule.wide c d
  Alpenglow.ratioBits nh nl dh dl

/-- Compares `ratio` with the slow one on `(a, b, c, d)`: the count of those that differ and a checksum, updated. -/
def check (acc : Nat × UInt64) (a b c d : UInt64) : Nat × UInt64 :=
  let q := Alpenglow.ratio a b c d
  ((if q == slow a b c d then acc.1 else acc.1 + 1), acc.2 * 31 + q)

def bytesOf (s0 : UInt64) (n : Nat) : UInt64 × ByteArray := Id.run do
  let mut s := s0
  let mut b := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    let (s1, r) := mix s
    s := s1
    b := b.push r.toUInt8
  return (s, b)

def main : IO Unit := do
  -- ---- the edge values, every quadruple
  let mut acc : Nat × UInt64 := (0, 0)
  for a in edges do
    for b in edges do
      for c in edges do
        for d in edges do
          acc := check acc a b c d
  IO.println s!"ratio, {edges.size * edges.size * edges.size * edges.size} quadruples of edge values: {acc.1} differ; checksum {acc.2}"
  IO.println s!"  e.g. 7 × 3 / (2 × 1) = {Alpenglow.ratio 7 3 2 1}; (2^64 - 1)^2 / (2^64 - 1) = {Alpenglow.ratio 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 1}; (2^64 - 1)^2 / 1, its low 64 bits = {Alpenglow.ratio 0xFFFFFFFFFFFFFFFF 0xFFFFFFFFFFFFFFFF 1 1}; 10 / 0 = {Alpenglow.ratio 10 1 0 5}"
  -- ---- pseudo-random, four shapes
  let mut s : UInt64 := 0x5EED
  for shape in [0:4] do
    acc := (0, 0)
    for _ in [0:5000] do
      let (s1, r1) := mix s
      let (s2, r2) := mix s1
      let (s3, r3) := mix s2
      let (s4, r4) := mix s3
      s := s4
      let (a, b, c, d) : UInt64 × UInt64 × UInt64 × UInt64 :=
        if shape == 0 then (r1, r2, r3, r4)
        else if shape == 1 then (r1, r2 >>> 32, r3 >>> (r4 &&& 63), 1)
        else if shape == 2 then (r1, r2, 0xFFFFFFFFFFFFFFFF - (r3 &&& 0xFFFF), 1)
        else
          -- (a numerator just below the divisor × 2^64: the quotient's top bits all set)
          let dv := r3 ||| 0x8000000000000000
          (dv - 1, 0xFFFFFFFFFFFFFFFF - (r1 &&& 0xFF), dv, 1)
      acc := check acc a b c d
    IO.println s!"ratio, 5000 pseudo-random quadruples of shape {shape}: {acc.1} differ; checksum {acc.2}"
  -- ---- the rewards' own: points (earned × stake / total), then the staker's share (points × (10,000 - bps) / 10,000)
  acc := (0, 0)
  for _ in [0:5000] do
    let (s1, r1) := mix s
    let (s2, r2) := mix s1
    let (s3, r3) := mix s2
    let (s4, r4) := mix s3
    s := s4
    let earned := r1 % 500000
    let total := (r2 % 0x10000000000000) + 1
    let stake := r3 % total + 1
    let points := Alpenglow.ratio earned stake total 1
    let bps := r4 % 10001
    acc := check acc earned stake total 1
    acc := check acc points (10000 - bps) 10000 1
  IO.println s!"ratio, 5000 rewards' points and stakers' shares: {acc.1} differ; checksum {acc.2}"
  -- ---- the rewards of a block's certificate: possible × stake / (slots of the epoch × total stake), where the
  -- divisor needs more than 64 bits (`ratioWide`); and divisors of both words large
  -- (from a seed of its own: the draws after it are as they were)
  acc := (0, 0)
  let mut wide := 0
  let mut w : UInt64 := 0x61DE
  for k in [0:5000] do
    let (s1, r1) := mix w
    let (s2, r2) := mix s1
    let (s3, r3) := mix s2
    let (s4, r4) := mix s3
    w := s4
    let (a, b, c, d) : UInt64 × UInt64 × UInt64 × UInt64 :=
      if k % 2 == 0 then
        let total := (r2 >>> 4) ||| 0x100000000000
        (r1 % 0x4000000000000, r3 % total + 1, r4 % 0x100000 + 1, total)
      else (r1, r2, r3 ||| 0x100000000, r4 ||| 0x100000000)
    if (LeaderSchedule.wide c d).1 != 0 then
      wide := wide + 1
    acc := check acc a b c d
  IO.println s!"ratio, 5000 with a divisor of more than 64 bits as the rewards' ({wide} of them): {acc.1} differ; checksum {acc.2}"
  -- ---- SipHash of 64 bytes in place, and the block each reward falls to
  let mut differ := 0
  let mut sum : UInt64 := 0
  for k in [0:2000] do
    let (s1, seed) := bytesOf s 32
    let (s2, inner) := bytesOf s1 48
    let (s3, r) := mix s2
    s := s3
    let off := k % 8
    let key := inner.extract off (off + 32)
    let blocks := r % 43200 + 1
    let h := SipHash.hash13Of64 0 0 seed 0 inner off
    let p := Epoch.partitionAt seed inner off blocks
    if h != SipHash.hash13 0 0 (seed ++ key) || p != Epoch.partition seed key blocks then
      differ := differ + 1
    sum := sum * 31 + h + p
  IO.println s!"siphash of 64 bytes in place, and the block: 2000 pseudo-random, {differ} differ; checksum {sum}"
  let (_, seed) := bytesOf 1 32
  let (_, short) := bytesOf 2 40
  IO.println s!"an address cut short: {Epoch.partitionAt seed short 20 586 == Epoch.partition seed (short.extract 20 52) 586}; a seed of 31 bytes: {Epoch.partitionAt (seed.extract 0 31) short 0 586 == Epoch.partition (seed.extract 0 31) (short.extract 0 32) 586}"
