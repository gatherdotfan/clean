import Fast

/-!
# Double-precision arithmetic, in integers

The chain computes one thing in floating point that every node must get
bit for bit: how much an epoch may pay in rewards (`Solana.Epoch`). The
compiler here has no floating point, so these are the IEEE 754 operations
that formula needs, on the 64 bits of a double, rounding to nearest, ties
to even. `mul`, `div`, `add` and `sub` cover positive, finite, normal
numbers and zero, which is all the formula meets; `pow` is the C library's
(as the nodes' is), for any doubles, on exact operations of its own.
-/

namespace Double

/-- A number's 53 significant bits, and the exponent field. -/
def parts (x : UInt64) : UInt64 × UInt64 := ((x &&& 0xFFFFFFFFFFFFF) ||| 0x10000000000000, (x >>> 52) &&& 0x7FF)

/-- The double nearest to `m × 2^(e − 1086)`, or just above it if `sticky`. -/
def round (m0 : UInt64) (sticky : Bool) (e0 : UInt64) : UInt64 := Id.run do
  if m0 == 0 then
    return 0
  let mut m := m0
  let mut e := e0
  while m >>> 63 == 0 do
    m := m <<< 1
    e := e - 1
  let rest := m &&& 0x7FF
  let mut kept := m >>> 11
  if rest > 0x400 || (rest == 0x400 && (sticky || kept &&& 1 == 1)) then
    kept := kept + 1
    if kept == 0x20000000000000 then
      kept := 0x10000000000000
      e := e + 1
  return (e <<< 52) ||| (kept &&& 0xFFFFFFFFFFFFF)

def ofU64 (n : UInt64) : UInt64 := round n false 1086

/-- The whole part (what `as u64` gives in Rust: 0 for a negative number or NaN, the most for anything too large). -/
def toU64 (x : UInt64) : UInt64 :=
  let (m, e) := parts x
  if x == 0 || e < 1023 || x >>> 63 == 1 || (e == 2047 && x &&& 0xFFFFFFFFFFFFF != 0) then 0
  else if e > 1086 then 0xFFFFFFFFFFFFFFFF
  else if e >= 1075 then m <<< (e - 1075) else m >>> (1075 - e)

def mul (x y : UInt64) : UInt64 :=
  if x == 0 || y == 0 then 0
  else
    let (mx, ex) := parts x
    let (my, ey) := parts y
    round (Fast.mulHi (mx <<< 11) (my <<< 11)) ((mx <<< 11) * (my <<< 11) != 0) (ex + ey - 1022)

def div (x y : UInt64) : UInt64 := Id.run do
  if x == 0 then
    return 0
  let (mx, ex) := parts x
  let (my, ey) := parts y
  let mut q := mx / my
  let mut r := mx % my
  for _ in [0:63] do
    r := r <<< 1
    q := q <<< 1
    if r >= my then
      r := r - my
      q := q ||| 1
  return round q (r != 0) (ex + 1023 - ey)

/-- `x + y`, or with `minus` the difference of the two. -/
def combine (x y : UInt64) (minus : Bool) : UInt64 :=
  if x == 0 then y else if y == 0 then x
  else
    -- (for positive numbers, the larger has the larger bits)
    let (ma, ea) := parts (if x >= y then x else y)
    let (mb, eb) := parts (if x >= y then y else x)
    let d := ea - eb
    -- the smaller, lined up with the larger; anything pushed off its end is remembered in its last place
    let lost : UInt64 := if d >= 64 || ((mb <<< 10) >>> d) <<< d != mb <<< 10 then 1 else 0
    let lined : UInt64 := if d >= 64 then 0 else (mb <<< 10) >>> d
    let b := lined ||| lost
    round (if minus then (ma <<< 10) - b else (ma <<< 10) + b) false (ea + 1)

def add (x y : UInt64) : UInt64 := combine x y false
def sub (x y : UInt64) : UInt64 := combine x y true


-- ------------------------------------------------------------------- pow

/-! `pow` is not the true power rounded once: it is the C library's, as the chain's nodes run it (glibc
2.28 and after, `sysdeps/ieee754/dbl-64/e_pow.c`). That is within 0.54 of a unit in
the last place, and one unit off the nearest double in about one case in a thousand, and a node's budget
is the one its library gives. On x86-64 the library picks, when it loads, the build of `pow` compiled for
processors with fused multiply-add and AVX2 (`__ieee754_pow_fma`), which every validator has; the compiler
fused many of the source's multiplications and additions in that build, so it rounds differently from the
plain build (`__ieee754_pow_sse2`) in about one case in two thousand. What follows is that build,
operation for operation in the order its machine code does them (Ubuntu's and Debian's glibc 2.35, 2.36
and 2.39 compile to the same), on the tables it reads. It is made of exact IEEE 754 operations on any
finite doubles, sign and subnormals included: `addAny`, `subAny`, `mulAny` and `fma`. -/

/-- A finite number held exactly: `(−1)^neg · (hi · 2⁶⁴ + lo) · 2^(e − 8192)`. -/
structure Exact where
  neg : Bool
  e : UInt64
  hi : UInt64
  lo : UInt64

def signBit : UInt64 := 0x8000000000000000

/-- A finite double, exactly. -/
def exact (x : UInt64) : Exact :=
  let field := (x >>> 52) &&& 0x7FF
  let fraction := x &&& 0xFFFFFFFFFFFFF
  if field == 0 then ⟨x >>> 63 == 1, 7118, 0, fraction⟩
  else ⟨x >>> 63 == 1, field + 7117, 0, fraction ||| 0x10000000000000⟩

/-- How many of the 64 bits lead with zeros. -/
def zeros (x : UInt64) : UInt64 := Id.run do
  if x == 0 then
    return 64
  let mut n : UInt64 := 0
  let mut v := x
  while v >>> 63 == 0 do
    v := v <<< 1
    n := n + 1
  return n

/-- `x` (not zero, below 2^(top + 1)) with its leading bit moved up to bit `top` of the 128, the exponent
made up for it. -/
def lift (x : Exact) (top : UInt64) : Exact :=
  let z := if x.hi == 0 then 64 + zeros x.lo else zeros x.hi
  let n := z - (127 - top)
  if n == 0 then x
  else if n < 64 then ⟨x.neg, x.e - n, (x.hi <<< n) ||| (x.lo >>> (64 - n)), x.lo <<< n⟩
  else ⟨x.neg, x.e - n, x.lo <<< (n - 64), 0⟩

/-- `m / 2^s` (1 ≤ s) to the nearest whole number, ties to even, `sticky` if a little more than `m` was
lost. -/
def shiftRound (m s : UInt64) (sticky : Bool) : UInt64 :=
  if s > 64 then 0
  else if s == 64 then (if m > signBit || (m == signBit && sticky) then 1 else 0)
  else
    let q := m >>> s
    let rest := m &&& ((1 <<< s) - 1)
    let half : UInt64 := 1 <<< (s - 1)
    if rest > half || (rest == half && (sticky || q &&& 1 == 1)) then q + 1 else q

/-- The double nearest `x`, ties to even; infinity past the largest. -/
def nearest (x : Exact) : UInt64 :=
  let sign := if x.neg then signBit else 0
  if x.hi == 0 && x.lo == 0 then sign
  else
    let y := lift x 127
    -- (the exponent field is `f` − 7170: below one, the number is subnormal and keeps fewer bits)
    let f := y.e + 128
    if f >= 7171 then
      let q := shiftRound y.hi 11 (y.lo != 0)
      let field := if q == 0x20000000000000 then f - 7169 else f - 7170
      if field >= 2047 then sign ||| 0x7FF0000000000000
      else sign ||| (field <<< 52) ||| (q &&& 0xFFFFFFFFFFFFF)
    else sign ||| shiftRound y.hi (7182 - f) (y.lo != 0)

/-- `a · b`, exactly, of two doubles (`exact`). -/
def times (a b : Exact) : Exact := ⟨a.neg != b.neg, a.e + b.e - 8192, Fast.mulHi a.lo b.lo, a.lo * b.lo⟩

/-- `a + b`, each of at most 106 bits (a double, or two multiplied): exact, but for its last bit, which
stands for whatever was lost far below where it will be rounded. -/
def plus (a b : Exact) : Exact :=
  if b.hi == 0 && b.lo == 0 then (if a.hi == 0 && a.lo == 0 then ⟨a.neg && b.neg, a.e, 0, 0⟩ else a)
  else if a.hi == 0 && a.lo == 0 then b
  else
    -- both lined up at bit 124, the smaller shifted down to the larger's exponent
    let x := lift a 124
    let y := lift b 124
    let xFirst := x.e > y.e || (x.e == y.e && (x.hi > y.hi || (x.hi == y.hi && x.lo >= y.lo)))
    let big := if xFirst then x else y
    let small := if xFirst then y else x
    let d := big.e - small.e
    let (h, l) :=
      if d == 0 then (small.hi, small.lo)
      else if d < 64 then
        (small.hi >>> d, (small.lo >>> d) ||| (small.hi <<< (64 - d)) ||| (if small.lo <<< (64 - d) != 0 then 1 else 0))
      else if d < 128 then
        (0, (small.hi >>> (d - 64)) ||| (if small.lo != 0 || (d > 64 && small.hi <<< (128 - d) != 0) then 1 else 0))
      else (0, 1)
    if big.neg == small.neg then
      let lo := big.lo + l
      ⟨big.neg, big.e, big.hi + h + (if lo < l then 1 else 0), lo⟩
    else
      let lo := big.lo - l
      let hi := big.hi - h - (if big.lo < l then 1 else 0)
      ⟨big.neg && (hi != 0 || lo != 0), big.e, hi, lo⟩

/-- `a + b`, `a − b`, `a · b` and `a · b + c` rounded once, for any finite doubles. -/
def addAny (a b : UInt64) : UInt64 := nearest (plus (exact a) (exact b))
def subAny (a b : UInt64) : UInt64 := addAny a (b ^^^ signBit)
def mulAny (a b : UInt64) : UInt64 := nearest (times (exact a) (exact b))
def fma (a b c : UInt64) : UInt64 := nearest (plus (times (exact a) (exact b)) (exact c))

/-- For `log`: 1/c, of the c near the middle of each of the 128 intervals `z` may fall in (`tab[i].invc`). -/
def logInvc : Vector UInt64 128 := #v[
  0x3FF6A00000000000, 0x3FF6800000000000, 0x3FF6600000000000, 0x3FF6400000000000,
  0x3FF6200000000000, 0x3FF6000000000000, 0x3FF5E00000000000, 0x3FF5C00000000000,
  0x3FF5A00000000000, 0x3FF5800000000000, 0x3FF5600000000000, 0x3FF5600000000000,
  0x3FF5400000000000, 0x3FF5200000000000, 0x3FF5000000000000, 0x3FF4E00000000000,
  0x3FF4C00000000000, 0x3FF4A00000000000, 0x3FF4A00000000000, 0x3FF4800000000000,
  0x3FF4600000000000, 0x3FF4400000000000, 0x3FF4200000000000, 0x3FF4000000000000,
  0x3FF4000000000000, 0x3FF3E00000000000, 0x3FF3C00000000000, 0x3FF3A00000000000,
  0x3FF3A00000000000, 0x3FF3800000000000, 0x3FF3600000000000, 0x3FF3400000000000,
  0x3FF3400000000000, 0x3FF3200000000000, 0x3FF3000000000000, 0x3FF3000000000000,
  0x3FF2E00000000000, 0x3FF2C00000000000, 0x3FF2C00000000000, 0x3FF2A00000000000,
  0x3FF2800000000000, 0x3FF2600000000000, 0x3FF2600000000000, 0x3FF2400000000000,
  0x3FF2400000000000, 0x3FF2200000000000, 0x3FF2000000000000, 0x3FF2000000000000,
  0x3FF1E00000000000, 0x3FF1C00000000000, 0x3FF1C00000000000, 0x3FF1A00000000000,
  0x3FF1A00000000000, 0x3FF1800000000000, 0x3FF1600000000000, 0x3FF1600000000000,
  0x3FF1400000000000, 0x3FF1400000000000, 0x3FF1200000000000, 0x3FF1000000000000,
  0x3FF1000000000000, 0x3FF0E00000000000, 0x3FF0E00000000000, 0x3FF0C00000000000,
  0x3FF0C00000000000, 0x3FF0A00000000000, 0x3FF0A00000000000, 0x3FF0800000000000,
  0x3FF0800000000000, 0x3FF0600000000000, 0x3FF0400000000000, 0x3FF0400000000000,
  0x3FF0200000000000, 0x3FF0200000000000, 0x3FF0000000000000, 0x3FF0000000000000,
  0x3FEFC00000000000, 0x3FEF800000000000, 0x3FEF400000000000, 0x3FEF000000000000,
  0x3FEEC00000000000, 0x3FEE800000000000, 0x3FEE400000000000, 0x3FEE200000000000,
  0x3FEDE00000000000, 0x3FEDA00000000000, 0x3FED600000000000, 0x3FED400000000000,
  0x3FED000000000000, 0x3FECC00000000000, 0x3FECA00000000000, 0x3FEC600000000000,
  0x3FEC400000000000, 0x3FEC000000000000, 0x3FEBE00000000000, 0x3FEBA00000000000,
  0x3FEB800000000000, 0x3FEB400000000000, 0x3FEB200000000000, 0x3FEAE00000000000,
  0x3FEAC00000000000, 0x3FEAA00000000000, 0x3FEA600000000000, 0x3FEA400000000000,
  0x3FEA000000000000, 0x3FE9E00000000000, 0x3FE9C00000000000, 0x3FE9A00000000000,
  0x3FE9600000000000, 0x3FE9400000000000, 0x3FE9200000000000, 0x3FE9000000000000,
  0x3FE8C00000000000, 0x3FE8A00000000000, 0x3FE8800000000000, 0x3FE8600000000000,
  0x3FE8400000000000, 0x3FE8200000000000, 0x3FE7E00000000000, 0x3FE7C00000000000,
  0x3FE7A00000000000, 0x3FE7800000000000, 0x3FE7600000000000, 0x3FE7400000000000,
  0x3FE7200000000000, 0x3FE7000000000000, 0x3FE6E00000000000, 0x3FE6C00000000000]

/-- For `log`: log c, its last bits rounded away (`tab[i].logc`). -/
def logC : Vector UInt64 128 := #v[
  0xBFD62C82F2B9C800, 0xBFD5D1BDBF580800, 0xBFD5767717455800, 0xBFD51AAD872DF800,
  0xBFD4BE5F95777800, 0xBFD4618BC21C6000, 0xBFD404308686A800, 0xBFD3A64C55694800,
  0xBFD347DD9A988000, 0xBFD2E8E2BAE12000, 0xBFD2895A13DE8800, 0xBFD2895A13DE8800,
  0xBFD22941FBCF7800, 0xBFD1C898C1699800, 0xBFD1675CABABA800, 0xBFD1058BF9AE4800,
  0xBFD0A324E2739000, 0xBFD0402594B4D000, 0xBFD0402594B4D000, 0xBFCFB9186D5E4000,
  0xBFCEF0ADCBDC6000, 0xBFCE27076E2AF000, 0xBFCD5C216B4FC000, 0xBFCC8FF7C79AA000,
  0xBFCC8FF7C79AA000, 0xBFCBC286742D9000, 0xBFCAF3C94E80C000, 0xBFCA23BC1FE2B000,
  0xBFCA23BC1FE2B000, 0xBFC9525A9CF45000, 0xBFC87FA06520D000, 0xBFC7AB890210E000,
  0xBFC7AB890210E000, 0xBFC6D60FE719D000, 0xBFC5FF3070A79000, 0xBFC5FF3070A79000,
  0xBFC526E5E3A1B000, 0xBFC44D2B6CCB8000, 0xBFC44D2B6CCB8000, 0xBFC371FC201E9000,
  0xBFC29552F81FF000, 0xBFC1B72AD52F6000, 0xBFC1B72AD52F6000, 0xBFC0D77E7CD09000,
  0xBFC0D77E7CD09000, 0xBFBFEC9131DBE000, 0xBFBE27076E2B0000, 0xBFBE27076E2B0000,
  0xBFBC5E548F5BC000, 0xBFBA926D3A4AE000, 0xBFBA926D3A4AE000, 0xBFB8C345D631A000,
  0xBFB8C345D631A000, 0xBFB6F0D28AE56000, 0xBFB51B073F062000, 0xBFB51B073F062000,
  0xBFB341D7961BE000, 0xBFB341D7961BE000, 0xBFB16536EEA38000, 0xBFAF0A30C0118000,
  0xBFAF0A30C0118000, 0xBFAB42DD71198000, 0xBFAB42DD71198000, 0xBFA77458F632C000,
  0xBFA77458F632C000, 0xBFA39E87B9FEC000, 0xBFA39E87B9FEC000, 0xBF9F829B0E780000,
  0xBF9F829B0E780000, 0xBF97B91B07D58000, 0xBF8FC0A8B0FC0000, 0xBF8FC0A8B0FC0000,
  0xBF7FE02A6B100000, 0xBF7FE02A6B100000, 0x0000000000000000, 0x0000000000000000,
  0x3F80101575890000, 0x3F90205658938000, 0x3F98492528C90000, 0x3FA0415D89E74000,
  0x3FA466AED42E0000, 0x3FA894AA149FC000, 0x3FACCB73CDDDC000, 0x3FAEEA31C006C000,
  0x3FB1973BD1466000, 0x3FB3BDF5A7D1E000, 0x3FB5E95A4D97A000, 0x3FB700D30AEAC000,
  0x3FB9335E5D594000, 0x3FBB6AC88DAD6000, 0x3FBC885801BC4000, 0x3FBEC739830A2000,
  0x3FBFE89139DBE000, 0x3FC1178E8227E000, 0x3FC1AA2B7E23F000, 0x3FC2D1610C868000,
  0x3FC365FCB0159000, 0x3FC4913D8333B000, 0x3FC527E5E4A1B000, 0x3FC6574EBE8C1000,
  0x3FC6F0128B757000, 0x3FC7898D85445000, 0x3FC8BEAFEB390000, 0x3FC95A5ADCF70000,
  0x3FCA93ED3C8AE000, 0x3FCB31D8575BD000, 0x3FCBD087383BE000, 0x3FCC6FFBC6F01000,
  0x3FCDB13DB0D49000, 0x3FCE530EFFE71000, 0x3FCEF5ADE4DD0000, 0x3FCF991C6CB3B000,
  0x3FD07138604D5800, 0x3FD0C42D67616000, 0x3FD1178E8227E800, 0x3FD16B5CCBACF800,
  0x3FD1BF99635A6800, 0x3FD214456D0EB800, 0x3FD2BEF07CDC9000, 0x3FD314F1E1D36000,
  0x3FD36B6776BE1000, 0x3FD3C25277333000, 0x3FD419B423D5E800, 0x3FD4718DC271C800,
  0x3FD4C9E09E173000, 0x3FD522AE0738A000, 0x3FD57BF753C8D000, 0x3FD5D5BDDF596000]

/-- For `log`: what `logC` leaves of log c (`tab[i].logctail`). -/
def logCTail : Vector UInt64 128 := #v[
  0x3CFAB42428375680, 0xBD1CA508D8E0F720, 0xBD2362A4D5B6506D, 0xBCE684E49EB067D5,
  0xBD041B6993293EE0, 0x3D13D82F484C84CC, 0x3CDC42F3ED820B3A, 0x3D20B1C686519460,
  0x3D25594DD4C58092, 0x3D267B1E99B72BD8, 0x3D15CA14B6CFB03F, 0x3D15CA14B6CFB03F,
  0xBD165A242853DA76, 0xBD1FAFBC68E75404, 0x3D1F1FC63382A8F0, 0xBD26A8C4FD055A66,
  0xBD0C6BEE7EF4030E, 0xBCF036B89EF42D7F, 0xBCF036B89EF42D7F, 0x3D0D572AAB993C87,
  0x3D2B26B79C86AF24, 0xBD172F4F543FFF10, 0x3D21BA91BBCA681B, 0x3D27794F689F8434,
  0x3D27794F689F8434, 0x3D194EB0318BB78F, 0x3CBA4E633FCD9066, 0xBD258C64DC46C1EA,
  0xBD258C64DC46C1EA, 0xBD2AD1D904C1D4E3, 0x3D2BBDBF7FDBFA09, 0x3D2BDB9072534A58,
  0x3D2BDB9072534A58, 0xBD10E46AA3B2E266, 0xBD1E9E439F105039, 0xBD1E9E439F105039,
  0xBD20DE8B90075B8F, 0x3D170CC16135783C, 0x3D170CC16135783C, 0x3CF178864D27543A,
  0xBD248D301771C408, 0xBD2E80A41811A396, 0xBD2E80A41811A396, 0x3D0A699688E85BF4,
  0x3D0A699688E85BF4, 0xBD2575545CA333F2, 0x3D2A342C2AF0003C, 0x3D2A342C2AF0003C,
  0xBD1D0C57585FBE06, 0x3D253935E85BAAC8, 0x3D253935E85BAAC8, 0x3D137C294D2F5668,
  0x3D137C294D2F5668, 0xBD269737C93373DA, 0x3D1F025B61C65E57, 0x3D1F025B61C65E57,
  0x3D2C5EDACCF913DF, 0x3D2C5EDACCF913DF, 0x3D147C5E768FA309, 0x3D2D599E83368E91,
  0x3D2D599E83368E91, 0x3D1C827AE5D6704C, 0x3D1C827AE5D6704C, 0xBD2CFC4634F2A1EE,
  0xBD2CFC4634F2A1EE, 0x3CF502B7F526FEAA, 0x3CF502B7F526FEAA, 0xBD2980267C7E09E4,
  0xBD2980267C7E09E4, 0xBD288D5493FAA639, 0xBCDF1E7CF6D3A69C, 0xBCDF1E7CF6D3A69C,
  0xBD19E23F0DDA40E4, 0xBD19E23F0DDA40E4, 0x0000000000000000, 0x0000000000000000,
  0xBD10C76B999D2BE8, 0xBD23DC5B06E2F7D2, 0xBD2AA0BA325A0C34, 0x3D0111C05CF1D753,
  0xBD2C167375BDFD28, 0xBD197995D05A267D, 0xBD1A68F247D82807, 0xBD0E113E4FC93B7B,
  0xBD25325D560D9E9B, 0x3D2CC85EA5DB4ED7, 0xBD2C69063C5D1D1E, 0x3CEC1E8DA99DED32,
  0x3D23115C3ABD47DA, 0xBD1390802BF768E5, 0x3D2646D1C65AACD3, 0xBD2DC068AFE645E0,
  0xBD2534D64FA10AFD, 0x3D21EF78CE2D07F2, 0x3D2CA78E44389934, 0x3D039D6CCB81B4A1,
  0x3CC62FA8234B7289, 0x3D25837954FDB678, 0x3D2633E8E5697DC7, 0x3D19CF8B2C3C2E78,
  0xBD25118DE59C21E1, 0xBD1C661070914305, 0xBD073D54AAE92CD1, 0x3D07F22858A0FF6F,
  0xBD28724350562169, 0xBD0C358D4EACE1AA, 0xBD2D4BC4595412B6, 0xBCF1EC72C5962BD2,
  0xBD2AFF2AF715B035, 0x3CC212276041F430, 0xBCCA211565BB8E11, 0x3D1BCBECCA0CDF30,
  0x3CF89CDB16ED4E91, 0x3D27188B163CEAE9, 0xBD2C210E63A5F01C, 0x3D2B9ACDF7A51681,
  0x3D2CA6ED5147BDB7, 0x3D0A87DEBA46BAEA, 0x3D2A9CFA4A5004F4, 0xBD28E27AD3213CB8,
  0x3D116ECDB0F177C8, 0x3D183B54B606BD5C, 0x3D08E436EC90E09D, 0xBD2F27CE0967D675,
  0xBD2E20891B0AD8A4, 0x3D2EBE708164C759, 0x3D1FADEDEE5D40EF, 0xBD0A0B2A08A465DC]

/-- For `exp`: 2^(j/128) is `expScale[j]` · (1 + `expTail[j]`) (`tab[2j]`). -/
def expTail : Vector UInt64 128 := #v[
  0x0000000000000000, 0x3C9B3B4F1A88BF6E, 0xBC7160139CD8DC5D, 0xBC905E7A108766D1,
  0x3C8CD2523567F613, 0xBC8BCE8023F98EFA, 0x3C60F74E61E6C861, 0x3C90A3E45B33D399,
  0x3C979AA65D837B6D, 0x3C8EB51A92FDEFFC, 0x3C3EBE3D702F9CD1, 0xBC6A033489906E0B,
  0xBC9556522A2FBD0E, 0xBC5080EF8C4EEA55, 0xBC91C923B9D5F416, 0x3C80D3E3E95C55AF,
  0xBC801B15EAA59348, 0xBC8F1FF055DE323D, 0x3C8B898C3F1353BF, 0xBC96D99C7611EB26,
  0x3C9AECF73E3A2F60, 0xBC8FE782CB86389D, 0x3C8A6F4144A6C38D, 0x3C807A05B0E4047D,
  0x3C968EFDE3A8A894, 0x3C875E18F274487D, 0x3C80472B981FE7F2, 0xBC96B87B3F71085E,
  0x3C82F7E16D09AB31, 0xBC3D219B1A6FBFFA, 0x3C8B3782720C0AB4, 0x3C6E149289CECB8F,
  0x3C834D754DB0ABB6, 0x3C864201E2AC744C, 0x3C8FDD395DD3F84A, 0xBC86A3803B8E5B04,
  0xBC924AEDCC4B5068, 0xBC9907F81B512D8E, 0xBC71D1E83E9436D2, 0xBC991919B3CE1B15,
  0x3C859F48A72A4C6D, 0xBC9312607A28698A, 0xBC58A78F4817895B, 0xBC7C2C9B67499A1B,
  0x3C4363ED60C2AC11, 0x3C9666093B0664EF, 0x3C6ECCE1DAA10379, 0x3C93FF8E3F0F1230,
  0x3C7690CEBB7AAFB0, 0x3C931DBDEB54E077, 0xBC8F94340071A38E, 0xBC87DECCDC93A349,
  0xBC78DEC6BD0F385F, 0xBC861246EC7B5CF6, 0x3C93350518FDD78E, 0x3C7B98B72F8A9B05,
  0x3C9063E1E21C5409, 0x3C34C7855019C6EA, 0x3C9432E62B64C035, 0xBC8CE44A6199769F,
  0xBC8C33C53BEF4DA8, 0xBC845378892BE9AE, 0xBC93CEDD78565858, 0x3C5710AA807E1964,
  0xBC93B3EFBF5E2228, 0xBC6A12AD8734B982, 0xBC6367EFB86DA9EE, 0xBC80DC3D54E08851,
  0xBC781F647E5A3ECF, 0xBC86EE4AC08B7DB0, 0xBC8619321E55E68A, 0x3C909CCB5E09D4D3,
  0xBC7B32DCB94DA51D, 0x3C94ECFD5467C06B, 0x3C65EBE1ABD66C55, 0xBC88A1C52FB3CF42,
  0xBC9369B6F13B3734, 0xBC805E843A19FF1E, 0xBC94D450D872576E, 0x3C90AD675B0E8A00,
  0x3C8DB72FC1F0EAB4, 0xBC65B6609CC5E7FF, 0x3C7BF68359F35F44, 0xBC93091FA71E3D83,
  0xBC5DA9B88B6C1E29, 0xBC6C23F97C90B959, 0xBC92434322F4F9AA, 0xBC85CA6CD7668E4B,
  0x3C71AFFC2B91CE27, 0x3C6DD235E10A73BB, 0xBC87C50422622263, 0x3C8B1C86E3E231D5,
  0xBC91BBD1D3BCBB15, 0x3C90CC319CEE31D2, 0x3C8469846E735AB3, 0xBC82DFCD978E9DB4,
  0x3C8C1A7792CB3387, 0xBC907B8F4AD1D9FA, 0xBC55C3D956DCAEBA, 0xBC90A40E3DA6F640,
  0xBC68D6F438AD9334, 0xBC91EEE26B588A35, 0x3C74FFD70A5FDDCD, 0xBC91BDFBFA9298AC,
  0x3C736EAE30AF0CB3, 0x3C8EE3325C9FFD94, 0x3C84E08FD10959AC, 0x3C63CDAF384E1A67,
  0x3C676B2C6C921968, 0xBC808A1883CCB5D2, 0xBC8FAD5D3FFFFA6F, 0xBC900DAE3875A949,
  0x3C74A385A63D07A7, 0xBC82919E2040220F, 0x3C8E5A50D5C192AC, 0x3C843A59AC016B4B,
  0xBC82D52107B43E1F, 0xBC892AB93B470DC9, 0x3C74B604603A88D3, 0x3C83C5EC519D7271,
  0xBC8FF7128FD391F0, 0xBC8DAE98E223747D, 0x3C8EC3BC41AA2008, 0x3C842B94C3A9EB32,
  0x3C8A64A931D185EE, 0xBC8E37BAE43BE3ED, 0x3C77893B4D91CD9D, 0x3C5305C14160CC89]

/-- For `exp`: the bits of 2^(j/128) less j · 2⁴⁵, so that adding k · 2⁴⁵, for a k that is j modulo 128, gives
those of 2^(k/128) (`tab[2j + 1]`). -/
def expScale : Vector UInt64 128 := #v[
  0x3FF0000000000000, 0x3FEFF63DA9FB3335, 0x3FEFEC9A3E778061, 0x3FEFE315E86E7F85,
  0x3FEFD9B0D3158574, 0x3FEFD06B29DDF6DE, 0x3FEFC74518759BC8, 0x3FEFBE3ECAC6F383,
  0x3FEFB5586CF9890F, 0x3FEFAC922B7247F7, 0x3FEFA3EC32D3D1A2, 0x3FEF9B66AFFED31B,
  0x3FEF9301D0125B51, 0x3FEF8ABDC06C31CC, 0x3FEF829AAEA92DE0, 0x3FEF7A98C8A58E51,
  0x3FEF72B83C7D517B, 0x3FEF6AF9388C8DEA, 0x3FEF635BEB6FCB75, 0x3FEF5BE084045CD4,
  0x3FEF54873168B9AA, 0x3FEF4D5022FCD91D, 0x3FEF463B88628CD6, 0x3FEF3F49917DDC96,
  0x3FEF387A6E756238, 0x3FEF31CE4FB2A63F, 0x3FEF2B4565E27CDD, 0x3FEF24DFE1F56381,
  0x3FEF1E9DF51FDEE1, 0x3FEF187FD0DAD990, 0x3FEF1285A6E4030B, 0x3FEF0CAFA93E2F56,
  0x3FEF06FE0A31B715, 0x3FEF0170FC4CD831, 0x3FEEFC08B26416FF, 0x3FEEF6C55F929FF1,
  0x3FEEF1A7373AA9CB, 0x3FEEECAE6D05D866, 0x3FEEE7DB34E59FF7, 0x3FEEE32DC313A8E5,
  0x3FEEDEA64C123422, 0x3FEEDA4504AC801C, 0x3FEED60A21F72E2A, 0x3FEED1F5D950A897,
  0x3FEECE086061892D, 0x3FEECA41ED1D0057, 0x3FEEC6A2B5C13CD0, 0x3FEEC32AF0D7D3DE,
  0x3FEEBFDAD5362A27, 0x3FEEBCB299FDDD0D, 0x3FEEB9B2769D2CA7, 0x3FEEB6DAA2CF6642,
  0x3FEEB42B569D4F82, 0x3FEEB1A4CA5D920F, 0x3FEEAF4736B527DA, 0x3FEEAD12D497C7FD,
  0x3FEEAB07DD485429, 0x3FEEA9268A5946B7, 0x3FEEA76F15AD2148, 0x3FEEA5E1B976DC09,
  0x3FEEA47EB03A5585, 0x3FEEA34634CCC320, 0x3FEEA23882552225, 0x3FEEA155D44CA973,
  0x3FEEA09E667F3BCD, 0x3FEEA012750BDABF, 0x3FEE9FB23C651A2F, 0x3FEE9F7DF9519484,
  0x3FEE9F75E8EC5F74, 0x3FEE9F9A48A58174, 0x3FEE9FEB564267C9, 0x3FEEA0694FDE5D3F,
  0x3FEEA11473EB0187, 0x3FEEA1ED0130C132, 0x3FEEA2F336CF4E62, 0x3FEEA427543E1A12,
  0x3FEEA589994CCE13, 0x3FEEA71A4623C7AD, 0x3FEEA8D99B4492ED, 0x3FEEAAC7D98A6699,
  0x3FEEACE5422AA0DB, 0x3FEEAF3216B5448C, 0x3FEEB1AE99157736, 0x3FEEB45B0B91FFC6,
  0x3FEEB737B0CDC5E5, 0x3FEEBA44CBC8520F, 0x3FEEBD829FDE4E50, 0x3FEEC0F170CA07BA,
  0x3FEEC49182A3F090, 0x3FEEC86319E32323, 0x3FEECC667B5DE565, 0x3FEED09BEC4A2D33,
  0x3FEED503B23E255D, 0x3FEED99E1330B358, 0x3FEEDE6B5579FDBF, 0x3FEEE36BBFD3F37A,
  0x3FEEE89F995AD3AD, 0x3FEEEE07298DB666, 0x3FEEF3A2B84F15FB, 0x3FEEF9728DE5593A,
  0x3FEEFF76F2FB5E47, 0x3FEF05B030A1064A, 0x3FEF0C1E904BC1D2, 0x3FEF12C25BD71E09,
  0x3FEF199BDD85529C, 0x3FEF20AB5FFFD07A, 0x3FEF27F12E57D14B, 0x3FEF2F6D9406E7B5,
  0x3FEF3720DCEF9069, 0x3FEF3F0B555DC3FA, 0x3FEF472D4A07897C, 0x3FEF4F87080D89F2,
  0x3FEF5818DCFBA487, 0x3FEF60E316C98398, 0x3FEF69E603DB3285, 0x3FEF7321F301B460,
  0x3FEF7C97337B9B5F, 0x3FEF864614F5A129, 0x3FEF902EE78B3FF6, 0x3FEF9A51FBC74C83,
  0x3FEFA4AFA2A490DA, 0x3FEFAF482D8E67F1, 0x3FEFBA1BEE615A27, 0x3FEFC52B376BBA97,
  0x3FEFD0765B6E4540, 0x3FEFDBFDAD9CBE14, 0x3FEFE7C1819E90D8, 0x3FEFF3C22B8F71F1]

/-- `log x` as `hi + lo` (`log_inline`), `x` positive and normal (in its bits, `ix`). -/
def logOf (ix : UInt64) : UInt64 × UInt64 :=
  -- x = 2^k · z, z in [0x1.6955p-1, 0x1.6955p0) and in the `i`th of 128 intervals, whose c is near z
  let tmp := ix - 0x3FE6955500000000
  let i := ((tmp >>> 45) &&& 127).toNat % 128
  have h : i < 128 := Nat.mod_lt _ (by decide)
  let k := tmp >>> 52
  let kd := if k >= 0x800 then ofU64 (0x1000 - k) ||| signBit else ofU64 k
  let z := ix - (tmp &&& 0xFFF0000000000000)
  -- log x = k · ln 2 + log c + log1p(r), r = z/c − 1 (exact); log1p(r) − r = −r²/2 + r³ · q(r)
  let t1 := fma kd 0x3FE62E42FEFA3800 logC[i]
  let lo1 := fma kd 0x3D2EF35793C76730 logCTail[i]
  let r := fma z logInvc[i] 0xBFF0000000000000
  let ar := mulAny r 0xBFE0000000000000
  let q1 := fma r 0x3FE0000000000006 0xBFE5555555555560
  let q2 := fma r 0xBFE555555529A47A 0x3FE999999959554E
  let t2 := addAny r t1
  let lo2 := addAny (subAny t1 t2) r
  let ar2 := mulAny r ar
  let ar3 := mulAny r ar2
  let lo3 := fma ar r (ar2 ^^^ signBit)
  let hi := addAny t2 ar2
  let q3 := fma r 0x3FF0002B8B263FC3 0xBFF2495B9B4845E9
  let lo4 := addAny (subAny t2 hi) ar2
  let q := fma ar2 (fma q3 ar2 q2) q1
  let lo := fma ar3 q (addAny (addAny (addAny lo1 lo2) lo3) lo4)
  let y := addAny hi lo
  (y, addAny (subAny hi y) lo)

/-- `2^(k/128) · (1 + tmp)` where the bits `sbits` of 2^(k/128) went out of range (`specialcase`): the
power is near overflow (k > 0) or underflow, where it is rounded once to the subnormal it is. -/
def scaled (tmp sbits ki : UInt64) : UInt64 :=
  if ki &&& 0x80000000 == 0 then
    let scale := sbits - 0x3F10000000000000
    mulAny (fma scale tmp scale) 0x7F00000000000000
  else
    let scale := sbits + 0x3FE0000000000000
    let st := mulAny scale tmp
    let y := addAny scale st
    let y :=
      if y &&& 0x7FFFFFFFFFFFFFFF < 0x3FF0000000000000 then
        let one : UInt64 := if y >>> 63 == 1 && y <<< 1 != 0 then 0xBFF0000000000000 else 0x3FF0000000000000
        let lo := addAny (subAny scale y) st
        let hi := addAny one y
        let lo := addAny (addAny (subAny one hi) y) lo
        let y := subAny (addAny hi lo) one
        if y <<< 1 == 0 then scale &&& signBit else y
      else y
    mulAny y 0x0010000000000000

/-- `exp(x + xtail)`, negated if `signBias` (`exp_inline`). -/
def expOf (x xtail signBias : UInt64) : UInt64 := Id.run do
  let abstop := (x >>> 52) &&& 0x7FF
  let mut near := false
  if abstop - 0x3C9 >= 0x3F then
    if abstop < 0x3C9 then
      -- |x| below 2⁻⁵⁴: 1 + x
      let one := addAny 0x3FF0000000000000 x
      return if signBias != 0 then one ^^^ signBit else one
    if abstop >= 0x409 then
      let huge : UInt64 := if x >>> 63 == 1 then 0 else 0x7FF0000000000000
      return huge ||| (if signBias != 0 then signBit else 0)
    near := true
  -- x = k · ln 2/128 + r, |r| ≤ ln 2/256; exp(x) = 2^(k/128) · exp(r)
  let kd := fma x 0x40671547652B82FE 0x4338000000000000
  let ki := kd
  let kd := subAny kd 0x4338000000000000
  let r := addAny xtail (fma kd 0xBD0CF79ABC9E3B3A (fma kd 0xBF762E42FEFA0000 x))
  let j := (ki &&& 127).toNat % 128
  have h : j < 128 := Nat.mod_lt _ (by decide)
  let sbits := expScale[j] + ((ki + signBias) <<< 45)
  -- 2^(k/128) · exp(r) = scale · (1 + tmp), tmp = tail + r + r² · (C2 + r · C3) + r⁴ · (C4 + r · C5)
  let r2 := mulAny r r
  let first := fma (fma r 0x3FC555555555543C 0x3FDFFFFFFFFFFDBD) r2 (addAny r expTail[j])
  let tmp := fma (fma r 0x3F81111167A4D017 0x3FA55555CF172B91) (mulAny r2 r2) first
  if near then
    return scaled tmp sbits ki
  return fma tmp sbits sbits

/-- 1 if `y` (finite, not zero) is an odd whole number, 2 if an even one, 0 if not whole (`checkint`). -/
def wholeness (y : UInt64) : UInt64 :=
  let e := (y >>> 52) &&& 0x7FF
  if e < 0x3FF then 0
  else if e > 0x3FF + 52 then 2
  else if y &&& ((1 <<< (0x3FF + 52 - e)) - 1) != 0 then 0
  else if y &&& (1 <<< (0x3FF + 52 - e)) != 0 then 1
  else 2

/-- A signaling not-a-number. -/
def signaling (x : UInt64) : Bool := x <<< 1 > 0xFFE0000000000000 && x &&& 0x8000000000000 == 0

/-- Zero, infinity or not a number. -/
def zeroInfNan (x : UInt64) : Bool := (x <<< 1) - 1 >= 0xFFDFFFFFFFFFFFFF

/-- `x` to the power `y` (`__pow`), as glibc's build for x86-64 processors with fused multiply-add gives
it; for any doubles (a result that is not a number comes out quieted, as there). -/
def pow (x y : UInt64) : UInt64 := Id.run do
  let one : UInt64 := 0x3FF0000000000000
  let mut ix := x
  let mut topx := x >>> 52
  let topy := y >>> 52
  let mut signBias : UInt64 := 0
  if topx - 1 >= 0x7FE || (topy &&& 0x7FF) - 0x3BE >= 0x80 then
    -- x is zero, subnormal, negative, infinite or not a number; or |y| < 2⁻⁶⁵, |y| ≥ 2⁶³, or not finite
    if zeroInfNan y then
      if y <<< 1 == 0 then
        return if signaling x then x ||| 0x8000000000000 else one
      if x == one then
        return if signaling y then y ||| 0x8000000000000 else one
      if x <<< 1 > 0xFFE0000000000000 then
        return x ||| 0x8000000000000
      if y <<< 1 > 0xFFE0000000000000 then
        return y ||| 0x8000000000000
      if x <<< 1 == one <<< 1 then
        return one
      if (x <<< 1 < one <<< 1) == (y >>> 63 == 0) then
        return 0
      return 0x7FF0000000000000
    if zeroInfNan x then
      if x <<< 1 > 0xFFE0000000000000 then
        return (x ||| 0x8000000000000) ^^^ (if x >>> 63 == 1 && wholeness y == 1 then signBit else 0)
      -- x² is 0 or infinity; negative if x is and y is odd; and its inverse for y < 0
      let square : UInt64 := (if x <<< 1 == 0 then 0 else 0x7FF0000000000000) |||
        (if x >>> 63 == 1 && wholeness y == 1 then signBit else 0)
      return if y >>> 63 == 1 then square ^^^ 0x7FF0000000000000 else square
    if x >>> 63 == 1 then
      let whole := wholeness y
      if whole == 0 then
        return 0xFFF8000000000000
      if whole == 1 then
        signBias := 0x40000
      ix := x &&& 0x7FFFFFFFFFFFFFFF
      topx := topx &&& 0x7FF
    if (topy &&& 0x7FF) - 0x3BE >= 0x80 then
      if ix == one then
        return one
      if topy &&& 0x7FF < 0x3BE then
        return if ix > one then addAny one y else subAny one y
      return if (ix > one) == (topy < 0x800) then 0x7FF0000000000000 else 0
    if topx == 0 then
      ix := (mulAny x 0x4330000000000000 &&& 0x7FFFFFFFFFFFFFFF) - 0x0340000000000000
  -- x^y = exp(y · log x), y · log x as ehi + elo
  let (hi, lo) := logOf ix
  let ehi := mulAny y hi
  return expOf ehi (fma y lo (fma hi y (ehi ^^^ signBit))) signBias

end Double
