/-!
# The kernel's limits on UDP sockets

The node asks the kernel for large receive buffers: 32 MB for shreds, 8 MB for gossip. The kernel grants
at most `net.core.rmem_max` (often 208 KB) unless the process may force more (`SO_RCVBUFFORCE`, with
`CAP_NET_ADMIN`). It grants less without a word. With a small buffer, a node that falls behind for a
moment (a busy machine, or the virtual machine the local cluster ran in) has its datagrams dropped by
the kernel before it sees them. Its blocks then arrive incomplete and have to be repaired, and nothing
in the node said why.

Agave checks these limits when it starts (its system monitor) and asks for 128 MiB. This node now reads
back what it was granted, says when it is short and what to raise, and counts what the kernel dropped
on its sockets (the `drops` column of `/proc/net/udp`).
-/

namespace Limits

/-- What Agave asks `net.core.rmem_max` to be: 128 MiB. -/
def recommended : UInt64 := 134217728

/-- What to say when a socket's buffer is short of what was asked (`rmemMax`: `net.core.rmem_max`, 0 if
it could not be read). -/
def warning (what : String) (asked got rmemMax : UInt64) : String :=
  s!"leansol: the kernel gave the {what} socket a receive buffer of {got / 1024} KB, not the {asked / 1024} KB asked for" ++
  (if rmemMax != 0 then s!" (net.core.rmem_max is {rmemMax})" else "") ++
  s!": a node that falls behind for a moment then loses {what} datagrams to the kernel before it sees them. Raise it as Agave asks: sysctl -w net.core.rmem_max={recommended} (or run with CAP_NET_ADMIN, and the node takes what it asks for)"

def isSpace (b : UInt8) : Bool := b == 32 || b == 9

/-- The words of a line, split at spaces and tabs. -/
def words (line : ByteArray) : Array ByteArray := Id.run do
  let mut out : Array ByteArray := Array.emptyWithCapacity 20
  let mut start := 0
  let mut inWord := false
  for h : i in [0:line.size] do
    let b := line[i]'h.upper
    if isSpace b then
      if inWord then
        out := out.push (line.extract start i)
        inWord := false
    else if !inWord then
      start := i
      inWord := true
  if inWord then
    out := out.push (line.extract start line.size)
  return out

/-- A decimal number at the start of `b` (digits only; 0 if none). -/
def decimal (b : ByteArray) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for h : i in [0:b.size] do
    let c := b[i]'h.upper
    if c >= 48 && c <= 57 then
      v := v * 10 + (c - 48).toUInt64
    else
      return v
  return v

/-- A hexadecimal number (0 if a character is not a hex digit). -/
def hex (b : ByteArray) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for h : i in [0:b.size] do
    let c := b[i]'h.upper
    let d : UInt64 := if c >= 48 && c <= 57 then (c - 48).toUInt64
      else if c >= 65 && c <= 70 then (c - 55).toUInt64
      else if c >= 97 && c <= 102 then (c - 87).toUInt64
      else 16
    if d == 16 then
      return 0
    v := v * 16 + d
  return v

/-- The port of an address as `/proc/net/udp` writes it (`0100007F:2329`, or 32 hex digits for IPv6). -/
def portOf (addr : ByteArray) : UInt64 := Id.run do
  for h : i in [0:addr.size] do
    if addr[i]'h.upper == 58 then
      return hex (addr.extract (i + 1) addr.size)
  return 0

/-- The datagrams the kernel dropped for lack of room on the UDP sockets bound to `port`, from the text of
`/proc/net/udp` (or `/proc/net/udp6`): the last column of each line whose local address has that port. -/
def drops (text : ByteArray) (port : UInt16) : UInt64 := Id.run do
  let mut total : UInt64 := 0
  let mut start := 0
  for h : i in [0:text.size + 1] do
    if i == text.size || (if hi : i < text.size then text[i] == 10 else false) then
      let w := words (text.extract start i)
      start := i + 1
      -- (the header's second word is `local_address`, which has no port)
      if h1 : 1 < w.size then
        if portOf w[1] == port.toUInt64 && port != 0 then
          total := total + decimal (w[w.size - 1]'(by omega))
  return total

end Limits
