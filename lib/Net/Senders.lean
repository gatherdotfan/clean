import Net.Quic

/-!
# A server's table of connections, and where a new one goes

The TPU takes connections from anyone, so its table is kept small and fair: at most 1,024 connections,
eight from one address. A first packet costs its sender one datagram, and its address may be anyone's
(UDP does not check it), so a connection does not keep its place until its handshake is done: one
whose handshake takes longer than two seconds is dropped, as the vote tile drops it, and when there
is no room a new connection takes the place of the one longest without its handshake. A sender that
cannot answer from the address it gives never finishes the handshake, and so gives way.
-/

structure Sender where
  conn : Quic.Conn
  ip : UInt32
  port : UInt16
  /-- when it last sent something, and when its first packet came (ms) -/
  heard : UInt64
  opened : UInt64
  deriving Inhabited

namespace Senders

def most : Nat := 1024
def perAddress : Nat := 8
/-- how long a handshake may take (ms) -/
def handshakeMs : UInt64 := 2000
/-- how long a connection may be quiet (ms) -/
def quietMs : UInt64 := 30000

/-- Whether a connection keeps its place at `now`. -/
def keeps (s : Sender) (now : UInt64) : Bool :=
  !s.conn.closed && now - s.heard < quietMs && (s.conn.established || now - s.opened < handshakeMs)

/-- Where a new connection from `ip` goes: at the end of `senders` (its size), in the place of a
connection whose handshake is not done (from `ip` if that address has its eight, from any if the
table is full), the earliest opened, or nowhere. -/
def place (senders : Array Sender) (ip : UInt32) : Option Nat := Id.run do
  let mut fromThere := 0
  for h : k in [0:senders.size] do
    if senders[k].ip == ip then
      fromThere := fromThere + 1
  if senders.size < most && fromThere < perAddress then
    return some senders.size
  let mut found : Option Nat := none
  let mut since : UInt64 := 0
  for h : k in [0:senders.size] do
    let s := senders[k]
    if !s.conn.established && (fromThere < perAddress || s.ip == ip) && (found.isNone || s.opened < since) then
      found := some k
      since := s.opened
  return found

end Senders
