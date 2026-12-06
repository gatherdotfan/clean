/-- Some fixtures sign or serialize a transaction and then pass the in-memory
value to the bank. Compare both parsers on those wire bytes as well. -/
def Transaction.serialize (tx : Transaction) : ByteArray :=
  let bytes := tx.serializeOriginal
  if sameResult (parseAtBefore bytes 0) (parseAtCurrent bytes 0) then bytes
  else panic! "Tx.parseAt differs on a serialized fixture transaction"

def sign (m : Message) (seeds : Array ByteArray) : Transaction :=
  let tx := signOriginal m seeds
  let bytes := tx.serializeOriginal
  if sameResult (parseAtBefore bytes 0) (parseAtCurrent bytes 0) then tx
  else panic! "Tx.parseAt differs on a signed fixture transaction"
