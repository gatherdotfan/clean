import RunReplay

/-! The tip the replay keeps from its looks at the node's summary (`RunReplay.tipAfter`), and the slots it then
asks the fetchers for (`RunReplay.wantedSlots`).

Every half second the replay reads `tipSlot` from the node's `/summary.json`. A look that failed (no answer, or an
answer without the field) used to set the tip to 0: the replay then asked the fetchers for nothing but the slot the
chain needed next, and said it was 0 slots behind, until a look worked again. The tip is now kept as it was. -/

open RunReplay

def summary (tip : UInt64) : ByteArray := s!"\{\"tipSlot\": {tip}, \"slotsBehind\": 3}".toUTF8

def main : IO Unit := do
  let t1 := tipAfter 0 (summary 2000)
  IO.println s!"first look: {t1}"
  let t2 := tipAfter t1 ByteArray.empty
  IO.println s!"failed look: {t2}"
  let t3 := tipAfter t2 "{\"slotsBehind\": 3}".toUTF8
  IO.println s!"no tipSlot: {t3}"
  let t4 := tipAfter t3 (summary 2010)
  IO.println s!"next look: {t4}"
  let t5 := tipAfter t4 (summary 1990)
  IO.println s!"a lower tip: {t5}"
  -- with the final slot at 1500 and nothing waiting: every slot up to 16 behind the tip, at most 256
  IO.println s!"asked with the tip kept: {(wantedSlots #[] 1500 0 t2).size}"
  IO.println s!"asked with a tip of 0: {(wantedSlots #[] 1500 0 0).size}"
  IO.println s!"asked with a tip of 0, slot 1501 missing: {(wantedSlots #[] 1500 1501 0).size}"
