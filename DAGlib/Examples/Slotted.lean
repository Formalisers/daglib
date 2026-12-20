/-
  A worked example for `DAGlib.Schedule.Slotted`: three tasks (spec -> impl ->
  test), three slots, and three plans against the same DAG and durations — one
  valid, one that overflows a slot's capacity, one that places a task before its
  dependency has finished. Every verdict is checked by the kernel via `decide`.
-/
import DAGlib.Core.Build
import DAGlib.Schedule.Slotted

namespace DAGlib.Examples

def planS : List (String × List String) :=
  [ ("spec", [])
  , ("impl", ["spec"])
  , ("test", ["impl"]) ]

def gSlotted : DAG String := (DAG.ofOrdered planS).get (by decide)

def mS : Nat := 3

def durS : Fin gSlotted.n → Nat := fun v => [60, 90, 30].getD v.val 0
def capS : Fin mS → Nat := fun s => [120, 120, 120].getD s.val 0
def scheduledS : Fin gSlotted.n → Bool := fun _ => true

-- spec fills slot 0, impl fills slot 1, test fills slot 2: every dependency
-- finishes in an earlier slot than its dependant, and every slot fits.
def piecesOK : List (gSlotted.Piece mS) :=
  [ { task := ⟨0, by decide⟩, slot := ⟨0, by decide⟩, minutes := 60 }
  , { task := ⟨1, by decide⟩, slot := ⟨1, by decide⟩, minutes := 90 }
  , { task := ⟨2, by decide⟩, slot := ⟨2, by decide⟩, minutes := 30 } ]

example : gSlotted.validB mS piecesOK capS durS scheduledS = true := by decide

-- Same placement, but slot 1's capacity is too small for impl's 90 minutes.
def capTooSmall : Fin mS → Nat := fun s => [120, 50, 120].getD s.val 0

example : gSlotted.validB mS piecesOK capTooSmall durS scheduledS = false := by decide
example : gSlotted.capacityOKB mS piecesOK capTooSmall = false := by decide

-- impl is moved into slot 0, the same slot as spec, so it no longer starts
-- after spec finishes. Capacity is widened so only precedence fails here.
def capWide : Fin mS → Nat := fun s => [500, 120, 120].getD s.val 0

def piecesEarly : List (gSlotted.Piece mS) :=
  [ { task := ⟨0, by decide⟩, slot := ⟨0, by decide⟩, minutes := 60 }
  , { task := ⟨1, by decide⟩, slot := ⟨0, by decide⟩, minutes := 90 }
  , { task := ⟨2, by decide⟩, slot := ⟨2, by decide⟩, minutes := 30 } ]

example : gSlotted.validB mS piecesEarly capWide durS scheduledS = false := by decide
example : gSlotted.precedenceOKB mS piecesEarly scheduledS = false := by decide
example : gSlotted.capacityOKB mS piecesEarly capWide = true := by decide

-- Deferring `test` beyond the horizon (no pieces, not scheduledS) is still a
-- valid plan for the tasks that are placed, and the deadline report flags it.
def scheduledPartial : Fin gSlotted.n → Bool := fun v => v.val != 2

def piecesPartial : List (gSlotted.Piece mS) :=
  [ { task := ⟨0, by decide⟩, slot := ⟨0, by decide⟩, minutes := 60 }
  , { task := ⟨1, by decide⟩, slot := ⟨1, by decide⟩, minutes := 90 } ]

example : gSlotted.validB mS piecesPartial capS durS scheduledPartial = true := by decide

def deadline : Fin gSlotted.n → Option (Fin mS) := fun v =>
  if v.val == 2 then some ⟨1, by decide⟩ else none

-- `test` is deferred yet has a deadline inside the horizon: reported as a miss.
example : gSlotted.deadlineMisses mS piecesPartial scheduledPartial deadline
    = [⟨2, by decide⟩] := by decide

end DAGlib.Examples
