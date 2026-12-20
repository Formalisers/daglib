/-
  DAGlib.Examples.Causal: the textbook cases, kernel-checked.

  Each fact is decided by the proved procedure and then turned into the
  Prop-level statement (`DSep`, `BackDoor`, `FrontDoor`) through its `_iff`
  theorem, so the claims below are about the definitions, not the code.
-/
import DAGlib.Core.Build
import DAGlib.Causal.Criteria

namespace DAGlib.Examples.Causal
open DAGlib DAG

/-- Smoking (S) causes tar (T) causes cancer (C); a hidden genotype U causes both S and C. -/
def smoking : DAG String :=
  DAG.ofIndexed ["U", "S", "T", "C"] [[], [0], [1], [0, 2]] (by decide)

/-- M-bias: A → X, A → M ← B, B → Y, X → Y. -/
def mbias : DAG String :=
  DAG.ofIndexed ["A", "B", "X", "M", "Y"] [[], [], [0], [0, 1], [1, 2]] (by decide)

/-- Collider: X → C ← Y, with a descendant C → D. -/
def collider : DAG String :=
  DAG.ofIndexed ["X", "Y", "C", "D"] [[], [], [0, 1], [2]] (by decide)

/-- Confounder: Z → X, Z → Y, X → Y. -/
def confounder : DAG String :=
  DAG.ofIndexed ["Z", "X", "Y"] [[], [0], [0, 1]] (by decide)

/-- Mediator: X → M → Y. -/
def mediator : DAG String :=
  DAG.ofIndexed ["X", "M", "Y"] [[], [0], [1]] (by decide)

abbrev V (g : DAG String) (i : Nat) (h : i < g.n := by decide) : Fin g.n := ⟨i, h⟩
def none' (g : DAG String) : Fin g.n → Bool := fun _ => false

/-! Smoking: no back-door set among observed variables; tar is a front door. -/
def obsSmoking : Fin smoking.n → Bool := fun v => v.val != 0

theorem smoking_frontdoor : smoking.FrontDoor (V smoking 1) (V smoking 3) (smoking.memSet [V smoking 2]) :=
  smoking.frontDoorB_iff.mp (by decide)

theorem smoking_no_backdoor :
    smoking.minAdjust obsSmoking (V smoking 1) (V smoking 3) = none := by decide

theorem smoking_no_backdoor_any (Z : Fin smoking.n → Bool)
    (hZ : ∀ v, Z v = true → smoking.candidate obsSmoking (V smoking 1) (V smoking 3) v = true) :
    ¬ smoking.BackDoor (V smoking 1) (V smoking 3) Z :=
  smoking.minAdjust_none smoking_no_backdoor hZ

/-- With U measured, {U} is a back-door set and the smallest. -/
theorem smoking_backdoor_U : smoking.minAdjust (fun _ => true) (V smoking 1) (V smoking 3) = some [V smoking 0] := by
  decide

/-! M-bias: the empty set works; adjusting for M alone opens a path; {M, A} closes it again. -/
theorem mbias_empty : mbias.BackDoor (V mbias 2) (V mbias 4) (none' mbias) :=
  mbias.backDoorB_iff.mp (by decide)

theorem mbias_M_fails : ¬ mbias.BackDoor (V mbias 2) (V mbias 4) (mbias.memSet [V mbias 3]) :=
  fun h => by have := mbias.backDoorB_iff.mpr h; revert this; decide

theorem mbias_MA : mbias.BackDoor (V mbias 2) (V mbias 4) (mbias.memSet [V mbias 3, V mbias 0]) :=
  mbias.backDoorB_iff.mp (by decide)

theorem mbias_min : mbias.minAdjust (fun _ => true) (V mbias 2) (V mbias 4) = some [] := by decide

/-! Collider: X and Y independent; conditioning on C, or on its descendant D, connects them. -/
theorem collider_sep : collider.DSep (none' collider) (V collider 0) (V collider 1) :=
  collider.dsepB_iff.mp (by decide)

theorem collider_C : ¬ collider.DSep (collider.memSet [V collider 2]) (V collider 0) (V collider 1) :=
  fun h => by have := collider.dsepB_iff.mpr h; revert this; decide

theorem collider_D : ¬ collider.DSep (collider.memSet [V collider 3]) (V collider 0) (V collider 1) :=
  fun h => by have := collider.dsepB_iff.mpr h; revert this; decide

/-! Confounder: must adjust for Z. -/
theorem confounder_needs_Z : ¬ confounder.BackDoor (V confounder 1) (V confounder 2) (none' confounder) :=
  fun h => by have := confounder.backDoorB_iff.mpr h; revert this; decide

theorem confounder_min : confounder.minAdjust (fun _ => true) (V confounder 1) (V confounder 2) =
    some [V confounder 0] := by decide

/-! Mediator: M screens X off from Y, and adjusting for M is not a back-door set. -/
theorem mediator_screen : mediator.DSep (mediator.memSet [V mediator 1]) (V mediator 0) (V mediator 2) :=
  mediator.dsepB_iff.mp (by decide)

theorem mediator_M_not_backdoor : ¬ mediator.BackDoor (V mediator 0) (V mediator 2) (mediator.memSet [V mediator 1]) :=
  fun h => by have := mediator.backDoorB_iff.mpr h; revert this; decide

theorem mediator_min : mediator.minAdjust (fun _ => true) (V mediator 0) (V mediator 2) = some [] := by decide

end DAGlib.Examples.Causal
