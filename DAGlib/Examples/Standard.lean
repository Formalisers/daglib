/-
  DAGlib.Examples.Standard: the causal standard on the smoking graph,
  kernel-checked.

  U (hidden genotype) → S → T → C, and U → C. With every edge given a mechanism,
  every node a measure, the three assumptions stated and both implications
  submitted to the tester, the graph meets the standard. Drop one mechanism,
  leave one implication untested, or let data refute one, and it does not.
  The `C ⊥ S | {T, U}` implication involves the hidden U: the tester reports
  `noData` for it, which the standard accepts (it was submitted, and refusing to
  guess is the honest answer), whereas `untested` (never submitted) fails.
-/
import DAGlib.Causal.Standard
import DAGlib.Examples.Causal

namespace DAGlib.Examples.Standard
open DAGlib DAG Examples.Causal

/-- Full annotations for the smoking graph. -/
def good : Annot smoking where
  mech := fun _ _ => "named mechanism"
  measure := fun _ => "named measure"
  assumed := DAG.assumptions
  status := fun _ _ => .noData

example : meetsB good = true := by decide +kernel
example : Meets good := (meetsB_iff good).mp (by decide +kernel)

/-- One edge without a mechanism (S → T): fails. -/
def noMech : Annot smoking :=
  { good with mech := fun u v => if smoking.label u = "S" ∧ smoking.label v = "T" then "" else "m" }
example : meetsB noMech = false := by decide +kernel

/-- Assumptions left unstated: fails. -/
example : meetsB { good with assumed := [] } = false := by decide +kernel

/-- An implication never submitted to the tester: fails. -/
example : meetsB { good with status := fun _ _ => .untested } = false := by decide +kernel

/-- Data refutes an implication: fails. -/
example : meetsB { good with status := fun _ _ => .refuted } = false := by decide +kernel

/-- A node with no measure: fails. -/
example : meetsB { good with measure := fun v => if smoking.label v = "U" then "" else "m" } = false := by
  decide +kernel

/-- A plan graph can never be used for a causal claim. -/
example : ¬ Admissible .plan true true [] := plan_never_causal true []

end DAGlib.Examples.Standard
