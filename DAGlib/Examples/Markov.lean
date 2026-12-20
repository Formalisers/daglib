/-
  DAGlib.Examples.Markov: local Markov implications of the smoking graph,
  kernel-checked.

  U (hidden genotype) → S (smoking) → T (tar) → C (cancer), and U → C.
  The graph implies exactly two independences beyond "roots are unrelated":
  T ⊥ U | S, and C ⊥ S | {T, U}. The second involves the hidden U, so data on
  S, T, C alone cannot test it: a reason the tester reports implications it
  cannot test instead of skipping them silently.
-/
import DAGlib.Causal.Markov
import DAGlib.Examples.Causal

namespace DAGlib.Examples.Markov
open DAGlib DAG Examples.Causal

/-- The implications, as (node, other, given) label triples. -/
def triples (g : DAG String) : List (String × String × List String) :=
  g.localMarkov.map fun s => (g.label s.node, g.label s.other, s.given.map g.label)

example : triples smoking = [("T", "U", ["S"]), ("C", "S", ["U", "T"])] := by decide +kernel

/-- Each is a d-separation, by the general theorem, with no computation. -/
example : ∀ s ∈ smoking.localMarkov, smoking.DSep (smoking.parentSet s.node) s.node s.other :=
  smoking.localMarkov_sound

/-- Cross-check against the decision procedure: every implication is `dsepB`-true. -/
example : smoking.localMarkov.all (fun s => smoking.dsepB (smoking.parentSet s.node) s.node s.other) = true := by
  decide +kernel

/-- Collider X → C ← Y with C → D: X ⊥ Y (no parents), D ⊥ {X, Y} | C. -/
example : triples collider = [("X", "Y", []), ("Y", "X", []), ("D", "X", ["C"]), ("D", "Y", ["C"])] := by
  decide +kernel

end DAGlib.Examples.Markov
