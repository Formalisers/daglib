/-
  DAGlib.Causal.Standard: when a DAG may carry a causal claim.

  Design rule: every DAGlib graph used causally must be causal "to the highest
  standard", and a graph that struggles to meet it must be broken down. This file states that standard
  as one decidable predicate, `Meets`, and proves the Boolean the tools run,
  `meetsB`, equal to it (`meetsB_iff`).

  A causal graph meets the standard when ALL of these hold:
    1. MECHANISM. every edge `u → v` names its mechanism (non-empty text);
    2. MEASURABLE. every node names how it is measured (non-empty text), whether
       or not data is collected yet (`observed`);
    3. ASSUMPTIONS STATED. the graph explicitly accepts each of the three
       assumptions in `DAG.assumptions` (causal Markov condition, faithfulness,
       causal sufficiency, i.e. no hidden common cause);
    4. NOT REFUTED. no local Markov implication (`localMarkov`, Markov.lean,
       proved sound and complete) is refuted by data;
    5. TESTED WHERE DATA EXISTS. every implication was submitted to the tester
       (scripts/core/markov_ci_test.py): it is `notRefuted`, or `noData` because
       the tester found too little data or an unobserved variable. Skipping the
       test (`untested`) fails the standard.

  Kinds. Plan and dependency DAGs only order work; they are `Kind.plan` and the
  standard does not apply to them, but they may never be used for a causal
  claim. A graph that cannot meet the standard is not weakened: it is broken into
  parts (`Kind.composite`), each of which must meet it; the composite itself makes
  no claim. `admissible` encodes all three cases.

  WHAT THIS IS NOT. The predicate checks that the claims about a graph are
  stated and that the data has not refuted them. It does not prove the
  assumptions (they are about the world), and "not refuted" is never
  "confirmed". This is the covenant boundary: no claim beyond what was checked.
-/
import DAGlib.Causal.Markov

namespace DAGlib
namespace DAG

/-- The outcome of testing one local Markov implication against data. -/
inductive TestStatus where
  | notRefuted   -- tested; the data did not contradict it
  | refuted      -- tested; the data contradicts it, so the graph is wrong
  | noData       -- the tester ran and found too little data, or an unobserved variable
  | untested     -- never submitted to the tester
  deriving DecidableEq, Repr

/-- What a graph is for. -/
inductive Kind where
  | causal       -- carries causal claims; must meet the standard
  | plan         -- orders work only; never carries a causal claim
  | composite    -- a causal question broken into parts, each causal
  deriving DecidableEq, Repr

variable {α : Type} (g : DAG α)

/-- The annotations a causal graph must carry. -/
structure Annot where
  mech     : Fin g.n → Fin g.n → String   -- mechanism of edge `u → v`
  measure  : Fin g.n → String             -- how the variable is measured
  assumed  : List String                  -- assumptions the author accepts
  status   : Fin g.n → Fin g.n → TestStatus  -- result for implication (node, other)

variable {g}

/-- THE STANDARD, as a proposition. -/
def Meets (a : Annot g) : Prop :=
  (∀ v : Fin g.n, ∀ u ∈ g.deps v, a.mech u v ≠ "") ∧
  (∀ v : Fin g.n, a.measure v ≠ "") ∧
  (∀ s ∈ DAG.assumptions, s ∈ a.assumed) ∧
  (∀ s ∈ g.localMarkov, a.status s.node s.other ≠ .refuted) ∧
  (∀ s ∈ g.localMarkov, a.status s.node s.other ≠ .untested)

/-- THE STANDARD, as the procedure the tools run. -/
def meetsB (a : Annot g) : Bool :=
  g.verts.all (fun v => (g.deps v).all (fun u => a.mech u v != "")) &&
  g.verts.all (fun v => a.measure v != "") &&
  DAG.assumptions.all (fun s => a.assumed.contains s) &&
  g.localMarkov.all (fun s => a.status s.node s.other != .refuted) &&
  g.localMarkov.all (fun s => a.status s.node s.other != .untested)

/-- THE THEOREM: the procedure decides exactly the standard. -/
theorem meetsB_iff (a : Annot g) : meetsB a = true ↔ Meets a := by
  simp only [meetsB, Meets, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    List.contains_iff_mem]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨fun v => h1 v (g.mem_verts v), fun v => h2 v (g.mem_verts v), h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨fun v _ => h1 v, fun v _ => h2 v⟩, h3⟩, h4⟩, h5⟩

instance (a : Annot g) : Decidable (Meets a) := decidable_of_iff _ (meetsB_iff a)

/-- Which graphs may stand: a causal graph that meets the standard; a plan graph
    (never used causally, `claimsCausal = false`); or a composite whose every part
    meets it. Nothing else. -/
def Admissible (kind : Kind) (claimsCausal : Bool) (meets : Bool) (partsMeet : List Bool) : Prop :=
  match kind with
  | .causal    => meets = true
  | .plan      => claimsCausal = false
  | .composite => partsMeet ≠ [] ∧ ∀ p ∈ partsMeet, p = true

instance (k : Kind) (c m : Bool) (ps : List Bool) : Decidable (Admissible k c m ps) := by
  unfold Admissible; cases k <;> infer_instance

/-- A plan graph that claims a causal effect is never admissible: the two kinds
    cannot be confused. -/
theorem plan_never_causal (m : Bool) (ps : List Bool) : ¬ Admissible .plan true m ps := by
  simp [Admissible]

/-- Break-down is closed: a composite stands exactly when every part meets. -/
theorem composite_iff (c m : Bool) (ps : List Bool) :
    Admissible .composite c m ps ↔ ps ≠ [] ∧ ∀ p ∈ ps, p = true := Iff.rfl

end DAG
end DAGlib
