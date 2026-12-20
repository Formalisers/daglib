/-
  DAGlib.Causal.Markov: the local Markov implications of a DAG, as
  d-separation statements.

  For each vertex `v`: `v` is d-separated from every non-descendant that is
  not one of its parents, given its parents. `localMarkov_dsep` proves this for
  EVERY DAG from the trail definition of d-separation (DSep.lean), not by
  checking a particular graph:
    * a trail leaving `v` through a parent `u` has `u` as an interior vertex
      that is not a collider (that would need `v → u → v`) and is conditioned
      on, so it is blocked;
    * a trail leaving `v` through a child stays among `v`'s descendants until
      its first collider; that collider and its descendants descend from `v`,
      and no parent of `v` does (acyclicity), so the collider is closed.

  WHAT THIS IS NOT. These are statements about the graph. That a probability
  distribution satisfies them (the causal Markov condition), that it has no
  further independences (faithfulness), and that no unmeasured common cause of
  two measured variables is missing from the graph (causal sufficiency) are
  assumptions about the world. They are named in `assumptions` and attached to
  every causal-check verdict; nothing here proves them. Testing the
  implications against data (scripts/core/markov_ci_test.py) can refute a
  graph, never confirm it.
-/
import DAGlib.Causal.DSep

namespace DAGlib
namespace DAG

variable {α : Type} (g : DAG α)

/-- The parents of `v` as a conditioning set. -/
def parentSet (v : Fin g.n) : Fin g.n → Bool := fun u => decide (u ∈ g.deps v)

theorem reach_trans {a b c : Fin g.n} (h₁ : g.Reach a b) (h₂ : g.Reach b c) : g.Reach a c := by
  induction h₁ with
  | step hd => exact .trans hd h₂
  | trans hd _ ih => exact .trans hd (ih h₂)

theorem reachRefl_of_edge {a b v : Fin g.n} (hab : g.Edge a b) (ha : g.ReachRefl a v) : g.ReachRefl b v := by
  rcases ha with rfl | ha
  · exact Or.inr (.step hab)
  · exact Or.inr (.trans hab ha)

/-- No parent of `v` descends from `v` (or is `v`). -/
theorem not_desc_of_parent {u v : Fin g.n} (hu : u ∈ g.deps v) : ¬ g.ReachRefl u v := by
  rintro (rfl | h)
  · exact g.acyclic _ (.step hu)
  · exact g.acyclic _ (.trans hu h)

/-- A trail that entered `x₁` along an arrow `x₀ → x₁`, with `x₁` a descendant
    of `v`, cannot be active given `v`'s parents and end at a non-descendant. -/
theorem no_active_from_desc (v : Fin g.n) {w : Fin g.n} (hw : ¬ g.ReachRefl w v) :
    ∀ (rest : List (Fin g.n)) (x₀ x₁ : Fin g.n), g.Edge x₀ x₁ → g.ReachRefl x₁ v →
      g.Active (g.parentSet v) (x₀ :: x₁ :: rest) → (x₁ :: rest).getLast? = some w → False
  | [], _, x₁, _, h1, _, hl => by
    simp at hl; subst hl; exact hw h1
  | x₂ :: rest, x₀, x₁, h01, h1, hact, hl => by
    obtain ⟨_, hopen, hact'⟩ := hact
    have hadj : g.Adj x₁ x₂ := hact'.adj
    rcases hadj with h12 | h21
    · -- x₁ → x₂: x₂ descends from v; keep walking.
      exact no_active_from_desc v hw rest x₁ x₂ h12 (g.reachRefl_of_edge h12 h1) hact'
        (by simpa using hl)
    · -- x₀ → x₁ ← x₂: a collider; it must have a descendant among v's parents.
      obtain ⟨d, hd, hz⟩ := hopen.1 ⟨h01, h21⟩
      have hdv : g.ReachRefl d v := by
        rcases hd with rfl | hd
        · exact h1
        · rcases h1 with rfl | h1
          · exact Or.inr hd
          · exact Or.inr (g.reach_trans hd h1)
      exact g.not_desc_of_parent (of_decide_eq_true hz) hdv

/-- The local Markov property, for every DAG: `v` is d-separated from each
    non-descendant that is not a parent, given its parents. -/
theorem localMarkov_dsep (v w : Fin g.n) (hnd : ¬ g.ReachRefl w v) (hpa : w ∉ g.deps v) :
    g.DSep (g.parentSet v) v w := by
  rintro ⟨u, rest, hact, hl⟩
  cases rest with
  | nil =>
    simp at hl; subst hl
    rcases (show g.Adj v u from hact) with hvu | huv
    · exact hnd (Or.inr (.step hvu))
    · exact hpa huv
  | cons c rest =>
    have hfull := hact
    obtain ⟨hadj, hopen, _⟩ := hact
    rcases hadj with hvu | huv
    · exact g.no_active_from_desc v hnd (c :: rest) v u hvu (Or.inr (.step hvu)) hfull hl
    · -- v ← u: u is a parent, so in the conditioning set; and not a collider.
      have hnc : ¬ g.Collider v u c := fun h => g.edge_asymm h.1 huv
      have := hopen.2 hnc
      simp [parentSet, show u ∈ g.deps v from huv] at this

/-- One local Markov implication: `node` ⊥ `other` | `given` (the parents). -/
structure MarkovStmt where
  node  : Fin g.n
  other : Fin g.n
  given : List (Fin g.n)

/-- Every local Markov implication of the graph, computed. -/
def localMarkov : List (MarkovStmt g) :=
  g.verts.flatMap fun v =>
    (g.verts.filter fun w => !(g.descendants v).contains w && !(g.deps v).contains w).map fun w =>
      { node := v, other := w, given := g.deps v }

/-- Each computed implication is a d-separation in the graph. -/
theorem localMarkov_sound : ∀ s ∈ g.localMarkov, g.DSep (g.parentSet s.node) s.node s.other := by
  intro s hs
  simp only [localMarkov, List.mem_flatMap, List.mem_map, List.mem_filter] at hs
  obtain ⟨v, _, w, ⟨_, hw⟩, rfl⟩ := hs
  have hw' : w ∉ g.descendants v ∧ w ∉ g.deps v := by simpa using hw
  exact g.localMarkov_dsep v w (fun h => hw'.1 (g.mem_descendants.mpr h)) hw'.2

/-- ... and the list is complete: every non-descendant non-parent of every vertex appears. -/
theorem localMarkov_complete (v w : Fin g.n) (hnd : ¬ g.ReachRefl w v) (hpa : w ∉ g.deps v) :
    ∃ s ∈ g.localMarkov, s.node = v ∧ s.other = w := by
  refine ⟨{ node := v, other := w, given := g.deps v }, ?_, rfl, rfl⟩
  simp only [localMarkov, List.mem_flatMap, List.mem_map, List.mem_filter]
  refine ⟨v, g.mem_verts v, w, ⟨g.mem_verts w, ?_⟩, rfl⟩
  have h1 : w ∉ g.descendants v := fun h => hnd (g.mem_descendants.mp h)
  simp [h1, hpa]

/-- The assumptions that turn these graph statements into claims about data.
    Stated, not proved: they are hypotheses about the world. -/
def assumptions : List String :=
  [ "causal Markov condition: each variable is independent of its non-descendants given its parents in the data-generating distribution"
  , "faithfulness: the distribution has no conditional independences beyond those the graph implies"
  , "causal sufficiency: no unmeasured common cause of two measured variables is missing from the graph" ]

end DAG
end DAGlib
