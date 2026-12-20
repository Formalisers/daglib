/-
  DAGlib.Core.Basic: the canonical finite DAG.

  Design decision (the load-bearing one): vertices are `Fin n`, numbered in a
  topological order, and every dependency of `v` has a strictly smaller index.
  Acyclicity is therefore a field (`deps_lt`), not a property checked later:
  a cyclic graph is unrepresentable. Every finite DAG admits such a numbering,
  so nothing is lost; arbitrary id-keyed graphs enter via `DAGlib.Core.Build`,
  which fails closed.

  Edge direction: `d ∈ g.deps v` means "v depends on d" (d must exist / finish
  before v). This is the Merkle, build-system and project-plan direction.
-/

namespace DAGlib

structure DAG (α : Type) where
  n       : Nat
  label   : Fin n → α
  deps    : Fin n → List (Fin n)
  deps_lt : ∀ v, ∀ d ∈ deps v, d < v

namespace DAG

variable {α : Type} (g : DAG α)

/-- `g.Reach v w`: v transitively depends on w (one or more dependency steps). -/
inductive Reach : Fin g.n → Fin g.n → Prop where
  | step  {v d}   : d ∈ g.deps v → Reach v d
  | trans {v d w} : d ∈ g.deps v → Reach d w → Reach v w

/-- Reflexive closure: the down-closure of `v` is `{w | g.ReachRefl v w}`. -/
def ReachRefl (v w : Fin g.n) : Prop := v = w ∨ g.Reach v w

theorem Reach.lt {g : DAG α} {v w : Fin g.n} (h : g.Reach v w) : w < v := by
  induction h with
  | step hd => exact g.deps_lt _ _ hd
  | trans hd _ ih => exact Fin.lt_trans ih (g.deps_lt _ _ hd)

/-- Acyclicity, as a theorem rather than an assumption. -/
theorem acyclic (v : Fin g.n) : ¬ g.Reach v v :=
  fun h => Fin.lt_irrefl v h.lt

theorem Reach.antisymm {g : DAG α} {v w : Fin g.n} (h₁ : g.Reach v w) :
    ¬ g.Reach w v :=
  fun h₂ => Fin.lt_asymm h₁.lt h₂.lt

theorem ReachRefl.of_dep {g : DAG α} {v d w : Fin g.n}
    (hd : d ∈ g.deps v) (h : g.ReachRefl d w) : g.ReachRefl v w := by
  rcases h with rfl | h
  · exact Or.inr (.step hd)
  · exact Or.inr (.trans hd h)

/-- Dependency induction: to prove `P v` for every vertex, prove it for `v`
    assuming it for each of `v`'s dependencies. The workhorse of the library:
    every recursive definition over a DAG is verified with it. -/
@[elab_as_elim]
theorem depInduction {motive : Fin g.n → Prop}
    (step : ∀ v, (∀ d ∈ g.deps v, motive d) → motive v) (v : Fin g.n) : motive v := by
  suffices h : ∀ k, ∀ w : Fin g.n, w.val < k → motive w from h (v.val + 1) v (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro w hw; exact absurd hw (Nat.not_lt_zero _)
  | succ k ih =>
    intro w hw
    apply step
    intro d hd
    have : d.val < w.val := g.deps_lt w d hd
    exact ih d (by omega)

/-- Reverse dependency induction: prove `P v` assuming it for every vertex that
    depends directly on `v`. Used for backward passes (latest start, slack). -/
@[elab_as_elim]
theorem depInductionRev {motive : Fin g.n → Prop}
    (step : ∀ v, (∀ u, v ∈ g.deps u → motive u) → motive v) (v : Fin g.n) : motive v := by
  suffices h : ∀ k, ∀ w : Fin g.n, g.n - w.val < k → motive w from
    h (g.n - v.val + 1) v (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro w hw; exact absurd hw (Nat.not_lt_zero _)
  | succ k ih =>
    intro w hw
    apply step
    intro u hu
    have h1 : w.val < u.val := g.deps_lt u w hu
    have h2 : u.val < g.n := u.isLt
    exact ih u (by omega)

/-- No stuck set: in a DAG, a list of vertices in which every member depends on
    some member must be empty. This is what makes a stuck set, reported by the
    topological sort, a certificate of a cycle in the input. -/
theorem no_stuck_set (S : List (Fin g.n)) (hS : ∀ x ∈ S, ∃ d ∈ g.deps x, d ∈ S) :
    S = [] := by
  have hnot : ∀ v, v ∉ S := by
    intro v
    induction v using DAG.depInduction with
    | step v ih =>
      intro hv
      obtain ⟨d, hd, hdS⟩ := hS v hv
      exact ih d hd hdS
  cases S with
  | nil => rfl
  | cons x xs => exact absurd (List.mem_cons_self ..) (hnot x)

/-- Same shape, new labels. Keeps `deps` and its proof, so shape-only facts transfer. -/
def withLabel (l : Fin g.n → α) : DAG α :=
  { n := g.n, label := l, deps := g.deps, deps_lt := g.deps_lt }

end DAG
end DAGlib
