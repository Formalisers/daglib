/-
  DAGlib.Merkle.Basic: content addressing over a DAG.

  `merkle g H v = H (label v) [merkle of each dependency]`. Three theorems make
  this a Merkle DAG rather than a hash table:

  1. `merkle_eq_hash_unfold`: the digest of `v` is the hash of the tree obtained
     by unfolding `v`'s down-closure (so it is shape-and-content, not identity).
  2. `merkle_eq_iff`: if `H` is injective (the idealised collision-resistance
     hypothesis, stated explicitly, never as an axiom), equal digests imply
     equal unfolded content, and conversely.
  3. `merkle_local` / `merkle_invalidation`: the digest of `v` depends only on
     labels in `v`'s down-closure; relabelling `x` changes digests only of
     vertices that (reflexively) depend on `x`. This is the incremental-build /
     cache-invalidation theorem.
-/
import DAGlib.Core.Basic

namespace DAGlib

/-- Rose tree: the unfolding of a DAG vertex (shared sub-DAGs are duplicated). -/
inductive Tree (α : Type) where
  | node : α → List (Tree α) → Tree α
  deriving Repr

namespace Tree

variable {α β : Type}

def hash (H : α → List β → β) : Tree α → β
  | .node a ts => H a (ts.map (hash H))

/-- Injective `H` makes `hash` injective on trees (proved by nested induction). -/
theorem hash_injective (H : α → List β → β)
    (hH : ∀ a a' l l', H a l = H a' l' → a = a' ∧ l = l') :
    ∀ t t' : Tree α, t.hash H = t'.hash H → t = t' := by
  intro t
  induction t using Tree.rec (motive_2 := fun ts =>
      ∀ ts' : List (Tree α), ts.map (hash H) = ts'.map (hash H) → ts = ts') with
  | node a ts ih =>
    intro t' h
    cases t' with
    | node a' ts' =>
      simp only [hash] at h
      obtain ⟨rfl, hl⟩ := hH _ _ _ _ h
      rw [ih ts' hl]
  | nil =>
    rename_i ts' h
    cases ts' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons t ts iht ihts =>
    rename_i ts' h
    cases ts' with
    | nil => simp at h
    | cons t' ts' =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [iht t' h.1, ihts ts' h.2]

end Tree

namespace DAG

variable {α β : Type}

def merkle (g : DAG α) (H : α → List β → β) (v : Fin g.n) : β :=
  H (g.label v) ((g.deps v).attach.map fun ⟨d, _⟩ => merkle g H d)
termination_by v.val
decreasing_by exact g.deps_lt v d ‹_›

def unfold (g : DAG α) (v : Fin g.n) : Tree α :=
  .node (g.label v) ((g.deps v).attach.map fun ⟨d, _⟩ => unfold g d)
termination_by v.val
decreasing_by exact g.deps_lt v d ‹_›

theorem merkle_eq (g : DAG α) (H : α → List β → β) (v : Fin g.n) :
    g.merkle H v = H (g.label v) ((g.deps v).attach.map fun ⟨d, _⟩ => g.merkle H d) := by
  rw [merkle]

theorem unfold_eq (g : DAG α) (v : Fin g.n) :
    g.unfold v = .node (g.label v) ((g.deps v).attach.map fun ⟨d, _⟩ => g.unfold d) := by
  rw [unfold]

theorem merkle_eq_hash_unfold (g : DAG α) (H : α → List β → β) (v : Fin g.n) :
    g.merkle H v = (g.unfold v).hash H := by
  induction v using DAG.depInduction with
  | step v ih =>
    rw [merkle_eq, unfold_eq, Tree.hash, List.map_map]
    congr 1
    apply List.map_congr_left
    intro ⟨d, hd⟩ _
    exact ih d hd

/-- Collision resistance, idealised as injectivity, yields content identity. -/
theorem merkle_eq_iff {g g' : DAG α} (H : α → List β → β)
    (hH : ∀ a a' l l', H a l = H a' l' → a = a' ∧ l = l')
    (v : Fin g.n) (v' : Fin g'.n) :
    g.merkle H v = g'.merkle H v' ↔ g.unfold v = g'.unfold v' := by
  rw [merkle_eq_hash_unfold, merkle_eq_hash_unfold]
  exact ⟨Tree.hash_injective H hH _ _, fun h => h ▸ rfl⟩

/-- Locality: `v`'s digest depends only on labels in its down-closure. -/
theorem merkle_local (g : DAG α) (H : α → List β → β) (l : Fin g.n → α) (v : Fin g.n) :
    (∀ w, g.ReachRefl v w → l w = g.label w) →
      (g.withLabel l).merkle H v = g.merkle H v := by
  induction v using DAG.depInduction with
  | step v ih =>
    intro hagree
    erw [merkle_eq (g.withLabel l), merkle_eq g]
    have hlab : (g.withLabel l).label v = g.label v := hagree v (Or.inl rfl)
    rw [hlab]
    congr 1
    apply List.map_congr_left
    intro ⟨d, hd⟩ _
    exact ih d hd (fun w hw => hagree w (DAG.ReachRefl.of_dep hd hw))

/-- Invalidation: relabelling `x` leaves the digest of every `v` that does not
    (reflexively) depend on `x` unchanged. The dirty set is exactly `x`'s
    reflexive dependants. -/
theorem merkle_invalidation (g : DAG α) (H : α → List β → β) (x : Fin g.n) (a : α)
    (v : Fin g.n) (hv : ¬ g.ReachRefl v x) :
    (g.withLabel fun w => if w = x then a else g.label w).merkle H v
      = g.merkle H v := by
  apply merkle_local
  intro w hw
  have : w ≠ x := fun e => hv (e ▸ hw)
  simp [this]

end DAG
end DAGlib
