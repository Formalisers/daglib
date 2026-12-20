/-
  DAGlib.Core.Sub: the induced sub-DAG on a chosen set of vertices, re-indexed.

  `g.sub keep` keeps the vertices with `keep v = true`, in their original
  order, and the edges between them. The kept list is a filter of the index
  list, so it is strictly increasing, and an edge `kept[j] → kept[i]` of `g`
  has `j < i`: `deps_lt` transfers without any search for an order.

  `sub_makespan_le`: dropping vertices and edges never lengthens the longest
  path, so a sub-DAG's makespan bounds the whole from below. Used by
  `DAGlib.Model.Refine` for the leaf DAG (`flatten`) and for the leaves under
  one refined vertex.
-/
import DAGlib.Schedule.CPM

namespace DAGlib

/-- In a strictly increasing list, index order is value order. -/
theorem lt_of_pairwise_lt {n : Nat} {l : List (Fin n)} (hp : l.Pairwise (· < ·))
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (h : l[j] < l[i]) : j < i := by
  rw [List.pairwise_iff_getElem] at hp
  rcases Nat.lt_trichotomy j i with hji | rfl | hij
  · exact hji
  · exact absurd h (Fin.lt_irrefl _)
  · exact absurd (hp i j hi hj hij) (Fin.lt_asymm h)

/-- In a strictly increasing list, equal values sit at equal indices. -/
theorem eq_of_pairwise_lt {n : Nat} {l : List (Fin n)} (hp : l.Pairwise (· < ·))
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (h : l[j] = l[i]) : j = i := by
  rw [List.pairwise_iff_getElem] at hp
  rcases Nat.lt_trichotomy j i with hji | rfl | hij
  · exact absurd (hp j i hj hi hji) (by rw [h]; exact Fin.lt_irrefl _)
  · rfl
  · exact absurd (hp i j hi hj hij) (by rw [h]; exact Fin.lt_irrefl _)

theorem pairwise_lt_finRange (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_finRange]
  exact hij

namespace DAG

variable {α : Type} (g : DAG α)

/-- The kept vertices, in index order. -/
def kept (keep : Fin g.n → Bool) : List (Fin g.n) := (List.finRange g.n).filter keep

theorem mem_kept {keep : Fin g.n → Bool} {v : Fin g.n} : v ∈ g.kept keep ↔ keep v = true := by
  simp [kept, List.mem_filter, List.mem_finRange]

theorem kept_pairwise (keep : Fin g.n → Bool) : (g.kept keep).Pairwise (· < ·) :=
  List.Pairwise.sublist List.filter_sublist (pairwise_lt_finRange g.n)

theorem kept_nodup (keep : Fin g.n → Bool) : (g.kept keep).Nodup :=
  (g.kept_pairwise keep).imp fun h => Fin.ne_of_lt h

/-- The index of `w` in the kept list, if `w` is kept. -/
def subIdx (keep : Fin g.n → Bool) (w : Fin g.n) : Option (Fin (g.kept keep).length) :=
  (g.kept keep).finIdxOf? w

/-- `subIdx` on a list computed once (`sub` hoists `kept` into a `let`, so
    compiled code filters the vertices once, not once per field access). -/
theorem subIdx_eq (keep : Fin g.n → Bool) (w : Fin g.n) :
    g.subIdx keep w = (g.kept keep).finIdxOf? w := rfl

theorem subIdx_spec {keep : Fin g.n → Bool} {w : Fin g.n} {j : Fin (g.kept keep).length}
    (h : g.subIdx keep w = some j) : (g.kept keep)[j] = w :=
  (List.finIdxOf?_eq_some_iff.mp h).1

theorem subIdx_isSome {keep : Fin g.n → Bool} {w : Fin g.n} (h : keep w = true) :
    (g.subIdx keep w).isSome = true := by
  unfold subIdx
  cases hf : (g.kept keep).finIdxOf? w with
  | some _ => rfl
  | none => exact absurd (g.mem_kept.mpr h) (List.finIdxOf?_eq_none_iff.mp hf)

/-- The induced sub-DAG on the kept vertices. The kept list is computed once
    (`let`), so compiled code pays O(n) once and O(1) per label; the lemmas
    below are stated on `g.kept keep`, to which the `let` reduces. -/
def sub (keep : Fin g.n → Bool) : DAG α :=
  let ks := g.kept keep
  { n := ks.length
    label := fun i => g.label ks[i]
    deps := fun i => (g.deps ks[i]).filterMap fun w => ks.finIdxOf? w
    deps_lt := fun i j hj => by
      obtain ⟨d, hd, hdj⟩ := List.mem_filterMap.mp hj
      have hlt : (g.kept keep)[j] < (g.kept keep)[i] := by
        rw [g.subIdx_spec hdj]; exact g.deps_lt _ d hd
      exact lt_of_pairwise_lt (g.kept_pairwise keep) i.isLt j.isLt hlt }

@[simp] theorem sub_n (keep : Fin g.n → Bool) : (g.sub keep).n = (g.kept keep).length := rfl

theorem sub_label (keep : Fin g.n → Bool) (i : Fin (g.sub keep).n) :
    (g.sub keep).label i = g.label (g.kept keep)[i] := rfl

theorem sub_deps (keep : Fin g.n → Bool) (i : Fin (g.sub keep).n) :
    (g.sub keep).deps i = (g.deps (g.kept keep)[i]).filterMap (g.subIdx keep) := rfl

/-- An edge of the sub-DAG is an edge of `g` between the corresponding vertices. -/
theorem mem_sub_deps {keep : Fin g.n → Bool} {i j : Fin (g.kept keep).length} :
    j ∈ (g.sub keep).deps i ↔ (g.kept keep)[j] ∈ g.deps (g.kept keep)[i] := by
  erw [sub_deps]
  constructor
  · intro hj
    obtain ⟨d, hd, hdj⟩ := List.mem_filterMap.mp hj
    rw [g.subIdx_spec hdj]; exact hd
  · intro h
    refine List.mem_filterMap.mpr ⟨(g.kept keep)[j], h, ?_⟩
    have hk : keep (g.kept keep)[j] = true := g.mem_kept.mp (List.getElem_mem _)
    cases hs : g.subIdx keep (g.kept keep)[j] with
    | none => have := g.subIdx_isSome hk; rw [hs] at this; cases this
    | some j' =>
      have h1 := g.subIdx_spec hs
      have h2 : j' = j := Fin.ext (eq_of_pairwise_lt (g.kept_pairwise keep) j.isLt j'.isLt h1)
      rw [h2]

/-- Every earliest start in the sub-DAG is at most the one in `g`. -/
theorem sub_est_le (keep : Fin g.n → Bool) (dur : Fin g.n → Nat) (i : Fin (g.sub keep).n) :
    (g.sub keep).est (fun j => dur (g.kept keep)[j]) i ≤ g.est dur (g.kept keep)[i] := by
  induction i using DAG.depInduction with
  | step i ih =>
    rw [(g.sub keep).est_eq_map]
    apply maxNat_le
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have h1 := ih j hj
    have h2 : g.est dur (g.kept keep)[j] + dur (g.kept keep)[j] ≤ g.est dur (g.kept keep)[i] :=
      g.est_feasible dur _ _ (g.mem_sub_deps.mp hj)
    omega

/-- Dropping vertices and edges never lengthens the plan. -/
theorem sub_makespan_le (keep : Fin g.n → Bool) (dur : Fin g.n → Nat) :
    (g.sub keep).makespan (fun j => dur (g.kept keep)[j]) ≤ g.makespan dur := by
  apply maxNat_le
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.le_trans (Nat.add_le_add_right (g.sub_est_le keep dur i) _)
    (g.est_add_le_makespan dur (g.kept keep)[i])

end DAG
end DAGlib
