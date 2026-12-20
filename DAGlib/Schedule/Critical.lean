/-
  DAGlib.Schedule.Critical: the critical path is a path.

  `critical` in CPM is a per-task property (zero slack). This module proves
  the stronger, path-shaped fact planners actually rely on: there is a chain
  of tasks, each binding the next (`TightFrom`), from a task that can start at
  time 0 to a task that finishes at the makespan, whose durations sum to the
  makespan, and every task on it has zero slack (`critical_chain`).

  The chain is computed, not just shown to exist: `criticalChain` returns it,
  and `criticalChain_spec` proves the returned list has all three properties.
  `prd-dag` prints it.
-/
import DAGlib.Schedule.CPM

namespace DAGlib

theorem maxNat_eq_zero_or_mem (l : List Nat) : maxNat l = 0 ∨ maxNat l ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    show max y (maxNat ys) = 0 ∨ max y (maxNat ys) ∈ y :: ys
    rcases Nat.le_total y (maxNat ys) with h | h
    · rw [Nat.max_eq_right h]
      exact ih.imp id (List.mem_cons_of_mem _)
    · rw [Nat.max_eq_left h]
      exact Or.inr (List.mem_cons_self ..)

theorem maxNat_mem {l : List Nat} (hl : l ≠ []) : maxNat l ∈ l := by
  rcases maxNat_eq_zero_or_mem l with h0 | hm
  · obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hl
    have : y ≤ 0 := h0 ▸ le_maxNat (List.mem_cons_self ..)
    rw [h0, show y = 0 by omega]
    exact List.mem_cons_self ..
  · exact hm

namespace DAG

variable {α : Type}

/-- `TightFrom g dur v p`: `p` starts at `v` and walks backwards through
    dependencies that bind exactly (`est v = est d + dur d`), ending at a task
    whose earliest start is 0. -/
inductive TightFrom (g : DAG α) (dur : Fin g.n → Nat) : Fin g.n → List (Fin g.n) → Prop
  | source {v} : g.est dur v = 0 → TightFrom g dur v [v]
  | step {v d p} : d ∈ g.deps v → g.est dur v = g.est dur d + dur d →
      TightFrom g dur d p → TightFrom g dur v (v :: p)

variable (g : DAG α) (dur : Fin g.n → Nat)

-- `hd` is used by `decreasing_by`, which the unused-variable linter does not see.
set_option linter.unusedVariables false in
/-- Follow the first binding dependency until none binds. -/
def tightChain (v : Fin g.n) : List (Fin g.n) :=
  match (g.deps v).attach.find? (fun x => g.est dur v == g.est dur x.1 + dur x.1) with
  | some ⟨d, hd⟩ => v :: tightChain d
  | none => [v]
termination_by v.val
decreasing_by exact g.deps_lt v d hd

theorem tightChain_tight (v : Fin g.n) : TightFrom g dur v (g.tightChain dur v) := by
  induction v using DAG.depInduction with
  | step v ih =>
    rw [tightChain]
    split
    · rename_i d hd hfind
      have hp := List.find?_some hfind
      exact .step hd (by simpa using hp) (ih d hd)
    · rename_i hnone
      apply TightFrom.source
      rw [g.est_eq dur v]
      rcases maxNat_eq_zero_or_mem ((g.deps v).attach.map fun ⟨d, _⟩ => g.est dur d + dur d)
        with h0 | hm
      · exact h0
      · exfalso
        obtain ⟨⟨d, hd⟩, _, heq⟩ := List.mem_map.mp hm
        have hn := List.find?_eq_none.mp hnone ⟨d, hd⟩ (List.mem_attach _ _)
        apply hn
        simp only [beq_iff_eq]
        rw [g.est_eq dur v]
        exact heq.symm

theorem TightFrom.cons {g : DAG α} {dur : Fin g.n → Nat} {v : Fin g.n} {p : List (Fin g.n)}
    (h : TightFrom g dur v p) : ∃ q, p = v :: q := by
  cases h with
  | source _ => exact ⟨[], rfl⟩
  | step _ _ _ => exact ⟨_, rfl⟩

/-- Durations strictly before the head of a tight chain sum to its earliest start. -/
theorem TightFrom.sum_tail {g : DAG α} {dur : Fin g.n → Nat} {v : Fin g.n} {p : List (Fin g.n)}
    (h : TightFrom g dur v p) : (p.tail.map dur).sum = g.est dur v := by
  induction h with
  | source h0 => simp [h0]
  | step _ htight hp ih =>
    obtain ⟨q, rfl⟩ := hp.cons
    simp only [List.tail_cons, List.map_cons, List.sum_cons] at *
    omega

theorem lst_eq_est_of_finishing (w : Fin g.n) (hw : g.est dur w + dur w = g.makespan dur) :
    g.lst dur w = g.est dur w := by
  have h1 : g.lft dur w ≤ g.makespan dur := minFrom_le_self
  have h2 := g.est_le_lst dur w
  rw [g.lst_eq] at h2 ⊢
  omega

/-- Zero slack propagates backwards along a tight chain. -/
theorem TightFrom.zero_slack {g : DAG α} {dur : Fin g.n → Nat} {v : Fin g.n} {p : List (Fin g.n)}
    (h : TightFrom g dur v p) (hv : g.lst dur v = g.est dur v) :
    ∀ u ∈ p, g.slack dur u = 0 := by
  induction h with
  | source _ =>
    intro u hu
    rw [List.mem_singleton.mp hu]
    simp [slack, hv]
  | @step v d p hd htight _ ih =>
    have hdl : g.lst dur d = g.est dur d := by
      have h1 : g.lft dur d ≤ g.lst dur v :=
        minFrom_le (List.mem_map.mpr ⟨⟨v, g.mem_dependants.mpr hd⟩, List.mem_attach _ _, rfl⟩)
      have h2 := g.est_le_lst dur d
      rw [g.lst_eq dur d] at h2 ⊢
      omega
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · simp [slack, hv]
    · exact ih hdl u hu

/-- A task finishing at the makespan, if there are any tasks. -/
def finishing : Option (Fin g.n) :=
  (List.finRange g.n).find? fun w => g.est dur w + dur w == g.makespan dur

/-- The critical chain, source first. Empty only for the empty DAG. -/
def criticalChain : List (Fin g.n) :=
  match g.finishing dur with
  | some w => (g.tightChain dur w).reverse
  | none => []

theorem finishing_isSome (hn : 0 < g.n) : (g.finishing dur).isSome := by
  have hne : (List.finRange g.n).map (fun v => g.est dur v + dur v) ≠ [] := by
    simp only [ne_eq, List.map_eq_nil_iff]
    exact List.ne_nil_of_length_pos (by simpa using hn)
  obtain ⟨w, _, hw⟩ := List.mem_map.mp (maxNat_mem hne)
  rw [finishing, List.find?_isSome]
  exact ⟨w, List.mem_finRange w, by simp [makespan, finish, hw]⟩

/-- The critical-path theorem: in a non-empty DAG, `criticalChain` is a chain
    of binding dependencies whose durations sum to the makespan and whose tasks
    all have zero slack. -/
theorem criticalChain_spec (hn : 0 < g.n) :
    ∃ w, TightFrom g dur w (g.criticalChain dur).reverse ∧
      ((g.criticalChain dur).map dur).sum = g.makespan dur ∧
      ∀ u ∈ g.criticalChain dur, g.slack dur u = 0 := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (g.finishing_isSome dur hn)
  have hfin : g.est dur w + dur w = g.makespan dur := by
    have := List.find?_some hw
    simpa using this
  have ht := g.tightChain_tight dur w
  obtain ⟨q, hq⟩ := ht.cons
  have hsum := ht.sum_tail
  have hz := ht.zero_slack (g.lst_eq_est_of_finishing dur w hfin)
  refine ⟨w, ?_, ?_, ?_⟩
  · simp only [criticalChain, hw, List.reverse_reverse]; exact ht
  · simp only [criticalChain, hw, List.map_reverse, List.sum_reverse]
    rw [hq] at hsum ⊢
    simp only [List.tail_cons] at hsum
    simp only [List.map_cons, List.sum_cons]
    omega
  · intro u hu
    simp only [criticalChain, hw, List.mem_reverse] at hu
    exact hz u hu

end DAG
end DAGlib
