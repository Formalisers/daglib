/-
  DAGlib.Causal.Closure: reachability over a finite state space, computed and proved.

  The causal layer needs three reachability questions: which vertices
  descend from a vertex, which states the d-separation "ball" can reach, and
  whether a directed path avoids a set. All three are instances of one thing:
  the least set containing `init` and closed under `step`. This file defines it
  as an inductive relation (`Reachable`, the specification), computes it by
  repeated growth (`closure`), and proves the two agree (`mem_closure_iff`).

  Termination argument, without Mathlib: each round that is not already closed
  adds a state of `univ` that was missing, so the count of members of `univ`
  rises by one; it cannot exceed `univ.length`, so after `univ.length + 1`
  rounds the set is closed. `univ` need not be duplicate-free, only complete.
-/

namespace DAGlib.Causal

section Closure
variable {σ : Type} [DecidableEq σ]

/-- The specification: `t` is reachable from some initial state by zero or more steps. -/
inductive Reachable (init : σ → Bool) (step : σ → σ → Bool) : σ → Prop where
  | base {s : σ} : init s = true → Reachable init step s
  | next {s t : σ} : Reachable init step s → step s t = true → Reachable init step t

/-- One round: add every state of `univ` that some member steps to. -/
def grow (univ : List σ) (step : σ → σ → Bool) (S : List σ) : List σ :=
  S ++ univ.filter (fun t => !decide (t ∈ S) && S.any (fun s => step s t))

/-- `k` rounds of growth. -/
def iter (univ : List σ) (step : σ → σ → Bool) (S : List σ) : Nat → List σ
  | 0 => S
  | k + 1 => grow univ step (iter univ step S k)

/-- The computed closure: `univ.length + 1` rounds from the initial states. -/
def closure (univ : List σ) (init : σ → Bool) (step : σ → σ → Bool) : List σ :=
  iter univ step (univ.filter init) (univ.length + 1)

/-- Number of members of `univ` in `S` (with `univ`'s multiplicity). -/
def count (univ : List σ) (S : List σ) : Nat := (univ.filter (fun t => decide (t ∈ S))).length

/-- `S` is closed under `step`. -/
def Closed (step : σ → σ → Bool) (S : List σ) : Prop :=
  ∀ s t, s ∈ S → step s t = true → t ∈ S

theorem mem_grow_of_mem {univ : List σ} {step : σ → σ → Bool} {S : List σ} {t : σ}
    (h : t ∈ S) : t ∈ grow univ step S :=
  List.mem_append_left _ h

theorem mem_iter_of_mem {univ : List σ} {step : σ → σ → Bool} {S : List σ} {t : σ}
    (h : t ∈ S) : ∀ k, t ∈ iter univ step S k
  | 0 => h
  | k + 1 => mem_grow_of_mem (mem_iter_of_mem h k)

omit [DecidableEq σ] in
theorem filter_length_le_of_imp {l : List σ} {p q : σ → Bool}
    (h : ∀ t, p t = true → q t = true) : (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp <;> try omega
    exact absurd (h a hp) (by simp [hq])

omit [DecidableEq σ] in
theorem filter_length_lt_of_imp {l : List σ} {p q : σ → Bool}
    (h : ∀ t, p t = true → q t = true) {a : σ} (ha : a ∈ l) (hpa : p a = false)
    (hqa : q a = true) : (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp ha with rfl | hl
    · have := filter_length_le_of_imp (l := l) h
      simp [hpa, hqa]; omega
    · have := ih hl
      cases hp : p b <;> cases hq : q b <;> simp <;> try omega
      exact absurd (h b hp) (by simp [hq])

theorem count_le (univ S : List σ) : count univ S ≤ univ.length :=
  List.length_filter_le _ _

theorem grow_eq_of_closed {univ : List σ} {step : σ → σ → Bool} {S : List σ}
    (hc : Closed step S) : grow univ step S = S := by
  unfold grow
  have : univ.filter (fun t => !decide (t ∈ S) && S.any (fun s => step s t)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t _ ht
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true] at ht
    obtain ⟨hnot, s, hs, hst⟩ := ht
    exact hnot (hc s t hs hst)
  rw [this, List.append_nil]

theorem count_grow_lt {univ : List σ} {step : σ → σ → Bool} {S : List σ}
    (huniv : ∀ s, s ∈ univ) (hc : ¬ Closed step S) :
    count univ S < count univ (grow univ step S) := by
  have ⟨s, t, hs, hst, ht⟩ : ∃ s t, s ∈ S ∧ step s t = true ∧ t ∉ S := by
    apply Classical.byContradiction
    intro hno
    apply hc
    intro s t hs hst
    apply Classical.byContradiction
    intro ht
    exact hno ⟨s, t, hs, hst, ht⟩
  unfold count
  apply filter_length_lt_of_imp (a := t) _ (huniv t)
  · simp [ht]
  · simp only [decide_eq_true_eq]
    unfold grow
    apply List.mem_append_right
    rw [List.mem_filter]
    refine ⟨huniv t, ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true]
    exact ⟨ht, s, hs, hst⟩
  · intro x hx
    simp only [decide_eq_true_eq] at hx ⊢
    exact mem_grow_of_mem hx

theorem iter_closed_or_count (univ : List σ) (step : σ → σ → Bool) (S : List σ)
    (huniv : ∀ s, s ∈ univ) :
    ∀ k, Closed step (iter univ step S k) ∨ k ≤ count univ (iter univ step S k)
  | 0 => Or.inr (Nat.zero_le _)
  | k + 1 => by
    rcases iter_closed_or_count univ step S huniv k with hc | hk
    · left
      show Closed step (grow univ step (iter univ step S k))
      rw [grow_eq_of_closed hc]; exact hc
    · by_cases hc : Closed step (iter univ step S k)
      · left
        show Closed step (grow univ step (iter univ step S k))
        rw [grow_eq_of_closed hc]; exact hc
      · right
        have := count_grow_lt (univ := univ) huniv hc
        show k + 1 ≤ count univ (grow univ step (iter univ step S k))
        omega

theorem closure_closed {univ : List σ} {init : σ → Bool} {step : σ → σ → Bool}
    (huniv : ∀ s, s ∈ univ) : Closed step (closure univ init step) := by
  rcases iter_closed_or_count univ step (univ.filter init) huniv (univ.length + 1) with hc | hk
  · exact hc
  · have := count_le univ (iter univ step (univ.filter init) (univ.length + 1))
    omega

theorem reachable_of_mem_iter {univ : List σ} {init : σ → Bool} {step : σ → σ → Bool} :
    ∀ k t, t ∈ iter univ step (univ.filter init) k → Reachable init step t
  | 0, t, h => Reachable.base (List.mem_filter.mp h).2
  | k + 1, t, h => by
    unfold iter grow at h
    rcases List.mem_append.mp h with h | h
    · exact reachable_of_mem_iter k t h
    · obtain ⟨_, h⟩ := List.mem_filter.mp h
      simp only [Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨_, s, hs, hst⟩ := h
      exact Reachable.next (reachable_of_mem_iter k s hs) hst

omit [DecidableEq σ] in
theorem mem_of_reachable {init : σ → Bool} {step : σ → σ → Bool} {S : List σ}
    (hinit : ∀ s, init s = true → s ∈ S) (hc : Closed step S) {t : σ}
    (h : Reachable init step t) : t ∈ S := by
  induction h with
  | base hs => exact hinit _ hs
  | next _ hst ih => exact hc _ _ ih hst

/-- The computed closure is exactly the reachable set. -/
theorem mem_closure_iff {univ : List σ} {init : σ → Bool} {step : σ → σ → Bool}
    (huniv : ∀ s, s ∈ univ) {t : σ} :
    t ∈ closure univ init step ↔ Reachable init step t := by
  constructor
  · exact reachable_of_mem_iter _ t
  · intro h
    refine mem_of_reachable (fun s hs => ?_) (closure_closed huniv) h
    exact mem_iter_of_mem (List.mem_filter.mpr ⟨huniv s, hs⟩) _

end Closure
end DAGlib.Causal
