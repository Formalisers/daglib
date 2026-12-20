/-
  DAGlib.Schedule.CPM: the Critical Path Method, proved.

  Given integer durations, `est v` (earliest start) is the longest weighted path
  into `v`. Two theorems make CPM a certificate, not a heuristic:

  * `est_feasible`: `est` respects every precedence edge.
  * `est_least`: every precedence-feasible schedule starts each task no earlier
    than `est` does. So `est` is the pointwise-least feasible schedule, and
    `makespan` is a lower bound on any feasible plan's finish time
    (`makespan_le`), attained by `est` itself.

  A Gantt chart is a rendering of a `Schedule`; it is a view, not this layer.
-/
import DAGlib.Core.Basic

namespace DAGlib

/-- Maximum of a list of naturals, `0` for the empty list. -/
def maxNat (l : List Nat) : Nat := l.foldr max 0

theorem le_maxNat {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ maxNat l := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp only [maxNat, List.foldr_cons] at *
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem maxNat_le {l : List Nat} {b : Nat} (h : ∀ x ∈ l, x ≤ b) : maxNat l ≤ b := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    simp only [maxNat, List.foldr_cons] at *
    exact Nat.max_le.mpr ⟨h y (List.mem_cons_self ..),
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- Minimum of `a` and a list of naturals. -/
def minFrom (a : Nat) (l : List Nat) : Nat := l.foldr min a

theorem minFrom_le_self {a : Nat} {l : List Nat} : minFrom a l ≤ a := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons y ys ih => simp only [minFrom, List.foldr_cons] at *; omega

theorem minFrom_le {a x : Nat} {l : List Nat} (h : x ∈ l) : minFrom a l ≤ x := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    simp only [minFrom, List.foldr_cons] at *
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem le_minFrom {a b : Nat} {l : List Nat} (ha : b ≤ a) (h : ∀ x ∈ l, b ≤ x) :
    b ≤ minFrom a l := by
  induction l with
  | nil => exact ha
  | cons y ys ih =>
    simp only [minFrom, List.foldr_cons] at *
    have := h y (List.mem_cons_self ..)
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

namespace DAG

variable {α : Type} (g : DAG α)

/-- A schedule assigns each task a start time. -/
abbrev Schedule := Fin g.n → Nat

/-- Precedence feasibility: each task starts after all its dependencies finish. -/
def Feasible (dur : Fin g.n → Nat) (s : g.Schedule) : Prop :=
  ∀ v, ∀ d ∈ g.deps v, s d + dur d ≤ s v

instance (dur : Fin g.n → Nat) (s : g.Schedule) : Decidable (g.Feasible dur s) := by
  unfold Feasible; infer_instance

/-- Earliest start: longest weighted path into `v`. -/
def est (g : DAG α) (dur : Fin g.n → Nat) (v : Fin g.n) : Nat :=
  maxNat ((g.deps v).attach.map fun ⟨d, _⟩ => est g dur d + dur d)
termination_by v.val
decreasing_by exact g.deps_lt v d ‹_›

theorem est_eq (dur : Fin g.n → Nat) (v : Fin g.n) :
    g.est dur v = maxNat ((g.deps v).attach.map fun ⟨d, _⟩ => g.est dur d + dur d) := by
  rw [est]

theorem est_feasible (dur : Fin g.n → Nat) : g.Feasible dur (g.est dur) := by
  intro v d hd
  rw [g.est_eq dur v]
  apply le_maxNat
  exact List.mem_map.mpr ⟨⟨d, hd⟩, List.mem_attach _ _, rfl⟩

theorem est_least (dur : Fin g.n → Nat) (s : g.Schedule) (hs : g.Feasible dur s)
    (v : Fin g.n) : g.est dur v ≤ s v := by
  induction v using DAG.depInduction with
  | step v ih =>
    rw [g.est_eq dur v]
    apply maxNat_le
    intro x hx
    obtain ⟨⟨d, hd⟩, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.le_trans (Nat.add_le_add_right (ih d hd) _) (hs v d hd)

/-! ### Linear-pass evaluator for `est`, registered with `@[csimp]`

  `est` is plain recursion: right for proofs and kernel evaluation, but compiled
  code re-evaluates shared sub-DAGs once per path (exponential; found on real
  data: prd-dag did not finish on an 86-requirement PRD). `estFast`
  fills a table in index order and is proved equal; `@[csimp]` makes the
  compiler use it. It sits HERE, before `finish`/`makespan`, because `csimp`
  only rewrites definitions compiled after it is registered. -/

theorem est_eq_map (g : DAG α) (dur : Fin g.n → Nat) (v : Fin g.n) :
    g.est dur v = maxNat ((g.deps v).map fun d => g.est dur d + dur d) := by
  rw [g.est_eq]; congr 1; simp

/-- `est` of vertices `0 .. k-1`, in order. -/
def estUpTo (g : DAG α) (dur : Fin g.n → Nat) : Nat → Array Nat
  | 0 => #[]
  | k + 1 =>
    let a := estUpTo g dur k
    a.push (if h : k < g.n then
      maxNat ((g.deps ⟨k, h⟩).map fun d => a[d.val]?.getD 0 + dur d) else 0)

theorem estUpTo_spec (g : DAG α) (dur : Fin g.n → Nat) : ∀ k,
    (g.estUpTo dur k).size = k ∧
      ∀ i (_ : i < k) (hn : i < g.n), (g.estUpTo dur k)[i]?.getD 0 = g.est dur ⟨i, hn⟩
  | 0 => ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1 => by
    obtain ⟨hs, hv⟩ := estUpTo_spec g dur k
    refine ⟨by simp [estUpTo, hs], ?_⟩
    intro i hi hn
    simp only [estUpTo, Array.getElem?_push, hs]
    by_cases hik : i = k
    · subst hik
      simp only [if_true, dif_pos hn, Option.getD_some]
      rw [est_eq_map]
      congr 1
      apply List.map_congr_left
      intro d hd
      have hlt : d.val < i := g.deps_lt ⟨i, hn⟩ d hd
      rw [hv d.val hlt d.isLt]
    · rw [if_neg hik]
      exact hv i (by omega) hn

def estFast (g : DAG α) (dur : Fin g.n → Nat) (v : Fin g.n) : Nat :=
  (g.estUpTo dur g.n)[v.val]?.getD 0

theorem estFast_eq (g : DAG α) (dur : Fin g.n → Nat) (v : Fin g.n) :
    g.estFast dur v = g.est dur v :=
  (g.estUpTo_spec dur g.n).2 v.val v.isLt v.isLt

@[csimp] theorem est_csimp : @est = @estFast := by
  funext α g dur v; exact (estFast_eq g dur v).symm

/-- Finish time of a schedule. -/
def finish (dur : Fin g.n → Nat) (s : g.Schedule) : Nat :=
  maxNat ((List.finRange g.n).map fun v => s v + dur v)

/-- Makespan: the finish time of the earliest-start schedule. -/
def makespan (dur : Fin g.n → Nat) : Nat := g.finish dur (g.est dur)

/-- `makespan` from one `est` table (compiled code only; see `makespan_csimp`). -/
def makespanFast (g : DAG α) (dur : Fin g.n → Nat) : Nat :=
  let t := g.estUpTo dur g.n
  maxNat ((List.finRange g.n).map fun v => t[v.val]?.getD 0 + dur v)

@[csimp] theorem makespan_csimp : @makespan = @makespanFast := by
  funext α g dur
  unfold makespan finish makespanFast
  congr 1
  apply List.map_congr_left
  intro v _
  rw [← g.estFast_eq dur v]
  rfl

/-- No precedence-feasible schedule finishes before the makespan. -/
theorem makespan_le (dur : Fin g.n → Nat) (s : g.Schedule) (hs : g.Feasible dur s) :
    g.makespan dur ≤ g.finish dur s := by
  apply maxNat_le
  intro x hx
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.le_trans (Nat.add_le_add_right (g.est_least dur s hs v) _)
    (le_maxNat (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))

/-- Vertices that depend directly on `v` (reverse edges). -/
def dependants (v : Fin g.n) : List (Fin g.n) :=
  (List.finRange g.n).filter fun u => decide (v ∈ g.deps u)

theorem mem_dependants {v u : Fin g.n} : u ∈ g.dependants v ↔ v ∈ g.deps u := by
  simp [dependants, List.mem_filter, List.mem_finRange]

/-! ### Backward pass: latest start and slack -/

/-- Latest start: as late as `v` can start without pushing any dependant past
    its own latest start, or the whole plan past the makespan. -/
def lst (g : DAG α) (dur : Fin g.n → Nat) (v : Fin g.n) : Nat :=
  minFrom (g.makespan dur) ((g.dependants v).attach.map fun ⟨u, _⟩ => lst g dur u) - dur v
termination_by g.n - v.val
decreasing_by
  have hu : v ∈ g.deps u := g.mem_dependants.mp ‹_›
  have h1 : v.val < u.val := g.deps_lt u v hu
  omega

/-- Latest finish of `v`: the bound its latest start is measured back from. -/
def lft (dur : Fin g.n → Nat) (v : Fin g.n) : Nat :=
  minFrom (g.makespan dur) ((g.dependants v).attach.map fun ⟨u, _⟩ => g.lst dur u)

theorem lst_eq (dur : Fin g.n → Nat) (v : Fin g.n) : g.lst dur v = g.lft dur v - dur v := by
  rw [lst]; rfl

/-! ### Linear-pass evaluator for `lst`, registered with `@[csimp]`
  (fills from the highest index down; placed before `slack`/`critical` for the
  same reason as `estFast`). -/

theorem lst_eq_map (g : DAG α) (dur : Fin g.n → Nat) (v : Fin g.n) :
    g.lst dur v = minFrom (g.makespan dur) ((g.dependants v).map fun u => g.lst dur u) - dur v := by
  rw [g.lst_eq]; unfold lft; congr 2; simp

/-- `lst` table: after `k` steps, entries `≥ n - k` are correct. -/
def lstFrom (g : DAG α) (dur : Fin g.n → Nat) (M : Nat) : Nat → Array Nat
  | 0 => Array.replicate g.n 0
  | k + 1 =>
    let a := lstFrom g dur M k
    let j := g.n - (k + 1)
    if h : j < g.n then
      a.setIfInBounds j (minFrom M ((g.dependants ⟨j, h⟩).map fun u => a[u.val]?.getD 0) - dur ⟨j, h⟩)
    else a

theorem lstFrom_spec (g : DAG α) (dur : Fin g.n → Nat) : ∀ k,
    (g.lstFrom dur (g.makespan dur) k).size = g.n ∧
      ∀ i (hn : i < g.n), g.n - k ≤ i →
        (g.lstFrom dur (g.makespan dur) k)[i]?.getD 0 = g.lst dur ⟨i, hn⟩
  | 0 => ⟨by simp [lstFrom], fun i hn hi => absurd hi (by omega)⟩
  | k + 1 => by
    obtain ⟨hs, hv⟩ := lstFrom_spec g dur k
    simp only [lstFrom]
    split
    · rename_i hj
      refine ⟨by simp [hs], ?_⟩
      intro i hn hi
      rw [Array.getElem?_setIfInBounds]
      by_cases hij : g.n - (k + 1) = i
      · subst hij
        simp only [if_true, hs, if_pos hj, Option.getD_some]
        rw [g.lst_eq_map dur]
        congr 2
        apply List.map_congr_left
        intro u hu
        have h1 : g.n - (k + 1) < u.val := g.deps_lt u _ (g.mem_dependants.mp hu)
        exact hv u.val u.isLt (by omega)
      · rw [if_neg hij]
        exact hv i hn (by omega)
    · rename_i hj
      exact ⟨hs, fun i hn hi => hv i hn (by omega)⟩

/-- All earliest / latest starts, each table built once; `estFast_eq` and
    `lstFast_eq` prove the entries equal `est` / `lst`. Use these when many
    values are needed: a per-vertex `est`/`lst` call rebuilds its table. -/
def estTable (g : DAG α) (dur : Fin g.n → Nat) : Array Nat := g.estUpTo dur g.n
def lstTable (g : DAG α) (dur : Fin g.n → Nat) : Array Nat := g.lstFrom dur (g.makespan dur) g.n

def lstFast (g : DAG α) (dur : Fin g.n → Nat) (v : Fin g.n) : Nat :=
  (g.lstFrom dur (g.makespan dur) g.n)[v.val]?.getD 0

theorem lstFast_eq (g : DAG α) (dur : Fin g.n → Nat) (v : Fin g.n) :
    g.lstFast dur v = g.lst dur v :=
  (g.lstFrom_spec dur g.n).2 v.val v.isLt (by omega)

@[csimp] theorem lst_csimp : @lst = @lstFast := by
  funext α g dur v; exact (lstFast_eq g dur v).symm

theorem est_add_le_makespan (dur : Fin g.n → Nat) (v : Fin g.n) :
    g.est dur v + dur v ≤ g.makespan dur :=
  le_maxNat (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)

/-- The backward-pass invariant: every task's earliest finish fits inside its
    latest finish. Everything else in this section follows from it. -/
theorem est_add_le_lft (dur : Fin g.n → Nat) (v : Fin g.n) :
    g.est dur v + dur v ≤ g.lft dur v := by
  induction v using DAG.depInductionRev with
  | step v ih =>
    apply le_minFrom (g.est_add_le_makespan dur v)
    intro x hx
    obtain ⟨⟨u, hu⟩, _, rfl⟩ := List.mem_map.mp hx
    have hvu : v ∈ g.deps u := g.mem_dependants.mp hu
    have h1 := g.est_feasible dur u v hvu
    have h2 := ih u hvu
    show g.est dur v + dur v ≤ g.lst dur u
    rw [g.lst_eq dur u]
    omega

/-- Slack is never negative: earliest start ≤ latest start. -/
theorem est_le_lst (dur : Fin g.n → Nat) (v : Fin g.n) : g.est dur v ≤ g.lst dur v := by
  have := g.est_add_le_lft dur v
  rw [g.lst_eq]; omega

/-- The latest-start schedule respects every precedence edge. -/
theorem lst_feasible (dur : Fin g.n → Nat) : g.Feasible dur (g.lst dur) := by
  intro v d hd
  have h1 := g.est_add_le_lft dur d
  have h2 : g.lft dur d ≤ g.lst dur v :=
    minFrom_le (List.mem_map.mpr ⟨⟨v, g.mem_dependants.mpr hd⟩, List.mem_attach _ _, rfl⟩)
  rw [g.lst_eq dur d]
  omega

/-- ...and finishes exactly at the makespan: latest start costs no time. -/
theorem finish_lst (dur : Fin g.n → Nat) : g.finish dur (g.lst dur) = g.makespan dur := by
  apply Nat.le_antisymm
  · apply maxNat_le
    intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    have h1 := g.est_add_le_lft dur v
    have h2 : g.lft dur v ≤ g.makespan dur := minFrom_le_self
    rw [g.lst_eq]; omega
  · exact g.makespan_le dur _ (g.lst_feasible dur)

/-- Total slack: how far `v` can slip without delaying the plan. -/
def slack (dur : Fin g.n → Nat) (v : Fin g.n) : Nat := g.lst dur v - g.est dur v

/-- Critical: zero slack. -/
def critical (dur : Fin g.n → Nat) (v : Fin g.n) : Bool := g.slack dur v == 0

end DAG
end DAGlib
