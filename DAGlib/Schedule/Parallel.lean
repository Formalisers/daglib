/-
  DAGlib.Schedule.Parallel: how much do more workers help?

  Discrete time, `m` identical workers. A schedule `s` is *greedy* (Graham's
  list scheduling, "never idle a worker while a task is startable") when at
  every time before it finishes, if some task is available (not started, all
  dependencies finished) then all `m` workers are busy.

  * `graham`:  m · finish ≤ W + (m − 1) · L   for every greedy schedule,
    where W is total work and L the critical-path length (CPM makespan).
    Neither capacity nor precedence feasibility is needed for this direction.
  * `brent`:   m · finish ≤ W + m · L, i.e. finish ≤ W/m + L.
  * `greedy_ratio`: against ANY precedence-feasible schedule that never runs
    more than m tasks at once, a greedy schedule is within (2m − 1)/m of it,
    so within 2× of optimal: m · finish(greedy) ≤ (2m − 1) · finish(other).

  Proof shape: every non-busy time step has a running task on a dependency
  chain (`one_le_running`), non-busy steps before a task starts are bounded
  by its earliest start (`nonbusy_le_est`), and work double-counts as the
  sum of running tasks over time (`sumTo_running`).
-/
import DAGlib.Schedule.Critical

namespace DAGlib

/-- Number of `t < x` with `p t`. -/
def cnt (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => cnt p k + if p k then 1 else 0

theorem cnt_mono (p : Nat → Bool) {a b : Nat} (h : a ≤ b) : cnt p a ≤ cnt p b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · have := ih (by omega); simp only [cnt]; split <;> omega
    · rw [h]; exact Nat.le_refl _

theorem cnt_add_le (p : Nat → Bool) (a b : Nat) : cnt p (a + b) ≤ cnt p a + b := by
  induction b with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc]; simp only [cnt]; split <;> omega

/-- If every counted `t < x` lies below `F`, counting to `x` counts no more than to `F`. -/
theorem cnt_cut (p : Nat → Bool) {x F : Nat} (h : ∀ t, t < x → p t = true → t < F) :
    cnt p x ≤ cnt p F := by
  induction x with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have ih := ih fun t ht hp => h t (by omega) hp
    simp only [cnt]
    split
    · rename_i hk
      have hkF := h k (by omega) hk
      have := cnt_mono p (show k + 1 ≤ F by omega)
      simp [cnt, hk] at this
      omega
    · omega

theorem cnt_add_cnt_not (p : Nat → Bool) (x : Nat) :
    cnt p x + cnt (fun t => !p t) x = x := by
  induction x with
  | zero => rfl
  | succ k ih =>
    simp only [cnt]
    rcases Bool.eq_false_or_eq_true (p k) with h | h <;> simp [h] <;> omega

/-- `∑_{t < T} f t`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumTo f k + f k

theorem sumTo_le_mul {f : Nat → Nat} {m : Nat} (h : ∀ t, f t ≤ m) (T : Nat) :
    sumTo f T ≤ m * T := by
  induction T with
  | zero => simp [sumTo]
  | succ k ih => simp only [sumTo, Nat.mul_succ]; have := h k; omega

theorem sum_map_add {β : Type} (L : List β) (f h : β → Nat) :
    (L.map fun x => f x + h x).sum = (L.map f).sum + (L.map h).sum := by
  induction L with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sumTo_sum_swap {β : Type} (L : List β) (h : β → Nat → Nat) (T : Nat) :
    sumTo (fun t => (L.map fun v => h v t).sum) T = (L.map fun v => sumTo (h v) T).sum := by
  induction T with
  | zero =>
    simp only [sumTo]
    induction L with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | succ k ih =>
    simp only [sumTo]
    rw [ih, ← sum_map_add]

/-- An interval indicator sums to the part of `[s, s + d)` below `T`. -/
theorem sumTo_indicator (s d T : Nat) :
    sumTo (fun t => if s ≤ t ∧ t < s + d then 1 else 0) T = min T (s + d) - min T s := by
  induction T with
  | zero => simp [sumTo]
  | succ k ih => simp only [sumTo, ih]; split <;> omega

theorem le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h; simp only [List.sum_cons]; omega

namespace DAG

variable {α : Type} (g : DAG α) (dur : Fin g.n → Nat)

/-- Number of tasks running at time `t`. -/
def running (s : g.Schedule) (t : Nat) : Nat :=
  ((List.finRange g.n).map fun v => if s v ≤ t ∧ t < s v + dur v then 1 else 0).sum

/-- Total work. -/
def work : Nat := ((List.finRange g.n).map dur).sum

/-- `v` could start at `t`: not yet started, every dependency finished. -/
def Available (s : g.Schedule) (t : Nat) (v : Fin g.n) : Prop :=
  t < s v ∧ ∀ d ∈ g.deps v, s d + dur d ≤ t

/-- Greedy on `m` workers: never leave a worker idle while a task is available. -/
def Greedy (m : Nat) (s : g.Schedule) : Prop :=
  ∀ t, t < g.finish dur s → (∃ v, g.Available dur s t v) → m ≤ g.running dur s t

/-- At most `m` tasks run at any time. -/
def Capacity (m : Nat) (s : g.Schedule) : Prop := ∀ t, g.running dur s t ≤ m

instance (s : g.Schedule) (t : Nat) (v : Fin g.n) : Decidable (g.Available dur s t v) := by
  unfold Available; infer_instance
instance (m : Nat) (s : g.Schedule) : Decidable (g.Greedy dur m s) := by
  unfold Greedy; infer_instance

theorem le_finish (s : g.Schedule) (v : Fin g.n) : s v + dur v ≤ g.finish dur s :=
  le_maxNat (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)

theorem one_le_running_of_active (s : g.Schedule) {v : Fin g.n} {t : Nat}
    (h1 : s v ≤ t) (h2 : t < s v + dur v) : 1 ≤ g.running dur s t := by
  apply Nat.le_trans _ (le_sum_of_mem (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩))
  simp [h1, h2]

/-- Before a task finishes, a non-busy step still has something running:
    follow unfinished dependencies back to a running task. -/
theorem one_le_running (m : Nat) (s : g.Schedule) (hg : g.Greedy dur m s) (t : Nat)
    (hnb : g.running dur s t < m) (v : Fin g.n) (hv : t < s v + dur v) :
    1 ≤ g.running dur s t := by
  induction v using DAG.depInduction with
  | step v ih =>
    by_cases hs : s v ≤ t
    · exact g.one_le_running_of_active dur s hs hv
    · by_cases hall : ∀ d ∈ g.deps v, s d + dur d ≤ t
      · have := hg t (Nat.lt_of_lt_of_le hv (g.le_finish dur s v)) ⟨v, by omega, hall⟩
        omega
      · simp only [Classical.not_forall, Nat.not_le] at hall
        obtain ⟨d, hd, hlt⟩ := hall
        exact ih d hd hlt

/-- Non-busy steps (fewer than `m` running). -/
def nonbusy (m : Nat) (s : g.Schedule) (t : Nat) : Bool := decide (g.running dur s t < m)

/-- Non-busy time before a task starts is at most its earliest start. -/
theorem nonbusy_le_est (m : Nat) (s : g.Schedule) (hg : g.Greedy dur m s) (v : Fin g.n) :
    cnt (g.nonbusy dur m s) (s v) ≤ g.est dur v := by
  induction v using DAG.depInduction with
  | step v ih =>
    let L := (g.deps v).attach.map fun ⟨d, _⟩ => s d + dur d
    have hcut : cnt (g.nonbusy dur m s) (s v) ≤ cnt (g.nonbusy dur m s) (maxNat L) := by
      apply cnt_cut
      intro t ht hp
      apply Nat.lt_of_not_le
      intro hF
      have hfin : t < g.finish dur s := Nat.lt_of_lt_of_le ht
        (Nat.le_trans (Nat.le_add_right _ _) (g.le_finish dur s v))
      have hall : ∀ d ∈ g.deps v, s d + dur d ≤ t := fun d hd =>
        Nat.le_trans (le_maxNat (List.mem_map.mpr ⟨⟨d, hd⟩, List.mem_attach _ _, rfl⟩)) hF
      have := hg t hfin ⟨v, ht, hall⟩
      simp [nonbusy] at hp
      omega
    rcases maxNat_eq_zero_or_mem L with h0 | hm
    · rw [h0] at hcut; simp [cnt] at hcut; omega
    · obtain ⟨⟨d, hd⟩, _, hdeq⟩ := List.mem_map.mp hm
      have h1 := cnt_add_le (g.nonbusy dur m s) (s d) (dur d)
      have h2 := ih d hd
      have h3 := g.est_feasible dur v d hd
      simp only at hdeq
      rw [← hdeq] at hcut
      omega

/-- Work double-counts as running tasks summed over time. -/
theorem sumTo_running (s : g.Schedule) {T : Nat} (hT : ∀ v, s v + dur v ≤ T) :
    sumTo (g.running dur s) T = g.work dur := by
  unfold running work
  rw [sumTo_sum_swap]
  congr 1
  apply List.map_congr_left
  intro v _
  rw [sumTo_indicator]
  have := hT v
  omega

theorem busy_count (m : Nat) (s : g.Schedule) (T : Nat)
    (hpos : ∀ t, t < T → g.running dur s t < m → 1 ≤ g.running dur s t) :
    m * cnt (fun t => !g.nonbusy dur m s t) T + cnt (g.nonbusy dur m s) T
      ≤ sumTo (g.running dur s) T := by
  induction T with
  | zero => simp [cnt, sumTo]
  | succ k ih =>
    have ih := ih fun t ht => hpos t (by omega)
    simp only [cnt, sumTo]
    by_cases hk : g.running dur s k < m
    · have hb : g.nonbusy dur m s k = true := by simp [nonbusy, hk]
      have := hpos k (by omega) hk
      rw [if_pos hb, if_neg (show ¬ ((!g.nonbusy dur m s k) = true) by simp [hb]), Nat.add_zero]
      omega
    · have hb : g.nonbusy dur m s k = false := by simp [nonbusy, hk]
      rw [if_neg (show ¬ (g.nonbusy dur m s k = true) by simp [hb]),
        if_pos (show (!g.nonbusy dur m s k) = true by simp [hb]), Nat.add_zero, Nat.mul_add,
        Nat.mul_one]
      omega

/-- Graham's bound for greedy schedules. Precedence feasibility is not even
    needed: greediness alone bounds the idle time by the critical path. -/
theorem graham (m : Nat) (s : g.Schedule) (hg : g.Greedy dur m s) :
    m * g.finish dur s ≤ g.work dur + (m - 1) * g.makespan dur := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rcases Nat.eq_zero_or_pos g.n with hn | hn
  · have hnil : List.finRange g.n = [] := List.eq_nil_of_length_eq_zero (by simp [hn])
    have : g.finish dur s = 0 := by simp [finish, hnil, maxNat]
    simp [this]
  have hne : (List.finRange g.n).map (fun v => s v + dur v) ≠ [] := by
    simp only [ne_eq, List.map_eq_nil_iff]
    exact List.ne_nil_of_length_pos (by simpa using hn)
  -- a task finishing last
  obtain ⟨w, _, hw⟩ := List.mem_map.mp (maxNat_mem hne)
  have hTw : g.finish dur s = s w + dur w := hw.symm
  have hW := g.sumTo_running dur s (T := g.finish dur s) (fun v => g.le_finish dur s v)
  have hbusy := g.busy_count dur m s (g.finish dur s) fun t ht hnb =>
    g.one_le_running dur m s hg t hnb w (by omega)
  have hsplit := cnt_add_cnt_not (g.nonbusy dur m s) (g.finish dur s)
  have hNB : cnt (g.nonbusy dur m s) (g.finish dur s) ≤ g.makespan dur := by
    have h1 := cnt_add_le (g.nonbusy dur m s) (s w) (dur w)
    have h2 := g.nonbusy_le_est dur m s hg w
    have h3 := g.est_add_le_makespan dur w
    rw [hTw]; omega
  -- algebra, products treated as atoms by omega
  have e1 : m * g.finish dur s = m * cnt (g.nonbusy dur m s) (g.finish dur s)
      + m * cnt (fun t => !g.nonbusy dur m s t) (g.finish dur s) := by
    rw [← Nat.mul_add, hsplit]
  have hmul : ∀ N, m * N = (m - 1) * N + N := fun N => by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
  have e2 := hmul (cnt (g.nonbusy dur m s) (g.finish dur s))
  have e3 : (m - 1) * cnt (g.nonbusy dur m s) (g.finish dur s) ≤ (m - 1) * g.makespan dur :=
    Nat.mul_le_mul_left _ hNB
  omega

/-- Brent's bound: finish ≤ W/m + L. -/
theorem brent (m : Nat) (s : g.Schedule) (hg : g.Greedy dur m s) :
    m * g.finish dur s ≤ g.work dur + m * g.makespan dur := by
  have := g.graham dur m s hg
  have : (m - 1) * g.makespan dur ≤ m * g.makespan dur := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Any schedule on `m` workers needs at least W/m time. -/
theorem work_le (m : Nat) (s : g.Schedule) (hc : g.Capacity dur m s) :
    g.work dur ≤ m * g.finish dur s := by
  rw [← g.sumTo_running dur s (fun v => g.le_finish dur s v)]
  exact sumTo_le_mul hc _

/-- Greedy is within (2m − 1)/m of any capacity- and precedence-feasible
    schedule, in particular of the optimum. -/
theorem greedy_ratio (m : Nat) (s s' : g.Schedule)
    (hg : g.Greedy dur m s) (hs' : g.Feasible dur s') (hc' : g.Capacity dur m s') :
    m * g.finish dur s ≤ (2 * m - 1) * g.finish dur s' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h1 := g.graham dur m s hg
  have h2 := g.work_le dur m s' hc'
  have h3 : (m - 1) * g.makespan dur ≤ (m - 1) * g.finish dur s' :=
    Nat.mul_le_mul_left _ (g.makespan_le dur s' hs')
  have e : (2 * m - 1) * g.finish dur s' = m * g.finish dur s' + (m - 1) * g.finish dur s' := by
    rw [show 2 * m - 1 = m + (m - 1) by omega, Nat.add_mul]
  omega

end DAG
end DAGlib
