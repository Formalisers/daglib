/-
  DAGlib.Order.Antichain: width caps useful parallelism.

  An antichain is a set of tasks none of which depends, even transitively, on
  another. In any precedence-feasible schedule the tasks running at one moment
  form an antichain (`active_antichain`), so no schedule, on any number of
  workers, runs more tasks at once than the largest antichain (`running_le_width`).
  Adding agents beyond the width cannot help: the DAG itself is the limit.
-/
import DAGlib.Schedule.Parallel

namespace DAGlib
namespace DAG

variable {α : Type} (g : DAG α) (dur : Fin g.n → Nat)

/-- No member (transitively) depends on another. -/
def IsAntichain (S : List (Fin g.n)) : Prop := ∀ u ∈ S, ∀ v ∈ S, ¬ g.Reach u v

/-- Feasibility propagates along dependency chains: whatever `u` transitively
    depends on has finished before `u` starts. -/
theorem finish_le_start_of_reach {s : g.Schedule} (hs : g.Feasible dur s) {u v : Fin g.n}
    (h : g.Reach u v) : s v + dur v ≤ s u := by
  induction h with
  | step hd => exact hs _ _ hd
  | trans hd _ ih =>
    have := hs _ _ hd
    omega

/-- Tasks running at time `t`. -/
def activeAt (s : g.Schedule) (t : Nat) : List (Fin g.n) :=
  (List.finRange g.n).filter fun v => decide (s v ≤ t ∧ t < s v + dur v)

theorem active_antichain {s : g.Schedule} (hs : g.Feasible dur s) (t : Nat) :
    g.IsAntichain (g.activeAt dur s t) := by
  intro u hu v hv hr
  simp only [activeAt, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hu hv
  have := g.finish_le_start_of_reach dur hs hr
  omega

theorem sum_indicator_eq_length_filter {β : Type} (l : List β) (p : β → Prop) [DecidablePred p] :
    (l.map fun x => if p x then 1 else 0).sum = (l.filter fun x => decide (p x)).length := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h : p y <;> simp [h, ih] <;> omega

theorem running_eq_length_active (s : g.Schedule) (t : Nat) :
    g.running dur s t = (g.activeAt dur s t).length := by
  unfold running activeAt
  exact sum_indicator_eq_length_filter _ _

theorem nodup_finRange (n : Nat) : (List.finRange n).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  simp [List.getElem_finRange] at heq
  omega

/-- Width bounds parallelism: if every duplicate-free antichain has at most
    `w` tasks, no feasible schedule ever runs more than `w` tasks at once. -/
theorem running_le_width {s : g.Schedule} (hs : g.Feasible dur s) {w : Nat}
    (hw : ∀ S : List (Fin g.n), S.Nodup → g.IsAntichain S → S.length ≤ w) (t : Nat) :
    g.running dur s t ≤ w := by
  rw [g.running_eq_length_active]
  exact hw _ ((nodup_finRange g.n).filter _) (g.active_antichain dur hs t)

end DAG
end DAGlib
