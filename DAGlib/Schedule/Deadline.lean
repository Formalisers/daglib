/-
  Calendar deadlines as a certificate over CPM.

  MOTIVATING CASE: in a supplier graph, a task can have a slack of 9 units -
  true in precedence terms and dangerously misleading, because its REAL
  constraint is a commercial offer expiring the next day. Slack answers "can this slip
  without delaying the makespan?"; a deadline answers "must this finish by a
  date?". Consumers otherwise hand-roll day-number theorems; this module makes the
  concept part of the library.

  THE THEOREM. `est` is precedence-feasible (`est_feasible`) and pointwise
  least among feasible schedules (`est_least`), so deadline feasibility needs
  no search: SOME feasible schedule meets the deadlines iff the earliest-start
  schedule does (`deadlines_feasible_iff`). The decidable instance makes the
  check a `decide`, in keeping with certificates-not-solvers.

  Deadlines are absolute times on the same clock as the schedule (e.g. day
  numbers from a project epoch); `some d` on a task means it must FINISH by d.
-/
import DAGlib.Schedule.CPM

namespace DAGlib
namespace DAG

variable {α : Type} (g : DAG α)

/-- `s` meets the deadlines: every task with a due time finishes by it. -/
def MeetsDeadlines (dur : Fin g.n → Nat) (due : Fin g.n → Option Nat)
    (s : g.Schedule) : Prop :=
  ∀ v, ∀ d ∈ due v, s v + dur v ≤ d

instance (dur : Fin g.n → Nat) (due : Fin g.n → Option Nat) (s : g.Schedule) :
    Decidable (g.MeetsDeadlines dur due s) := by
  unfold MeetsDeadlines; infer_instance

/-- Deadline feasibility needs no search: some precedence-feasible schedule
    meets the deadlines iff the earliest-start schedule does, because `est`
    is pointwise least among feasible schedules. -/
theorem deadlines_feasible_iff (dur : Fin g.n → Nat) (due : Fin g.n → Option Nat) :
    (∃ s, g.Feasible dur s ∧ g.MeetsDeadlines dur due s) ↔
      g.MeetsDeadlines dur due (g.est dur) := by
  constructor
  · rintro ⟨s, hf, hm⟩ v d hd
    exact Nat.le_trans (Nat.add_le_add_right (g.est_least dur s hf v) _) (hm v d hd)
  · exact fun h => ⟨g.est dur, g.est_feasible dur, h⟩

/-- A task whose deadline the earliest schedule already misses is
    IMPOSSIBLE, not merely late: no feasible schedule can save it. -/
theorem missed_by_est_missed_by_all (dur : Fin g.n → Nat) (due : Fin g.n → Option Nat)
    {v : Fin g.n} {d : Nat} (hd : d ∈ due v) (hmiss : d < g.est dur v + dur v)
    (s : g.Schedule) (hf : g.Feasible dur s) : ¬ (s v + dur v ≤ d) := by
  intro habs
  exact Nat.lt_irrefl d (Nat.lt_of_lt_of_le hmiss
    (Nat.le_trans (Nat.add_le_add_right (g.est_least dur s hf v) _) habs))

end DAG
end DAGlib
