/-
  DAGlib.Schedule.Monotone: duration uncertainty without probability.

  Earliest start and makespan are monotone in the durations, so if each
  duration is only known to lie in an interval `[lo v, hi v]`, running CPM on
  `lo` and on `hi` bounds every earliest start and the makespan of the real
  plan (`est_interval`, `makespan_interval`). This is the sound core of
  PERT-style three-point estimates, before any distribution is assumed.
-/
import DAGlib.Schedule.CPM

namespace DAGlib
namespace DAG

variable {α : Type} (g : DAG α)

theorem est_mono {dur dur' : Fin g.n → Nat} (h : ∀ v, dur v ≤ dur' v) (v : Fin g.n) :
    g.est dur v ≤ g.est dur' v := by
  induction v using DAG.depInduction with
  | step v ih =>
    rw [g.est_eq dur v, g.est_eq dur' v]
    apply maxNat_le
    intro x hx
    obtain ⟨⟨d, hd⟩, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.le_trans (Nat.add_le_add (ih d hd) (h d))
      (le_maxNat (List.mem_map.mpr ⟨⟨d, hd⟩, List.mem_attach _ _, rfl⟩))

theorem makespan_mono {dur dur' : Fin g.n → Nat} (h : ∀ v, dur v ≤ dur' v) :
    g.makespan dur ≤ g.makespan dur' := by
  apply maxNat_le
  intro x hx
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.le_trans (Nat.add_le_add (g.est_mono h v) (h v)) (g.est_add_le_makespan dur' v)

/-- Interval durations give interval earliest starts. -/
theorem est_interval {lo dur hi : Fin g.n → Nat}
    (hlo : ∀ v, lo v ≤ dur v) (hhi : ∀ v, dur v ≤ hi v) (v : Fin g.n) :
    g.est lo v ≤ g.est dur v ∧ g.est dur v ≤ g.est hi v :=
  ⟨g.est_mono hlo v, g.est_mono hhi v⟩

/-- Interval durations give an interval makespan: plan against `hi`, and the
    real plan cannot finish later; against `lo`, it cannot finish earlier. -/
theorem makespan_interval {lo dur hi : Fin g.n → Nat}
    (hlo : ∀ v, lo v ≤ dur v) (hhi : ∀ v, dur v ≤ hi v) :
    g.makespan lo ≤ g.makespan dur ∧ g.makespan dur ≤ g.makespan hi :=
  ⟨g.makespan_mono hlo, g.makespan_mono hhi⟩

end DAG
end DAGlib
