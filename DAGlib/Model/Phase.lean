/-
  DAGlib.Model.Phase: the generic task phase vocabulary.

  A task is an index in `Fin n`; its phase is a function on it. Five phases
  carry every scheduling distinction the library makes, and nothing else:

    pending  remaining work, not begun
    active   remaining work, begun
    done     no remaining work; the only phase that unblocks dependants
    parked   no remaining work now; open, but not planned; never ready, never
             critical, does not unblock dependants
    dropped  no remaining work, abandoned; never ready, never critical, does
             not unblock dependants

  The adapter (`DAGlibTools.StatusMap`) translates a domain's status strings
  into `Phase` and reports what it cannot translate; nothing in this file knows
  a status spelling, a date or a person.

  `held : Fin n → Bool` is the one notion beside phase that readiness needs: a
  task held by something outside the graph (an external prerequisite, a
  blocker that is not a vertex) has remaining work but is not startable.

  Motivation: a status spelt `superseded-by-x` or `DONE` can be read as open
  work by string-list membership, so its dependants are wrongly projected as
  blocked. With a
  closed vocabulary the adapter must either map a spelling or report it.
-/
import DAGlib.Schedule.CPM
import DAGlib.Schedule.Monotone

namespace DAGlib

inductive Phase where
  | pending
  | active
  | done
  | parked
  | dropped
  deriving DecidableEq, Repr, Inhabited

namespace Phase

/-- Remaining work: the task's duration counts. -/
def remaining : Phase → Bool
  | pending | active => true
  | done | parked | dropped => false

/-- Unblocks dependants: `done` and nothing else. -/
def unblocks : Phase → Bool
  | done => true
  | pending | active | parked | dropped => false

/-- Terminal: no remaining work and not coming back (`done` or `dropped`).
    `parked` is not terminal: it is open work that is not planned now. -/
def terminal : Phase → Bool
  | done | dropped => true
  | pending | active | parked => false

theorem remaining_iff (p : Phase) : p.remaining = true ↔ p = pending ∨ p = active := by
  cases p <;> simp [remaining]

theorem unblocks_iff (p : Phase) : p.unblocks = true ↔ p = done := by
  cases p <;> simp [unblocks]

theorem terminal_iff (p : Phase) : p.terminal = true ↔ p = done ∨ p = dropped := by
  cases p <;> simp [terminal]

theorem unblocks_not_remaining {p : Phase} (h : p.unblocks = true) : p.remaining = false := by
  cases p <;> simp_all [unblocks, remaining]

theorem parked_not_terminal : parked.terminal = false := rfl
theorem parked_not_remaining : parked.remaining = false := rfl
theorem dropped_not_unblocks : dropped.unblocks = false := rfl
theorem parked_not_unblocks : parked.unblocks = false := rfl
theorem done_unblocks : done.unblocks = true := rfl

end Phase

namespace DAG

variable {α : Type} (g : DAG α)

/-- Remaining duration: `dur` for tasks with remaining work, `0` otherwise. CPM
    over `phasedDur` is the remaining-work schedule. -/
def phasedDur (phase : Fin g.n → Phase) (dur : Fin g.n → Nat) (v : Fin g.n) : Nat :=
  if (phase v).remaining then dur v else 0

theorem phasedDur_le (phase : Fin g.n → Phase) (dur : Fin g.n → Nat) (v : Fin g.n) :
    g.phasedDur phase dur v ≤ dur v := by
  unfold phasedDur; split <;> simp

theorem phasedDur_of_remaining (phase : Fin g.n → Phase) (dur : Fin g.n → Nat) {v : Fin g.n}
    (h : (phase v).remaining = true) : g.phasedDur phase dur v = dur v := by
  simp [phasedDur, h]

theorem phasedDur_of_not_remaining (phase : Fin g.n → Phase) (dur : Fin g.n → Nat) {v : Fin g.n}
    (h : (phase v).remaining = false) : g.phasedDur phase dur v = 0 := by
  simp [phasedDur, h]

/-- A parked task carries zero remaining work, whatever its estimate. -/
theorem parked_zero_remaining (phase : Fin g.n → Phase) (dur : Fin g.n → Nat) {v : Fin g.n}
    (h : phase v = .parked) : g.phasedDur phase dur v = 0 :=
  g.phasedDur_of_not_remaining phase dur (by rw [h]; rfl)

theorem dropped_zero_remaining (phase : Fin g.n → Phase) (dur : Fin g.n → Nat) {v : Fin g.n}
    (h : phase v = .dropped) : g.phasedDur phase dur v = 0 :=
  g.phasedDur_of_not_remaining phase dur (by rw [h]; rfl)

theorem done_zero_remaining (phase : Fin g.n → Phase) (dur : Fin g.n → Nat) {v : Fin g.n}
    (h : phase v = .done) : g.phasedDur phase dur v = 0 :=
  g.phasedDur_of_not_remaining phase dur (by rw [h]; rfl)

/-- Parking or closing tasks never lengthens the plan: the remaining-work
    makespan is at most the full makespan (`makespan_mono`). -/
theorem phased_makespan_le (phase : Fin g.n → Phase) (dur : Fin g.n → Nat) :
    g.makespan (g.phasedDur phase dur) ≤ g.makespan dur :=
  g.makespan_mono (g.phasedDur_le phase dur)

/-- Ready: remaining work, not held, and every dependency unblocks (is `done`). -/
def Ready (phase : Fin g.n → Phase) (held : Fin g.n → Bool) (v : Fin g.n) : Prop :=
  (phase v).remaining = true ∧ held v = false ∧ ∀ d ∈ g.deps v, (phase d).unblocks = true

instance (phase : Fin g.n → Phase) (held : Fin g.n → Bool) (v : Fin g.n) :
    Decidable (g.Ready phase held v) := by
  unfold Ready; infer_instance

/-- The checker the executable runs: one pass over the dependencies. (The
    `Decidable` instance is for `decide` in proofs; compiled, it enumerated
    every vertex per task and made the ready set cubic at forest scale.) -/
def readyB (phase : Fin g.n → Phase) (held : Fin g.n → Bool) (v : Fin g.n) : Bool :=
  (phase v).remaining && !held v && (g.deps v).all fun d => (phase d).unblocks

theorem readyB_iff (phase : Fin g.n → Phase) (held : Fin g.n → Bool) (v : Fin g.n) :
    g.readyB phase held v = true ↔ g.Ready phase held v := by
  simp [readyB, Ready, List.all_eq_true, and_assoc]

/-- Only `done` unblocks: a ready task's dependencies are all done. -/
theorem ready_dep_done {phase : Fin g.n → Phase} {held : Fin g.n → Bool} {v : Fin g.n}
    (h : g.Ready phase held v) {d : Fin g.n} (hd : d ∈ g.deps v) : phase d = .done :=
  (Phase.unblocks_iff _).mp (h.2.2 d hd)

/-- Done dependencies unblock: a task with remaining work, not held, all of
    whose dependencies are done, is ready. -/
theorem done_unblocks {phase : Fin g.n → Phase} {held : Fin g.n → Bool} {v : Fin g.n}
    (hr : (phase v).remaining = true) (hh : held v = false)
    (hdeps : ∀ d ∈ g.deps v, phase d = .done) : g.Ready phase held v :=
  ⟨hr, hh, fun d hd => by rw [hdeps d hd]; rfl⟩

/-- A dropped dependency never unblocks: its dependants are never ready. -/
theorem dropped_never_unblocks {phase : Fin g.n → Phase} {held : Fin g.n → Bool}
    {v d : Fin g.n} (hd : d ∈ g.deps v) (hp : phase d = .dropped) :
    ¬ g.Ready phase held v :=
  fun h => by have := g.ready_dep_done h hd; rw [hp] at this; cases this

/-- A parked dependency never unblocks either. -/
theorem parked_never_unblocks {phase : Fin g.n → Phase} {held : Fin g.n → Bool}
    {v d : Fin g.n} (hd : d ∈ g.deps v) (hp : phase d = .parked) :
    ¬ g.Ready phase held v :=
  fun h => by have := g.ready_dep_done h hd; rw [hp] at this; cases this

/-- An open (pending or active) dependency keeps its dependants waiting. -/
theorem open_never_unblocks {phase : Fin g.n → Phase} {held : Fin g.n → Bool}
    {v d : Fin g.n} (hd : d ∈ g.deps v) (hp : (phase d).remaining = true) :
    ¬ g.Ready phase held v :=
  fun h => by
    have := g.ready_dep_done h hd
    rw [this] at hp
    cases hp

theorem parked_never_ready {phase : Fin g.n → Phase} {held : Fin g.n → Bool} {v : Fin g.n}
    (hp : phase v = .parked) : ¬ g.Ready phase held v :=
  fun h => by have h1 := h.1; rw [hp] at h1; cases h1

theorem dropped_never_ready {phase : Fin g.n → Phase} {held : Fin g.n → Bool} {v : Fin g.n}
    (hp : phase v = .dropped) : ¬ g.Ready phase held v :=
  fun h => by have h1 := h.1; rw [hp] at h1; cases h1

theorem done_never_ready {phase : Fin g.n → Phase} {held : Fin g.n → Bool} {v : Fin g.n}
    (hp : phase v = .done) : ¬ g.Ready phase held v :=
  fun h => by have h1 := h.1; rw [hp] at h1; cases h1

theorem held_never_ready {phase : Fin g.n → Phase} {held : Fin g.n → Bool} {v : Fin g.n}
    (hh : held v = true) : ¬ g.Ready phase held v :=
  fun h => by have h1 := h.2.1; rw [hh] at h1; cases h1

/-- Critical among the planned tasks: remaining work and zero slack in the
    remaining-work schedule. A task without remaining work has duration 0 and
    may sit on a tight chain, but it is not planned work, so it is not called
    critical. -/
def CriticalRemaining (phase : Fin g.n → Phase) (dur : Fin g.n → Nat) (v : Fin g.n) : Prop :=
  (phase v).remaining = true ∧ g.critical (g.phasedDur phase dur) v = true

instance (phase : Fin g.n → Phase) (dur : Fin g.n → Nat) (v : Fin g.n) :
    Decidable (g.CriticalRemaining phase dur v) := by
  unfold CriticalRemaining; infer_instance

theorem parked_not_critical {phase : Fin g.n → Phase} {dur : Fin g.n → Nat} {v : Fin g.n}
    (hp : phase v = .parked) : ¬ g.CriticalRemaining phase dur v :=
  fun h => by have h1 := h.1; rw [hp] at h1; cases h1

theorem dropped_not_critical {phase : Fin g.n → Phase} {dur : Fin g.n → Nat} {v : Fin g.n}
    (hp : phase v = .dropped) : ¬ g.CriticalRemaining phase dur v :=
  fun h => by have h1 := h.1; rw [hp] at h1; cases h1

/-- A ready task's dependencies contribute no duration to its earliest start:
    each is done, so its remaining duration is 0, and `est v` is the largest
    dependency `est` alone. -/
theorem ready_est_eq {phase : Fin g.n → Phase} {held : Fin g.n → Bool} {dur : Fin g.n → Nat}
    {v : Fin g.n} (h : g.Ready phase held v) :
    g.est (g.phasedDur phase dur) v =
      maxNat ((g.deps v).map fun d => g.est (g.phasedDur phase dur) d) := by
  rw [g.est_eq_map]
  congr 1
  apply List.map_congr_left
  intro d hd
  rw [g.done_zero_remaining phase dur (g.ready_dep_done h hd), Nat.add_zero]

end DAG
end DAGlib
