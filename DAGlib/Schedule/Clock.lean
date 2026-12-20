/-
  DAGlib.Schedule.Clock: deadlines relative to now.

  `Deadline` certifies whether SOME feasible schedule meets a set of absolute
  due ticks. This module adds the clock: `now : Nat` in the same tick unit as
  durations, with `est` / `lst` read as offsets from `now`, and gives every
  task with a due tick one of three verdicts:

    ok      now + est + dur ≤ due and now + lst + dur ≤ due:
            the earliest schedule meets it and so does the latest one that
            keeps the makespan, so slack remains.
    atRisk  now + est + dur ≤ due < now + lst + dur:
            meetable, but only by starting before the latest start; any
            schedule that meets it starts `v` strictly before `lst`
            (`atRisk_before_lst`).
    missed  due < now + est + dur:
            no precedence-feasible schedule can meet it
            (`missed_certificate`, the clocked form of
            `missed_by_est_missed_by_all`).

  Nothing here is a date: a tick is a natural number and the adapter decides
  what one tick is (a day, an hour, a build step).

  Motivation: a consumer computed deadline misses in Python
  beside a `valid: true` certificate; a project file carried deadline fields
  the tool never read; a due date was never a scheduling input.
-/
import DAGlib.Schedule.Deadline

namespace DAGlib

inductive Verdict where
  | ok
  | atRisk
  | missed
  deriving DecidableEq, Repr, Inhabited

namespace DAG

variable {α : Type} (g : DAG α)

/-- A schedule in absolute ticks: offsets from `now`. -/
def shift (now : Nat) (s : g.Schedule) : g.Schedule := fun w => now + s w

/-- Shifting every start by the same amount preserves precedence feasibility. -/
theorem feasible_shift (dur : Fin g.n → Nat) (now : Nat) {s : g.Schedule}
    (hs : g.Feasible dur s) : g.Feasible dur (g.shift now s) := by
  intro v d hd
  have := hs v d hd
  simp only [shift]
  omega

/-- The verdict from the numbers: earliest start `e`, latest start `l`,
    duration `d` and the due tick. What a tool evaluates on its tables. -/
def verdictAt (now e l d : Nat) : Option Nat → Option Verdict
  | none => none
  | some due =>
    some (if now + e + d ≤ due then (if now + l + d ≤ due then .ok else .atRisk) else .missed)

/-- The verdict for `v` at `now`, or `none` when `v` has no due tick. -/
def verdict (dur : Fin g.n → Nat) (now : Nat) (due : Fin g.n → Option Nat) (v : Fin g.n) :
    Option Verdict :=
  (due v).map fun d =>
    if now + g.est dur v + dur v ≤ d then
      (if now + g.lst dur v + dur v ≤ d then .ok else .atRisk)
    else .missed

/-- `verdict` is `verdictAt` on `v`'s own numbers, so a tool holding `est` and
    `lst` tables (`estFast_eq`, `lstFast_eq`) evaluates the same function. -/
theorem verdict_eq_verdictAt (dur : Fin g.n → Nat) (now : Nat) (due : Fin g.n → Option Nat)
    (v : Fin g.n) :
    g.verdict dur now due v = verdictAt now (g.est dur v) (g.lst dur v) (dur v) (due v) := by
  unfold verdict verdictAt
  cases due v <;> rfl

theorem verdict_none_iff (dur : Fin g.n → Nat) (now : Nat) (due : Fin g.n → Option Nat)
    (v : Fin g.n) : g.verdict dur now due v = none ↔ due v = none := by
  simp [verdict]

theorem missed_iff (dur : Fin g.n → Nat) (now : Nat) (due : Fin g.n → Option Nat) (v : Fin g.n) :
    g.verdict dur now due v = some .missed ↔ ∃ d ∈ due v, d < now + g.est dur v + dur v := by
  unfold verdict
  cases due v with
  | none => simp
  | some d =>
    simp only [Option.map_some, Option.some.injEq, Option.mem_def, exists_eq_left']
    by_cases h1 : now + g.est dur v + dur v ≤ d
    · simp only [if_pos h1]
      constructor
      · intro h; split at h <;> cases h
      · intro h; omega
    · simp only [if_neg h1]; exact ⟨fun _ => by omega, fun _ => trivial⟩

theorem ok_iff (dur : Fin g.n → Nat) (now : Nat) (due : Fin g.n → Option Nat) (v : Fin g.n) :
    g.verdict dur now due v = some .ok ↔ ∃ d ∈ due v, now + g.lst dur v + dur v ≤ d := by
  unfold verdict
  have hel := g.est_le_lst dur v
  cases due v with
  | none => simp
  | some d =>
    simp only [Option.map_some, Option.some.injEq, Option.mem_def, exists_eq_left']
    by_cases h1 : now + g.est dur v + dur v ≤ d
    · simp only [if_pos h1]
      by_cases h2 : now + g.lst dur v + dur v ≤ d
      · simp [h2]
      · simp only [if_neg h2]; constructor
        · intro h; cases h
        · intro h; exact absurd h h2
    · simp only [if_neg h1]; constructor
      · intro h; cases h
      · intro h; omega

theorem atRisk_iff (dur : Fin g.n → Nat) (now : Nat) (due : Fin g.n → Option Nat) (v : Fin g.n) :
    g.verdict dur now due v = some .atRisk ↔
      ∃ d ∈ due v, now + g.est dur v + dur v ≤ d ∧ d < now + g.lst dur v + dur v := by
  unfold verdict
  cases due v with
  | none => simp
  | some d =>
    simp only [Option.map_some, Option.some.injEq, Option.mem_def, exists_eq_left']
    by_cases h1 : now + g.est dur v + dur v ≤ d
    · simp only [if_pos h1]
      by_cases h2 : now + g.lst dur v + dur v ≤ d
      · simp only [if_pos h2]; constructor
        · intro h; cases h
        · intro h; omega
      · simp only [if_neg h2]; exact ⟨fun _ => by omega, fun _ => trivial⟩
    · simp only [if_neg h1]; constructor
      · intro h; cases h
      · intro h; omega

/-- A missed deadline stays missed as the clock advances. -/
theorem missed_mono (dur : Fin g.n → Nat) {now now' : Nat} (h : now ≤ now')
    (due : Fin g.n → Option Nat) (v : Fin g.n)
    (hm : g.verdict dur now due v = some .missed) : g.verdict dur now' due v = some .missed := by
  rw [missed_iff] at hm ⊢
  obtain ⟨d, hd, hlt⟩ := hm
  exact ⟨d, hd, by omega⟩

/-- Not missed: the earliest schedule, read from `now`, meets `v`'s deadline
    and is precedence-feasible. The witness for "some feasible schedule meets
    it" (`deadlines_feasible_iff`) is `est` itself. -/
theorem not_missed_feasible (dur : Fin g.n → Nat) (now : Nat) (due : Fin g.n → Option Nat)
    (v : Fin g.n) (h : g.verdict dur now due v ≠ some .missed) :
    g.Feasible dur (g.shift now (g.est dur)) ∧
      ∀ d ∈ due v, g.shift now (g.est dur) v + dur v ≤ d := by
  refine ⟨g.feasible_shift dur now (g.est_feasible dur), ?_⟩
  intro d hd
  simp only [shift]
  exact Nat.le_of_not_lt fun hlt => h ((g.missed_iff dur now due v).mpr ⟨d, hd, by omega⟩)

/-- `ok` (or `atRisk`) for `v` is exactly `MeetsDeadlines` for the due
    function that names only `v`, witnessed by the clocked earliest schedule. -/
theorem ok_meetsDeadlines (dur : Fin g.n → Nat) (now : Nat) (due : Fin g.n → Option Nat)
    (v : Fin g.n) (h : g.verdict dur now due v ≠ some .missed) :
    g.MeetsDeadlines dur (fun w => if w = v then due v else none) (g.shift now (g.est dur)) := by
  intro w d hd
  by_cases hw : w = v
  · subst hw
    simp only [if_true] at hd
    exact (g.not_missed_feasible dur now due w h).2 d hd
  · simp [hw] at hd

/-- The certificate behind `missed`: no precedence-feasible schedule, read
    from `now`, finishes `v` by its due tick. -/
theorem missed_certificate (dur : Fin g.n → Nat) (now : Nat) (due : Fin g.n → Option Nat)
    (v : Fin g.n) (hm : g.verdict dur now due v = some .missed)
    (s : g.Schedule) (hs : g.Feasible dur s) : ∀ d ∈ due v, ¬ (now + s v + dur v ≤ d) := by
  intro d hd habs
  obtain ⟨d', hd', hlt⟩ := (g.missed_iff dur now due v).mp hm
  rw [Option.mem_def] at hd hd'
  rw [hd] at hd'
  cases hd'
  have := g.est_least dur s hs v
  omega

/-- `atRisk` means the latest start is too late: every schedule that meets
    `v`'s deadline starts `v` strictly before `lst`, so `v` has no usable
    slack even though the plan's makespan would allow some. -/
theorem atRisk_before_lst (dur : Fin g.n → Nat) (now : Nat) (due : Fin g.n → Option Nat)
    (v : Fin g.n) (hr : g.verdict dur now due v = some .atRisk)
    (s : g.Schedule) (hmeets : ∀ d ∈ due v, now + s v + dur v ≤ d) : s v < g.lst dur v := by
  obtain ⟨d, hd, _, hlt⟩ := (g.atRisk_iff dur now due v).mp hr
  have := hmeets d hd
  omega

/-- Verdicts by count: how many tasks are ok / at risk / missed. -/
def verdictCount (dur : Fin g.n → Nat) (now : Nat) (due : Fin g.n → Option Nat)
    (x : Verdict) : Nat :=
  ((List.finRange g.n).filter fun v => g.verdict dur now due v == some x).length

end DAG
end DAGlib
