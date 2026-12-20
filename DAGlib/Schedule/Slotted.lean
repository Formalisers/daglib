/-
  DAGlib.Schedule.Slotted: a certificate for resource-constrained slotted schedules.

  CPM (`DAGlib.Schedule.CPM`) answers "how early can this finish, ignoring resource
  limits". Real single-person planning also has a wall: each slot (a day, a half
  day) has finitely many minutes, and only one thing happens in a slot at a time in
  the sense that the sum of everything placed in it must fit. Resource-constrained
  scheduling with capacity limits is NP-hard in general, so this module is
  deliberately a checker, not a solver: an external planner (a Python CPM/greedy/ILP
  planner) proposes a `Piece`-list plan, and `Valid` is a decidable predicate that
  either accepts or rejects it, with a proof, never a heuristic.

  Shape:
  * Slots are `Fin m`, already in time order, each with `cap : Fin m → Nat` minutes.
  * Tasks are the vertices of a `DAG`, `dur : Fin g.n → Nat` minutes each.
  * A plan is a `List Piece` (task/slot/minutes triples) plus which tasks are
    `scheduled` (the rest are deferred beyond the horizon).
  * `CapacityOK`: no slot is over-filled.
  * `CoverageOK`: every scheduled task's pieces sum to exactly its duration;
    every deferred task has no pieces at all.
  * `PrecedenceOK`: a piece of `v` may only be placed after every dependency of
    `v` has finished — every dependency must itself be scheduled, and every one
    of its pieces must sit in a strictly earlier slot.
  * `Valid := CapacityOK ∧ CoverageOK ∧ PrecedenceOK`.

  Each predicate carries a `Bool` checker (the function the executable `checkplan`
  actually runs) and a reflection lemma tying the checker to the `Prop` it decides,
  so `decide` and `checkplan` agree by construction, not by convention.
-/
import DAGlib.Core.Basic

namespace DAGlib

namespace DAG

variable {α : Type} (g : DAG α) (m : Nat)

/-- One placement: `minutes` of `task` assigned to `slot`. A plan is a `List Piece`. -/
structure Piece where
  task    : Fin g.n
  slot    : Fin m
  minutes : Nat
  deriving DecidableEq

variable (pieces : List (g.Piece m))

/-- Pieces belonging to task `v`. -/
def taskPieces (v : Fin g.n) : List (g.Piece m) :=
  pieces.filter fun p => decide (p.task = v)

/-- Pieces sitting in slot `s`. -/
def slotPieces (s : Fin m) : List (g.Piece m) :=
  pieces.filter fun p => decide (p.slot = s)

/-- Minutes of `v` placed so far. -/
def taskMinutes (v : Fin g.n) : Nat :=
  (taskPieces g m pieces v).foldr (fun p acc => p.minutes + acc) 0

/-- Minutes occupied in slot `s`. -/
def slotMinutes (s : Fin m) : Nat :=
  (slotPieces g m pieces s).foldr (fun p acc => p.minutes + acc) 0

/-- Every slot fits within its capacity. -/
def CapacityOK (cap : Fin m → Nat) : Prop :=
  ∀ s : Fin m, slotMinutes g m pieces s ≤ cap s

instance instDecidableCapacityOK (cap : Fin m → Nat) : Decidable (CapacityOK g m pieces cap) := by
  unfold CapacityOK; infer_instance

/-- Scheduled tasks are fully covered by their pieces; deferred tasks have none. -/
def CoverageOK (dur : Fin g.n → Nat) (scheduled : Fin g.n → Bool) : Prop :=
  ∀ v : Fin g.n,
    (scheduled v = true → taskMinutes g m pieces v = dur v) ∧
    (scheduled v = false → taskPieces g m pieces v = [])

instance instDecidableCoverageOK (dur : Fin g.n → Nat) (scheduled : Fin g.n → Bool) :
    Decidable (CoverageOK g m pieces dur scheduled) := by
  unfold CoverageOK; infer_instance

/-- Every piece of `v` sits after every piece of every dependency of `v`, and every
    dependency of a placed task is itself scheduled (not deferred). -/
def PrecedenceOK (scheduled : Fin g.n → Bool) : Prop :=
  ∀ p ∈ pieces, ∀ d ∈ g.deps p.task,
    scheduled d = true ∧ ∀ q ∈ pieces, q.task = d → q.slot < p.slot

instance instDecidablePrecedenceOK (scheduled : Fin g.n → Bool) :
    Decidable (PrecedenceOK g m pieces scheduled) := by
  unfold PrecedenceOK; infer_instance

/-- A plan is valid iff it respects capacity, coverage and precedence. -/
def Valid (cap : Fin m → Nat) (dur : Fin g.n → Nat) (scheduled : Fin g.n → Bool) : Prop :=
  CapacityOK g m pieces cap ∧ CoverageOK g m pieces dur scheduled ∧
    PrecedenceOK g m pieces scheduled

instance instDecidableValid (cap : Fin m → Nat) (dur : Fin g.n → Nat)
    (scheduled : Fin g.n → Bool) : Decidable (Valid g m pieces cap dur scheduled) := by
  unfold Valid; infer_instance

/-! ## Bool checkers

`checkplan` runs these, not `decide` on the `Prop`s directly, so the executable and
the theorems below are provably the same computation. -/

def capacityOKB (cap : Fin m → Nat) : Bool := decide (CapacityOK g m pieces cap)

def coverageOKB (dur : Fin g.n → Nat) (scheduled : Fin g.n → Bool) : Bool :=
  decide (CoverageOK g m pieces dur scheduled)

def precedenceOKB (scheduled : Fin g.n → Bool) : Bool :=
  decide (PrecedenceOK g m pieces scheduled)

def validB (cap : Fin m → Nat) (dur : Fin g.n → Nat) (scheduled : Fin g.n → Bool) : Bool :=
  decide (Valid g m pieces cap dur scheduled)

theorem capacityOKB_iff (cap : Fin m → Nat) :
    capacityOKB g m pieces cap = true ↔ CapacityOK g m pieces cap := decide_eq_true_iff

theorem coverageOKB_iff (dur : Fin g.n → Nat) (scheduled : Fin g.n → Bool) :
    coverageOKB g m pieces dur scheduled = true ↔ CoverageOK g m pieces dur scheduled :=
  decide_eq_true_iff

theorem precedenceOKB_iff (scheduled : Fin g.n → Bool) :
    precedenceOKB g m pieces scheduled = true ↔ PrecedenceOK g m pieces scheduled :=
  decide_eq_true_iff

theorem validB_iff (cap : Fin m → Nat) (dur : Fin g.n → Nat) (scheduled : Fin g.n → Bool) :
    validB g m pieces cap dur scheduled = true ↔ Valid g m pieces cap dur scheduled :=
  decide_eq_true_iff

/-! ## The empty plan -/

/-- Deferring every task with no pieces at all is always a valid plan (it just
    schedules nothing). This is the base case any planner can fall back to. -/
theorem empty_valid (cap : Fin m → Nat) (dur : Fin g.n → Nat) :
    Valid g m [] cap dur (fun _ => false) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s; simp [slotMinutes, slotPieces]
  · intro v; simp [taskPieces]
  · intro p hp; cases hp

/-! ## Capacity bound: total scheduled minutes never exceeds total capacity -/

/-- Sum of a `Fin n`-indexed `Nat` family, via `List.finRange`. -/
def sumFin (n : Nat) (f : Fin n → Nat) : Nat := (List.finRange n).foldr (fun i acc => f i + acc) 0

theorem sumFin_congr {n : Nat} {f h : Fin n → Nat} (he : ∀ i, f i = h i) :
    sumFin n f = sumFin n h := by
  unfold sumFin; congr 1; funext i acc; rw [he i]

/-- `sumFin` distributes over pointwise sums (linearity), proved once and reused
    for both the per-task and per-slot regrouping below. -/
theorem sumFin_add {n : Nat} (f h : Fin n → Nat) :
    sumFin n (fun i => f i + h i) = sumFin n f + sumFin n h := by
  unfold sumFin
  induction (List.finRange n) with
  | nil => simp
  | cons i is ih => simp only [List.foldr_cons] at ih ⊢; omega

/-- A pointwise upper bound on `f`/`h` lifts to `sumFin`. -/
theorem sumFin_le {n : Nat} {f h : Fin n → Nat} (hle : ∀ i, f i ≤ h i) :
    sumFin n f ≤ sumFin n h := by
  unfold sumFin
  induction (List.finRange n) with
  | nil => simp
  | cons i is ih => simp only [List.foldr_cons] at ih ⊢; have := hle i; omega

/-- The crux regrouping fact: summing an indicator that is `w` exactly at `j` and
    `0` elsewhere, over all of `Fin n`, gives `w` back. -/
theorem sumFin_indicator {n : Nat} (j : Fin n) (w : Nat) :
    sumFin n (fun i => if j = i then w else 0) = w := by
  unfold sumFin
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
    cases j using Fin.cases with
    | zero =>
      have hz : ∀ i : Fin n, ((0 : Fin (n + 1)) = i.succ) = False := by
        intro i; simp [Fin.succ_ne_zero, eq_comm]
      simp only [hz, if_false, if_true]
      have hzero : (List.finRange n).foldr (fun _ acc => (0 : Nat) + acc) 0 = 0 := by
        induction (List.finRange n) with
        | nil => simp
        | cons _ _ ih' => simp only [List.foldr_cons] at ih' ⊢; omega
      omega
    | succ i =>
      have hs : ∀ v : Fin n, ((Fin.succ i : Fin (n + 1)) = v.succ) = (i = v) := by
        intro v; simp [Fin.succ_inj]
      simp only [Fin.succ_ne_zero, if_false, hs]
      have hthis := ih i
      simp only [] at hthis
      omega

/-- Regrouping pieces by an arbitrary `Fin k`-valued key does not change the total:
    the sum, over all keys, of the minutes of pieces carrying that key, equals the
    sum of minutes over every piece. Applied below to `task` (coverage) and `slot`
    (capacity). -/
theorem sumFin_bucket {k : Nat} (key : g.Piece m → Fin k) :
    ∀ ps : List (g.Piece m),
      sumFin k (fun j => (ps.filter fun p => decide (key p = j)).foldr
          (fun p acc => p.minutes + acc) 0)
        = ps.foldr (fun p acc => p.minutes + acc) 0 := by
  intro ps
  induction ps with
  | nil =>
    have hzero : sumFin k (fun _ : Fin k => (0 : Nat)) = 0 := by
      unfold sumFin
      induction (List.finRange k) with
      | nil => simp
      | cons _ _ ih' => simp only [List.foldr_cons] at ih' ⊢; omega
    simpa using hzero
  | cons p ps ih =>
    have hstep : ∀ j : Fin k,
        ((p :: ps).filter fun q => decide (key q = j)).foldr (fun q acc => q.minutes + acc) 0
          = (if key p = j then p.minutes else 0)
            + (ps.filter fun q => decide (key q = j)).foldr (fun q acc => q.minutes + acc) 0 := by
      intro j
      by_cases h : key p = j <;> simp [h]
    calc
      sumFin k (fun j => ((p :: ps).filter fun q => decide (key q = j)).foldr
            (fun q acc => q.minutes + acc) 0)
          = sumFin k (fun j => (if key p = j then p.minutes else 0)
              + (ps.filter fun q => decide (key q = j)).foldr (fun q acc => q.minutes + acc) 0) :=
            sumFin_congr hstep
      _ = sumFin k (fun j => if key p = j then p.minutes else 0)
            + sumFin k (fun j => (ps.filter fun q => decide (key q = j)).foldr
                (fun q acc => q.minutes + acc) 0) := sumFin_add _ _
      _ = p.minutes + ps.foldr (fun q acc => q.minutes + acc) 0 := by
            rw [sumFin_indicator (key p) p.minutes, ih]
      _ = (p :: ps).foldr (fun q acc => q.minutes + acc) 0 := by simp

/-- Total minutes committed to scheduled tasks (`dur` for scheduled, `0` for deferred). -/
def totalScheduledMinutes (dur : Fin g.n → Nat) (scheduled : Fin g.n → Bool) : Nat :=
  sumFin g.n (fun v => if scheduled v then dur v else 0)

/-- Total capacity across every slot. -/
def totalCapacity (cap : Fin m → Nat) : Nat := sumFin m cap

/-- A valid plan never commits more minutes than the slots can hold. -/
theorem valid_totalScheduledMinutes_le_totalCapacity
    (cap : Fin m → Nat) (dur : Fin g.n → Nat) (scheduled : Fin g.n → Bool)
    (h : Valid g m pieces cap dur scheduled) :
    totalScheduledMinutes g dur scheduled ≤ totalCapacity m cap := by
  obtain ⟨hcap, hcov, _⟩ := h
  have hTaskEq : totalScheduledMinutes g dur scheduled
      = sumFin g.n (fun v => taskMinutes g m pieces v) := by
    unfold totalScheduledMinutes
    apply sumFin_congr
    intro v
    cases hb : scheduled v with
    | false =>
      have := (hcov v).2 hb
      simp [taskMinutes, this]
    | true =>
      have := (hcov v).1 hb
      simp [this]
  have hTaskPieces : sumFin g.n (fun v => taskMinutes g m pieces v)
      = pieces.foldr (fun p acc => p.minutes + acc) 0 :=
    sumFin_bucket g m (fun p => p.task) pieces
  have hSlotPieces : sumFin m (fun s => slotMinutes g m pieces s)
      = pieces.foldr (fun p acc => p.minutes + acc) 0 :=
    sumFin_bucket g m (fun p => p.slot) pieces
  have hCapLe : sumFin m (fun s => slotMinutes g m pieces s) ≤ sumFin m cap := sumFin_le hcap
  calc totalScheduledMinutes g dur scheduled
      = sumFin g.n (fun v => taskMinutes g m pieces v) := hTaskEq
    _ = pieces.foldr (fun p acc => p.minutes + acc) 0 := hTaskPieces
    _ = sumFin m (fun s => slotMinutes g m pieces s) := hSlotPieces.symm
    _ ≤ sumFin m cap := hCapLe
    _ = totalCapacity m cap := rfl

/-! ## Deadline report

Not part of `Valid`: a plan can be capacity/coverage/precedence-valid and still
miss a soft or hard deadline. This is a diagnostic, reported alongside validity,
not a gate on it. -/

/-- The latest slot any piece of `v` occupies, or `none` if `v` has no pieces. -/
def lastSlot (v : Fin g.n) : Option (Fin m) :=
  (taskPieces g m pieces v).foldl
    (fun acc p => match acc with
      | none => some p.slot
      | some s => if p.slot.val > s.val then some p.slot else some s)
    none

/-- Tasks whose deadline is missed: either scheduled with a last piece after the
    deadline slot, or deferred while a deadline inside the horizon was given. -/
def deadlineMisses (scheduled : Fin g.n → Bool) (deadline : Fin g.n → Option (Fin m)) :
    List (Fin g.n) :=
  (List.finRange g.n).filter fun v =>
    match deadline v with
    | none => false
    | some dl =>
      if scheduled v then
        match lastSlot g m pieces v with
        | some s => decide (dl.val < s.val)
        | none => false
      else
        true

end DAG
end DAGlib
