/-
  DAGlib.Schedule.ListSchedule: an m-worker schedule you can act on, with
  Graham's guarantee attached.

  `listSchedule` is Graham's list scheduling in discrete time: at each step,
  walk a priority list and start every available task, zero-duration tasks
  unconditionally and the rest while fewer than `m` run; repeat the walk
  within the step so zero-duration chains resolve.

  Library rule "certificates, not solvers": `certifiedListSchedule` returns the
  schedule only if the decidable checks `Feasible`, `Capacity` and `Greedy`
  pass on it. Every schedule it returns therefore satisfies Graham's bound and
  is within (2m-1)/m of ANY precedence- and capacity-feasible schedule
  (`certified_graham`, `certified_ratio`). That the simulation always passes
  the check (completeness) is a separate, open theorem; a `none` is
  reported, never papered over.
-/
import DAGlib.Schedule.Parallel

namespace DAGlib
namespace DAG

variable {α : Type} (g : DAG α) (dur : Fin g.n → Nat)

/-- One walk over the priority list at time `t`. `starts` holds assigned
    start times; `busy` counts tasks with positive duration running at `t`. -/
def walkOnce (g : DAG α) (dur : Fin g.n → Nat) (m t : Nat) (prio : List (Fin g.n)) (starts : Array (Option Nat)) : Array (Option Nat) :=
  prio.foldl (fun (st : Array (Option Nat)) v =>
    let started := (st[v.val]?).join.isSome
    let depsDone := (g.deps v).all fun d =>
      match (st[d.val]?).join with
      | some sd => sd + dur d ≤ t
      | none => false
    let busy := ((List.finRange g.n).filter fun u =>
      match (st[u.val]?).join with
      | some su => su ≤ t && t < su + dur u
      | none => false).length
    if !started && depsDone && (dur v == 0 || busy < m) then st.set! v.val (some t) else st)
    starts

/-- Walk to a fixpoint within step `t` (at most `n + 1` walks). -/
def settle (g : DAG α) (dur : Fin g.n → Nat) (m t : Nat) (prio : List (Fin g.n)) :
    Nat → Array (Option Nat) → Array (Option Nat)
  | 0, st => st
  | k + 1, st =>
    let st' := walkOnce g dur m t prio st
    if st' == st then st else settle g dur m t prio k st'

/-- Run time steps until every task has started (fuel: total work + n + 1). -/
def simulate (g : DAG α) (dur : Fin g.n → Nat) (m : Nat) (prio : List (Fin g.n)) :
    Nat → Nat → Array (Option Nat) → Array (Option Nat)
  | 0, _, st => st
  | fuel + 1, t, st =>
    if st.all Option.isSome then st
    else simulate g dur m prio fuel (t + 1) (settle g dur m t prio (g.n + 1) st)

/-- Stable insertion by key (structural, so the kernel can evaluate it). -/
def insertByKey {β : Type} (key : β → Nat) (x : β) : List β → List β
  | [] => [x]
  | y :: ys => if key x < key y then x :: y :: ys else y :: insertByKey key x ys

/-- Critical first: ascending latest start (one `lstTable`), ties by index.
    Only a priority heuristic: soundness comes from the certification check. -/
def criticalFirst (g : DAG α) (dur : Fin g.n → Nat) : List (Fin g.n) :=
  let t := g.lstTable dur
  (List.finRange g.n).foldr (fun v acc => insertByKey (fun u => t[u.val]?.getD 0) v acc) []

/-- The start table, computed once. (A definition that returns a function is
    eta-expanded by the compiler, so building the table inside `listSchedule`
    re-ran the whole simulation on every lookup.) -/
def listStarts (g : DAG α) (dur : Fin g.n → Nat) (m : Nat) : Array Nat :=
  let st := simulate g dur m (criticalFirst g dur) (g.work dur + g.n + 1) 0
    (Array.replicate g.n none)
  st.map fun o => o.getD 0

@[noinline] def ofStarts (a : Array Nat) : g.Schedule := fun v => a[v.val]?.getD 0

def listSchedule (g : DAG α) (dur : Fin g.n → Nat) (m : Nat) : g.Schedule :=
  g.ofStarts (listStarts g dur m)

/-- `Capacity` restricted to times before the finish (decidable); equivalent
    to `Capacity` because nothing runs from the finish on. -/
def CapacityBefore (m : Nat) (s : g.Schedule) : Prop :=
  ∀ t, t < g.finish dur s → g.running dur s t ≤ m

instance (m : Nat) (s : g.Schedule) : Decidable (g.CapacityBefore dur m s) := by
  unfold CapacityBefore; infer_instance

/-- The schedule, only if it passes all three decidable checks. -/
def certifiedListSchedule (g : DAG α) (dur : Fin g.n → Nat) (m : Nat) : Option g.Schedule :=
  let a := listStarts g dur m
  let s := g.ofStarts a
  if g.Feasible dur s ∧ g.CapacityBefore dur m s ∧ g.Greedy dur m s then some s else none

theorem sum_eq_zero_of_all {l : List Nat} (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.sum_cons]
    rw [h y (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem running_eq_zero_of_finish_le (s : g.Schedule) {t : Nat} (ht : g.finish dur s ≤ t) :
    g.running dur s t = 0 := by
  unfold running
  apply sum_eq_zero_of_all
  intro x hx
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
  have := g.le_finish dur s v
  split <;> omega

theorem capacity_of_capacity' {m : Nat} {s : g.Schedule}
    (h : g.CapacityBefore dur m s) : g.Capacity dur m s := by
  intro t
  by_cases ht : t < g.finish dur s
  · exact h t ht
  · rw [g.running_eq_zero_of_finish_le dur s (by omega)]; exact Nat.zero_le _

theorem certified_spec {m : Nat} {s : g.Schedule} (h : g.certifiedListSchedule dur m = some s) :
    g.Feasible dur s ∧ g.Capacity dur m s ∧ g.Greedy dur m s := by
  unfold certifiedListSchedule at h
  dsimp only at h
  split at h
  · rename_i hc
    cases h
    exact ⟨hc.1, g.capacity_of_capacity' dur hc.2.1, hc.2.2⟩
  · cases h

/-- Every certified schedule satisfies Graham's bound. -/
theorem certified_graham {m : Nat} {s : g.Schedule} (h : g.certifiedListSchedule dur m = some s) :
    m * g.finish dur s ≤ g.work dur + (m - 1) * g.makespan dur :=
  g.graham dur m s (g.certified_spec dur h).2.2

/-- ...and is within (2m-1)/m of any precedence- and capacity-feasible schedule. -/
theorem certified_ratio {m : Nat} {s s' : g.Schedule}
    (h : g.certifiedListSchedule dur m = some s) (hs' : g.Feasible dur s')
    (hc' : g.Capacity dur m s') :
    m * g.finish dur s ≤ (2 * m - 1) * g.finish dur s' :=
  g.greedy_ratio dur m s s' (g.certified_spec dur h).2.2 hs' hc'

end DAG
end DAGlib
