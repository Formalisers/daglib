/-
  DAGlib.Schedule.Resource: resource classes.

  `cls : Fin n → ρ` assigns every task a class, for any `ρ` with decidable
  equality: a person, a team, a machine type, a queue. Nothing here names one.

  * `readyFor cls r v`: `v` is ready and belongs to class `r`. The ready set is
    the disjoint union of the per-class ready sets (`readyFor_disjoint`,
    `readyFor_cover`, `readyFor_partition`), so a resource reading only its
    own list misses nothing and sees nothing it cannot act on.
  * `waitingOn phase cls v`: the classes of `v`'s unmet dependencies, the
    resources whose work would move `v`. Empty iff every dependency unblocks.
  * Per-class capacity for the slotted checker: `ClassCapacityOK` bounds the
    minutes each class spends in each slot, with a `Bool` checker and its
    reflection lemma, in the shape of `CapacityOK`.

  Motivation: a forest-wide ready set of thousands of items is useless to any
  one resource; consumers otherwise re-derive the class by hand.
-/
import DAGlib.Model.Phase
import DAGlib.Schedule.Slotted

namespace DAGlib

/-- `(l.map fun x => f x + h x).sum` splits. Core lacks the lemma. -/
theorem sum_map_add {β : Type} (l : List β) (f h : β → Nat) :
    (l.map fun x => f x + h x).sum = (l.map f).sum + (l.map h).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sum_map_zero {β : Type} (l : List β) : (l.map fun _ => (0 : Nat)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]

/-- The indicator of `x` sums to 0 over a list not containing `x`. -/
theorem sum_indicator_of_not_mem {ρ : Type} [DecidableEq ρ] {cs : List ρ} {x : ρ}
    (h : x ∉ cs) : (cs.map fun r => if x = r then 1 else 0).sum = 0 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hne : x ≠ c := fun hx => h (hx ▸ List.mem_cons_self ..)
    rw [if_neg hne, ih fun hx => h (List.mem_cons_of_mem _ hx)]

/-- The indicator of `x` sums to 1 over a duplicate-free list containing `x`. -/
theorem sum_indicator {ρ : Type} [DecidableEq ρ] {cs : List ρ} (hnd : cs.Nodup) {x : ρ}
    (hx : x ∈ cs) : (cs.map fun r => if x = r then 1 else 0).sum = 1 := by
  induction cs with
  | nil => cases hx
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [if_pos rfl, sum_indicator_of_not_mem (List.nodup_cons.mp hnd).1]
    · have hne : x ≠ c := fun hxc => (List.nodup_cons.mp hnd).1 (hxc ▸ hx')
      rw [if_neg hne, ih (List.nodup_cons.mp hnd).2 hx']

/-- Filtering a list by each key of a duplicate-free list of keys that covers
    it partitions it: the per-key lengths sum to the length. -/
theorem length_filter_partition {β ρ : Type} [DecidableEq ρ] (l : List β) (f : β → ρ)
    (cs : List ρ) (hnd : cs.Nodup) (hcov : ∀ a ∈ l, f a ∈ cs) :
    (cs.map fun r => (l.filter fun a => decide (f a = r)).length).sum = l.length := by
  induction l with
  | nil => simp only [List.filter_nil, List.length_nil]; exact sum_map_zero cs
  | cons a l ih =>
    have hstep : ∀ r, ((a :: l).filter fun b => decide (f b = r)).length =
        (if f a = r then 1 else 0) + (l.filter fun b => decide (f b = r)).length := by
      intro r
      by_cases h : f a = r <;> simp [h] <;> omega
    simp only [hstep]
    rw [sum_map_add, sum_indicator hnd (hcov a (List.mem_cons_self ..)),
      ih fun b hb => hcov b (List.mem_cons_of_mem _ hb)]
    simp only [List.length_cons]
    omega

namespace DAG

variable {α ρ : Type} [DecidableEq ρ] (g : DAG α)

/-- Ready and of class `r`. -/
def readyFor (phase : Fin g.n → Phase) (held : Fin g.n → Bool) (cls : Fin g.n → ρ) (r : ρ)
    (v : Fin g.n) : Prop :=
  g.Ready phase held v ∧ cls v = r

instance (phase : Fin g.n → Phase) (held : Fin g.n → Bool) (cls : Fin g.n → ρ) (r : ρ)
    (v : Fin g.n) : Decidable (g.readyFor phase held cls r v) := by
  unfold readyFor; infer_instance

/-- The ready set, in index order. -/
def readyList (phase : Fin g.n → Phase) (held : Fin g.n → Bool) : List (Fin g.n) :=
  (List.finRange g.n).filter fun v => g.readyB phase held v

/-- The ready set of class `r`, in index order. -/
def readyForList (phase : Fin g.n → Phase) (held : Fin g.n → Bool) (cls : Fin g.n → ρ)
    (r : ρ) : List (Fin g.n) :=
  (g.readyList phase held).filter fun v => decide (cls v = r)

theorem mem_readyList {phase : Fin g.n → Phase} {held : Fin g.n → Bool} {v : Fin g.n} :
    v ∈ g.readyList phase held ↔ g.Ready phase held v := by
  simp [readyList, List.mem_filter, List.mem_finRange, readyB_iff]

theorem mem_readyForList {phase : Fin g.n → Phase} {held : Fin g.n → Bool}
    {cls : Fin g.n → ρ} {r : ρ} {v : Fin g.n} :
    v ∈ g.readyForList phase held cls r ↔ g.readyFor phase held cls r v := by
  simp [readyForList, List.mem_filter, mem_readyList, readyFor]

omit [DecidableEq ρ] in
/-- Two classes never share a ready task. -/
theorem readyFor_disjoint {phase : Fin g.n → Phase} {held : Fin g.n → Bool}
    {cls : Fin g.n → ρ} {r r' : ρ} (hne : r ≠ r') {v : Fin g.n}
    (h : g.readyFor phase held cls r v) : ¬ g.readyFor phase held cls r' v :=
  fun h' => hne (h.2.symm.trans h'.2)

omit [DecidableEq ρ] in
/-- Every ready task is ready for its own class. -/
theorem readyFor_cover {phase : Fin g.n → Phase} {held : Fin g.n → Bool}
    {cls : Fin g.n → ρ} {v : Fin g.n} (h : g.Ready phase held v) :
    g.readyFor phase held cls (cls v) v :=
  ⟨h, rfl⟩

omit [DecidableEq ρ] in
/-- Ready for some class iff ready. -/
theorem ready_iff_readyFor {phase : Fin g.n → Phase} {held : Fin g.n → Bool}
    {cls : Fin g.n → ρ} {v : Fin g.n} :
    g.Ready phase held v ↔ ∃ r, g.readyFor phase held cls r v :=
  ⟨fun h => ⟨cls v, g.readyFor_cover h⟩, fun ⟨_, h⟩ => h.1⟩

/-- The ready set is the disjoint union of the per-class ready sets: over any
    duplicate-free list of classes covering the ready tasks, the per-class
    counts sum to the ready count. With `readyFor_disjoint` and
    `readyFor_cover`, this is the partition. -/
theorem readyFor_partition (phase : Fin g.n → Phase) (held : Fin g.n → Bool)
    (cls : Fin g.n → ρ) (cs : List ρ) (hnd : cs.Nodup)
    (hcov : ∀ v, g.Ready phase held v → cls v ∈ cs) :
    (cs.map fun r => (g.readyForList phase held cls r).length).sum =
      (g.readyList phase held).length :=
  length_filter_partition (g.readyList phase held) cls cs hnd fun v hv =>
    hcov v (g.mem_readyList.mp hv)

/-- The classes of `v`'s unmet dependencies: the resources whose work would
    move `v`. -/
def waitingOn (phase : Fin g.n → Phase) (cls : Fin g.n → ρ) (v : Fin g.n) : List ρ :=
  ((g.deps v).filter fun d => !(phase d).unblocks).map cls

omit [DecidableEq ρ] in
theorem waitingOn_nil_iff {phase : Fin g.n → Phase} {cls : Fin g.n → ρ} {v : Fin g.n} :
    g.waitingOn phase cls v = [] ↔ ∀ d ∈ g.deps v, (phase d).unblocks = true := by
  simp only [waitingOn, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  constructor
  · intro h d hd
    have := h d hd
    simpa using this
  · intro h d hd
    simp [h d hd]

omit [DecidableEq ρ] in
theorem waitingOn_nil_of_ready {phase : Fin g.n → Phase} {held : Fin g.n → Bool}
    {cls : Fin g.n → ρ} {v : Fin g.n} (h : g.Ready phase held v) :
    g.waitingOn phase cls v = [] :=
  g.waitingOn_nil_iff.mpr h.2.2

omit [DecidableEq ρ] in
/-- For a task with remaining work that is not held, readiness is exactly an
    empty waiting list. -/
theorem ready_iff_waitingOn_nil {phase : Fin g.n → Phase} {held : Fin g.n → Bool}
    {cls : Fin g.n → ρ} {v : Fin g.n} (hr : (phase v).remaining = true) (hh : held v = false) :
    g.Ready phase held v ↔ g.waitingOn phase cls v = [] :=
  ⟨g.waitingOn_nil_of_ready, fun h => ⟨hr, hh, g.waitingOn_nil_iff.mp h⟩⟩

omit [DecidableEq ρ] in
theorem mem_waitingOn {phase : Fin g.n → Phase} {cls : Fin g.n → ρ} {v : Fin g.n} {r : ρ} :
    r ∈ g.waitingOn phase cls v ↔ ∃ d ∈ g.deps v, (phase d).unblocks = false ∧ cls d = r := by
  simp only [waitingOn, List.mem_map, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩; exact ⟨a, h1, h2, h3⟩
  · rintro ⟨a, h1, h2, h3⟩; exact ⟨a, ⟨h1, h2⟩, h3⟩

/-! ### Per-class capacity for the slotted checker -/

variable (m : Nat) (pieces : List (g.Piece m))

/-- Minutes of class `r` placed in slot `s`. -/
def classSlotMinutes (cls : Fin g.n → ρ) (r : ρ) (s : Fin m) : Nat :=
  ((g.slotPieces m pieces s).filter fun p => decide (cls p.task = r)).foldr
    (fun p acc => p.minutes + acc) 0

/-- Capacity per class and slot, over the classes `cs`: no class overfills a
    slot. With one class this is `CapacityOK`. -/
def ClassCapacityOK (cls : Fin g.n → ρ) (cs : List ρ) (cap : ρ → Fin m → Nat) : Prop :=
  ∀ r ∈ cs, ∀ s : Fin m, g.classSlotMinutes m pieces cls r s ≤ cap r s

instance (cls : Fin g.n → ρ) (cs : List ρ) (cap : ρ → Fin m → Nat) :
    Decidable (g.ClassCapacityOK m pieces cls cs cap) := by
  unfold ClassCapacityOK; infer_instance

def classCapacityOKB (cls : Fin g.n → ρ) (cs : List ρ) (cap : ρ → Fin m → Nat) : Bool :=
  decide (g.ClassCapacityOK m pieces cls cs cap)

theorem classCapacityOKB_iff (cls : Fin g.n → ρ) (cs : List ρ) (cap : ρ → Fin m → Nat) :
    g.classCapacityOKB m pieces cls cs cap = true ↔ g.ClassCapacityOK m pieces cls cs cap :=
  decide_eq_true_iff

theorem foldr_minutes_filter_le (ps : List (g.Piece m)) (p : g.Piece m → Bool) :
    (ps.filter p).foldr (fun q acc => q.minutes + acc) 0 ≤
      ps.foldr (fun q acc => q.minutes + acc) 0 := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons q ps ih =>
    simp only [List.filter_cons, List.foldr_cons]
    split <;> (try simp only [List.foldr_cons]) <;> omega

/-- A class never uses more of a slot than the slot holds in total. -/
theorem classSlotMinutes_le_slotMinutes (cls : Fin g.n → ρ) (r : ρ) (s : Fin m) :
    g.classSlotMinutes m pieces cls r s ≤ g.slotMinutes m pieces s :=
  g.foldr_minutes_filter_le m _ _

/-- Slot capacity bounds every class: `CapacityOK` implies the per-class
    predicate with each class given the whole slot. -/
theorem classCapacityOK_of_capacityOK (cls : Fin g.n → ρ) (cs : List ρ) (cap : Fin m → Nat)
    (h : g.CapacityOK m pieces cap) : g.ClassCapacityOK m pieces cls cs (fun _ => cap) :=
  fun _ _ s => Nat.le_trans (g.classSlotMinutes_le_slotMinutes m pieces cls _ s) (h s)

end DAG
end DAGlib
