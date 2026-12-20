/-
  DAGlib.Model.Refine: a vertex that is itself a DAG.

  A hierarchical DAG is a DAG plus a parent forest on the same `Fin n`:
  `parent v = some p` says `v` refines `p`, and `parent_lt` numbers a parent
  before its children. Leaves carry work; a refined vertex is the group of its
  leaves. Nothing here decides how to refine: decomposition is judgement made
  elsewhere, and this module holds it and checks it.

  Derived, all computable and proved against their membership specifications:

    children / isLeaf / leaves   from the parent function (one pass, `childrenTable`)
    ancestorsOrSelf              the chain up to a root; `under_iff_child`,
                                 `anc_total` (two ancestors of one vertex are
                                 comparable) and `children_anc_unique` (a leaf
                                 sits under exactly one child of a group: the
                                 exclusivity half of MECE, by construction)
    leavesUnder                  the leaves of a group
    inheritDeps                  a dependency of a group or of any ancestor is a
                                 dependency of every leaf under it, on every
                                 leaf under the target
    HDAG                         a DAG, a forest, and the certificate that the
                                 inherited relation respects the numbering, so
                                 `flatten` (the leaf DAG, `Core.Sub`) is
                                 acyclic by construction (`flatten_acyclic`)
    hphase                       the phase of a group from its members:
                                 done iff all done (`done_iff_children_done`);
                                 remaining iff some member remains
    hsum                         a group's work is the sum of its members'
                                 (`remaining_eq_sum_children`) and, through the
                                 partition, of its leaves' (`hsum_eq_sum_leaves`)
    HReady                       a group is ready iff some member is
                                 (`ready_iff_some_child_ready`); a leaf is
                                 ready in the hierarchy iff it is ready in the
                                 flat DAG (`flatten_ready_iff`)
    MECE                         the decidable certificate (`meceB_iff`):
                                 every declared group is non-empty and its
                                 members' work covers its estimate within a
                                 tolerance; nothing outside a group has members
    Hier.refine                  substitute a DAG for a vertex, re-indexed
                                 (`refine_preserves_deps_lt`, `refine_parent_lt`)

  No domain noun appears: a task is an index, a group is an index with
  children, and the adapter says what a phase or a subtask is.
-/
import DAGlib.Core.Sub
import DAGlib.Schedule.Resource

namespace DAGlib

/-! ### List sums: three lemmas core lacks -/

theorem sum_map_filter {β : Type} (l : List β) (p : β → Bool) (g : β → Nat) :
    ((l.filter p).map g).sum = (l.map fun x => if p x then g x else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split <;> simp_all

theorem sum_map_comm {β γ : Type} (l₁ : List β) (l₂ : List γ) (h : β → γ → Nat) :
    (l₁.map fun x => (l₂.map fun y => h x y).sum).sum =
      (l₂.map fun y => (l₁.map fun x => h x y).sum).sum := by
  induction l₁ with
  | nil => simp only [List.map_nil, List.sum_nil]; exact (sum_map_zero l₂).symm
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (sum_map_add l₂ (fun y => h a y) (fun y => (l.map fun x => h x y).sum)).symm

/-- Over a duplicate-free list in which at most one element satisfies `P`, the
    indicator sum is the value iff some element does. -/
theorem sum_ite_unique {β : Type} {cs : List β} (hnd : cs.Nodup) (P : β → Prop) [DecidablePred P]
    (huniq : ∀ a ∈ cs, ∀ b ∈ cs, P a → P b → a = b) (x : Nat) :
    (cs.map fun c => if P c then x else 0).sum = if ∃ c ∈ cs, P c then x else 0 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hc : P c
    · have hrest : (cs.map fun c => if P c then x else 0).sum = 0 := by
        rw [ih hnd'.2 fun a ha b hb => huniq a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)]
        rw [if_neg]
        rintro ⟨d, hd, hPd⟩
        exact hnd'.1 (huniq c (List.mem_cons_self ..) d (List.mem_cons_of_mem _ hd) hc hPd ▸ hd)
      rw [if_pos hc, hrest, if_pos ⟨c, List.mem_cons_self .., hc⟩, Nat.add_zero]
    · rw [if_neg hc, Nat.zero_add,
        ih hnd'.2 fun a ha b hb => huniq a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)]
      congr 1
      apply propext
      constructor
      · rintro ⟨d, hd, hPd⟩; exact ⟨d, List.mem_cons_of_mem _ hd, hPd⟩
      · rintro ⟨d, hd, hPd⟩
        rcases List.mem_cons.mp hd with rfl | hd
        · exact absurd hPd hc
        · exact ⟨d, hd, hPd⟩

/-! ### The parent forest -/

/-- A parent forest on `Fin n`: every vertex has at most one parent, numbered
    before it. `children` is carried as a function so that a lookup is O(1)
    (`ofParent` tabulates it once); `mem_children'` ties it to `parent`. -/
structure Forest (n : Nat) where
  parent    : Fin n → Option (Fin n)
  children  : Fin n → List (Fin n)
  parent_lt : ∀ v p, parent v = some p → p < v
  mem_children' : ∀ v w, w ∈ children v ↔ parent w = some v
  children_pairwise' : ∀ v, (children v).Pairwise (· < ·)

namespace Forest

/-! #### Children, in one pass -/

/-- `childrenUpTo parent k`: each vertex's children among the vertices `< k`,
    in index order. `childrenUpTo_spec` is its specification. -/
def childrenUpTo {n : Nat} (parent : Fin n → Option (Fin n)) : Nat → Array (List (Fin n))
  | 0 => Array.replicate n []
  | k + 1 =>
    let a := childrenUpTo parent k
    if h : k < n then
      match parent ⟨k, h⟩ with
      | some p => a.setIfInBounds p.val (a[p.val]?.getD [] ++ [⟨k, h⟩])
      | none => a
    else a

theorem childrenUpTo_spec {n : Nat} (parent : Fin n → Option (Fin n)) : ∀ k,
    (childrenUpTo parent k).size = n ∧
    ∀ p : Fin n, ((childrenUpTo parent k)[p.val]?.getD []).Pairwise (· < ·) ∧
      ∀ w : Fin n, w ∈ (childrenUpTo parent k)[p.val]?.getD [] ↔ (w.val < k ∧ parent w = some p)
  | 0 => ⟨by simp [childrenUpTo], fun p => by
      simp [childrenUpTo, p.isLt]⟩
  | k + 1 => by
    obtain ⟨hs, hv⟩ := childrenUpTo_spec parent k
    simp only [childrenUpTo]
    split
    · rename_i h
      split
      · rename_i p₀ hp₀
        refine ⟨by simp [hs], ?_⟩
        intro p
        rw [Array.getElem?_setIfInBounds]
        by_cases hpp : p₀.val = p.val
        · rw [if_pos hpp, if_pos (by rw [hs]; exact p₀.isLt), Option.getD_some]
          have hp_eq : p₀ = p := Fin.ext hpp
          subst hp_eq
          obtain ⟨hpw, hmem⟩ := hv p₀
          constructor
          · rw [List.pairwise_append]
            refine ⟨hpw, List.pairwise_singleton .., ?_⟩
            intro a ha b hb
            rw [List.mem_singleton] at hb
            subst hb
            exact ((hmem a).mp ha).1
          · intro w
            rw [List.mem_append, List.mem_singleton, hmem]
            constructor
            · rintro (⟨hwk, hw⟩ | rfl)
              · exact ⟨Nat.lt_succ_of_lt hwk, hw⟩
              · exact ⟨Nat.lt_succ_self _, hp₀⟩
            · rintro ⟨hwk, hw⟩
              by_cases hwk' : w.val = k
              · right; exact Fin.ext hwk'
              · left; exact ⟨by omega, hw⟩
        · rw [if_neg hpp]
          obtain ⟨hpw, hmem⟩ := hv p
          refine ⟨hpw, fun w => ?_⟩
          rw [hmem]
          constructor
          · rintro ⟨hwk, hw⟩; exact ⟨Nat.lt_succ_of_lt hwk, hw⟩
          · rintro ⟨hwk, hw⟩
            refine ⟨?_, hw⟩
            by_cases hwk' : w.val = k
            · exfalso
              have hwk'' : w = ⟨k, h⟩ := Fin.ext hwk'
              subst hwk''
              rw [hp₀] at hw
              exact hpp (by cases hw; rfl)
            · omega
      · rename_i hp₀
        refine ⟨hs, fun p => ?_⟩
        obtain ⟨hpw, hmem⟩ := hv p
        refine ⟨hpw, fun w => ?_⟩
        rw [hmem]
        constructor
        · rintro ⟨hwk, hw⟩; exact ⟨Nat.lt_succ_of_lt hwk, hw⟩
        · rintro ⟨hwk, hw⟩
          refine ⟨?_, hw⟩
          by_cases hwk' : w.val = k
          · exfalso
            have hwk'' : w = ⟨k, h⟩ := Fin.ext hwk'
            subst hwk''
            rw [hp₀] at hw
            cases hw
          · omega
    · rename_i h
      refine ⟨hs, fun p => ?_⟩
      obtain ⟨hpw, hmem⟩ := hv p
      refine ⟨hpw, fun w => ?_⟩
      rw [hmem]
      have hwk : w.val < k := by have := w.isLt; omega
      constructor
      · rintro ⟨_, hw⟩; exact ⟨Nat.lt_succ_of_lt hwk, hw⟩
      · rintro ⟨_, hw⟩; exact ⟨hwk, hw⟩

/-- A forest from its parent function and the proof that parents precede
    children; the children table is built once here. -/
def ofParent {n : Nat} (parent : Fin n → Option (Fin n))
    (h : ∀ v p, parent v = some p → p < v) : Forest n :=
  let tab := childrenUpTo parent n
  { parent := parent
    children := fun v => tab[v.val]?.getD []
    parent_lt := h
    mem_children' := fun v w => by
      have := ((childrenUpTo_spec parent n).2 v).2 w
      show w ∈ (childrenUpTo parent n)[v.val]?.getD [] ↔ _
      rw [this]
      exact ⟨fun h => h.2, fun h => ⟨w.isLt, h⟩⟩
    children_pairwise' := fun v => ((childrenUpTo_spec parent n).2 v).1 }

/-- Fail-closed constructor: `none` unless every parent precedes its child. -/
def ofParent? {n : Nat} (parent : Fin n → Option (Fin n)) : Option (Forest n) :=
  if h : ((List.finRange n).all fun v =>
      match parent v with | some p => decide (p < v) | none => true) = true then
    some (ofParent parent fun v p hp => by
      have := List.all_eq_true.mp h v (List.mem_finRange v)
      rw [hp] at this
      exact of_decide_eq_true this)
  else none

/-- The forest with no refinement: every vertex is a leaf. -/
def flat (n : Nat) : Forest n :=
  { parent := fun _ => none, children := fun _ => [], parent_lt := fun _ _ h => (nomatch h),
    mem_children' := fun _ _ => (by simp), children_pairwise' := fun _ => List.Pairwise.nil }

variable {n : Nat} (f : Forest n)

theorem mem_children {v w : Fin n} : w ∈ f.children v ↔ f.parent w = some v :=
  f.mem_children' v w

theorem children_pairwise (v : Fin n) : (f.children v).Pairwise (· < ·) :=
  f.children_pairwise' v

theorem children_nodup (v : Fin n) : (f.children v).Nodup :=
  (f.children_pairwise v).imp fun h => Fin.ne_of_lt h

theorem lt_of_mem_children {v w : Fin n} (h : w ∈ f.children v) : v < w :=
  f.parent_lt w v (f.mem_children.mp h)

/-- A leaf has no children; a refined vertex has some. -/
def isLeaf (v : Fin n) : Bool := (f.children v).isEmpty
def refined (v : Fin n) : Bool := !(f.children v).isEmpty

theorem isLeaf_iff {v : Fin n} : f.isLeaf v = true ↔ f.children v = [] := by
  simp [isLeaf]

theorem refined_iff {v : Fin n} : f.refined v = true ↔ f.children v ≠ [] := by
  simp [refined]

theorem isLeaf_eq_false_iff {v : Fin n} : f.isLeaf v = false ↔ f.children v ≠ [] := by
  simp [isLeaf]

/-- The leaves, in index order. -/
def leaves : List (Fin n) := (List.finRange n).filter f.isLeaf

theorem mem_leaves {v : Fin n} : v ∈ f.leaves ↔ f.isLeaf v = true := by
  simp [leaves, List.mem_filter, List.mem_finRange]

theorem leaves_nodup : f.leaves.Nodup :=
  ((pairwise_lt_finRange n).sublist List.filter_sublist).imp fun h => Fin.ne_of_lt h

/-! #### Ancestors -/

/-- `v`, its parent, its parent's parent, ... up to a root. -/
def ancestorsOrSelf (v : Fin n) : List (Fin n) :=
  v :: (match h : f.parent v with
    | some p => ancestorsOrSelf p
    | none => [])
termination_by v.val
decreasing_by exact f.parent_lt v p h

theorem anc_of_parent {v p : Fin n} (h : f.parent v = some p) :
    f.ancestorsOrSelf v = v :: f.ancestorsOrSelf p := by
  rw [ancestorsOrSelf]
  split
  · rename_i p' hp'; rw [h] at hp'; cases hp'; rfl
  · rename_i hp'; rw [h] at hp'; cases hp'

theorem anc_of_root {v : Fin n} (h : f.parent v = none) : f.ancestorsOrSelf v = [v] := by
  rw [ancestorsOrSelf]
  split
  · rename_i p' hp'; rw [h] at hp'; cases hp'
  · rfl

theorem mem_anc_self (v : Fin n) : v ∈ f.ancestorsOrSelf v := by
  rw [ancestorsOrSelf]; exact List.mem_cons_self ..

theorem mem_anc_iff {t w : Fin n} :
    t ∈ f.ancestorsOrSelf w ↔ t = w ∨ ∃ p, f.parent w = some p ∧ t ∈ f.ancestorsOrSelf p := by
  cases hp : f.parent w with
  | none =>
    rw [f.anc_of_root hp, List.mem_singleton]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨p, hp', _⟩)
      · exact h
      · cases hp'
  | some p =>
    rw [f.anc_of_parent hp, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨p, rfl, h⟩
    · rintro (h | ⟨p', hp', h⟩)
      · exact Or.inl h
      · cases hp'; exact Or.inr h

theorem mem_anc_of_parent {w p : Fin n} (hp : f.parent w = some p) : p ∈ f.ancestorsOrSelf w :=
  f.mem_anc_iff.mpr (Or.inr ⟨p, hp, f.mem_anc_self p⟩)

theorem mem_anc_of_child {v c : Fin n} (hc : c ∈ f.children v) : v ∈ f.ancestorsOrSelf c :=
  f.mem_anc_of_parent (f.mem_children.mp hc)

/-- An ancestor is numbered no later. -/
theorem le_of_mem_anc {w t : Fin n} (h : t ∈ f.ancestorsOrSelf w) : t.val ≤ w.val := by
  rcases f.mem_anc_iff.mp h with rfl | ⟨p, hp, ht⟩
  · exact Nat.le_refl _
  · have h1 := le_of_mem_anc ht
    have h2 : p.val < w.val := f.parent_lt w p hp
    omega
termination_by w.val
decreasing_by exact f.parent_lt w p hp

theorem anc_trans {w t u : Fin n} (h1 : t ∈ f.ancestorsOrSelf w) (h2 : u ∈ f.ancestorsOrSelf t) :
    u ∈ f.ancestorsOrSelf w := by
  rcases f.mem_anc_iff.mp h1 with rfl | ⟨p, hp, ht⟩
  · exact h2
  · exact f.mem_anc_iff.mpr (Or.inr ⟨p, hp, anc_trans ht h2⟩)
termination_by w.val
decreasing_by exact f.parent_lt w p hp

/-- Two ancestors of one vertex lie on one chain. -/
theorem anc_total {w t₁ t₂ : Fin n} (h1 : t₁ ∈ f.ancestorsOrSelf w) (h2 : t₂ ∈ f.ancestorsOrSelf w) :
    t₁ ∈ f.ancestorsOrSelf t₂ ∨ t₂ ∈ f.ancestorsOrSelf t₁ := by
  rcases f.mem_anc_iff.mp h1 with rfl | ⟨p, hp, ht1⟩
  · exact Or.inr h2
  · rcases f.mem_anc_iff.mp h2 with rfl | ⟨p', hp', ht2⟩
    · exact Or.inl h1
    · rw [hp] at hp'; cases hp'
      exact anc_total ht1 ht2
termination_by w.val
decreasing_by exact f.parent_lt w p hp

/-- `v` is above `w` iff `w` is `v` or lies under one of `v`'s children. -/
theorem under_iff_child {v w : Fin n} :
    v ∈ f.ancestorsOrSelf w ↔ w = v ∨ ∃ c ∈ f.children v, c ∈ f.ancestorsOrSelf w := by
  constructor
  · intro h
    rcases f.mem_anc_iff.mp h with rfl | ⟨p, hp, hv⟩
    · exact Or.inl rfl
    · rcases under_iff_child.mp hv with rfl | ⟨c, hc, hcp⟩
      · exact Or.inr ⟨w, f.mem_children.mpr hp, f.mem_anc_self w⟩
      · exact Or.inr ⟨c, hc, f.anc_trans (f.mem_anc_of_parent hp) hcp⟩
  · rintro (rfl | ⟨c, hc, hcw⟩)
    · exact f.mem_anc_self _
    · exact f.anc_trans hcw (f.mem_anc_of_child hc)
termination_by w.val
decreasing_by exact f.parent_lt w p hp

/-- Exclusivity by construction: a vertex lies under at most one child of any
    group. -/
theorem children_anc_unique {v c₁ c₂ l : Fin n} (h1 : c₁ ∈ f.children v) (h2 : c₂ ∈ f.children v)
    (hl1 : c₁ ∈ f.ancestorsOrSelf l) (hl2 : c₂ ∈ f.ancestorsOrSelf l) : c₁ = c₂ := by
  have key : ∀ {a b : Fin n}, a ∈ f.children v → b ∈ f.children v →
      a ∈ f.ancestorsOrSelf b → a = b := by
    intro a b ha hb hab
    rcases f.mem_anc_iff.mp hab with rfl | ⟨p, hp, hap⟩
    · rfl
    · rw [f.mem_children.mp hb] at hp
      cases hp
      have h1 := f.le_of_mem_anc hap
      have h2 : v.val < a.val := f.lt_of_mem_children ha
      omega
  rcases f.anc_total hl1 hl2 with h | h
  · exact key h1 h2 h
  · exact (key h2 h1 h).symm

/-! #### Leaves under a vertex -/

/-- The leaves under `t` (`t` itself when it is a leaf). -/
def leavesUnder (t : Fin n) : List (Fin n) :=
  if f.isLeaf t then [t] else f.leaves.filter fun l => decide (t ∈ f.ancestorsOrSelf l)

theorem mem_leavesUnder {t l : Fin n} :
    l ∈ f.leavesUnder t ↔ f.isLeaf l = true ∧ t ∈ f.ancestorsOrSelf l := by
  unfold leavesUnder
  split
  · rename_i ht
    rw [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨ht, f.mem_anc_self _⟩
    · rintro ⟨_, h⟩
      rcases f.under_iff_child.mp h with rfl | ⟨c, hc, _⟩
      · rfl
      · rw [f.isLeaf_iff.mp ht] at hc; cases hc
  · simp [List.mem_filter, mem_leaves]

theorem leavesUnder_self {t : Fin n} (ht : f.isLeaf t = true) : f.leavesUnder t = [t] := by
  simp [leavesUnder, ht]

theorem leavesUnder_of_refined {t : Fin n} (ht : f.isLeaf t = false) :
    f.leavesUnder t = f.leaves.filter fun l => decide (t ∈ f.ancestorsOrSelf l) := by
  simp [leavesUnder, ht]

theorem isLeaf_of_mem_leavesUnder {t l : Fin n} (h : l ∈ f.leavesUnder t) : f.isLeaf l = true :=
  (f.mem_leavesUnder.mp h).1

theorem le_of_mem_leavesUnder {t l : Fin n} (h : l ∈ f.leavesUnder t) : t.val ≤ l.val :=
  f.le_of_mem_anc (f.mem_leavesUnder.mp h).2

/-- Siblings share no leaf. -/
theorem leavesUnder_sibling_disjoint {v c₁ c₂ l : Fin n} (h1 : c₁ ∈ f.children v)
    (h2 : c₂ ∈ f.children v) (hne : c₁ ≠ c₂) (hl : l ∈ f.leavesUnder c₁) : l ∉ f.leavesUnder c₂ :=
  fun hl2 => hne (f.children_anc_unique h1 h2 (f.mem_leavesUnder.mp hl).2 (f.mem_leavesUnder.mp hl2).2)

/-- A leaf lies under a group iff it lies under one of its children. -/
theorem mem_leavesUnder_iff_child {v l : Fin n} (hv : f.children v ≠ []) :
    l ∈ f.leavesUnder v ↔ ∃ c ∈ f.children v, l ∈ f.leavesUnder c := by
  rw [f.mem_leavesUnder]
  constructor
  · rintro ⟨hl, h⟩
    rcases f.under_iff_child.mp h with rfl | ⟨c, hc, hcl⟩
    · exact absurd (f.isLeaf_iff.mp hl) hv
    · exact ⟨c, hc, f.mem_leavesUnder.mpr ⟨hl, hcl⟩⟩
  · rintro ⟨c, hc, hlc⟩
    obtain ⟨hl, hcl⟩ := f.mem_leavesUnder.mp hlc
    exact ⟨hl, f.under_iff_child.mpr (Or.inr ⟨c, hc, hcl⟩)⟩

/-- The sum over the leaves under `t`, as an indicator sum over all leaves. -/
theorem sum_leavesUnder_eq (t : Fin n) (val : Fin n → Nat) :
    ((f.leavesUnder t).map val).sum =
      (f.leaves.map fun l => if t ∈ f.ancestorsOrSelf l then val l else 0).sum := by
  cases ht : f.isLeaf t with
  | true =>
    rw [f.leavesUnder_self ht]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    -- t is a leaf: the only vertex it is above is itself
    have key : ∀ {x : Fin n}, t ∈ f.ancestorsOrSelf x → x = t := by
      intro x hx
      rcases f.under_iff_child.mp hx with rfl | ⟨c, hc, _⟩
      · rfl
      · rw [f.isLeaf_iff.mp ht] at hc; cases hc
    have hpt : (f.leaves.map fun l => if t ∈ f.ancestorsOrSelf l then val l else 0) =
        (f.leaves.map fun l => if t ∈ f.ancestorsOrSelf l then val t else 0) := by
      apply List.map_congr_left
      intro l _
      by_cases hl : t ∈ f.ancestorsOrSelf l
      · rw [if_pos hl, if_pos hl, key hl]
      · rw [if_neg hl, if_neg hl]
    rw [hpt, sum_ite_unique f.leaves_nodup (fun l => t ∈ f.ancestorsOrSelf l)
      (fun a _ b _ hta htb => by rw [key hta, key htb]) (val t)]
    rw [if_pos ⟨t, f.mem_leaves.mpr ht, f.mem_anc_self t⟩]
  | false =>
    rw [f.leavesUnder_of_refined ht, sum_map_filter]
    congr 1
    apply List.map_congr_left
    intro l _
    simp

end Forest

/-! ### Inherited dependencies and the flat leaf DAG -/

namespace DAG

variable {α : Type} (g : DAG α) (f : Forest g.n)

/-- The dependencies `v` inherits: every dependency of `v` or of any ancestor,
    expanded to the leaves under the target. On a leaf these are exactly the
    edges of the flat DAG. -/
def inheritDeps (v : Fin g.n) : List (Fin g.n) :=
  (f.ancestorsOrSelf v).flatMap fun a => (g.deps a).flatMap f.leavesUnder

theorem mem_inheritDeps {v d : Fin g.n} :
    d ∈ g.inheritDeps f v ↔ ∃ a ∈ f.ancestorsOrSelf v, ∃ t ∈ g.deps a, d ∈ f.leavesUnder t := by
  simp only [inheritDeps, List.mem_flatMap]

theorem isLeaf_of_mem_inheritDeps {v d : Fin g.n} (h : d ∈ g.inheritDeps f v) : f.isLeaf d = true := by
  obtain ⟨_, _, _, _, hd⟩ := (g.mem_inheritDeps f).mp h
  exact f.isLeaf_of_mem_leavesUnder hd

/-- A dependency written on a vertex is inherited by every leaf under it. -/
theorem mem_inheritDeps_of_deps {v t d : Fin g.n} (ht : t ∈ g.deps v) (hd : d ∈ f.leavesUnder t) :
    d ∈ g.inheritDeps f v :=
  (g.mem_inheritDeps f).mpr ⟨v, f.mem_anc_self v, t, ht, hd⟩

/-- Inheritance is monotone down the tree. -/
theorem inheritDeps_mono {v w : Fin g.n} (h : v ∈ f.ancestorsOrSelf w) {d : Fin g.n}
    (hd : d ∈ g.inheritDeps f v) : d ∈ g.inheritDeps f w := by
  obtain ⟨a, ha, t, ht, hdt⟩ := (g.mem_inheritDeps f).mp hd
  exact (g.mem_inheritDeps f).mpr ⟨a, f.anc_trans h ha, t, ht, hdt⟩

end DAG

/-- A DAG with a parent forest: the refinement before its certificate. -/
structure Hier (α : Type) where
  dag    : DAG α
  forest : Forest dag.n

/-- A hierarchical DAG: the certificate that the inherited relation respects
    the numbering, so the leaf DAG is acyclic by construction. `parent_lt` and
    `deps_lt` alone do not give it: a leaf under an earlier group may be
    numbered after a vertex that depends on that group. -/
structure HDAG (α : Type) extends Hier α where
  inherit_lt : ∀ v, ∀ d ∈ dag.inheritDeps forest v, d < v

namespace Hier

variable {α : Type} (r : Hier α)

/-- Certify: `none` unless every inherited dependency precedes its dependant. -/
def check? : Option (HDAG α) :=
  if h : ((List.finRange r.dag.n).all fun v => (r.dag.inheritDeps r.forest v).all fun d => decide (d < v)) = true then
    some { r with inherit_lt := fun v d hd =>
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h v (List.mem_finRange v)) d hd) }
  else none

theorem check?_isSome_iff :
    r.check?.isSome = true ↔ ∀ v, ∀ d ∈ r.dag.inheritDeps r.forest v, d < v := by
  unfold check?
  split
  · rename_i h
    simp only [Option.isSome_some, true_iff]
    intro v d hd
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h v (List.mem_finRange v)) d hd)
  · rename_i h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro hall
    apply h
    rw [List.all_eq_true]
    intro v _
    rw [List.all_eq_true]
    intro d hd
    exact decide_eq_true (hall v d hd)

/-! #### `refine`: substitute a DAG for a vertex -/

/-- Where an old vertex lands once `m` new vertices are inserted after `v`. -/
def shiftIdx (n m : Nat) (v : Fin n) (w : Fin n) : Fin (n + m) :=
  if w.val ≤ v.val then ⟨w.val, by omega⟩ else ⟨w.val + m, by omega⟩

theorem shiftIdx_lt {n m : Nat} {v w w' : Fin n} (h : w < w') :
    shiftIdx n m v w < shiftIdx n m v w' := by
  unfold shiftIdx
  rw [Fin.lt_def] at h ⊢
  split <;> split <;> simp only [] <;> omega

/-- `refine r v sub`: the vertices of `sub` become children of `v`, inserted
    right after `v` (so `v`'s dependants stay after them), keeping the edges of
    `sub` among themselves and every edge of `r`. -/
def refine (v : Fin r.dag.n) (sub : DAG α) : Hier α :=
  let n := r.dag.n
  let m := sub.n
  let ins := shiftIdx n m v
  let nw (i : Fin m) : Fin (n + m) := ⟨v.val + 1 + i.val, by omega⟩
  { dag := {
      n := n + m
      label := fun x =>
        if h1 : x.val ≤ v.val then r.dag.label ⟨x.val, by omega⟩
        else if h2 : x.val ≤ v.val + m then sub.label ⟨x.val - v.val - 1, by omega⟩
        else r.dag.label ⟨x.val - m, by omega⟩
      deps := fun x =>
        if h1 : x.val ≤ v.val then (r.dag.deps ⟨x.val, by omega⟩).map ins
        else if h2 : x.val ≤ v.val + m then (sub.deps ⟨x.val - v.val - 1, by omega⟩).map nw
        else (r.dag.deps ⟨x.val - m, by omega⟩).map ins
      deps_lt := by
        intro x d hd
        split at hd
        · rename_i h1
          obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
          have h3 : d'.val < x.val := r.dag.deps_lt _ d' hd'
          rw [Fin.lt_def]
          simp only [ins, shiftIdx]
          split <;> (try dsimp only) <;> omega
        · split at hd
          · rename_i h1 h2
            obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
            have h3 : d'.val < x.val - v.val - 1 := sub.deps_lt _ d' hd'
            rw [Fin.lt_def]
            simp only [nw]
            omega
          · rename_i h1 h2
            obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
            have h3 : d'.val < x.val - m := r.dag.deps_lt _ d' hd'
            rw [Fin.lt_def]
            simp only [ins, shiftIdx]
            split <;> (try dsimp only) <;> omega }
    forest := Forest.ofParent
      (fun x =>
        if h1 : x.val ≤ v.val then (r.forest.parent ⟨x.val, by omega⟩).map ins
        else if h2 : x.val ≤ v.val + m then some (ins v)
        else (r.forest.parent ⟨x.val - m, by have hx : x.val < n + m := x.isLt; omega⟩).map ins)
      (by
        intro x p hp
        dsimp only at hp
        split at hp
        · rename_i h1
          obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hp
          have h3 : p'.val < x.val := r.forest.parent_lt _ p' hp'
          rw [Fin.lt_def]
          simp only [ins, shiftIdx]
          split <;> (try dsimp only) <;> omega
        · split at hp
          · rename_i h1 h2
            cases hp
            rw [Fin.lt_def]
            simp only [ins, shiftIdx]
            split <;> (try dsimp only) <;> omega
          · rename_i h1 h2
            obtain ⟨p', hp', rfl⟩ := Option.map_eq_some_iff.mp hp
            have h3 : p'.val < x.val - m := r.forest.parent_lt _ p' hp'
            rw [Fin.lt_def]
            simp only [ins, shiftIdx]
            split <;> (try dsimp only) <;> omega) }

/-- The refined graph is a DAG: every edge points to an earlier vertex. -/
theorem refine_preserves_deps_lt (v : Fin r.dag.n) (sub : DAG α) :
    ∀ x, ∀ d ∈ (r.refine v sub).dag.deps x, d < x :=
  (r.refine v sub).dag.deps_lt

/-- ...and its forest is a forest: every parent precedes its child. -/
theorem refine_parent_lt (v : Fin r.dag.n) (sub : DAG α) :
    ∀ x p, (r.refine v sub).forest.parent x = some p → p < x :=
  (r.refine v sub).forest.parent_lt

@[simp] theorem refine_n (v : Fin r.dag.n) (sub : DAG α) : (r.refine v sub).dag.n = r.dag.n + sub.n := rfl

/-- The new vertices are the children of `v`. -/
theorem refine_parent_new (v : Fin r.dag.n) (sub : DAG α) (i : Fin sub.n) :
    (r.refine v sub).forest.parent ⟨v.val + 1 + i.val, by show _ < r.dag.n + sub.n; omega⟩ =
      some (shiftIdx r.dag.n sub.n v v) := by
  simp only [refine, Forest.ofParent]
  rw [dif_neg (by omega), dif_pos (by omega)]

end Hier

namespace HDAG

variable {α : Type} (h : HDAG α)

/-- The same vertices with the inherited dependencies as edges. -/
def inherit : DAG α :=
  { h.dag with deps := h.dag.inheritDeps h.forest, deps_lt := h.inherit_lt }

/-- The flat leaf DAG: the leaves, with the inherited dependencies. -/
def flatten : DAG α := h.inherit.sub h.forest.isLeaf

/-- Acyclic by construction: `flatten` is a `DAG`. -/
theorem flatten_acyclic (i : Fin h.flatten.n) : ¬ h.flatten.Reach i i :=
  DAG.acyclic _ i

/-- The leaves in flat order. -/
def leafAt (i : Fin h.flatten.n) : Fin h.dag.n := (h.inherit.kept h.forest.isLeaf)[i.val]'i.isLt

theorem leafAt_isLeaf (i : Fin h.flatten.n) : h.forest.isLeaf (h.leafAt i) = true :=
  h.inherit.mem_kept.mp (List.getElem_mem _)

theorem mem_flatten_deps {i j : Fin h.flatten.n} :
    j ∈ h.flatten.deps i ↔ h.leafAt j ∈ h.dag.inheritDeps h.forest (h.leafAt i) :=
  h.inherit.mem_sub_deps

/-- Lift a function on vertices to the flat DAG. -/
def onLeaves {β : Type} (fn : Fin h.dag.n → β) : Fin h.flatten.n → β := fun i => fn (h.leafAt i)

/-- The leaves under `v`, as a predicate on the flat DAG. -/
def under (v : Fin h.dag.n) : Fin h.flatten.n → Bool := fun i => decide (v ∈ h.forest.ancestorsOrSelf (h.leafAt i))

/-- The flat sub-DAG of the leaves under `v`: what the group takes on its own. -/
def subUnder (v : Fin h.dag.n) : DAG α := h.flatten.sub (h.under v)

/-- A group's own makespan never exceeds the plan's. -/
theorem subUnder_makespan_le (v : Fin h.dag.n) (dur : Fin h.dag.n → Nat) :
    (h.subUnder v).makespan (fun j => h.onLeaves dur ((h.flatten.kept (h.under v))[j.val]'j.isLt)) ≤
      h.flatten.makespan (h.onLeaves dur) :=
  h.flatten.sub_makespan_le (h.under v) (h.onLeaves dur)

end HDAG

/-! ### Phase, work and readiness of a group -/

namespace Phase

/-- The phase of a group from its members' phases (for a non-empty list):
    done iff all done; with no remaining work otherwise, parked if any member
    is parked and dropped if not; with remaining work, active if any member
    has begun (active or done), pending otherwise. -/
def combine (ps : List Phase) : Phase :=
  if ps.all (· == .done) then .done
  else if ps.all (fun p => !p.remaining) then (if ps.any (· == .parked) then .parked else .dropped)
  else if ps.any (fun p => p == .active || p == .done) then .active
  else .pending

theorem combine_done_iff {ps : List Phase} (h : ps ≠ []) :
    combine ps = .done ↔ ∀ p ∈ ps, p = .done := by
  unfold combine
  by_cases hall : ps.all (· == .done) = true
  · rw [if_pos hall]; simp only [true_iff]
    intro p hp; simpa using List.all_eq_true.mp hall p hp
  · rw [if_neg hall]
    constructor
    · intro hc; exfalso
      split at hc
      · split at hc <;> cases hc
      · split at hc <;> cases hc
    · intro hp; exact absurd (List.all_eq_true.mpr fun p hp' => by simp [hp p hp']) hall

theorem combine_remaining_iff {ps : List Phase} (h : ps ≠ []) :
    (combine ps).remaining = true ↔ ∃ p ∈ ps, p.remaining = true := by
  unfold combine
  by_cases hall : ps.all (· == .done) = true
  · rw [if_pos hall]
    constructor
    · intro hr; exact absurd hr (by decide)
    · rintro ⟨p, hp, hr⟩
      have := List.all_eq_true.mp hall p hp
      rw [beq_iff_eq] at this; subst this; exact absurd hr (by decide)
  · rw [if_neg hall]
    by_cases hclosed : ps.all (fun p => !p.remaining) = true
    · rw [if_pos hclosed]
      have : ∀ p ∈ ps, p.remaining = false := fun p hp => by
        have := List.all_eq_true.mp hclosed p hp; simpa using this
      constructor
      · intro hc; exfalso; split at hc <;> simp [Phase.remaining] at hc
      · rintro ⟨p, hp, hr⟩; rw [this p hp] at hr; cases hr
    · rw [if_neg hclosed]
      have hex : ∃ p ∈ ps, p.remaining = true := Classical.byContradiction fun hno =>
        hclosed (List.all_eq_true.mpr fun p hp => by
          cases hr : p.remaining with
          | true => exact absurd ⟨p, hp, hr⟩ hno
          | false => simp)
      constructor
      · intro _; exact hex
      · intro _; split <;> rfl

theorem combine_parked_iff {ps : List Phase} (h : ps ≠ []) :
    combine ps = .parked ↔ (∀ p ∈ ps, p.remaining = false) ∧ ∃ p ∈ ps, p = .parked := by
  unfold combine
  by_cases hall : ps.all (· == .done) = true
  · rw [if_pos hall]
    simp only [reduceCtorEq, false_iff, not_and, not_exists]
    intro _ p hp hpp
    have := List.all_eq_true.mp hall p hp
    rw [hpp] at this; cases this
  · rw [if_neg hall]
    by_cases hclosed : ps.all (fun p => !p.remaining) = true
    · rw [if_pos hclosed]
      have hc : ∀ p ∈ ps, p.remaining = false := fun p hp => by
        have := List.all_eq_true.mp hclosed p hp; simpa using this
      by_cases hany : ps.any (· == .parked) = true
      · rw [if_pos hany]
        simp only [true_iff]
        refine ⟨hc, ?_⟩
        obtain ⟨p, hp, hpp⟩ := List.any_eq_true.mp hany
        exact ⟨p, hp, by simpa using hpp⟩
      · rw [if_neg hany]
        simp only [reduceCtorEq, false_iff, not_and, not_exists]
        intro _ p hp hpp
        exact hany (List.any_eq_true.mpr ⟨p, hp, by simp [hpp]⟩)
    · rw [if_neg hclosed]
      constructor
      · intro hc; exfalso; split at hc <;> cases hc
      · rintro ⟨hc, _⟩
        exact absurd (List.all_eq_true.mpr fun p hp => by simp [hc p hp]) hclosed

theorem combine_dropped_iff {ps : List Phase} (h : ps ≠ []) :
    combine ps = .dropped ↔
      (∀ p ∈ ps, p.remaining = false) ∧ (∀ p ∈ ps, p ≠ .parked) ∧ ¬ ∀ p ∈ ps, p = .done := by
  unfold combine
  by_cases hall : ps.all (· == .done) = true
  · rw [if_pos hall]
    simp only [reduceCtorEq, false_iff, not_and]
    intro _ _ hnd
    exact hnd fun p hp => by have := List.all_eq_true.mp hall p hp; simpa using this
  · rw [if_neg hall]
    have hnotall : ¬ ∀ p ∈ ps, p = .done := fun hp =>
      hall (List.all_eq_true.mpr fun p hp' => by simp [hp p hp'])
    by_cases hclosed : ps.all (fun p => !p.remaining) = true
    · rw [if_pos hclosed]
      have hc : ∀ p ∈ ps, p.remaining = false := fun p hp => by
        have := List.all_eq_true.mp hclosed p hp; simpa using this
      by_cases hany : ps.any (· == .parked) = true
      · rw [if_pos hany]
        simp only [reduceCtorEq, false_iff, not_and]
        intro _ hnp
        obtain ⟨p, hp, hpp⟩ := List.any_eq_true.mp hany
        exact absurd (by simpa using hpp) (hnp p hp)
      · rw [if_neg hany]
        simp only [true_iff]
        refine ⟨hc, fun p hp hpp => hany (List.any_eq_true.mpr ⟨p, hp, by simp [hpp]⟩), hnotall⟩
    · rw [if_neg hclosed]
      constructor
      · intro hc; exfalso; split at hc <;> cases hc
      · rintro ⟨hc, _, _⟩
        exact absurd (List.all_eq_true.mpr fun p hp => by simp [hc p hp]) hclosed

/-- All members parked or dropped: the group is parked or dropped. -/
theorem combine_closed_of_all {ps : List Phase} (h : ps ≠ [])
    (hall : ∀ p ∈ ps, p = .parked ∨ p = .dropped) :
    combine ps = .parked ∨ combine ps = .dropped := by
  have hc : ∀ p ∈ ps, p.remaining = false := fun p hp => by
    rcases hall p hp with rfl | rfl <;> rfl
  by_cases hp : ∃ p ∈ ps, p = .parked
  · exact Or.inl ((combine_parked_iff h).mpr ⟨hc, hp⟩)
  · refine Or.inr ((combine_dropped_iff h).mpr ⟨hc, fun p hpp hpk => hp ⟨p, hpp, hpk⟩, fun hd => ?_⟩)
    obtain ⟨p, hpp⟩ := List.exists_mem_of_ne_nil ps h
    rcases hall p hpp with hpk | hpk <;> rw [hd p hpp] at hpk <;> cases hpk

end Phase

namespace Forest

variable {n : Nat} (f : Forest n)

/-- The phase of every vertex: a leaf's own, a group's from its members. -/
def hphase (leaf : Fin n → Phase) (v : Fin n) : Phase :=
  match hc : f.children v with
  | [] => leaf v
  | c :: cs => Phase.combine ((c :: cs).attach.map fun ⟨w, hw⟩ => hphase leaf w)
termination_by n - v.val
decreasing_by
  have h1 : v < w := f.lt_of_mem_children (hc ▸ hw)
  rw [Fin.lt_def] at h1
  have := w.isLt
  omega

theorem hphase_leaf (leaf : Fin n → Phase) {v : Fin n} (hc : f.children v = []) :
    f.hphase leaf v = leaf v := by
  rw [hphase]; split
  · rfl
  · rename_i c cs hc'; rw [hc] at hc'; cases hc'

theorem hphase_refined (leaf : Fin n → Phase) {v : Fin n} (hc : f.children v ≠ []) :
    f.hphase leaf v = Phase.combine ((f.children v).map (f.hphase leaf)) := by
  rw [hphase]; split
  · rename_i hc'; exact absurd hc' hc
  · rename_i c cs hc'
    rw [hc']
    congr 1
    simp

/-- A group is done iff every member is. -/
theorem done_iff_children_done (leaf : Fin n → Phase) {v : Fin n} (hc : f.children v ≠ []) :
    f.hphase leaf v = .done ↔ ∀ c ∈ f.children v, f.hphase leaf c = .done := by
  rw [f.hphase_refined leaf hc, Phase.combine_done_iff (by simpa using hc)]
  simp [List.mem_map]

/-- A group has remaining work iff some member has. -/
theorem remaining_iff_some_child_remaining (leaf : Fin n → Phase) {v : Fin n} (hc : f.children v ≠ []) :
    (f.hphase leaf v).remaining = true ↔ ∃ c ∈ f.children v, (f.hphase leaf c).remaining = true := by
  rw [f.hphase_refined leaf hc, Phase.combine_remaining_iff (by simpa using hc)]
  constructor
  · rintro ⟨p, hp, hr⟩
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hp
    exact ⟨c, hc', hr⟩
  · rintro ⟨c, hc', hr⟩
    exact ⟨_, List.mem_map.mpr ⟨c, hc', rfl⟩, hr⟩

/-- A group all of whose members are parked or dropped is parked or dropped. -/
theorem closed_of_children_closed (leaf : Fin n → Phase) {v : Fin n} (hc : f.children v ≠ [])
    (hall : ∀ c ∈ f.children v, f.hphase leaf c = .parked ∨ f.hphase leaf c = .dropped) :
    f.hphase leaf v = .parked ∨ f.hphase leaf v = .dropped := by
  rw [f.hphase_refined leaf hc]
  apply Phase.combine_closed_of_all (by simpa using hc)
  intro p hp
  obtain ⟨c, hcv, rfl⟩ := List.mem_map.mp hp
  exact hall c hcv

/-- A quantity summed up the tree: a leaf's own value, a group's the sum of
    its members'. With `phasedDur` this is remaining work; with the estimate,
    total work. -/
def hsum (val : Fin n → Nat) (v : Fin n) : Nat :=
  match hc : f.children v with
  | [] => val v
  | c :: cs => ((c :: cs).attach.map fun ⟨w, hw⟩ => hsum val w).sum
termination_by n - v.val
decreasing_by
  have h1 : v < w := f.lt_of_mem_children (hc ▸ hw)
  rw [Fin.lt_def] at h1
  have := w.isLt
  omega

theorem hsum_leaf (val : Fin n → Nat) {v : Fin n} (hc : f.children v = []) :
    f.hsum val v = val v := by
  rw [hsum]; split
  · rfl
  · rename_i c cs hc'; rw [hc] at hc'; cases hc'

/-- A group's work is the sum of its members' work. -/
theorem remaining_eq_sum_children (val : Fin n → Nat) {v : Fin n} (hc : f.children v ≠ []) :
    f.hsum val v = ((f.children v).map (f.hsum val)).sum := by
  rw [hsum]; split
  · rename_i hc'; exact absurd hc' hc
  · rename_i c cs hc'
    rw [hc']
    congr 1
    simp

/-- ...and, through the partition of its leaves among its members, the sum
    over the leaves under it. -/
theorem hsum_eq_sum_leaves (val : Fin n → Nat) (v : Fin n) :
    f.hsum val v = ((f.leavesUnder v).map val).sum := by
  cases hc : f.children v with
  | nil =>
    rw [f.hsum_leaf val hc, f.leavesUnder_self (f.isLeaf_iff.mpr hc)]
    simp
  | cons c cs =>
    have hne : f.children v ≠ [] := by rw [hc]; simp
    rw [f.remaining_eq_sum_children val hne, f.sum_leavesUnder_eq]
    have hleaf : f.isLeaf v = false := f.isLeaf_eq_false_iff.mpr hne
    -- each member's sum, as an indicator sum over all leaves
    have step : ∀ w ∈ f.children v, f.hsum val w =
        (f.leaves.map fun l => if w ∈ f.ancestorsOrSelf l then val l else 0).sum := by
      intro w hw
      rw [hsum_eq_sum_leaves val w, f.sum_leavesUnder_eq]
    rw [List.map_congr_left step, sum_map_comm]
    congr 1
    apply List.map_congr_left
    intro l hl
    have hll : f.isLeaf l = true := f.mem_leaves.mp hl
    rw [sum_ite_unique (f.children_nodup v) (fun c => c ∈ f.ancestorsOrSelf l)
      (fun a ha b hb hal hbl => f.children_anc_unique ha hb hal hbl) (val l)]
    by_cases hv : v ∈ f.ancestorsOrSelf l
    · rw [if_pos hv, if_pos]
      rcases f.under_iff_child.mp hv with hlv | hex
      · exact absurd (f.isLeaf_iff.mp (hlv ▸ hll)) hne
      · exact hex
    · rw [if_neg hv, if_neg]
      intro hex
      exact hv (f.under_iff_child.mpr (Or.inr hex))
termination_by n - v.val
decreasing_by
  have h1 : v < w := f.lt_of_mem_children hw
  rw [Fin.lt_def] at h1
  have := w.isLt
  omega

/-- Held by itself or by an ancestor. -/
def hheld (held : Fin n → Bool) (v : Fin n) : Bool := (f.ancestorsOrSelf v).any held

theorem hheld_of_held {held : Fin n → Bool} {v : Fin n} (h : held v = true) : f.hheld held v = true :=
  List.any_eq_true.mpr ⟨v, f.mem_anc_self v, h⟩

theorem hheld_mono {held : Fin n → Bool} {v w : Fin n} (h : v ∈ f.ancestorsOrSelf w)
    (hv : f.hheld held v = true) : f.hheld held w = true := by
  obtain ⟨a, ha, hha⟩ := List.any_eq_true.mp hv
  exact List.any_eq_true.mpr ⟨a, f.anc_trans h ha, hha⟩

end Forest

namespace DAG

variable {α : Type} (g : DAG α) (f : Forest g.n)

/-- A leaf is ready with its inherited dependencies: remaining work, not held
    (by itself or an ancestor), every inherited dependency done. -/
def LeafReady (phase : Fin g.n → Phase) (held : Fin g.n → Bool) (l : Fin g.n) : Prop :=
  f.isLeaf l = true ∧ (phase l).remaining = true ∧ f.hheld held l = false ∧
    ∀ d ∈ g.inheritDeps f l, (phase d).unblocks = true

def leafReadyB (phase : Fin g.n → Phase) (held : Fin g.n → Bool) (l : Fin g.n) : Bool :=
  f.isLeaf l && (phase l).remaining && !f.hheld held l &&
    (g.inheritDeps f l).all fun d => (phase d).unblocks

theorem leafReadyB_iff (phase : Fin g.n → Phase) (held : Fin g.n → Bool) (l : Fin g.n) :
    g.leafReadyB f phase held l = true ↔ g.LeafReady f phase held l := by
  simp [leafReadyB, LeafReady, List.all_eq_true, and_assoc]

/-- A vertex is ready iff some leaf under it is. -/
def HReady (phase : Fin g.n → Phase) (held : Fin g.n → Bool) (v : Fin g.n) : Prop :=
  ∃ l ∈ f.leavesUnder v, g.LeafReady f phase held l

def hreadyB (phase : Fin g.n → Phase) (held : Fin g.n → Bool) (v : Fin g.n) : Bool :=
  (f.leavesUnder v).any (g.leafReadyB f phase held)

theorem hreadyB_iff (phase : Fin g.n → Phase) (held : Fin g.n → Bool) (v : Fin g.n) :
    g.hreadyB f phase held v = true ↔ g.HReady f phase held v := by
  simp [hreadyB, HReady, List.any_eq_true, leafReadyB_iff]

/-- On a leaf, hierarchical readiness is leaf readiness. -/
theorem hready_leaf {phase : Fin g.n → Phase} {held : Fin g.n → Bool} {v : Fin g.n}
    (hv : f.isLeaf v = true) : g.HReady f phase held v ↔ g.LeafReady f phase held v := by
  unfold HReady
  rw [f.leavesUnder_self hv]
  simp

/-- A group is ready iff some member is. -/
theorem ready_iff_some_child_ready {phase : Fin g.n → Phase} {held : Fin g.n → Bool} {v : Fin g.n}
    (hc : f.children v ≠ []) :
    g.HReady f phase held v ↔ ∃ c ∈ f.children v, g.HReady f phase held c := by
  unfold HReady
  constructor
  · rintro ⟨l, hl, hr⟩
    obtain ⟨c, hc', hlc⟩ := (f.mem_leavesUnder_iff_child hc).mp hl
    exact ⟨c, hc', l, hlc, hr⟩
  · rintro ⟨c, hc', l, hlc, hr⟩
    exact ⟨l, (f.mem_leavesUnder_iff_child hc).mpr ⟨c, hc', hlc⟩, hr⟩

/-- A held vertex holds everything under it: no leaf under it is ready. -/
theorem not_hready_of_held {phase : Fin g.n → Phase} {held : Fin g.n → Bool} {v : Fin g.n}
    (hv : held v = true) : ¬ g.HReady f phase held v := by
  rintro ⟨l, hl, _, _, hh, _⟩
  have := f.hheld_mono (f.mem_leavesUnder.mp hl).2 (f.hheld_of_held hv)
  rw [hh] at this; cases this

/-- The MECE certificate at one vertex, for a declared grouping `group`: a
    declared group is non-empty and its members' work covers its estimate
    within `tol`; an undeclared vertex has no members. -/
def MECEAt (group : Fin g.n → Bool) (estimate : Fin g.n → Option Nat) (val : Fin g.n → Nat)
    (tol : Nat) (v : Fin g.n) : Prop :=
  (group v = true → f.children v ≠ [] ∧ ∀ e ∈ estimate v, e ≤ f.hsum val v + tol) ∧
  (group v = false → f.children v = [])

def meceAtB (group : Fin g.n → Bool) (estimate : Fin g.n → Option Nat) (val : Fin g.n → Nat)
    (tol : Nat) (v : Fin g.n) : Bool :=
  (!group v || (!(f.children v).isEmpty &&
    (match estimate v with | none => true | some e => decide (e ≤ f.hsum val v + tol)))) &&
  (group v || (f.children v).isEmpty)

theorem meceAtB_iff (group : Fin g.n → Bool) (estimate : Fin g.n → Option Nat) (val : Fin g.n → Nat)
    (tol : Nat) (v : Fin g.n) :
    g.meceAtB f group estimate val tol v = true ↔ g.MECEAt f group estimate val tol v := by
  unfold meceAtB MECEAt
  cases estimate v <;> cases hg : group v <;> simp

/-- MECE: mutually exclusive (by construction: `children_anc_unique`),
    collectively exhaustive within tolerance, and no empty group. -/
def MECE (group : Fin g.n → Bool) (estimate : Fin g.n → Option Nat) (val : Fin g.n → Nat)
    (tol : Nat) : Prop :=
  ∀ v, g.MECEAt f group estimate val tol v

def meceB (group : Fin g.n → Bool) (estimate : Fin g.n → Option Nat) (val : Fin g.n → Nat)
    (tol : Nat) : Bool :=
  (List.finRange g.n).all (g.meceAtB f group estimate val tol)

theorem meceB_iff (group : Fin g.n → Bool) (estimate : Fin g.n → Option Nat) (val : Fin g.n → Nat)
    (tol : Nat) : g.meceB f group estimate val tol = true ↔ g.MECE f group estimate val tol := by
  simp [meceB, MECE, List.all_eq_true, meceAtB_iff]

/-- The coverage gap: how far the members' work falls short of the estimate. -/
def coverageGap (estimate : Fin g.n → Option Nat) (val : Fin g.n → Nat) (v : Fin g.n) : Nat :=
  match estimate v with
  | none => 0
  | some e => e - f.hsum val v

theorem coverageGap_le_tol_of_mece {group : Fin g.n → Bool} {estimate : Fin g.n → Option Nat}
    {val : Fin g.n → Nat} {tol : Nat} (h : g.MECE f group estimate val tol) {v : Fin g.n}
    (hg : group v = true) : g.coverageGap f estimate val v ≤ tol := by
  unfold coverageGap
  cases he : estimate v with
  | none => exact Nat.zero_le _
  | some e =>
    have := ((h v).1 hg).2 e (by rw [he]; rfl)
    show e - f.hsum val v ≤ tol
    omega

end DAG

namespace HDAG

variable {α : Type} (h : HDAG α)

/-- A leaf is ready in the flat DAG (phase and hold read through `leafAt`)
    iff it is ready in the hierarchy. -/
theorem flatten_ready_iff (phase : Fin h.dag.n → Phase) (held : Fin h.dag.n → Bool)
    (i : Fin h.flatten.n) :
    h.flatten.Ready (h.onLeaves phase) (h.onLeaves (h.forest.hheld held)) i ↔
      h.dag.LeafReady h.forest phase held (h.leafAt i) := by
  unfold DAG.Ready DAG.LeafReady onLeaves
  constructor
  · rintro ⟨hr, hh, hd⟩
    refine ⟨h.leafAt_isLeaf i, hr, hh, ?_⟩
    intro d hd'
    have hdl : h.forest.isLeaf d = true := h.dag.isLeaf_of_mem_inheritDeps h.forest hd'
    have hsome := h.inherit.subIdx_isSome (keep := h.forest.isLeaf) hdl
    cases hs : h.inherit.subIdx h.forest.isLeaf d with
    | none => rw [hs] at hsome; cases hsome
    | some j =>
      have hj : (h.inherit.kept h.forest.isLeaf)[j] = d := h.inherit.subIdx_spec hs
      have hmem : j ∈ h.flatten.deps i := h.mem_flatten_deps.mpr (by
        show (h.inherit.kept h.forest.isLeaf)[j] ∈ _
        rw [hj]; exact hd')
      have := hd j hmem
      show (phase d).unblocks = true
      rw [← hj]; exact this
  · rintro ⟨_, hr, hh, hd⟩
    refine ⟨hr, hh, ?_⟩
    intro j hj
    exact hd _ (h.mem_flatten_deps.mp hj)

end HDAG

end DAGlib
