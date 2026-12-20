/-
  DAGlib.Causal.Criteria: the back-door and front-door criteria and a smallest
  adjustment set, each decided by a procedure proved equal to its definition.

  Definitions follow Pearl, Causality (2nd ed. 2009), §3.3, in the standard
  mutilated-graph form: "Z blocks every path between X and Y that contains an
  arrow into X" is "Z d-separates X and Y once X's outgoing arrows are cut"
  (written `g.cut M`: every arrow leaving a member of M removed). The cut form
  is used because it is also correct for trails that revisit a vertex, where
  "path with an arrow into X" is not.
-/
import DAGlib.Causal.DSep

namespace DAGlib
namespace DAG

variable {α : Type} (g : DAG α)

/-- `g` with every arrow leaving a member of `M` removed. Same vertices. -/
def cut (M : Fin g.n → Bool) : DAG α where
  n := g.n
  label := g.label
  deps := fun v => (g.deps v).filter (fun d => !M d)
  deps_lt := fun v d hd => g.deps_lt v d (List.mem_filter.mp hd).1

/-- The singleton `{x}` as a conditioning set. -/
def single (x : Fin g.n) : Fin g.n → Bool := fun v => decide (v = x)

/-! ### Back door -/

/-- Pearl's back-door criterion for `Z` relative to `(x, y)`: (i) no member of
    `Z` descends from `x` (nor is `x`); (ii) `Z` blocks every back-door path, i.e.
    d-separates `x` and `y` once `x`'s outgoing arrows are cut. When it holds,
    P(y | do(x)) = Σ_z P(y | x, z) P(z). -/
def BackDoor (x y : Fin g.n) (Z : Fin g.n → Bool) : Prop :=
  (∀ d, Z d = true → ¬ g.ReachRefl d x) ∧ (g.cut (g.single x)).DSep Z x y

def backDoorB (x y : Fin g.n) (Z : Fin g.n → Bool) : Bool :=
  (g.descendants x).all (fun d => !Z d) && (g.cut (g.single x)).dsepB Z x y

theorem backDoorB_iff {x y : Fin g.n} {Z : Fin g.n → Bool} :
    g.backDoorB x y Z = true ↔ g.BackDoor x y Z := by
  unfold backDoorB BackDoor
  erw [Bool.and_eq_true, DAG.dsepB_iff, List.all_eq_true]
  simp only [mem_descendants, Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun d hz hr => by simp [h1 d hr] at hz, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun d hr => ?_, h2⟩
    cases hz : Z d
    · rfl
    · exact absurd hr (h1 d hz)

instance (x y : Fin g.n) (Z : Fin g.n → Bool) : Decidable (g.BackDoor x y Z) :=
  decidable_of_iff _ g.backDoorB_iff

/-! ### Directed paths avoiding a set -/

/-- A directed path `x → … → y` none of whose interior vertices is in `M`. -/
inductive PathAvoiding (M : Fin g.n → Bool) (x : Fin g.n) : Fin g.n → Prop where
  | edge {c : Fin g.n} : g.Edge x c → PathAvoiding M x c
  | step {a c : Fin g.n} : PathAvoiding M x a → M a = false → g.Edge a c → PathAvoiding M x c

def avoidReach (M : Fin g.n → Bool) (x : Fin g.n) : List (Fin g.n) :=
  Causal.closure g.verts (fun c => decide (g.Edge x c)) (fun a c => !M a && decide (g.Edge a c))

theorem mem_avoidReach {M : Fin g.n → Bool} {x y : Fin g.n} :
    y ∈ g.avoidReach M x ↔ g.PathAvoiding M x y := by
  unfold avoidReach
  rw [Causal.mem_closure_iff g.mem_verts]
  constructor
  · intro h
    induction h with
    | base hs => exact .edge (of_decide_eq_true hs)
    | next _ hst ih =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hst
      exact .step ih hst.1 hst.2
  · intro h
    induction h with
    | edge he => exact .base (decide_eq_true he)
    | step _ hm he ih => exact .next ih (by simp [hm, he])

instance (M : Fin g.n → Bool) (x y : Fin g.n) : Decidable (g.PathAvoiding M x y) :=
  decidable_of_iff _ g.mem_avoidReach

/-! ### Front door -/

/-- Pearl's front-door criterion for `M` relative to `(x, y)`: (i) `M` intercepts
    every directed path from `x` to `y`; (ii) no unblocked back-door path from
    `x` to any member of `M`; (iii) every back-door path from `M` to `y` is
    blocked by `{x}`. When it holds, the effect of `x` on `y` is identified even
    with an unmeasured common cause of `x` and `y`. -/
def FrontDoor (x y : Fin g.n) (M : Fin g.n → Bool) : Prop :=
  ¬ g.PathAvoiding M x y ∧
  (∀ m, M m = true → (g.cut (g.single x)).DSep (fun _ => false) x m) ∧
  (∀ m, M m = true → (g.cut M).DSep (g.single x) m y)

def frontDoorB (x y : Fin g.n) (M : Fin g.n → Bool) : Bool :=
  !decide (y ∈ g.avoidReach M x) &&
  g.verts.all (fun m => !M m || (g.cut (g.single x)).dsepB (fun _ => false) x m) &&
  g.verts.all (fun m => !M m || (g.cut M).dsepB (g.single x) m y)

theorem frontDoorB_iff {x y : Fin g.n} {M : Fin g.n → Bool} :
    g.frontDoorB x y M = true ↔ g.FrontDoor x y M := by
  unfold frontDoorB FrontDoor
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, mem_avoidReach,
    List.all_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun m hm => ?_, fun m hm => ?_⟩
    · rcases h2 m (g.mem_verts m) with h | h
      · simp [hm] at h
      · exact (DAG.dsepB_iff (g := _)).mp h
    · rcases h3 m (g.mem_verts m) with h | h
      · simp [hm] at h
      · exact (DAG.dsepB_iff (g := _)).mp h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun m _ => ?_⟩, fun m _ => ?_⟩
    · cases hm : M m
      · exact Or.inl rfl
      · exact Or.inr ((DAG.dsepB_iff (g := _)).mpr (h2 m hm))
    · cases hm : M m
      · exact Or.inl rfl
      · exact Or.inr ((DAG.dsepB_iff (g := _)).mpr (h3 m hm))

instance (x y : Fin g.n) (M : Fin g.n → Bool) : Decidable (g.FrontDoor x y M) :=
  decidable_of_iff _ g.frontDoorB_iff

/-! ### Smallest adjustment set -/

/-- Every sublist (as a set of chosen elements, order kept). -/
def powerset {β : Type} : List β → List (List β)
  | [] => [[]]
  | a :: l => powerset l ++ (powerset l).map (a :: ·)

theorem filter_mem_powerset {β : Type} (p : β → Bool) : ∀ l : List β, l.filter p ∈ powerset l
  | [] => by simp [powerset]
  | a :: l => by
    unfold powerset
    rw [List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, filter_mem_powerset p l, rfl⟩)
    · exact List.mem_append_left _ (filter_mem_powerset p l)

theorem sub_of_mem_powerset {β : Type} : ∀ {l S : List β}, S ∈ powerset l → ∀ v ∈ S, v ∈ l
  | [], S, h, v, hv => by simp [powerset] at h; subst h; simp at hv
  | a :: l, S, h, v, hv => by
    unfold powerset at h
    rcases List.mem_append.mp h with h | h
    · exact List.mem_cons_of_mem _ (sub_of_mem_powerset h v hv)
    · obtain ⟨T, hT, rfl⟩ := List.mem_map.mp h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sub_of_mem_powerset hT v hv)

/-- A shortest list, if any. -/
def argminLen {β : Type} : List (List β) → Option (List β)
  | [] => none
  | s :: ss => match argminLen ss with
    | none => some s
    | some t => if t.length < s.length then some t else some s

theorem argminLen_none {β : Type} : ∀ {l : List (List β)}, argminLen l = none → l = []
  | [], _ => rfl
  | a :: l, h => by
    unfold argminLen at h
    split at h <;> (try split at h) <;> simp at h

theorem argminLen_spec {β : Type} : ∀ {l : List (List β)} {s : List β}, argminLen l = some s →
    s ∈ l ∧ ∀ t ∈ l, s.length ≤ t.length
  | [], s, h => by simp [argminLen] at h
  | a :: l, s, h => by
    unfold argminLen at h
    split at h
    · rename_i hn
      cases h
      refine ⟨List.mem_cons_self, fun t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Nat.le_refl _
      · rw [argminLen_none hn] at ht; simp at ht
    · rename_i t' ht'
      obtain ⟨hmem, hmin⟩ := argminLen_spec ht'
      split at h
      · cases h
        refine ⟨List.mem_cons_of_mem _ hmem, fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · omega
        · exact hmin t ht
      · cases h
        refine ⟨List.mem_cons_self, fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · exact Nat.le_refl _
        · have := hmin t ht; omega

/-- The set given by a list. -/
def memSet (S : List (Fin g.n)) : Fin g.n → Bool := fun v => decide (v ∈ S)

/-- Number of vertices in a set. -/
def size (Z : Fin g.n → Bool) : Nat := (g.verts.filter Z).length

/-- Allowed adjustment variables: observed, not `y`, not `x` or a descendant of `x`. -/
def candidate (obs : Fin g.n → Bool) (x y : Fin g.n) (v : Fin g.n) : Bool :=
  obs v && !decide (v = y) && !decide (v ∈ g.descendants x)

def candidates (obs : Fin g.n → Bool) (x y : Fin g.n) : List (Fin g.n) :=
  g.verts.filter (g.candidate obs x y)

/-- A smallest back-door adjustment set among observed variables, if one exists. -/
def minAdjust (obs : Fin g.n → Bool) (x y : Fin g.n) : Option (List (Fin g.n)) :=
  argminLen ((powerset (g.candidates obs x y)).filter (fun S => g.backDoorB x y (g.memSet S)))

theorem memSet_filter {obs : Fin g.n → Bool} {x y : Fin g.n} {Z : Fin g.n → Bool}
    (hZ : ∀ v, Z v = true → g.candidate obs x y v = true) :
    g.memSet ((g.candidates obs x y).filter Z) = Z := by
  funext v
  unfold memSet candidates
  cases hz : Z v
  · simp [List.mem_filter, hz]
  · simp [List.mem_filter, hz, hZ v hz, g.mem_verts v]

theorem length_filter_candidates {obs : Fin g.n → Bool} {x y : Fin g.n} {Z : Fin g.n → Bool}
    (hZ : ∀ v, Z v = true → g.candidate obs x y v = true) :
    ((g.candidates obs x y).filter Z).length = g.size Z := by
  unfold candidates size
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro v _
  cases hz : Z v
  · simp
  · simp [hZ v hz]

/-- Soundness: the set returned satisfies the back-door criterion and uses only candidates. -/
theorem minAdjust_sound {obs : Fin g.n → Bool} {x y : Fin g.n} {S : List (Fin g.n)}
    (h : g.minAdjust obs x y = some S) :
    g.BackDoor x y (g.memSet S) ∧ ∀ v ∈ S, g.candidate obs x y v = true := by
  obtain ⟨hmem, _⟩ := argminLen_spec h
  obtain ⟨hpow, hbd⟩ := List.mem_filter.mp hmem
  refine ⟨g.backDoorB_iff.mp hbd, fun v hv => ?_⟩
  have := sub_of_mem_powerset hpow v hv
  exact (List.mem_filter.mp this).2

/-- Minimality: no admissible set of candidates is smaller. -/
theorem minAdjust_min {obs : Fin g.n → Bool} {x y : Fin g.n} {S : List (Fin g.n)}
    (h : g.minAdjust obs x y = some S) {Z : Fin g.n → Bool}
    (hZ : ∀ v, Z v = true → g.candidate obs x y v = true) (hbd : g.BackDoor x y Z) :
    S.length ≤ g.size Z := by
  obtain ⟨_, hmin⟩ := argminLen_spec h
  rw [← g.length_filter_candidates hZ]
  apply hmin
  rw [List.mem_filter]
  refine ⟨filter_mem_powerset _ _, ?_⟩
  rw [g.memSet_filter hZ]
  exact g.backDoorB_iff.mpr hbd

/-- Completeness: `none` means no set of observed candidates satisfies the criterion. -/
theorem minAdjust_none {obs : Fin g.n → Bool} {x y : Fin g.n}
    (h : g.minAdjust obs x y = none) {Z : Fin g.n → Bool}
    (hZ : ∀ v, Z v = true → g.candidate obs x y v = true) : ¬ g.BackDoor x y Z := by
  intro hbd
  have hnil := argminLen_none h
  have : (g.candidates obs x y).filter Z ∈
      (powerset (g.candidates obs x y)).filter (fun S => g.backDoorB x y (g.memSet S)) := by
    rw [List.mem_filter]
    refine ⟨filter_mem_powerset _ _, ?_⟩
    rw [g.memSet_filter hZ]
    exact g.backDoorB_iff.mpr hbd
  rw [hnil] at this
  simp at this

end DAG
end DAGlib
