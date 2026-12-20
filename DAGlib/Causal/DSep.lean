/-
  DAGlib.Causal.DSep: d-separation, its textbook definition, and a decision
  procedure proved equal to it.

  Reading the existing DAG causally: `d ∈ g.deps v` is the arrow `d → v`
  ("d is a direct cause of v"). Nothing about `DAG` changes.

  THE DEFINITION (path blocking, Pearl 1988 / Koller-Friedman Def 3.6). A trail
  is a sequence of vertices, each adjacent to the next by an arrow in either
  direction. An interior vertex `m` with neighbours `a`, `b` is a COLLIDER if
  both arrows point into it (`a → m ← b`). Given a conditioning set `Z`, the
  trail is ACTIVE when every collider is in `Z` or has a descendant in `Z`, and
  every other interior vertex is outside `Z`. `x` and `y` are d-connected given
  `Z` if an active trail joins them, and d-separated otherwise.

  Trails here may revisit a vertex. With the "or has a descendant in Z" rule this
  gives the same d-separation relation as simple paths (the standard
  equivalence; not re-proved here, and cross-checked by brute force over every
  conditioning set of the test graphs in DAGlib.Examples.Causal).

  THE PROCEDURE ("Bayes ball", Koller-Friedman Alg. 3.1): walk states
  `(v, up)` = reached `v` from one of its children, `(v, down)` = reached `v`
  from one of its parents, starting from `y`. `dsepB` asks whether `x` is
  reachable; `dsepB_iff` proves it decides exactly `DSep`.
-/
import DAGlib.Core.Basic
import DAGlib.Causal.Closure

namespace DAGlib
namespace DAG

variable {α : Type} (g : DAG α)

/-! ### The definition -/

/-- The arrow `u → w`: `u` is a direct cause (parent) of `w`. -/
def Edge (u w : Fin g.n) : Prop := u ∈ g.deps w

instance (u w : Fin g.n) : Decidable (g.Edge u w) := inferInstanceAs (Decidable (u ∈ g.deps w))

/-- Adjacent by an arrow in either direction. -/
def Adj (u w : Fin g.n) : Prop := g.Edge u w ∨ g.Edge w u

/-- `m` is in `Z` or has a descendant in `Z` (`g.Reach d m`: `d` descends from `m`). -/
def AnZ (Z : Fin g.n → Bool) (m : Fin g.n) : Prop := ∃ d, g.ReachRefl d m ∧ Z d = true

/-- `a → m ← b`. -/
def Collider (a m b : Fin g.n) : Prop := g.Edge a m ∧ g.Edge b m

/-- The interior vertex `m` of `a - m - b` lets the trail through, given `Z`. -/
def Open (Z : Fin g.n → Bool) (a m b : Fin g.n) : Prop :=
  (g.Collider a m b → g.AnZ Z m) ∧ (¬ g.Collider a m b → Z m = false)

/-- An active trail given `Z`: consecutive vertices adjacent, every interior vertex open. -/
def Active (Z : Fin g.n → Bool) : List (Fin g.n) → Prop
  | [] => True
  | [_] => True
  | [a, b] => g.Adj a b
  | a :: b :: c :: rest => g.Adj a b ∧ g.Open Z a b c ∧ Active Z (b :: c :: rest)

/-- `x` and `y` are d-connected given `Z`: some active trail `x, w, …, y` joins them. -/
def DConnected (Z : Fin g.n → Bool) (x y : Fin g.n) : Prop :=
  ∃ w rest, g.Active Z (x :: w :: rest) ∧ (w :: rest).getLast? = some y

/-- d-separation: every trail between `x` and `y` is blocked by `Z`. -/
def DSep (Z : Fin g.n → Bool) (x y : Fin g.n) : Prop := ¬ g.DConnected Z x y

/-! ### Small facts -/

theorem edge_asymm {u w : Fin g.n} (h₁ : g.Edge u w) (h₂ : g.Edge w u) : False :=
  Fin.lt_asymm (g.deps_lt _ _ h₁) (g.deps_lt _ _ h₂)

theorem Active.adj {Z : Fin g.n → Bool} {a b : Fin g.n} {rest : List (Fin g.n)}
    (h : g.Active Z (a :: b :: rest)) : g.Adj a b := by
  cases rest with
  | nil => exact h
  | cons c r => exact h.1

/-! ### Descendants, decided -/

/-- Every vertex, listed. -/
def verts : List (Fin g.n) := List.finRange g.n

theorem mem_verts (v : Fin g.n) : v ∈ g.verts := List.mem_finRange v

/-- `v` and its descendants, computed. -/
def descendants (v : Fin g.n) : List (Fin g.n) :=
  Causal.closure g.verts (fun d => decide (d = v)) (fun a b => decide (a ∈ g.deps b))

theorem mem_descendants {v d : Fin g.n} : d ∈ g.descendants v ↔ g.ReachRefl d v := by
  unfold descendants
  rw [Causal.mem_closure_iff g.mem_verts]
  constructor
  · intro h
    induction h with
    | base hs => exact Or.inl (of_decide_eq_true hs)
    | next _ hst ih => exact ReachRefl.of_dep (of_decide_eq_true hst) ih
  · rintro (rfl | h)
    · exact .base (decide_eq_true rfl)
    · induction h with
      | step hd => exact .next (.base (decide_eq_true rfl)) (decide_eq_true hd)
      | trans hd _ ih => exact .next ih (decide_eq_true hd)

/-- Decides `AnZ`. -/
def anZB (Z : Fin g.n → Bool) (m : Fin g.n) : Bool := (g.descendants m).any Z

theorem anZB_iff {Z : Fin g.n → Bool} {m : Fin g.n} : g.anZB Z m = true ↔ g.AnZ Z m := by
  unfold anZB AnZ
  simp only [List.any_eq_true, mem_descendants]

instance (Z : Fin g.n → Bool) (m : Fin g.n) : Decidable (g.AnZ Z m) :=
  decidable_of_iff _ (g.anZB_iff)

/-! ### The ball -/

/-- Ball states: `(v, true)` reached from a child (moving up), `(v, false)` from a parent. -/
abbrev BState := Fin g.n × Bool

def ballUniv : List g.BState := g.verts.flatMap (fun v => [(v, true), (v, false)])

theorem mem_ballUniv (s : g.BState) : s ∈ g.ballUniv := by
  unfold ballUniv
  rw [List.mem_flatMap]
  refine ⟨s.1, g.mem_verts _, ?_⟩
  rcases s with ⟨v, _ | _⟩ <;> simp

/-- First moves from `y`: up to a parent, or down to a child. -/
def ballInit (y : Fin g.n) (s : g.BState) : Bool :=
  if s.2 then decide (g.Edge s.1 y) else decide (g.Edge y s.1)

/-- One move. Down to a child, or up through a non-collider, needs the current
    vertex outside `Z`; turning back up after arriving from a parent (a
    collider) needs it in `Z` or above a member of `Z`. -/
def ballStep (Z : Fin g.n → Bool) (s t : g.BState) : Bool :=
  match s.2, t.2 with
  | _, false => !Z s.1 && decide (g.Edge s.1 t.1)
  | true, true => !Z s.1 && decide (g.Edge t.1 s.1)
  | false, true => g.anZB Z s.1 && decide (g.Edge t.1 s.1)

/-- Direction of the last move into `v` from its trail-neighbour `w`. -/
def Arr : Bool → Fin g.n → Fin g.n → Prop
  | true, v, w => g.Edge v w
  | false, v, w => g.Edge w v

theorem trail_of_ball {Z : Fin g.n → Bool} {y : Fin g.n} {s : g.BState}
    (h : Causal.Reachable (g.ballInit y) (g.ballStep Z) s) :
    ∃ w rest, g.Active Z (s.1 :: w :: rest) ∧ (w :: rest).getLast? = some y ∧ g.Arr s.2 s.1 w := by
  induction h with
  | @base s hs =>
    refine ⟨y, [], ?_, rfl, ?_⟩
    · rcases s with ⟨v, _ | _⟩ <;> simp [ballInit] at hs
      · exact Or.inr hs
      · exact Or.inl hs
    · rcases s with ⟨v, _ | _⟩ <;> simp [ballInit] at hs <;> exact hs
  | @next s t _ hst ih =>
    obtain ⟨w, rest, hact, hlast, harr⟩ := ih
    rcases s with ⟨v, dv⟩
    rcases t with ⟨u, du⟩
    refine ⟨v, w :: rest, ⟨?_, ?_, hact⟩, by simpa [List.getLast?_cons_cons] using hlast, ?_⟩
    · cases du <;> cases dv <;> simp [ballStep] at hst
      all_goals first
        | exact Or.inr hst.2 | exact Or.inl hst.2
    · cases du <;> cases dv <;> simp [ballStep, Arr] at hst harr
      · -- down from v (arrived from child) to child u
        exact ⟨fun hc => absurd (g.edge_asymm hst.2 hc.1) id, fun _ => hst.1⟩
      · exact ⟨fun hc => absurd (g.edge_asymm hst.2 hc.1) id, fun _ => hst.1⟩
      · -- collider: arrived from parent w, turn up to parent u
        refine ⟨fun _ => g.anZB_iff.mp hst.1, fun hn => absurd ⟨hst.2, harr⟩ hn⟩
      · exact ⟨fun hc => absurd (g.edge_asymm harr hc.2) id, fun _ => hst.1⟩
    · cases du <;> cases dv <;> simp [ballStep] at hst <;> exact hst.2

theorem ball_of_trail {Z : Fin g.n → Bool} {y : Fin g.n} :
    ∀ (rest : List (Fin g.n)) (v w : Fin g.n), g.Active Z (v :: w :: rest) →
      (w :: rest).getLast? = some y → ∀ d, g.Arr d v w →
      Causal.Reachable (g.ballInit y) (g.ballStep Z) (v, d)
  | [], v, w, _, hlast, d, harr => by
    simp at hlast; subst hlast
    apply Causal.Reachable.base
    cases d <;> simp [ballInit, Arr] at harr ⊢ <;> exact harr
  | u :: rest, v, w, hact, hlast, d, harr => by
    obtain ⟨_, hopen, hact'⟩ := hact
    have hlast' : (u :: rest).getLast? = some y := by simpa [List.getLast?_cons_cons] using hlast
    have hwu := Active.adj g hact'
    have step : ∀ d', g.Arr d' w u → g.ballStep Z (w, d') (v, d) = true := by
      intro d' harr'
      cases d <;> cases d' <;> simp [Arr] at harr harr' <;> simp [ballStep]
      · exact ⟨hopen.2 (fun hc => g.edge_asymm harr hc.1), harr⟩
      · exact ⟨hopen.2 (fun hc => g.edge_asymm harr hc.1), harr⟩
      · exact ⟨g.anZB_iff.mpr (hopen.1 ⟨harr, harr'⟩), harr⟩
      · exact ⟨hopen.2 (fun hc => g.edge_asymm harr' hc.2), harr⟩
    rcases hwu with h | h
    · exact .next (ball_of_trail rest w u hact' hlast' true h) (step true h)
    · exact .next (ball_of_trail rest w u hact' hlast' false h) (step false h)

/-- States the ball from `y` reaches, computed. -/
def ball (Z : Fin g.n → Bool) (y : Fin g.n) : List g.BState :=
  Causal.closure g.ballUniv (g.ballInit y) (g.ballStep Z)

/-- Decides d-separation. -/
def dsepB (Z : Fin g.n → Bool) (x y : Fin g.n) : Bool :=
  let b := g.ball Z y
  !(decide ((x, true) ∈ b) || decide ((x, false) ∈ b))

theorem dconnected_iff_ball {Z : Fin g.n → Bool} {x y : Fin g.n} :
    g.DConnected Z x y ↔
      Causal.Reachable (g.ballInit y) (g.ballStep Z) (x, true) ∨
      Causal.Reachable (g.ballInit y) (g.ballStep Z) (x, false) := by
  constructor
  · rintro ⟨w, rest, hact, hlast⟩
    rcases Active.adj g hact with h | h
    · exact Or.inl (g.ball_of_trail rest x w hact hlast true h)
    · exact Or.inr (g.ball_of_trail rest x w hact hlast false h)
  · rintro (h | h)
    · obtain ⟨w, rest, hact, hlast, _⟩ := g.trail_of_ball h; exact ⟨w, rest, hact, hlast⟩
    · obtain ⟨w, rest, hact, hlast, _⟩ := g.trail_of_ball h; exact ⟨w, rest, hact, hlast⟩

/-- THE THEOREM: the procedure decides exactly the path-blocking definition. -/
theorem dsepB_iff {Z : Fin g.n → Bool} {x y : Fin g.n} : g.dsepB Z x y = true ↔ g.DSep Z x y := by
  unfold dsepB DSep ball
  rw [dconnected_iff_ball]
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    Causal.mem_closure_iff g.mem_ballUniv]
  constructor
  · rintro ⟨h1, h2⟩ (h | h)
    · exact h1 h
    · exact h2 h
  · intro h; exact ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩

instance (Z : Fin g.n → Bool) (x y : Fin g.n) : Decidable (g.DSep Z x y) :=
  decidable_of_iff _ g.dsepB_iff

end DAG
end DAGlib
