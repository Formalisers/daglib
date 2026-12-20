/-
  DAGlib.Examples.CausalCrossCheck: the trail-based `DSep` agrees with the
  SIMPLE-path textbook definition on every pair and every conditioning set of
  the five textbook graphs.

  This is an exhaustive test (`#guard`, compiled evaluation), not a proof: the
  general equivalence of walk and simple-path d-connection is a standard result
  that DAGlib does not yet prove. It would fail the build if the two disagreed.
-/
import DAGlib.Examples.Causal

namespace DAGlib.Examples.CausalCrossCheck
open DAGlib DAG DAGlib.Examples.Causal

variable {α : Type} (g : DAG α)

/-- Bool mirror of `Open`. -/
def openB (Z : Fin g.n → Bool) (a m b : Fin g.n) : Bool :=
  if decide (g.Edge a m) && decide (g.Edge b m) then g.anZB Z m else !Z m

def activeB (Z : Fin g.n → Bool) : List (Fin g.n) → Bool
  | a :: b :: c :: rest => openB g Z a b c && activeB Z (b :: c :: rest)
  | _ => true

/-- Every simple path from `cur` to `y` not revisiting `seen`, in the skeleton. -/
def simplePaths (y : Fin g.n) : Nat → List (Fin g.n) → Fin g.n → List (List (Fin g.n))
  | 0, _, _ => []
  | k + 1, seen, cur =>
    (g.verts.filter (fun w => (decide (g.Edge cur w) || decide (g.Edge w cur)) && !decide (w ∈ seen))).flatMap
      (fun w => if w = y then [[cur, y]] else (simplePaths y k (cur :: seen) w).map (cur :: ·))

/-- Textbook d-separation over simple paths. -/
def dsepSimple (Z : Fin g.n → Bool) (x y : Fin g.n) : Bool :=
  !((simplePaths g y g.n [] x).any (activeB g Z))

def agreeAll : Bool :=
  g.verts.all fun x => g.verts.all fun y =>
    if x = y then true else
    (DAG.powerset (g.verts.filter (fun v => !decide (v = x) && !decide (v = y)))).all fun S =>
      g.dsepB (g.memSet S) x y == dsepSimple g (g.memSet S) x y

#guard agreeAll smoking
#guard agreeAll mbias
#guard agreeAll collider
#guard agreeAll confounder
#guard agreeAll mediator

end DAGlib.Examples.CausalCrossCheck
