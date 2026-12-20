/-
  DAGlib.Examples.Refine: a five-vertex refinement, every number checked by
  `decide +kernel`. `ancestorsOrSelf`, `hphase` and `hsum` are
  well-founded recursions (on the vertex index), which the kernel unfolds
  through `Acc.rec`: fine at this size, and the rule of
  `DAGlib.Examples.KernelScale` applies (do not `decide` them on hundreds of
  vertices; the tool evaluates them compiled).

    0  group A          (estimate 5)
    1  leaf a1 in A     duration 2, done
    2  leaf a2 in A     duration 3, active
    3  group B          (estimate 6, depends on A)
    4  leaf b1 in B     duration 4, pending

  Inherited: B and b1 depend on every leaf of A, so A's leaves must be
  numbered before B: `parent_lt` and `deps_lt` alone would also accept
  A=0, B=1, a1=2, a2=3, b1=4, and `Hier.check?` rejects that numbering (its
  inherited edges 2 → 1 and 3 → 1 point forward). Flat DAG: [a1, a2, b1]
  with b1 → {a1, a2}. A is ready (a2 is active and unheld); B is not (a2
  remains). A's members cover its estimate (2 + 3 ≥ 5); B's do not (4 < 6):
  the certificate fails on B, gap 2, and passes with tolerance 2.
-/
import DAGlib.Model.Refine

namespace DAGlib.Examples.Refine

open DAGlib

def parent : Fin 5 → Option (Fin 5)
  | 1 => some 0 | 2 => some 0 | 4 => some 3 | _ => none

def deps : Fin 5 → List (Fin 5)
  | 3 => [0]
  | _ => []

@[reducible] def dag : DAG String :=
  { n := 5, label := fun v => #["A", "a1", "a2", "B", "b1"][v.val]!, deps := deps,
    deps_lt := by decide }

def forest : Forest 5 := Forest.ofParent parent (by decide)

def hier : Hier String := { dag := dag, forest := forest }

def phase : Fin 5 → Phase
  | 1 => .done | 2 => .active | _ => .pending

def dur : Fin 5 → Nat
  | 1 => 2 | 2 => 3 | 4 => 4 | _ => 0

def estimate : Fin 5 → Option Nat
  | 0 => some 5 | 3 => some 6 | _ => none

def group : Fin 5 → Bool
  | 0 | 3 => true | _ => false

example : forest.children 0 = [1, 2] := by decide +kernel
example : forest.children 3 = [4] := by decide +kernel
example : forest.leaves = [1, 2, 4] := by decide +kernel
example : forest.leavesUnder 0 = [1, 2] := by decide +kernel

theorem inh0 : @Eq (List (Fin 5)) (dag.inheritDeps forest (0 : Fin 5)) [] := by decide +kernel
theorem inh1 : @Eq (List (Fin 5)) (dag.inheritDeps forest (1 : Fin 5)) [] := by decide +kernel
theorem inh2 : @Eq (List (Fin 5)) (dag.inheritDeps forest (2 : Fin 5)) [] := by decide +kernel
theorem inh3 : @Eq (List (Fin 5)) (dag.inheritDeps forest (3 : Fin 5)) [1, 2] := by decide +kernel
theorem inh4 : @Eq (List (Fin 5)) (dag.inheritDeps forest (4 : Fin 5)) [1, 2] := by decide +kernel

/-- The inherited relation respects the numbering: the certificate is
    accepted (`check?_isSome_iff` over the five kernel-decided edge lists). -/
example : hier.check?.isSome = true := by
  rw [Hier.check?_isSome_iff]
  intro v d hd
  match v with
  | ⟨0, h⟩ => rw [show hier.dag.inheritDeps hier.forest ⟨0, h⟩ = [] from inh0] at hd; cases hd
  | ⟨1, h⟩ => rw [show hier.dag.inheritDeps hier.forest ⟨1, h⟩ = [] from inh1] at hd; cases hd
  | ⟨2, h⟩ => rw [show hier.dag.inheritDeps hier.forest ⟨2, h⟩ = [] from inh2] at hd; cases hd
  | ⟨3, h⟩ =>
    rw [show hier.dag.inheritDeps hier.forest ⟨3, h⟩ = ([1, 2] : List (Fin 5)) from inh3] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · show (1 : Nat) < 3; decide
    · rcases List.mem_cons.mp hd with rfl | hd
      · show (2 : Nat) < 3; decide
      · cases hd
  | ⟨4, h⟩ =>
    rw [show hier.dag.inheritDeps hier.forest ⟨4, h⟩ = ([1, 2] : List (Fin 5)) from inh4] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · show (1 : Nat) < 4; decide
    · rcases List.mem_cons.mp hd with rfl | hd
      · show (2 : Nat) < 4; decide
      · cases hd

example : forest.hphase phase 0 = .active := by decide +kernel
example : forest.hphase phase 3 = .pending := by decide +kernel
example : forest.hsum (dag.phasedDur phase dur) 0 = 3 := by decide +kernel
example : forest.hsum dur 3 = 4 := by decide +kernel

example : dag.hreadyB forest phase (fun _ => false) (0 : Fin 5) = true := by decide +kernel
example : dag.hreadyB forest phase (fun _ => false) (3 : Fin 5) = false := by decide +kernel

example : dag.meceAtB forest group estimate dur 0 (0 : Fin 5) = true := by decide +kernel
example : dag.meceAtB forest group estimate dur 0 (3 : Fin 5) = false := by decide +kernel
example : dag.meceB forest group estimate dur 0 = false := by decide +kernel
example : dag.meceB forest group estimate dur 2 = true := by decide +kernel
example : dag.coverageGap forest estimate dur (3 : Fin 5) = 2 := by decide +kernel

end DAGlib.Examples.Refine
