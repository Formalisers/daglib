/-
  Kernel-scale evaluation: state concrete facts over the STRUCTURAL
  tables, then rewrite to the well-founded definitions.

  `est` / `makespan` are defined by well-founded recursion, which `decide
  +kernel` unfolds through `Acc.rec`: fine for a five-task example, 17s for
  a 41-node supplier graph (measured), and superlinear
  beyond. `estUpTo` / `makespanFast` are structural in the vertex count, so the
  kernel evaluates them in linear passes: this 200-node graph below proves in a
  few seconds. `makespan_csimp` (`@makespan = @makespanFast`) then turns the
  fast fact into a fact about `makespan` itself, so consumers keep their
  theorems in the vocabulary of the proved definitions.

  Rule for consumers: never `decide +kernel` a `makespan`/`est` fact on more
  than a few dozen nodes; `rw [DAG.makespan_csimp]` first (or state it over
  `makespanFast`). `tools/kernel-time.sh` fails a build that ignores this.
-/
import DAGlib.Schedule.CPM
import DAGlib.Core.Build

namespace DAGlib.Examples.KernelScale

/-- Node `i` depends on `i-1` and `i-3`: a chain with fan-in, 200 nodes. -/
def bigDeps (n : Nat) : Fin n → List (Fin n) := fun v =>
  ((if h : 1 ≤ v.val then [⟨v.val - 1, by omega⟩] else []) ++
   (if h : 3 ≤ v.val then [⟨v.val - 3, by omega⟩] else []))

theorem bigDeps_lt (n : Nat) (v d : Fin n) (hd : d ∈ bigDeps n v) : d < v := by
  unfold bigDeps at hd
  rw [List.mem_append] at hd
  rcases hd with hd | hd <;> split at hd <;> simp at hd <;> subst hd <;> simp [Fin.lt_def] <;> omega

def big (n : Nat) : DAG Nat :=
  { n := n, label := fun v => v.val, deps := bigDeps n, deps_lt := bigDeps_lt n }

def dur (n : Nat) : Fin n → Nat := fun v => v.val % 3 + 1

-- 200 nodes, kernel-checked through the structural table, then rewritten to
-- the well-founded definition. (Directly `decide +kernel` on `makespan` here
-- would take minutes.)
set_option maxRecDepth 100000 in
theorem makespan_200 : (big 200).makespan (dur 200) = 399 := by
  rw [DAG.makespan_csimp]
  decide +kernel

-- Index-based literal graph: the shape a Lean file should use for a
-- concrete, named plan whose facts are kernel-checked. Names are a lookup that
-- proofs never evaluate; `deps_lt` is Nat comparisons only.
def named : DAG String :=
  DAG.ofIndexed ["spec", "schema", "api", "ui", "ship"]
    [[], [0], [1], [0], [2, 3]] (by decide +kernel)

def namedDur : Fin named.n → Nat := fun v => [2, 3, 5, 4, 1].getD v.val 0

theorem named_makespan : named.makespan namedDur = 11 := by
  rw [DAG.makespan_csimp]; decide +kernel

theorem named_critical :
    ((List.finRange named.n).filter (named.critical namedDur)).map named.label
      = ["spec", "schema", "api", "ship"] := by
  unfold DAG.critical DAG.slack
  rw [DAG.est_csimp, DAG.lst_csimp]; decide +kernel

end DAGlib.Examples.KernelScale
