/-
  DAGlib.Core.Tabulate: the same DAG with array-backed `label` and `deps`.

  A DAG built by `DAG.ofOrdered` answers `g.deps v` and `g.label v` by walking
  a list to index `v`: O(v) per call. Every pass that asks for the dependants
  of each vertex (`lst`, so `lstTable`, slack and the critical set) then costs
  O(n³) in compiled code; a forest run over thousands of requirements did not
  finish in minutes, where a single 259-requirement file takes 30 ms. `DAG.tabulate` copies both
  functions into arrays once, O(n), so each call is O(1) afterwards.

  `tabulate_eq` proves the copy IS the original graph, so every theorem about
  `g` is a theorem about `g.tabulate` and a tool may schedule the copy while
  citing the proofs. Nothing is trusted: the equality is kernel-checked.
-/
import DAGlib.Core.Basic

namespace DAGlib
namespace DAG

variable {α : Type}

/-- `g` with `label` and `deps` tabulated into arrays (O(1) access). -/
def tabulate (g : DAG α) : DAG α :=
  let labA : Array α := Array.ofFn g.label
  let depsA : Array (List (Fin g.n)) := Array.ofFn g.deps
  { n := g.n
    label := fun v => labA[v.val]'(by simp [labA])
    deps := fun v => depsA[v.val]'(by simp [depsA])
    deps_lt := fun v d hd => g.deps_lt v d (by simpa [depsA, Array.getElem_ofFn] using hd) }

@[simp] theorem tabulate_n (g : DAG α) : g.tabulate.n = g.n := rfl

theorem tabulate_label (g : DAG α) (v : Fin g.n) : g.tabulate.label v = g.label v := by
  simp [tabulate, Array.getElem_ofFn]

theorem tabulate_deps (g : DAG α) (v : Fin g.n) : g.tabulate.deps v = g.deps v := by
  simp [tabulate, Array.getElem_ofFn]

/-- The tabulated graph is the graph: same vertices, labels and edges. -/
theorem tabulate_eq (g : DAG α) : g.tabulate = g := by
  cases g with
  | mk n label deps deps_lt =>
    simp only [tabulate, DAG.mk.injEq, heq_eq_eq, true_and]
    constructor
    · funext v; simp [Array.getElem_ofFn]
    · funext v; simp [Array.getElem_ofFn]

end DAG
end DAGlib
