/-
  DAGlib.Core.Build: the fail-closed entry point from id-keyed data (e.g. a
  prd.json `dependsOn` list) to the canonical `DAG`.

  Input: nodes as `(id, dependsOn ids)`, listed in a claimed topological order.
  Output: `some g` only if every id resolves AND every dependency points to an
  earlier node, and ids are unique. Dangling references, back-edges (hence
  cycles) and duplicate ids yield `none`; nothing is silently dropped.
-/
import DAGlib.Core.Basic

namespace DAGlib

/-- Index of the first occurrence of `x` in `xs`. -/
def firstIndex? {β : Type} [DecidableEq β] : List β → β → Option Nat
  | [], _ => none
  | y :: ys, x => if y == x then some 0 else (firstIndex? ys x).map (· + 1)

/-- Resolve a dependency id to a vertex; `none` if dangling. -/
def resolve {β : Type} [DecidableEq β] (ids : List β) (x : β) : Option (Fin ids.length) :=
  match firstIndex? ids x with
  | none => none
  | some i => if hi : i < ids.length then some ⟨i, hi⟩ else none

def DAG.ofOrdered {β : Type} [DecidableEq β] (nodes : List (β × List β)) : Option (DAG β) :=
  let ids := nodes.map (·.1)
  let n := ids.length
  -- Duplicate ids would make dependency resolution ambiguous; fail closed.
  if !decide ids.Nodup then none else
  let depsOf : Fin n → Option (List (Fin n)) := fun v =>
    ((nodes[v.val]'(by simpa [n, ids] using v.isLt)).2).mapM (resolve ids)
  -- All dependency lists must resolve; otherwise fail closed.
  match hall : (List.finRange n).mapM depsOf with
  | none => none
  | some resolved =>
    if hlen : resolved.length = n then
      let deps : Fin n → List (Fin n) := fun v => resolved[v.val]'(by omega)
      -- Decide the inner quantifier over the LIST `deps v`, not over all of
      -- `Fin n`: the default instance (`Nat.decidableForallFin`) tries every
      -- `d : Fin n` and re-indexes `resolved` each time, which is O(n³) in
      -- compiled code (7 s at 1,000 nodes, measured).
      -- The proposition is unchanged; only its decision procedure is.
      haveI : ∀ v : Fin n, Decidable (∀ d ∈ deps v, d < v) := fun v => List.decidableBAll _ _
      if hlt : ∀ v : Fin n, ∀ d ∈ deps v, d < v then
        some { n := n, label := fun v => ids[v.val], deps := deps, deps_lt := hlt }
      else none
    else none

/-- Kernel-cheap construction. `deps` gives each node's dependencies BY
    INDEX in `names` order; the only proof obligation is Nat comparisons, so
    `decide +kernel` settles it in milliseconds even at hundreds of nodes,
    whereas `ofOrdered` over String ids costs the kernel seconds PER THEOREM
    (String is `List Char` to the kernel). Measured: a 41-node
    supplier graph, 25s -> 3.5s. Use `ofOrdered`/`ofList` for
    compiled, fail-closed ingestion; use this when the graph is a literal in a
    Lean file and its facts are kernel-checked. -/
def DAG.ofIndexed (names : List String) (deps : List (List Nat))
    (h : ∀ v : Fin names.length, ∀ d ∈ (deps.getD v.val []).filterMap
        (fun i => if hi : i < names.length then some (⟨i, hi⟩ : Fin names.length) else none), d < v) :
    DAG String :=
  { n := names.length, label := fun v => names.getD v.val "",
    deps := fun v => (deps.getD v.val []).filterMap fun i =>
      if hi : i < names.length then some ⟨i, hi⟩ else none,
    deps_lt := h }

end DAGlib
