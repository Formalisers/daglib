/-
  A worked example: a five-task project entered as id-keyed data (the shape a
  prd.json `dependsOn` list has), built fail-closed, then scheduled and hashed.
  Every claim below is checked by the kernel. `decide +kernel` evaluates the
  well-founded definitions inside the kernel (no `native_decide`, so the trusted
  base does not grow); it is fine at this size and is the scaling limit that
  the structural evaluator removes.
-/
import DAGlib.Core.Build
import DAGlib.Core.Toposort
import DAGlib.Merkle.Basic
import DAGlib.Schedule.CPM
import DAGlib.Schedule.Critical
import DAGlib.Schedule.Parallel
import DAGlib.Schedule.ListSchedule

namespace DAGlib.Examples

def plan : List (String × List String) :=
  [ ("spec",   [])
  , ("schema", ["spec"])
  , ("api",    ["schema"])
  , ("ui",     ["spec"])
  , ("ship",   ["api", "ui"]) ]

def g : DAG String := (DAG.ofOrdered plan).get (by decide)

def dur : Fin g.n → Nat := fun v => [2, 3, 5, 4, 1].getD v.val 0

-- Earliest starts: spec 0, schema 2, api 5, ui 2, ship 10; makespan 11.
example : (List.finRange g.n).map (g.est dur) = [0, 2, 5, 2, 10] := by decide +kernel
example : g.makespan dur = 11 := by decide +kernel

-- Backward pass: ui can slip 4 without delaying the plan; the rest is critical.
example : (List.finRange g.n).map (g.lst dur) = [0, 2, 5, 6, 10] := by decide +kernel
example : (List.finRange g.n).map (g.slack dur) = [0, 0, 0, 4, 0] := by decide +kernel

-- The critical chain, source first: spec -> schema -> api -> ship, 2+3+5+1 = 11.
example : (g.criticalChain dur).map g.label = ["spec", "schema", "api", "ship"] := by decide +kernel

-- Two workers, greedy: spec 0-2; schema 2-5 and ui 2-6 in parallel; api 5-10; ship 10-11.
def twoWorkers : g.Schedule := fun v => [0, 2, 5, 2, 10].getD v.val 0
example : g.Greedy dur 2 twoWorkers := by decide +kernel
example : g.finish dur twoWorkers = 11 ∧ g.work dur = 15 := by decide +kernel
-- Graham: 2 * 11 ≤ 15 + (2 - 1) * 11, instantiated from the theorem, not recomputed.
example : 2 * g.finish dur twoWorkers ≤ g.work dur + (2 - 1) * g.makespan dur :=
  g.graham dur 2 twoWorkers (by decide +kernel)
-- Starting ui late leaves a worker idle while ui is available: not greedy.
example : ¬ g.Greedy dur 2 (fun v => [0, 2, 5, 6, 10].getD v.val 0) := by decide +kernel

-- The certified list scheduler: 2 workers finish at 11 (= the critical path);
-- 1 worker must do all 15 units of work in sequence.
example : ((g.certifiedListSchedule dur 2).map fun s => g.finish dur s) = some 11 := by decide +kernel
example : ((g.certifiedListSchedule dur 1).map fun s => g.finish dur s) = some 15 := by decide +kernel

-- Unordered input goes through Kahn; durations keyed by id give the same makespan.
def durById (id : String) : Nat :=
  ([("spec", 2), ("schema", 3), ("api", 5), ("ui", 4), ("ship", 1)].lookup id).getD 0
example : (match DAG.ofList plan.reverse with
    | .ok h => some (h.makespan fun v => durById (h.label v))
    | .error _ => none) = some 11 := by decide +kernel

-- A cycle comes back with a checked closed walk, not just "failed".
example : (match DAG.ofList [("a", ["b"]), ("b", ["c"]), ("c", ["a"]), ("d", [])] with
    | .error (.cycle walk _) => walk
    | _ => []) = ["a", "b", "c"] := by decide +kernel
example : (match DAG.ofList [("a", ["a"])] with
    | .error (.cycle walk _) => walk | _ => []) = ["a"] := by decide +kernel
example : (match DAG.ofList [("a", []), ("a", [])] with
    | .error (.duplicate ids) => ids | _ => []) = ["a"] := by decide +kernel

-- Fail-closed ingestion: a back-edge (cycle) and a dangling id are both rejected.
example : (DAG.ofOrdered [("a", ["b"]), ("b", ["a"])]).isNone = true := by decide
example : (DAG.ofOrdered [("a", ["ghost"])]).isNone = true := by decide

-- Merkle with a toy (non-cryptographic) hash, just to exercise the definition.
def toyH (a : String) (hs : List Nat) : Nat := hs.foldl (fun acc h => acc * 31 + h) a.length

#eval (List.finRange g.n).map (g.merkle toyH)

end DAGlib.Examples
