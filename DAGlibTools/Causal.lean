/-
  causal-check: run DAGlib's proved causal checks on a graph in JSON.

  Input:
    { "nodes": [{"id": "S", "parents": ["U"], "observed": true}, ...],   -- any order
      "queries": [
        {"id": "q1", "kind": "dsep",      "x": "S", "y": "C", "given": ["T"]},
        {"id": "q2", "kind": "backdoor",  "x": "S", "y": "C", "given": ["U"]},
        {"id": "q3", "kind": "frontdoor", "x": "S", "y": "C", "via": ["T"]},
        {"id": "q4", "kind": "adjust",    "x": "S", "y": "C"} ] }

  `observed` defaults to true; `adjust` searches only observed variables.

  every answer carries `assumes`, the three
  assumptions that turn a graph statement into a claim about data (causal
  Markov condition, faithfulness, causal sufficiency: `DAG.assumptions`). They
  are stated, never proved. The report also lists `localMarkov`: for each
  variable, the variables it must be independent of given its parents if the
  graph is right (`localMarkov_sound` proves each is a d-separation in every
  DAG, `localMarkov_complete` that none is missing). Data that contradicts one
  refutes the graph (scripts/core/markov_ci_test.py).
  Each answer is exactly `dsepB` / `backDoorB` / `frontDoorB` / `minAdjust`,
  which `dsepB_iff`, `backDoorB_iff`, `frontDoorB_iff` and
  `minAdjust_sound/min/none` prove equal to the textbook definitions. The graph
  is built by `DAG.ofList` (fail-closed: a cycle, a duplicate or a dangling
  parent is an error, exit 2). An unknown id in a query is an error too.
-/
import Lean.Data.Json
import DAGlib.Core.Toposort
import DAGlib.Causal.Criteria
import DAGlib.Causal.Markov

namespace DAGlib.Tools.Causal
open Lean DAGlib DAG

structure NodeIn where
  id : String
  parents : List String
  observed : Bool

def parseNode (j : Json) : Except String NodeIn := do
  let id ← j.getObjValAs? String "id"
  let parents := (j.getObjValAs? (List String) "parents").toOption.getD []
  let observed := (j.getObjValAs? Bool "observed").toOption.getD true
  return { id, parents, observed }

def idx (g : DAG String) (id : String) : Except String (Fin g.n) :=
  match g.verts.find? (fun v => g.label v == id) with
  | some v => .ok v
  | none => .error s!"unknown node id {id}"

def setOf (g : DAG String) (ids : List String) : Except String (Fin g.n → Bool) := do
  let vs ← ids.mapM (idx g)
  return g.memSet vs

def names (g : DAG String) (vs : List (Fin g.n)) : Json :=
  Json.arr (vs.map (fun v => Json.str (g.label v))).toArray

def runQuery (g : DAG String) (obs : Fin g.n → Bool) (q : Json) : Except String Json := do
  let qid := (q.getObjValAs? String "id").toOption.getD ""
  let kind ← q.getObjValAs? String "kind"
  let x ← idx g (← q.getObjValAs? String "x")
  let y ← idx g (← q.getObjValAs? String "y")
  let given := (q.getObjValAs? (List String) "given").toOption.getD []
  let base : List (String × Json) := [("id", qid), ("kind", kind), ("assumes", toJson DAG.assumptions)]
  match kind with
  | "dsep" =>
    let Z ← setOf g given
    return Json.mkObj (base ++ [("dseparated", Json.bool (g.dsepB Z x y))])
  | "backdoor" =>
    let Z ← setOf g given
    return Json.mkObj (base ++ [("backdoor", Json.bool (g.backDoorB x y Z))])
  | "frontdoor" =>
    let M ← setOf g ((q.getObjValAs? (List String) "via").toOption.getD [])
    return Json.mkObj (base ++ [("frontdoor", Json.bool (g.frontDoorB x y M))])
  | "adjust" =>
    match g.minAdjust obs x y with
    | some S => return Json.mkObj (base ++ [("identified", Json.bool true), ("adjustmentSet", names g S)])
    | none => return Json.mkObj (base ++ [("identified", Json.bool false), ("adjustmentSet", Json.null)])
  | k => throw s!"unknown query kind {k}"

def analyse (root : Json) : Except String Json := do
  let nodes ← (← root.getObjValAs? (Array Json) "nodes").toList.mapM parseNode
  let g ← match DAG.ofList (nodes.map (fun n => (n.id, n.parents))) with
    | .ok g => pure g
    | .error e => throw s!"graph rejected: {repr e}"
  let obsIds := (nodes.filter (·.observed)).map (·.id)
  let obs : Fin g.n → Bool := fun v => obsIds.contains (g.label v)
  let qs := (root.getObjValAs? (Array Json) "queries").toOption.getD #[]
  let answers ← qs.toList.mapM (runQuery g obs)
  -- Grouped per variable: v is independent of `independentOf` given `given` (its parents).
  let markov := g.verts.filterMap fun v =>
    let others := ((g.localMarkov).filter (·.node == v)).map (·.other)
    if others.isEmpty then none else
      some (Json.mkObj [("node", toJson (g.label v)), ("given", names g (g.deps v)),
        ("independentOf", names g others)])
  return Json.mkObj [("tool", "causal-check"), ("answers", Json.arr answers.toArray),
    ("assumptions", toJson DAG.assumptions),
    ("localMarkov", Json.arr markov.toArray),
    ("localMarkovProof", toJson "DAGlib/Causal/Markov.lean localMarkov_sound (each is a d-separation in the graph) and localMarkov_complete; the step from graph to data is the assumptions above")]

end DAGlib.Tools.Causal
