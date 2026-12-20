/-
  causal-standard: run DAGlib's causal standard (DAGlib/Causal/Standard.lean)
  on an annotated graph in JSON.

  Input (a causal-model graph, plus the standard's fields):
    { "kind": "causal" | "plan" | "composite",
      "nodes": [{"id": "V", "parents": ["P"], "measure": "how V is measured",
                 "mechanisms": {"P": "how P changes V"}}],
      "assumptions": ["<each of DAG.assumptions, verbatim>"],
      "markovTests": [{"node": "V", "other": "W", "status": "notRefuted" | "refuted" | "noData"}] }

  For kind "causal" the verdict `meets` is exactly `meetsB`, which `meetsB_iff`
  proves equal to the standard `Meets`. `failures` names each failing node, edge
  or implication; it is a diagnostic for breaking the graph down, not the verdict.
  Kinds "plan" and "composite" are reported, not judged here: `Admissible` is
  applied by scripts/gates/causal_dag_standard.py, which reads the parts.
-/
import Lean.Data.Json
import DAGlib.Core.Toposort
import DAGlib.Causal.Standard

namespace DAGlib.Tools.CausalStandard
open Lean DAGlib DAG

structure NodeIn where
  id : String
  parents : List String
  measure : String
  mechanisms : List (String × String)

def parseNode (j : Json) : Except String NodeIn := do
  let id ← j.getObjValAs? String "id"
  let parents := (j.getObjValAs? (List String) "parents").toOption.getD []
  let measure := (j.getObjValAs? String "measure").toOption.getD ""
  let mechanisms := match j.getObjVal? "mechanisms" with
    | .ok (.obj kvs) => kvs.toList.filterMap fun (k, v) =>
        match v with | .str s => some (k, s) | _ => none
    | _ => []
  return { id, parents, measure, mechanisms }

def parseStatus : String → Except String TestStatus
  | "notRefuted" => .ok .notRefuted
  | "refuted" => .ok .refuted
  | "noData" => .ok .noData
  | s => .error s!"unknown test status {s}"

def analyse (root : Json) : Except String Json := do
  let kind := (root.getObjValAs? String "kind").toOption.getD ""
  unless kind == "causal" || kind == "plan" || kind == "composite" do
    throw "every graph must declare kind: causal, plan or composite"
  if kind != "causal" then
    return Json.mkObj [("tool", "causal-standard"), ("kind", kind), ("meets", Json.null)]
  let nodes ← (← root.getObjValAs? (Array Json) "nodes").toList.mapM parseNode
  let g ← match DAG.ofList (nodes.map (fun n => (n.id, n.parents))) with
    | .ok g => pure g
    | .error e => throw s!"graph rejected: {repr e}"
  let find (v : Fin g.n) : Option NodeIn := nodes.find? (·.id == g.label v)
  let assumed := (root.getObjValAs? (List String) "assumptions").toOption.getD []
  let tests ← ((root.getObjValAs? (Array Json) "markovTests").toOption.getD #[]).toList.mapM fun t => do
    return ((← t.getObjValAs? String "node"), (← t.getObjValAs? String "other"),
            (← parseStatus (← t.getObjValAs? String "status")))
  let a : Annot g :=
    { mech := fun u v => ((find v).bind fun n => n.mechanisms.lookup (g.label u)).getD ""
      measure := fun v => ((find v).map (·.measure)).getD ""
      assumed
      status := fun v w =>
        match tests.find? (fun (x, y, _) => x == g.label v && y == g.label w) with
        | some (_, _, s) => s
        | none => .untested }
  let edgeFails := g.verts.flatMap fun v => (g.deps v).filterMap fun u =>
    if a.mech u v == "" then some s!"edge {g.label u} -> {g.label v}: no mechanism" else none
  let nodeFails := g.verts.filterMap fun v =>
    if a.measure v == "" then some s!"node {g.label v}: no measure" else none
  let assFails := DAG.assumptions.filterMap fun s =>
    if assumed.contains s then none else some s!"assumption not stated: {s}"
  let mkFails := g.localMarkov.filterMap fun s =>
    match a.status s.node s.other with
    | .refuted => some s!"refuted by data: {g.label s.node} ⊥ {g.label s.other} | parents"
    | .untested => some s!"not submitted to the tester: {g.label s.node} ⊥ {g.label s.other} | parents"
    | _ => none
  return Json.mkObj [("tool", "causal-standard"), ("kind", kind),
    ("meets", Json.bool (meetsB a)),
    ("failures", toJson (edgeFails ++ nodeFails ++ assFails ++ mkFails)),
    ("implications", toJson g.localMarkov.length),
    ("proof", toJson "DAGlib/Causal/Standard.lean meetsB_iff: `meets` is exactly the standard `Meets`; assumptions are stated, never proved; noData and notRefuted are not confirmation")]

end DAGlib.Tools.CausalStandard
