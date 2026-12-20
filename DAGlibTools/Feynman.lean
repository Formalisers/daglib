/-
  feynman-check: run DAGlib's proved workflow invariant (DAGlib.Workflow.Feynman) on a
  workflow diagram in JSON (schema: docs/contract/feynman-workflow.schema.json).

  Output: { schemaVersion, name, wellFormed, stopsTerminal, outboundNeedsPerson,
            irreversibleNodes, violations: [{node, path: [{from, to, decider, label, source}]}] }
  Each violation path lists the edges nearest the node first. Exit 0 when the diagram is
  well formed (the verdict, pass or fail, is in the report); 2 on unreadable input, bad JSON,
  a bad effect/decider, or a malformed diagram (fail-closed: the invariant is not trusted on
  a diagram that does not hold together).
-/
import Lean.Data.Json
import DAGlib.Workflow.Feynman

namespace DAGlib.Tools.Feynman
open Lean DAGlib.Workflow

def parseEffect (j : Json) : Except String Effect := do
  let k ← j.getObjValAs? String "effect"
  match k with
  | "read" => return .read
  | "reversible" => return .reversible
  | "irreversible" => return .irreversible
  | "stop" => return .stop
  | "wait" => return .wait
  | "trust" => return .trust (← j.getObjValAs? Nat "hours")
  | k => throw s!"unknown effect {k}"

def parseDecider (s : String) : Except String Decider :=
  match s with
  | "code" => .ok .code
  | "model" => .ok .model
  | "human" => .ok .human
  | "wait" => .ok .wait
  | k => .error s!"unknown decider {k}"

def parseNode (j : Json) : Except String Node := do
  return { id := ← j.getObjValAs? String "id", effect := ← parseEffect j,
           label := ← j.getObjValAs? String "label", source := ← j.getObjValAs? String "source" }

def parseEdge (j : Json) : Except String Edge := do
  return { src := ← j.getObjValAs? String "from", dst := ← j.getObjValAs? String "to",
           decider := ← parseDecider (← j.getObjValAs? String "decider"),
           label := ← j.getObjValAs? String "label", source := ← j.getObjValAs? String "source" }

def parse (j : Json) : Except String Workflow := do
  let nodes ← (← j.getObjValAs? (List Json) "nodes").mapM parseNode
  let edges ← (← j.getObjValAs? (List Json) "edges").mapM parseEdge
  return { name := ← j.getObjValAs? String "name", nodes, edges }

def edgeJson (e : Edge) : Json :=
  Json.mkObj [("from", e.src), ("to", e.dst),
    ("decider", match e.decider with | .code => "code" | .model => "model" | .human => "human" | .wait => "wait"),
    ("label", e.label), ("source", e.source)]

def analyse (j : Json) : Except String Json := do
  let w ← parse j
  unless w.wellFormed do throw "diagram is not well formed (duplicate node id or dangling edge)"
  let vs := w.violations
  return Json.mkObj [
    ("name", w.name),
    ("wellFormed", true),
    ("stopsTerminal", w.stopsTerminal),
    ("outboundNeedsPerson", w.outboundNeedsPerson),
    ("irreversibleNodes", Json.arr (w.irreversible.map (fun n => Json.str n.id)).toArray),
    ("violations", Json.arr (vs.map (fun (n, p) =>
      Json.mkObj [("node", n.id), ("path", Json.arr (p.map edgeJson).toArray)])).toArray)]

end DAGlib.Tools.Feynman
