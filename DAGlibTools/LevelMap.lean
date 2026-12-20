/-
  prd.json levels -> refinement.

  The ONLY place the level vocabulary of prd.json means anything. What is read:

    phases[]                 an array of objects: `id` (a string; a phase
                             without one is named `phases[i]` and cannot be
                             referenced), `name`, `status` (through the
                             status table of `DAGlibTools.StatusMap`; the
                             stored progress), `prioritization.effort` (the
                             estimate; `estimatedHours` / `estimatedEffort` /
                             `estimatedDuration` are free text in another
                             unit and are listed as unread, never parsed),
                             `requirements` (requirement ids: the phase's
                             members), dependency and blocker keys (ids of
                             phases or requirements of the same file; free
                             text naming none holds the phase).
    requirement.phase        a string naming a phase id of the same file:
                             the requirement's parent. A non-string value
                             (integers occur) is reported, never matched.
    requirement.subtasks[]   objects with `id`, optional `status` and
    requirement.children[]   `prioritization.effort` / `effort`: the
                             requirement's members. Any other shape (a list
                             of strings, an object) is reported as
                             unsupported and not read.

  Goals are NOT read: schemas/prd.schema.json defines no field relating a
  requirement to a goal (a `goalRef` key occurs on four requirements of one
  file and is outside the schema), and a forest holds one parent per vertex,
  so a second partition of the requirements would need a second forest.

  Every unresolved or conflicting reference is reported under
  `danglingLevelRefs`; nothing is guessed (a requirement listed by two phases,
  or whose `phase` names one phase while another phase lists it, gets no
  parent and a report row).

  Survey of real files: `phases` arrays, `phase` fields (strings, occasionally
  integers) and phase-level `requirements` lists all occur; no requirement
  carries `subtasks` or `children`.
-/
import Lean.Data.Json
import DAGlibTools.StatusMap

namespace DAGlib.Tools
open Lean

/-- A member written inside a requirement (`subtasks` / `children`). -/
structure SubItem where
  id     : String
  status : Option String
  effort : Option Nat
  deriving Repr, Inhabited

/-- What one requirement says about its levels. -/
structure LevelRefs where
  /-- The raw `phase` value, if present. -/
  phaseRef       : Option Json := none
  /-- Members read from `subtasks` / `children`. -/
  subs           : List SubItem := []
  /-- (key, raw value) for a `subtasks` / `children` shape not read. -/
  subUnsupported : List (String × Json) := []
  deriving Inhabited

/-- Keys inside a requirement that hold its own refinement. -/
def subtaskKeys : List String := ["subtasks", "children"]

/-- The natural number at `prioritization.effort`, else at `effort`. -/
def effortOf (j : Json) : Option Nat :=
  match ((j.getObjVal? "prioritization").bind (·.getObjVal? "effort")).toOption.bind (·.getNat?.toOption) with
  | some e => some e
  | none => (j.getObjVal? "effort").toOption.bind (·.getNat?.toOption)

/-- A list of objects with a string `id`; anything else is unsupported. -/
def parseSubItems (j : Json) : Option (List SubItem) :=
  match j with
  | .arr a => a.toList.mapM fun
    | e@(.obj _) => (e.getObjValAs? String "id").toOption.map fun id =>
        { id, status := (e.getObjValAs? String "status").toOption, effort := effortOf e }
    | _ => none
  | _ => none

def parseLevelRefs (j : Json) : LevelRefs :=
  let phaseRef := (j.getObjVal? "phase").toOption
  let read := subtaskKeys.filterMap fun k => (j.getObjVal? k).toOption.map fun v =>
    match v with
    | .null => (k, some [])
    | _ => (k, (parseSubItems v).map fun items => items)
  { phaseRef
    subs := read.flatMap fun (_, r) => r.getD []
    subUnsupported := read.filterMap fun (k, r) =>
      if r.isNone then (j.getObjVal? k).toOption.map (k, ·) else none }

/-- One entry of `phases[]`. -/
structure PhaseNode where
  index        : Nat
  /-- `id` when it is a string. -/
  id           : Option String
  name         : String
  /-- The raw `status`. -/
  status       : Option String
  /-- `prioritization.effort`. -/
  estimate     : Option Nat
  /-- Estimate keys present but in another unit (not read). -/
  estimateUnread : List String
  /-- Entries of the dependency / blocker keys, as texts. -/
  deps         : List String
  /-- String entries of `requirements`. -/
  requirements : List String
  /-- `requirements` held a non-string entry. -/
  requirementsUnsupported : Bool
  /-- `tasks[]` count (free text, not a relation). -/
  tasks        : Nat
  deriving Repr, Inhabited

/-- The display id of a phase: its `id`, else its position. -/
def PhaseNode.label (p : PhaseNode) : String := p.id.getD s!"phases[{p.index}]"

def phaseEstimateKeys : List String := ["estimatedHours", "estimatedEffort", "estimatedDuration"]

/-- Dependency and blocker keys read on a phase. Each entry is an id of a
    phase or requirement of the same file, or free text. -/
def phaseDepKeys : List String :=
  ["dependsOn", "depends_on", "dependencies", "blockedBy", "blocked_by", "blockedOn",
   "blocker", "blockers", "prerequisite", "prerequisites"]

/-- Strings, or lists of strings / objects (an object stands by its `id`). -/
def depTexts : Json → List String
  | .null => []
  | .str s => if s.isEmpty then [] else [s]
  | .arr a => a.toList.flatMap fun
    | .str s => if s.isEmpty then [] else [s]
    | j@(.obj _) => [(j.getObjValAs? String "id").toOption.getD j.compress]
    | other => [other.compress]
  | j@(.obj _) => [(j.getObjValAs? String "id").toOption.getD j.compress]
  | other => [other.compress]

/-- The levels one file declares. -/
structure LevelFile where
  path   : String
  /-- `none`: no `phases` array. -/
  phases : Option (List PhaseNode)
  /-- Entries of `phases` that are not objects, by position. -/
  phasesUnsupported : List Nat
  deriving Inhabited

def parsePhaseNode (i : Nat) (j : Json) : PhaseNode :=
  let field (k : String) : Json := (j.getObjVal? k).toOption.getD .null
  let reqs := match field "requirements" with
    | .arr a => a.toList
    | .null => []
    | other => [other]
  { index := i
    id := (j.getObjValAs? String "id").toOption
    name := (j.getObjValAs? String "name").toOption.getD
      ((j.getObjValAs? String "title").toOption.getD "")
    status := (j.getObjValAs? String "status").toOption
    estimate := ((j.getObjVal? "prioritization").bind (·.getObjVal? "effort")).toOption.bind
      (·.getNat?.toOption)
    estimateUnread := phaseEstimateKeys.filter fun k => (j.getObjVal? k).toOption.isSome
    deps := (phaseDepKeys.flatMap fun k => depTexts (field k)).eraseDups
    requirements := reqs.filterMap fun | .str s => some s | _ => none
    requirementsUnsupported := reqs.any fun | .str _ => false | _ => true
    tasks := match field "tasks" with | .arr a => a.size | _ => 0 }

def parseLevelFile (path : String) (root : Json) : LevelFile :=
  match root.getObjVal? "phases" with
  | .ok (.arr a) =>
    let entries := a.toList.zipIdx
    { path
      phases := some (entries.filterMap fun (j, i) => match j with
        | .obj _ => some (parsePhaseNode i j)
        | _ => none)
      phasesUnsupported := entries.filterMap fun (j, i) => match j with
        | .obj _ => none
        | _ => some i }
  | _ => { path, phases := none, phasesUnsupported := [] }

/-- The stored progress of a phase: its status through the status table. -/
def PhaseNode.stored (p : PhaseNode) : Option Phase :=
  p.status.bind fun s => (statusMeaning s).map (·.phase)

end DAGlib.Tools
