/-
  checkplan: certify a resource-constrained slotted schedule produced by an
  external planner (for example a Python single-person planner) against
  `DAGlib.Schedule.Slotted`.

  Input JSON:
    { "slots": [{"id": "s0", "capMin": 150}, ...],           -- time order
      "tasks": [{"id": "T-071", "durMin": 150,
                 "deps": ["X"], "deadlineSlot": "s5" | null}, ...],  -- any order
      "scheduled": ["T-071", ...],
      "pieces": [{"task": "T-071", "slot": "s3", "min": 120}, ...] }

  Tasks are built into a `DAG` via `DAG.ofList` (Kahn, fail-closed), so any
  order in the input is accepted; a cycle or a dangling `deps` reference is
  reported and rejected. A piece, a `scheduled` entry, or a `deadlineSlot`
  naming an id that resolves to no task/slot is rejected the same way: this
  tool never silently drops a reference it cannot resolve.

  The three checks it prints (`capacityOK`, `coverageOK`, `precedenceOK`) and
  the `valid` verdict are exactly `DAG.capacityOKB` / `coverageOKB` /
  `precedenceOKB` / `validB` from `DAGlib.Schedule.Slotted` — the same
  functions the module's reflection lemmas relate to `CapacityOK` /
  `CoverageOK` / `PrecedenceOK` / `Valid`. `violations` and `deadlineMisses`
  are human-readable diagnostics computed from the same proved building
  blocks (`slotMinutes`, `taskMinutes`, `taskPieces`, `deadlineMisses`), not a
  second, unchecked reimplementation of the rules.
-/
import Lean.Data.Json
import DAGlib.Core.Toposort
import DAGlib.Schedule.Slotted

namespace DAGlib.Tools.CheckPlan
open Lean DAGlib DAGlib.DAG

structure SlotIn where
  id     : String
  capMin : Nat

structure TaskIn where
  id           : String
  durMin       : Nat
  deps         : List String
  deadlineSlot : Option String

structure PieceIn where
  task    : String
  slot    : String
  minutes : Nat

structure Opts where
  path : String

def usage : String := "usage: checkplan <plan.json>"

def parseArgs : List String → Opts → Except String Opts
  | [], o => if o.path.isEmpty then throw usage else pure o
  | p :: rest, o =>
    if o.path.isEmpty then parseArgs rest { o with path := p }
    else throw s!"more than one input path\n{usage}"

def parseSlot (j : Json) : Except String SlotIn := do
  let id ← j.getObjValAs? String "id"
  let capMin ← j.getObjValAs? Nat "capMin"
  pure { id, capMin }

/-- `deadlineSlot` may be absent, JSON `null`, or a string id. -/
def parseDeadlineSlot (j : Json) : Except String (Option String) :=
  match j.getObjVal? "deadlineSlot" with
  | .error _ => pure none
  | .ok Json.null => pure none
  | .ok (Json.str s) => pure (some s)
  | .ok _ => throw "deadlineSlot must be a string id or null"

def parseTask (j : Json) : Except String TaskIn := do
  let id ← j.getObjValAs? String "id"
  let durMin ← j.getObjValAs? Nat "durMin"
  let deps ← match j.getObjVal? "deps" with
    | .error _ => pure []
    | .ok v => match fromJson? (α := List String) v with
      | .ok ds => pure ds
      | .error e => throw s!"{id}: deps is not a list of strings ({e})"
  let deadlineSlot ← parseDeadlineSlot j
  pure { id, durMin, deps, deadlineSlot }

def parsePiece (j : Json) : Except String PieceIn := do
  let task ← j.getObjValAs? String "task"
  let slot ← j.getObjValAs? String "slot"
  let minutes ← j.getObjValAs? Nat "min"
  pure { task, slot, minutes }

def buildErrorMsg : BuildError String → String
  | .duplicate ids => s!"duplicate task ids: {ids}"
  | .dangling ps => s!"dangling task dependency: {ps.map fun (a, b) => a ++ " -> " ++ b}"
  | .cycle walk _ => s!"cycle among tasks: {walk}"
  | .internal msg => s!"internal: {msg}"

/-- Task id `id` as a vertex of `g`, if it resolves. -/
def taskIdx (g : DAG String) (id : String) : Option (Fin g.n) :=
  (List.finRange g.n).find? fun v => g.label v == id

/-- Slot id `id` as an index into `slotIds`, if it resolves. -/
def slotIdxIn (slotIds : List String) (id : String) : Option (Fin slotIds.length) :=
  resolve slotIds id

/-- Runs the checks and builds the report. `Except.error` here means a
    structural failure the caller should fail closed on (exit 2): a dangling
    task dependency, a cycle, or a piece/scheduled/deadline id that names no
    task or slot. -/
def analyse (root : Json) : Except String Json := do
  let slotsJ ← root.getObjVal? "slots"
  let slotArr ← slotsJ.getArr?
  let slots ← slotArr.toList.mapM parseSlot
  let slotIds := slots.map (·.id)
  let dupSlots := (slotIds.filter fun x => slotIds.count x > 1).eraseDups
  if !dupSlots.isEmpty then throw s!"duplicate slot ids: {dupSlots}"

  let tasksJ ← root.getObjVal? "tasks"
  let taskArr ← tasksJ.getArr?
  let tasksIn ← taskArr.toList.mapM parseTask

  let scheduledJ ← root.getObjVal? "scheduled"
  let scheduledIds ← match fromJson? (α := List String) scheduledJ with
    | .ok ss => pure ss
    | .error e => throw s!"scheduled is not a list of strings ({e})"

  let piecesJ ← root.getObjVal? "pieces"
  let pieceArr ← piecesJ.getArr?
  let piecesIn ← pieceArr.toList.mapM parsePiece

  match DAG.ofList (tasksIn.map fun t => (t.id, t.deps)) with
  | .error e => throw (buildErrorMsg e)
  | .ok g =>
    let m := slotIds.length
    let findTask (id : String) : Option TaskIn := tasksIn.find? (·.id == id)
    let dur : Fin g.n → Nat := fun v => ((findTask (g.label v)).map (·.durMin)).getD 0
    let cap : Fin m → Nat := fun s => (slots.map (·.capMin)).getD s.val 0
    let slotIdx (id : String) : Option (Fin m) := slotIdxIn slotIds id

    for id in scheduledIds do
      if (taskIdx g id).isNone then throw s!"scheduled: unknown task id {id}"
    let scheduled : Fin g.n → Bool := fun v => scheduledIds.contains (g.label v)

    let mut pieces : List (g.Piece m) := []
    for p in piecesIn do
      match taskIdx g p.task, slotIdx p.slot with
      | none, _ => throw s!"piece: unknown task id {p.task}"
      | _, none => throw s!"piece: unknown slot id {p.slot}"
      | some tv, some sv => pieces := pieces ++ [{ task := tv, slot := sv, minutes := p.minutes }]

    for t in tasksIn do
      match t.deadlineSlot with
      | none => pure ()
      | some sid => if (slotIdx sid).isNone then throw s!"{t.id}: unknown deadlineSlot {sid}"
    let deadline : Fin g.n → Option (Fin m) := fun v =>
      (findTask (g.label v)).bind (·.deadlineSlot) |>.bind slotIdx

    let capacityOK := g.capacityOKB m pieces cap
    let coverageOK := g.coverageOKB m pieces dur scheduled
    let precedenceOK := g.precedenceOKB m pieces scheduled
    let valid := g.validB m pieces cap dur scheduled

    let capacityViolations := (List.finRange m).filterMap fun s =>
      let used := g.slotMinutes m pieces s
      if used > cap s then
        some s!"slot {slotIds.getD s.val ("#" ++ toString s.val)} over capacity: {used} > {cap s}"
      else none

    let coverageViolations := (List.finRange g.n).filterMap fun v =>
      let id := g.label v
      if scheduled v then
        let got := g.taskMinutes m pieces v
        if got != dur v then some s!"{id}: scheduled pieces sum to {got}, expected {dur v}" else none
      else
        let pcs := g.taskPieces m pieces v
        if !pcs.isEmpty then some s!"{id}: deferred but has {pcs.length} piece(s)" else none

    let precedenceViolations := piecesIn.zip pieces |>.filterMap fun (pin, p) =>
      match g.deps p.task |>.filterMap fun d =>
        let dId := g.label d
        if scheduled d then
          let late := pieces.any fun q => q.task == d && !(q.slot < p.slot)
          if late then some s!"{pin.task}@{pin.slot}: dependency {dId} not finished before it" else none
        else some s!"{pin.task}@{pin.slot}: dependency {dId} is not scheduled"
      with
      | [] => none
      | msgs => some (String.intercalate "; " msgs)

    let violations := capacityViolations ++ coverageViolations ++ precedenceViolations

    let deadlineMissIds := (g.deadlineMisses m pieces scheduled deadline).map g.label

    return Json.mkObj
      [ ("valid", valid)
      , ("capacityOK", capacityOK)
      , ("coverageOK", coverageOK)
      , ("precedenceOK", precedenceOK)
      , ("violations", toJson violations)
      , ("deadlineMisses", toJson deadlineMissIds)
      , ("scheduledMin", totalScheduledMinutes g dur scheduled)
      , ("capacityMin", totalCapacity m cap) ]

end DAGlib.Tools.CheckPlan
