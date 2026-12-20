/-
  prd-dag: run DAGlib's proved definitions on a real prd.json.

  Reads `requirements[]` (`id`, dependency keys `dependsOn` / `depends_on` /
  `dependencies`, blocker keys `blockedBy` / `blocker` / `blockers`, `status`,
  `prioritization.effort`, and `owner` / `blockerKind` / due keys); any other
  dependency-looking key is an error,
  builds the DAG with `DAG.ofList` (fail-closed, certificate-checked), and
  reports the remaining-work schedule: earliest/latest start, slack, the
  critical tasks, the critical chain and the ready set. Durations are WSJF
  `effort`. A status spelling becomes a `DAGlib.Phase` through the table in
  `DAGlibTools.StatusMap`: done, dropped and parked carry zero
  remaining work (`phasedDur`), only done unblocks dependants (`Ready`), and
  a non-canonical spelling is reported under `nonCanonicalStatuses`; an
  unknown one fails the run unless `--allow-unknown-status`.

  `--today YYYY-MM-DD` reads the due keys of `DAGlibTools.DueMap`
  and reports `deadlines[]` with the verdict of `DAGlib.Schedule.Clock`
  (ok / atRisk / missed); `--strict-deadlines` makes a miss exit 1.
  `readyBy` / `waitingOnBy` split the ready set and the waiting
  requirements by resource class (`DAGlibTools.ClassMap`: owner, else
  blockerKind), the partition `DAGlib.Schedule.Resource` proves.

  Nothing is guessed: a requirement with no numeric effort is an error unless
  `--default-duration N` is given, and the output lists every id that used it.
  A dependency on an id not in the file is an error unless `--allow-external`
  is given; then it is listed and keeps its requirement out of `ready` (an
  unknown dependency is never assumed delivered). Free-text blockers are
  listed under `externalBlockers` and likewise keep a requirement out of `ready`.

  The numbers come from `est` / `lst` / `slack`, the same definitions that
  `DAGlib.Schedule.CPM` proves feasible and optimal; the compiled evaluator is
  the only trusted step beyond the kernel.

  Forest mode (`--forest` / `--forest-root`) lives in
  `DAGlibTools.PrdForest`: it resolves references across a set of prd.json
  files into file-qualified ids and hands the result to the same `schedule`.
-/
import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet
import DAGlib.Core.Toposort
import DAGlib.Core.Tabulate
import DAGlib.Schedule.CPM
import DAGlib.Schedule.Critical
import DAGlib.Schedule.Parallel
import DAGlib.Schedule.ListSchedule
import DAGlib.Schedule.Clock
import DAGlib.Schedule.Resource
import DAGlibTools.StatusMap
import DAGlibTools.DueMap
import DAGlibTools.ClassMap
import DAGlibTools.LevelMap
import DAGlibTools.Levels
import DAGlibTools.Width

namespace DAGlib.Tools
open Lean

structure Task where
  id       : String
  /-- References from the dependency keys (must be requirement ids). -/
  deps     : List String
  /-- References from the blocker keys (ids, or free-text external blockers). -/
  blockers : List String
  status   : String
  effort   : Option Nat
  /-- Who can clear the blocker (schema enum); none = unspecified. -/
  kind     : Option String := none
  /-- `owner`, as written (a non-string owner is its compressed JSON). -/
  owner    : Option String := none
  /-- (due key, raw value) for every `dueKeys` entry present. -/
  dues     : List (String × Json) := []
  /-- (key, raw value) for every `dueOtherUnitKeys` entry present. -/
  dueOther : List (String × Json) := []
  /-- Due-looking keys the adapter does not classify. -/
  dueUnknown : List String := []
  /-- Forest mode: (prd.json path, bare id) of this requirement; `id` is then
      the file-qualified `path#id`. `none` in single-file mode. -/
  origin   : Option (String × String) := none
  /-- `phase`, `subtasks` / `children`, as read by `DAGlibTools.LevelMap`. -/
  levels   : LevelRefs := {}

structure Opts where
  path            : String
  defaultDuration : Option Nat := none
  allowExternal   : Bool := false
  workers         : Option Nat := none
  /-- Forest mode: explicit prd.json paths (`--forest a b c`). -/
  forest          : List String := []
  /-- Forest mode: a directory walked for prd.json files (`--forest-root`). -/
  forestRoot      : Option String := none
  /-- map an unknown status spelling to pending (and report it)
      instead of failing the run. -/
  allowUnknownStatus : Bool := false
  /-- `now`, as a day number (see `DAGlibTools.DueMap`). -/
  today           : Option Nat := none
  /-- a missed deadline fails the run. -/
  strictDeadlines : Bool := false
  /-- how far members' work may fall short of a group's estimate and
      still count as covering it (`MECE` exhaustiveness). -/
  meceTolerance   : Nat := 0

def Opts.isForest (o : Opts) : Bool := !o.forest.isEmpty || o.forestRoot.isSome

/-- The meaning of a task's status: the table, or the `--allow-unknown-status`
    reading. `schedule` refuses unknown spellings first unless that flag is
    set, so this default is only ever applied with consent. -/
def Task.meaning (t : Task) : StatusMeaning := (statusMeaning t.status).getD unknownStatusMeaning
def Task.phase (t : Task) : Phase := t.meaning.phase

/-- Dependency keys: every entry must be a requirement id (else dangling). -/
def dependencyKeys : List String := ["dependsOn", "depends_on", "dependencies"]

/-- Blocker keys: an entry that is an id, or free text naming known ids, gives
    edges; free text naming no id is an external blocker that keeps the
    requirement out of `ready`. Objects are accepted as opaque blockers. -/
def blockerKeys : List String :=
  ["blockedBy", "blocked_by", "blockedOn", "blocker", "blockers", "blockedReason",
   "blockerFinding", "prerequisite", "prerequisites", "externalDependsOn"]

/-- Reverse keys: `X.blocks = [Y]` means `Y` depends on `X`. -/
def reverseKeys : List String := ["blocks"]

/-- Prose about dependencies that is explicitly not a dependency, and the
    typed `blockerKind` field (read separately). -/
def annotationKeys : List String := ["dependencyNote", "blockerKind"]

def blockerKinds : List String := ["agent", "owner-gated", "owner-fact", "partner", "external"]

/-- Substrings that make a requirement key look like a dependency. A matching
    key not listed above fails the run, so a new alias can never be silently
    read as "no dependencies". Motivation: a tool that read only
    `dependsOn`, the minority key, missed many variants in real files. -/
def dependencyLike : List String :=
  ["depend", "block", "prereq", "requires", "predecessor", "upstream"]

def containsSub (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- Strict: a string or a list of strings (ids expected). -/
def strList (id key : String) : Json → Except String (List String)
  | .null => pure []
  | .str s => pure (if s.isEmpty then [] else [s])
  | .arr a => a.toList.mapM fun
      | .str s => pure s
      | other => throw s!"{id}: {key} holds a non-string entry {other.compress}"
  | other => throw s!"{id}: {key} is neither a string nor a list ({other.compress})"

/-- Lenient: strings, objects, or lists of either; each becomes one text. -/
def oneText : Json → List String
  | .null => []
  | .str s => if s.isEmpty then [] else [s]
  | .bool false => []
  | j@(.obj _) => [(j.getObjValAs? String "id").toOption.getD j.compress]
  | other => [other.compress]

def blockerTexts : Json → List String
  | .arr a => a.toList.flatMap oneText
  | j => oneText j

def keysOf : Json → List String
  | .obj kvs => kvs.toList.map (·.1)
  | _ => []

structure Raw where
  task   : Task
  blocks : List String

/-- Parse one requirement with the given dependency / blocker key sets
    (single-file mode uses `dependencyKeys` / `blockerKeys`; forest mode moves
    `externalDependsOn` across). -/
def parseTaskWith (depKeys blkKeys : List String) (j : Json) : Except String Raw := do
  let id ← j.getObjValAs? String "id"
  let known := depKeys ++ blkKeys ++ reverseKeys ++ annotationKeys
  let unknown := (keysOf j).filter fun k =>
    !known.contains k && dependencyLike.any (containsSub k.toLower ·)
  unless unknown.isEmpty do
    throw s!"unrecognised-dependency-key: {id} has {unknown}"
  let field (k : String) : Json := (j.getObjVal? k).toOption.getD .null
  let deps ← depKeys.mapM fun k => strList id k (field k)
  let blocks ← reverseKeys.mapM fun k => strList id k (field k)
  let blockers := blkKeys.flatMap fun k => blockerTexts (field k)
  let status := (j.getObjValAs? String "status").toOption.getD ""
  let effort := ((j.getObjVal? "prioritization").bind (·.getObjVal? "effort")).toOption.bind
    fun e => e.getNat?.toOption
  let kind := (j.getObjValAs? String "blockerKind").toOption
  if let some k := kind then
    unless blockerKinds.contains k do
      throw s!"unrecognised-dependency-key: {id} has blockerKind {k}, not one of {blockerKinds}"
  let owner := (j.getObjVal? "owner").toOption.map fun
    | .str o => o
    | other => other.compress
  -- Due keys: recorded here, read only under --today.
  let dueKnown := dueKeys ++ dueOtherUnitKeys ++ dueAnnotationKeys
  let dueUnknown := (keysOf j).filter fun k =>
    !dueKnown.contains k && dueLike.any (containsSub k.toLower ·)
  let dues := dueKeys.filterMap fun k => (j.getObjVal? k).toOption.map (k, ·)
  let dueOther := dueOtherUnitKeys.filterMap fun k => (j.getObjVal? k).toOption.map (k, ·)
  pure { task := { id, deps := (deps.flatten.filter (!·.isEmpty)).eraseDups,
                   blockers := blockers.eraseDups, status, effort, kind, owner,
                   dues, dueOther, dueUnknown, levels := parseLevelRefs j },
         blocks := blocks.flatten }

def parseTask : Json → Except String Raw := parseTaskWith dependencyKeys blockerKeys

/-- Tokens of a free-text blocker that could be ids. -/
def idTokens (s : String) : List String :=
  ((s.map fun c => if c.isAlphanum || c == '-' || c == '_' || c == '.' then c else ' ').splitOn " ").filter
    (!·.isEmpty)

def parseTasksWith (depKeys blkKeys : List String) (root : Json) : Except String (List Raw) := do
  let reqs ← root.getObjVal? "requirements"
  match reqs.getArr? with
  | .ok arr => arr.toList.mapM (parseTaskWith depKeys blkKeys)
  | .error _ =>
    -- Phased form: an object whose values are arrays of requirements.
    match reqs with
    | .obj kvs => do
      let phases := kvs.toList.filterMap fun (_, v) => v.getArr?.toOption
      (phases.flatMap Array.toList).mapM (parseTaskWith depKeys blkKeys)
    | _ => throw "requirements is neither an array nor a phased object"

def parseTasks : Json → Except String (List Raw) := parseTasksWith dependencyKeys blockerKeys

def errorJson : BuildError String → Json
  | .duplicate ids => Json.mkObj [("error", "duplicate-ids"), ("ids", toJson ids)]
  | .dangling ps => Json.mkObj [("error", "dangling-dependencies"),
      ("pairs", toJson (ps.map fun (a, b) => Json.mkObj [("requirement", a), ("dependsOn", b)]))]
  | .cycle walk stuck => Json.mkObj [("error", "cycle"),
      ("cycle", toJson walk), ("stuck", toJson stuck)]
  | .internal msg => Json.mkObj [("error", "internal"), ("message", msg)]

/-- Everything `schedule` needs once every reference has been resolved to an
    id of the task set, whether that set is one file or a forest. -/
structure Resolved where
  source          : String
  name            : String
  /-- `deps` hold only ids of this set: the edges. -/
  tasks           : List Task
  /-- Requirements waiting on something outside the set: never `ready`. -/
  waitingExternal : List String
  /-- (requirement, dependency-key entry that is not an id of the set). -/
  external        : List (String × String)
  /-- (requirement, free-text blocker naming no id of the set). -/
  freeBlockers    : List (String × String)
  /-- (requirement, `blocks` target that is not an id of the set). -/
  reverseDangling : List (String × String)
  /-- Extra top-level report fields (forest mode: census, cross edges). -/
  extra           : List (String × Json) := []
  /-- the levels each file declares (`phases[]`), one entry per file. -/
  levelFiles      : List LevelFile := []

/-- Forest mode adds `prdPath` and `reqId` to a row; single-file rows are
    unchanged (the fields are absent, not null). -/
def originFields (t? : Option Task) : List (String × Json) :=
  match t?.bind (·.origin) with
  | some (p, r) => [("prdPath", p), ("reqId", r)]
  | none => []

/-- A Json object keyed by class, classes in sorted order. -/
def byClass (rows : List (String × String)) : Json :=
  let classes := (rows.map (·.1)).eraseDups.toArray.qsort (· < ·)
  Json.mkObj (classes.toList.map fun c => (c, toJson ((rows.filter (·.1 == c)).map (·.2))))

/-- Rows grouped by a key, keys in sorted order, each with its ids. -/
def groupSorted (rows : List (List (String × Json) × String × String)) : List Json :=
  -- (row fields, sort key, id)
  let keys := (rows.map (·.2.1)).eraseDups.toArray.qsort (· < ·)
  keys.toList.map fun k =>
    let mine := rows.filter (·.2.1 == k)
    Json.mkObj ((mine.head?.map (·.1)).getD [] ++ [("ids", toJson (mine.map (·.2.2)))])

def verdictName : Verdict → String
  | .ok => "ok"
  | .atRisk => "atRisk"
  | .missed => "missed"

/-- one requirement as the level layer sees it. -/
def levelReqAt (label : String) (t? : Option Task) (phase : Phase) (rawDur : Nat) (held : Bool)
    (external : List String) : Levels.ReqInfo :=
  { id := label,
    path := (t?.bind (·.origin.map (·.1))).getD "",
    bare := (t?.bind (·.origin.map (·.2))).getD label,
    status := (t?.map (·.status)).getD "",
    phase, rawDur, held,
    levels := (t?.map (·.levels)).getD {},
    external }

/-- Build the DAG and report the schedule. Returns the report and whether the
    analysis succeeded. -/
def schedule (o : Opts) (r : Resolved) : Except String (Json × Bool) := do
  let tasks := r.tasks
  -- every spelling is in the table, or the run says which are not.
  let unknownStatus := tasks.filter fun t => (statusMeaning t.status).isNone
  if !unknownStatus.isEmpty && !o.allowUnknownStatus then
    return (Json.mkObj [("error", "unknown-status"),
      ("ids", toJson (unknownStatus.map (·.id))),
      ("statuses", toJson (unknownStatus.map (·.status)).eraseDups),
      ("hint", "canonicalise the status (schema enum), add the spelling to DAGlibTools/StatusMap.lean, or pass --allow-unknown-status to read it as pending")], false)
  let missing := tasks.filter fun t => t.phase.remaining && t.effort.isNone
  if !missing.isEmpty && o.defaultDuration.isNone then
    return (Json.mkObj [("error", "missing-effort"),
      ("ids", toJson (missing.map (·.id))),
      ("hint", "set prioritization.effort, or pass --default-duration N")], false)
  -- under --today, every due-looking key is classified or the run fails.
  if o.today.isSome then
    let bad := tasks.filter fun t => !t.dueUnknown.isEmpty
    if !bad.isEmpty then
      return (Json.mkObj [("error", "unrecognised-due-key"),
        ("detail", toJson (bad.map fun t => Json.mkObj [("requirement", t.id), ("keys", toJson t.dueUnknown)])),
        ("hint", "classify the key in DAGlibTools/DueMap.lean (due, other unit, or annotation)")], false)
  match DAG.ofList (tasks.map fun t => (t.id, t.deps)) with
  | .error e => return (errorJson e, false)
  | .ok g0 =>
    -- The same graph (`tabulate_eq`) with O(1) `deps` / `label`: `ofOrdered`'s
    -- list-indexed functions made the backward pass cubic at forest scale.
    let g := g0.tabulate
    -- Tasks by id, hashed once: `find` runs inside every per-vertex loop.
    let table : Std.HashMap String Task := tasks.foldl (fun m t => m.insert t.id t) {}
    let find (id : String) : Option Task := table[id]?
    let verts := List.finRange g.n
    -- Phase, estimate, hold and class per vertex, each looked up once into an
    -- array: these are called inside the scheduler's inner loops.
    let phaseArr : Array Phase := (verts.map fun v => ((find (g.label v)).map Task.phase).getD .pending).toArray
    let phase : Fin g.n → Phase := fun v => phaseArr[v.val]?.getD .pending
    let rawArr : Array Nat := (verts.map fun v =>
      ((find (g.label v)).bind (·.effort)).getD (o.defaultDuration.getD 0)).toArray
    let rawDur : Fin g.n → Nat := fun v => rawArr[v.val]?.getD 0
    -- Remaining duration (`phasedDur`): the estimate for pending / active
    -- tasks, 0 for done, parked and dropped ones. Tabulated once: `dur` is
    -- called inside the scheduler's inner loops.
    let durArr : Array Nat := (verts.map (g.phasedDur phase rawDur)).toArray
    let dur : Fin g.n → Nat := fun v => durArr[v.val]?.getD 0
    let waitingSet : Std.HashSet String := r.waitingExternal.foldl (·.insert ·) {}
    let heldArr : Array Bool := (verts.map fun v =>
      ((find (g.label v)).map (·.meaning.held)).getD false || waitingSet.contains (g.label v)).toArray
    let held : Fin g.n → Bool := fun v => heldArr[v.val]?.getD false
    let clsArr : Array String := (verts.map fun v =>
      ((find (g.label v)).map fun t => (classOf t.owner t.kind).1).getD defaultClass).toArray
    let cls : Fin g.n → String := fun v => clsArr[v.val]?.getD defaultClass
    -- One table each (entries = est / lst by estFast_eq / lstFast_eq).
    let estA := g.estTable dur
    let lstA := g.lstTable dur
    let estOf (v : Fin g.n) : Nat := estA[v.val]?.getD 0
    let lstOf (v : Fin g.n) : Nat := lstA[v.val]?.getD 0
    let done (v : Fin g.n) : Bool := (phase v).unblocks
    let row (v : Fin g.n) : Json :=
      let t? := find (g.label v)
      Json.mkObj (([("id", g.label v), ("status", (t?.map (·.status)).getD ""),
        ("duration", dur v), ("est", estOf v), ("lst", lstOf v),
        ("slack", lstOf v - estOf v)] : List (String × Json)) ++ originFields t?)
    let open_ := verts.filter fun v => !(phase v).terminal
    let planned := open_.filter fun v => (phase v).remaining
    -- `CriticalRemaining` on the tables: remaining work and zero slack.
    let critical := (planned.filter fun v => lstOf v - estOf v == 0).map g.label
    -- `Ready`: remaining work, not held, every dependency done (readyB_iff).
    let readyV := g.readyList phase held
    let ready := readyV.map g.label
    let readySet : Std.HashSet String := ready.foldl (·.insert ·) {}
    let blockedByAbandoned := (open_.filter fun v =>
      (g.deps v).any fun d => phase d == .dropped).map g.label
    let doneBeforeDeps := (verts.filter fun v =>
      done v && (g.deps v).any fun d => !done d).map g.label
    let waiting := planned.filter fun v => !readySet.contains (g.label v)
    -- the ready set by class (`readyForList`, a partition of `ready`
    -- by `readyFor_partition`), and the waiting requirements by the classes
    -- of their unmet dependencies (`waitingOn`).
    let classes := (readyV.map cls).eraseDups
    let readyBy := byClass (classes.flatMap fun c =>
      (g.readyForList phase held cls c).map fun v => (c, g.label v))
    let waitingOnBy := byClass (waiting.flatMap fun v =>
      (g.waitingOn phase cls v).eraseDups.map fun c => (c, g.label v))
    let nonCanonicalOwners := groupSorted (tasks.filterMap fun t =>
      if (classOf t.owner t.kind).2 then none else
        let path := (t.origin.map (·.1)).getD ""
        some (originFields (some t) ++ [("owner", toJson ((classOf t.owner t.kind).1))],
          path ++ "\x00" ++ (classOf t.owner t.kind).1, t.id))
    -- every non-canonical spelling, with the mapping applied.
    let nonCanonical := groupSorted (tasks.filterMap fun t =>
      if t.meaning.canonical then none else
        let path := (t.origin.map (·.1)).getD ""
        some (originFields (some t) ++ [("status", toJson t.status),
            ("phase", toJson (phaseName t.phase)), ("held", toJson t.meaning.held),
            ("unknown", toJson (statusMeaning t.status).isNone)],
          path ++ "\x00" ++ t.status, t.id))
    -- due ticks, verdicts, and what could not be translated.
    let (deadlineFields, missedCount) : List (String × Json) × Nat := match o.today with
      | none => ([], 0)
      | some now =>
        let untranslated : List Json := tasks.flatMap fun t =>
          let parsed := t.dues.map fun (k, v) => (k, v, match v with
            | .str x => daysOfIso x
            | _ => none)
          let badRows := (parsed.filter fun (_, _, d) => d.isNone).map fun (k, v, _) =>
            Json.mkObj (([("requirement", toJson t.id), ("key", toJson k), ("value", v),
              ("reason", toJson "not a YYYY-MM-DD date on or after 1970-01-01")] : List (String × Json)) ++ originFields (some t))
          let ticks := (parsed.filterMap fun (_, _, d) => d).eraseDups
          let disagree := if ticks.length > 1 then
            [Json.mkObj (([("requirement", toJson t.id),
              ("keys", toJson (t.dues.map (·.1))),
              ("values", toJson (t.dues.map (·.2))),
              ("reason", toJson "several due keys with different dates")] : List (String × Json)) ++ originFields (some t))]
            else []
          let other := t.dueOther.map fun (k, v) =>
            Json.mkObj (([("requirement", toJson t.id), ("key", toJson k), ("value", v),
              ("reason", toJson "a due in a unit this adapter does not read (not days)")] : List (String × Json)) ++ originFields (some t))
          badRows ++ disagree ++ other
        -- The due tick of a task: its one agreed date; none when a key is
        -- unparsable or the keys disagree (reported above, never guessed),
        -- and none for tasks without remaining work (a deadline on done,
        -- dropped or parked work is moot).
        let dueArr : Array (Option Nat) := (verts.map fun v =>
          if !(phase v).remaining then none else
          match find (g.label v) with
          | none => none
          | some t =>
            let parsed := t.dues.map fun (_, v) => match v with | .str x => daysOfIso x | _ => none
            if parsed.any (·.isNone) then none else
            match parsed.filterMap id |>.eraseDups with
            | [d] => some d
            | _ => none).toArray
        let due : Fin g.n → Option Nat := fun v => dueArr[v.val]?.getD none
        -- `verdictAt` on the tables is `verdict` (verdict_eq_verdictAt).
        let rows := verts.filterMap fun v =>
          match due v, DAG.verdictAt now (estOf v) (lstOf v) (dur v) (due v) with
          | some d, some verdict =>
            let t? := find (g.label v)
            some (Json.mkObj (([("task", toJson (g.label v)), ("due", toJson (isoOfDays d)),
              ("finishNoEarlierThan", toJson (isoOfDays (now + estOf v + dur v))),
              ("finishNoLaterThan", toJson (isoOfDays (now + lstOf v + dur v))),
              ("verdict", toJson (verdictName verdict))] : List (String × Json)) ++ originFields t?), verdict)
          | _, _ => none
        let count (x : Verdict) : Nat := (rows.filter fun (_, w) => w == x).length
        ([("today", toJson (isoOfDays now)),
          ("deadlines", toJson (rows.map (·.1))),
          ("deadlineCounts", Json.mkObj [("ok", toJson (count .ok)), ("atRisk", toJson (count .atRisk)),
            ("missed", toJson (count .missed))])] ++
          (if untranslated.isEmpty then [] else [("dueUntranslated", toJson untranslated)]),
         count .missed)
    -- levels as refinement. Keys appear only when a file declares a
    -- level; the schedule above is untouched.
    let externalOf : Std.HashMap String (List String) :=
      r.external.foldl (fun m (a, b) => m.insert a (m.getD a [] ++ [b])) {}
    let levelReqs := verts.map fun v =>
      levelReqAt (g.label v) (find (g.label v)) (phase v) (rawDur v) (held v) (externalOf.getD (g.label v) [])
    let levelFields := Levels.report
      { files := r.levelFiles, reqs := levelReqs, tolerance := o.meceTolerance,
        defaultDuration := o.defaultDuration, forest := o.isForest }
    return (Json.mkObj (([
      ("source", r.source), ("name", r.name),
      ("remainingMakespan", g.makespan dur),
      ("order", toJson (verts.map g.label)),
      ("ready", toJson ready),
      ("critical", toJson critical),
      -- The proved chain (`criticalChain_spec`) minus zero-duration steps
      -- (closed or parked items); the duration sum is unchanged.
      ("criticalChain", toJson (((g.criticalChain dur).filter fun v => dur v > 0).map g.label)),
      -- With m workers: no schedule beats max(L, ⌈W/m⌉) (work_le, makespan_le);
      -- every greedy one finishes by ⌊(W + (m-1)·L)/m⌋ (graham).
      ("parallelBounds", toJson ((List.range 4).map fun i =>
        let m : Nat := i + 1
        let W : Nat := g.work dur
        let L : Nat := g.makespan dur
        let lower : Nat := max L ((W + m - 1) / m)
        let upper : Nat := (W + (m - 1) * L) / m
        Json.mkObj [("workers", toJson m), ("lowerBound", toJson lower),
          ("greedyUpperBound", toJson upper)])),
      -- the width of the tasks with work left, reported only when its
      -- certificate passes WidthCert.check (check_spec): the cap on useful
      -- parallel agents, with the antichain that reaches it.
      ("width", Width.report g dur),
      -- For each planned requirement that is not ready: walk its proved tight
      -- chain (tightChain_tight) back to the first ready task, the one whose
      -- completion moves it forward soonest, and list what it waits on.
      ("unblock", toJson (waiting.map fun v =>
        let chain := (g.tightChain dur v).reverse.map g.label
        let t? := find (g.label v)
        Json.mkObj (([("requirement", toJson (g.label v)),
          ("via", toJson (chain.find? readySet.contains)),
          ("chain", toJson chain),
          ("blockerKind", toJson ((t?.bind (·.kind)).getD "owner-fact")),
          ("blockerKindDefaulted", toJson (t?.bind (·.kind)).isNone),
          ("waitingOn", toJson (((g.deps v).filter fun d => !done d).map fun d =>
            Json.mkObj [("id", toJson (g.label d)),
              ("status", toJson (((find (g.label d)).map (·.status)).getD ""))]))]
          : List (String × Json)) ++ originFields t?))),
      -- An m-worker schedule, emitted only if it passes Feasible, Capacity
      -- and Greedy (certified_spec), so certified_graham / certified_ratio hold.
      ("listSchedule", match o.workers with
        | none => Json.null
        | some m => match g.certifiedListSchedule dur m with
          | none => Json.mkObj [("workers", toJson m), ("certified", toJson false),
              ("detail", toJson "the list scheduler's output failed its own check; nothing emitted. This is a defect: report it.")]
          | some sch => Json.mkObj [("workers", toJson m), ("certified", toJson true),
              ("finish", toJson (g.finish dur sch)),
              ("grahamBound", toJson ((g.work dur + (m - 1) * g.makespan dur) / m)),
              ("starts", toJson ((verts.filter fun v => dur v > 0).map fun v =>
                Json.mkObj [("id", toJson (g.label v)), ("start", toJson (sch v)),
                  ("end", toJson (sch v + dur v))]))]),
      ("parked", toJson ((open_.filter fun v => phase v == .parked).map g.label)),
      ("doneWithOpenDependencies", toJson doneBeforeDeps),
      ("blockedByAbandonedDependency", toJson blockedByAbandoned),
      ("defaultedDuration", toJson (missing.map (·.id))),
      ("externalDependencies", toJson (if o.allowExternal then
        r.external.map (fun (a, b) => Json.mkObj [("requirement", a), ("dependsOn", b)]) else [])),
      ("externalBlockers", toJson (r.freeBlockers.map fun (a, b) =>
        let t? := find a
        Json.mkObj (([("requirement", a), ("blocker", b),
          ("blockerKind", toJson ((t?.bind (·.kind)).getD "owner-fact"))] : List (String × Json))
          ++ originFields t?))),
      ("unknownBlocksTargets", toJson (r.reverseDangling.map fun (a, b) =>
        Json.mkObj [("requirement", a), ("blocks", b)])),
      ("tasks", toJson (verts.map row)),
      ("readyBy", readyBy),
      ("waitingOnBy", waitingOnBy)] : List (String × Json)) ++
      (if nonCanonical.isEmpty then [] else [("nonCanonicalStatuses", toJson nonCanonical)]) ++
      (if nonCanonicalOwners.isEmpty then [] else [("nonCanonicalOwners", toJson nonCanonicalOwners)]) ++
      deadlineFields ++ r.extra ++ levelFields),
      -- Pull-rule sensor: an uncertified schedule is a loud failure, exit 1.
      (match o.workers with
        | some m => (g.certifiedListSchedule dur m).isSome
        | none => true) &&
      -- a missed deadline is a loud failure only when asked for.
      (!o.strictDeadlines || missedCount == 0))

/-- Single-file mode: parse, resolve references within the file, schedule.
    Returns the report and whether the analysis succeeded. -/
def analyse (o : Opts) (root : Json) : Except String (Json × Bool) := do
  let raws ← match parseTasks root with
    | .ok r => pure r
    | .error e =>
      if e.startsWith "unrecognised-dependency-key" then
        return (Json.mkObj [("error", "unrecognised-dependency-key"), ("detail", e),
          ("hint", "classify the key in DAGlibTools/PrdDag.lean (dependency, blocker, reverse or annotation)")], false)
      else throw e
  let ids := raws.map (·.task.id)
  -- Reverse edges: X.blocks = [Y] means Y depends on X.
  let reverseDangling := raws.flatMap fun r => (r.blocks.filter (!ids.contains ·)).map (r.task.id, ·)
  let revDeps (id : String) : List String :=
    (raws.filter fun r => r.blocks.contains id).map (·.task.id)
  -- Blocker texts: an id is an edge; free text naming known ids gives those
  -- edges; free text naming none is an external blocker.
  let blockerIds (t : Task) : List String :=
    t.blockers.flatMap fun b => if ids.contains b then [b] else (idTokens b).filter ids.contains
  let freeBlockers := raws.flatMap fun r =>
    (r.task.blockers.filter fun b => !ids.contains b && ((idTokens b).filter ids.contains).isEmpty).map
      (r.task.id, ·)
  let tasks0 := raws.map (·.task)
  -- Dependency-key entries that are not ids: dangling unless --allow-external,
  -- and then unresolved external dependencies (never "satisfied").
  let external := tasks0.flatMap fun t => (t.deps.filter (!ids.contains ·)).map (t.id, ·)
  if !reverseDangling.isEmpty && !o.allowExternal then
    return (errorJson (.dangling (reverseDangling.map fun (a, b) => (a, "blocks:" ++ b))), false)
  let waitingExternal : List String :=
    ((if o.allowExternal then external else []) ++ freeBlockers).map (·.1)
  let tasks := tasks0.map fun t =>
    { t with deps := ((if o.allowExternal then t.deps.filter ids.contains else t.deps) ++
        blockerIds t ++ revDeps t.id).eraseDups }
  schedule o {
    source := o.path, name := (root.getObjValAs? String "name").toOption.getD "",
    tasks := tasks, waitingExternal := waitingExternal, external := external,
    freeBlockers := freeBlockers, reverseDangling := reverseDangling,
    levelFiles := [parseLevelFile "" root] }

def usage : String :=
  "usage: prd-dag <prd.json> [--default-duration N] [--allow-external] [--workers M]\n" ++
  "               [--allow-unknown-status] [--today YYYY-MM-DD [--strict-deadlines]]\n" ++
  "               [--mece-tolerance N]\n" ++
  "       prd-dag --forest <prd.json>... | --forest-root <dir>  [same flags] "

/-- `--forest` consumes the run of non-flag arguments; this bounds the recursion. -/
theorem length_dropWhile_le (p : String → Bool) :
    ∀ l : List String, (l.dropWhile p).length ≤ l.length
  | [] => Nat.le_refl _
  | x :: xs => by
    simp only [List.dropWhile]
    split
    · exact Nat.le_succ_of_le (length_dropWhile_le p xs)
    · exact Nat.le_refl _

def parseArgs : List String → Opts → Except String Opts
  | [], o =>
    if o.path.isEmpty && !o.isForest then throw usage
    else if !o.path.isEmpty && o.isForest then throw s!"a single path and --forest / --forest-root exclude each other\n{usage}"
    else if !o.forest.isEmpty && o.forestRoot.isSome then throw s!"--forest and --forest-root exclude each other\n{usage}"
    else pure o
  | "--allow-external" :: rest, o => parseArgs rest { o with allowExternal := true }
  | "--allow-unknown-status" :: rest, o => parseArgs rest { o with allowUnknownStatus := true }
  | "--strict-deadlines" :: rest, o => parseArgs rest { o with strictDeadlines := true }
  | "--today" :: d :: rest, o => match daysOfIso d with
    | some k => parseArgs rest { o with today := some k }
    | none => throw s!"--today needs a YYYY-MM-DD date on or after 1970-01-01, got {d}"
  | ["--today"], _ => throw s!"--today needs a date\n{usage}"
  | "--forest" :: rest, o =>
    let files := rest.takeWhile fun a => !a.startsWith "--"
    if files.isEmpty then throw s!"--forest needs at least one prd.json\n{usage}"
    else parseArgs (rest.dropWhile fun a => !a.startsWith "--") { o with forest := o.forest ++ files }
  | "--forest-root" :: d :: rest, o =>
    if o.forestRoot.isSome then throw s!"more than one --forest-root\n{usage}"
    else parseArgs rest { o with forestRoot := some d }
  | ["--forest-root"], _ => throw s!"--forest-root needs a directory\n{usage}"
  | "--workers" :: n :: rest, o => match n.toNat? with
    | some k => if k == 0 then throw "--workers must be at least 1" else parseArgs rest { o with workers := some k }
    | none => throw s!"--workers needs a natural number, got {n}"
  | "--default-duration" :: n :: rest, o => match n.toNat? with
    | some k => parseArgs rest { o with defaultDuration := some k }
    | none => throw s!"--default-duration needs a natural number, got {n}"
  | "--mece-tolerance" :: n :: rest, o => match n.toNat? with
    | some k => parseArgs rest { o with meceTolerance := k }
    | none => throw s!"--mece-tolerance needs a natural number, got {n}"
  | p :: rest, o =>
    if p.startsWith "--" then throw s!"unknown flag {p}\n{usage}"
    else if o.path.isEmpty then parseArgs rest { o with path := p }
    else throw s!"more than one input path\n{usage}"
termination_by args _ => args.length
decreasing_by all_goals simp_wf <;> first
  | omega
  | exact Nat.lt_succ_of_le (length_dropWhile_le ..)

end DAGlib.Tools
