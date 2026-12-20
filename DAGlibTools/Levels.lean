/-
  prd-dag level analysis: the levels a prd.json declares, read as
  refinement and checked with `DAGlib.Model.Refine`.

  Vertices of the level graph: every phase, every requirement, every subtask.
  A phase refines into the requirements that name it (`requirement.phase`)
  or that it lists (`phase.requirements`); a requirement with `subtasks` /
  `children` refines into them. The requirement schedule reported by
  `DAGlib.Tools.schedule` is untouched: this layer adds `levels`,
  `meceCertificates` and `danglingLevelRefs`, and only when a file declares
  a level.

  Dependencies at the level layer: a phase's own dependency keys (ids of
  phases or requirements of its file), and a requirement's dependency entry
  that names a phase of its file (such an entry is external to the
  requirement graph, where it is already reported). These become inherited
  edges on every leaf under the dependant (`inheritDeps`), and the order is
  certified by `Hier.check?` before anything is computed; a cycle through the
  inherited relation is reported and nothing is asserted.

  What each level row states, and the theorem behind it:
    computedProgress  `Forest.hphase` (done iff all members done,
                      `done_iff_children_done`; remaining iff some member
                      remains, `remaining_iff_some_child_remaining`)
    remainingWork /   `Forest.hsum` over `phasedDur` / the estimate: the sum of
    totalWork         the members (`remaining_eq_sum_children`), equal to the
                      sum over the leaves (`hsum_eq_sum_leaves`)
    ready             `DAG.hreadyB`: some leaf under it is ready with its
                      inherited dependencies (`ready_iff_some_child_ready`,
                      `flatten_ready_iff`)
    mece              `DAG.meceAtB` (`meceAtB_iff`): non-empty, and members'
                      work covers the estimate within `--mece-tolerance`
    childrenMakespan  `makespan` of the flat sub-DAG of the leaves under it
                      (`sub_makespan_le`: never more than the flat makespan)
-/
import Std.Data.HashMap
import Std.Data.HashSet
import DAGlib.Core.Build
import DAGlib.Core.Tabulate
import DAGlib.Model.Refine
import DAGlibTools.LevelMap

namespace DAGlib.Tools.Levels
open Lean

/-- One requirement as the level layer sees it. -/
structure ReqInfo where
  /-- The vertex label of the requirement schedule (file-qualified in forest mode). -/
  id       : String
  path     : String
  bare     : String
  status   : String
  phase    : Phase
  rawDur   : Nat
  held     : Bool
  levels   : LevelRefs
  /-- Dependency-key entries that resolved to no requirement. -/
  external : List String

structure Input where
  files           : List LevelFile
  reqs            : List ReqInfo
  tolerance       : Nat
  defaultDuration : Option Nat
  forest          : Bool

/-- A vertex of the level graph. Its key is its position in the node array,
    so the fail-closed build (`DAG.ofOrdered`) compares naturals, not
    path-qualified strings. -/
structure Node where
  kind      : String
  /-- Display id: file-qualified in forest mode, like the schedule's. -/
  id        : String
  path      : String
  name      : String
  /-- Declared as a group (a phase; a requirement with members). -/
  group     : Bool
  stored    : Option Phase := none
  storedRaw : Option String := none
  leafPhase : Phase := .pending
  dur       : Nat := 0
  estimate  : Option Nat := none
  held      : Bool := false
  parent    : Option Nat := none
  deps      : List Nat := []
  extra     : List (String × Json) := []
  deriving Inhabited

structure Dangling where
  kind      : String
  subject   : String
  fromKind  : String
  path      : String
  reference : Json
  reason    : String

def Dangling.json (forest : Bool) (d : Dangling) : Json :=
  Json.mkObj (([("kind", toJson d.kind), ("from", toJson d.subject), ("fromKind", toJson d.fromKind)] ++
    (if forest then [("prdPath", toJson d.path)] else []) ++
    [("reference", d.reference), ("reason", toJson d.reason)] : List (String × Json)))

/-- Tokens of a free-text entry that could be ids. -/
def tokens (s : String) : List String :=
  ((s.map fun c => if c.isAlphanum || c == '-' || c == '_' || c == '.' then c else ' ').splitOn " ").filter
    (!·.isEmpty)

def qualify (forest : Bool) (path id : String) : String :=
  if forest then path ++ "#" ++ id else id

/-- Kahn's algorithm on array-indexed vertices: the order in which
    `DAG.ofOrdered` (fail-closed) then builds the graph. Returns
    `(order, stuck)`. -/
def kahnOrder (deps : Array (List Nat)) : Array Nat × Array Nat := Id.run do
  let n := deps.size
  let mut indeg : Array Nat := deps.map (·.length)
  let mut dependants : Array (Array Nat) := Array.replicate n #[]
  for k in [0:n] do
    for d in deps[k]! do
      if d < n then dependants := dependants.modify d (·.push k)
  let mut queue : Array Nat := #[]
  for k in [0:n] do
    if indeg[k]! == 0 then queue := queue.push k
  let mut order : Array Nat := #[]
  let mut i := 0
  while i < queue.size do
    let k := queue[i]!
    order := order.push k
    i := i + 1
    for u in dependants[k]! do
      let r := indeg[u]! - 1
      indeg := indeg.set! u r
      if r == 0 then queue := queue.push u
  let mut placed : Array Bool := Array.replicate n false
  for k in order do placed := placed.set! k true
  let stuck := (Array.range n).filter fun k => !placed[k]!
  return (order, stuck)

/-- The three report keys, or `[]` when no file declares a level. -/
def report (inp : Input) : List (String × Json) := Id.run do
  let hasLevels := inp.files.any (·.phases.isSome) ||
    inp.reqs.any fun r => r.levels.phaseRef.isSome || !r.levels.subs.isEmpty || !r.levels.subUnsupported.isEmpty
  if !hasLevels then return []
  let mut nodes : Array Node := #[]
  let mut dangling : Array Dangling := #[]
  -- phase id -> key, per file (only phases with a string id can be named);
  -- phase label -> key, per file (every phase, for `phase.requirements`)
  let mut phaseIx : Std.HashMap String (Std.HashMap String Nat) := {}
  let mut phaseAt : Std.HashMap String (Std.HashMap String Nat) := {}
  for f in inp.files do
    for i in f.phasesUnsupported do
      dangling := dangling.push
          { kind := "phases[]", subject := "phases[" ++ toString i ++ "]", fromKind := "phase",
            path := f.path, reference := Json.null, reason := "not an object; not read" }
    if let some ps := f.phases then
      let mut ix : Std.HashMap String Nat := {}
      let mut at_ : Std.HashMap String Nat := {}
      for p in ps do
        let key := nodes.size
        if let some id := p.id then ix := ix.insert id key
        at_ := at_.insert p.label key
        nodes := nodes.push
            { kind := "phase", id := qualify inp.forest f.path p.label,
              path := f.path, name := p.name, group := true, stored := p.stored, storedRaw := p.status,
              leafPhase := p.stored.getD .pending, estimate := p.estimate,
              extra := [("idMissing", toJson p.id.isNone)] ++
              (if p.estimateUnread.isEmpty then [] else [("estimateUnread", toJson p.estimateUnread)]) ++
              (if p.tasks == 0 then [] else [("freeTextTasks", toJson p.tasks)]) }
        if let some s := p.status then
          if (statusMeaning s).isNone then
            dangling := dangling.push
                { kind := "phase.status", subject := qualify inp.forest f.path p.label,
                  fromKind := "phase", path := f.path, reference := toJson s,
                  reason := "unknown status spelling; storedProgress is null" }
        if p.requirementsUnsupported then
          dangling := dangling.push
              { kind := "phase.requirements", subject := qualify inp.forest f.path p.label,
                fromKind := "phase", path := f.path, reference := Json.null,
                reason := "a non-string entry; not read" }
      phaseIx := phaseIx.insert f.path ix
      phaseAt := phaseAt.insert f.path at_
  -- requirement bare id -> key, per file
  let mut reqIx : Std.HashMap String (Std.HashMap String Nat) := {}
  let mut reqKeyOf : Std.HashMap String Nat := {}
  for r in inp.reqs do
    let key := nodes.size
    reqIx := reqIx.insert r.path ((reqIx.getD r.path {}).insert r.bare key)
    reqKeyOf := reqKeyOf.insert r.id key
    let group := !r.levels.subs.isEmpty
    nodes := nodes.push
        { kind := "requirement", id := r.id, path := r.path,
          name := "", group, stored := if group then some r.phase else none,
          storedRaw := if group then some r.status else none, leafPhase := r.phase, dur := r.rawDur,
          estimate := if group then some r.rawDur else none, held := r.held }
    for (k, v) in r.levels.subUnsupported do
      dangling := dangling.push
          { kind := "requirement." ++ k, subject := r.id, fromKind := "requirement",
            path := r.path, reference := v, reason := "unsupported shape (expected a list of objects with id); not read" }
    let mut seen : Std.HashSet String := {}
    for s in r.levels.subs do
      if seen.contains s.id then
        dangling := dangling.push
            { kind := "requirement.subtasks", subject := r.id, fromKind := "requirement",
              path := r.path, reference := toJson s.id, reason := "duplicate subtask id; only the first is read" }
        continue
      seen := seen.insert s.id
      let (ph, statusNote) : Phase × Option String := match s.status with
        | none => (.pending, some "subtask without status; read as pending")
        | some st => match statusMeaning st with
          | some m => (m.phase, none)
          | none => (.pending, some "unknown subtask status spelling; read as pending")
      if let some note := statusNote then
        dangling := dangling.push
            { kind := "subtask.status", subject := r.id ++ "/" ++ s.id, fromKind := "subtask",
              path := r.path, reference := toJson (s.status.getD ""), reason := note }
      let dur := match s.effort, inp.defaultDuration with
        | some e, _ => e
        | none, some d => d
        | none, none => 0
      if s.effort.isNone && inp.defaultDuration.isNone then
        dangling := dangling.push
            { kind := "subtask.effort", subject := r.id ++ "/" ++ s.id, fromKind := "subtask",
              path := r.path, reference := Json.null, reason := "no effort and no --default-duration; read as 0" }
      nodes := nodes.push
          { kind := "subtask", id := r.id ++ "/" ++ s.id,
            path := r.path, name := "", group := false, leafPhase := ph, dur, parent := some key }
  let display (k : Nat) : String := (nodes[k]?.map (·.id)).getD (toString k)
  -- parents of requirements: requirement.phase and phase.requirements, agreeing
  let mut cand : Array (List Nat) := Array.replicate nodes.size []
  for r in inp.reqs do
    let rk := reqKeyOf.getD r.id 0
    match r.levels.phaseRef with
    | none => pure ()
    | some (.str s) =>
      match (phaseIx.getD r.path {})[s]? with
      | some pk => cand := cand.modify rk fun cs => if cs.contains pk then cs else cs ++ [pk]
      | none => dangling := dangling.push
                    { kind := "requirement.phase", subject := r.id, fromKind := "requirement",
                      path := r.path, reference := toJson s, reason := "no phase with this id in the file" }
    | some other => dangling := dangling.push
                        { kind := "requirement.phase", subject := r.id, fromKind := "requirement",
                          path := r.path, reference := other, reason := "not a string; not matched" }
  for f in inp.files do
    if let some ps := f.phases then
      for p in ps do
        let pk := (phaseAt.getD f.path {}).getD p.label 0
        for e in p.requirements do
          match (reqIx.getD f.path {})[e]? with
          | some rk => cand := cand.modify rk fun cs => if cs.contains pk then cs else cs ++ [pk]
          | none => dangling := dangling.push
                        { kind := "phase.requirements", subject := qualify inp.forest f.path p.label,
                          fromKind := "phase", path := f.path, reference := toJson e, reason := "no requirement with this id in the file" }
  for r in inp.reqs do
    let rk := reqKeyOf.getD r.id 0
    match cand[rk]! with
    | [] => pure ()
    | [pk] => nodes := nodes.modify rk fun x => { x with parent := some pk }
    | many => dangling := dangling.push
                  { kind := "requirement.phase", subject := r.id, fromKind := "requirement",
                    path := r.path, reference := toJson (many.map display),
                    reason := "conflicting phase references (requirement.phase and phase.requirements disagree, or several phases list it); no parent" }
  -- level dependencies: a phase's own entries; a requirement's entry naming a phase
  for f in inp.files do
    if let some ps := f.phases then
      for p in ps do
        let pk := (phaseAt.getD f.path {}).getD p.label 0
        let pix := phaseIx.getD f.path {}
        let rix := reqIx.getD f.path {}
        let resolve1 (e : String) : Option Nat :=
          match pix[e]? with
          | some k => if k == pk then none else some k
          | none => rix[e]?
        let mut edges : Array Nat := #[]
        let mut held := false
        for e in p.deps do
          match resolve1 e with
          | some k => edges := edges.push k
          | none =>
            let ks := (tokens e).filterMap resolve1
            if ks.isEmpty then
              held := true
              dangling := dangling.push
                  { kind := "phase.dependency", subject := qualify inp.forest f.path p.label,
                    fromKind := "phase", path := f.path, reference := toJson e,
                    reason := "names no phase or requirement of the file; the phase is held (never ready)" }
            else edges := edges ++ ks.toArray
        nodes := nodes.modify pk fun x => { x with deps := edges.toList.eraseDups, held := held }
  for r in inp.reqs do
    let pix := phaseIx.getD r.path {}
    let ks := r.external.filterMap fun e => pix[e]?
    if !ks.isEmpty then
      let rk := reqKeyOf.getD r.id 0
      nodes := nodes.modify rk fun x => { x with deps := (x.deps ++ ks).eraseDups }
  -- children, leaves and ancestors, for the inherited edges Kahn must see
  let n := nodes.size
  let mut childrenOf : Array (Array Nat) := Array.replicate n #[]
  for k in [0:n] do
    if let some pk := nodes[k]!.parent then childrenOf := childrenOf.modify pk (·.push k)
  let ancOf (k : Nat) : List Nat := Id.run do
    let mut out : List Nat := [k]
    let mut cur := k
    let mut fuel := n
    while fuel > 0 do
      fuel := fuel - 1
      match nodes[cur]?.bind (·.parent) with
      | some pk => out := out ++ [pk]; cur := pk
      | none => break
    return out
  let mut underOf : Array (Array Nat) := Array.replicate n #[]
  for k in [0:n] do
    if childrenOf[k]!.isEmpty then
      for a in ancOf k do
        underOf := underOf.modify a (·.push k)
  let leavesUnder (t : Nat) : Array Nat :=
    if childrenOf[t]!.isEmpty then #[t] else underOf[t]!
  let combined : Array (List Nat) := (Array.range n).map fun k =>
    let x := nodes[k]!
    let inherited := (ancOf k).flatMap fun a =>
      nodes[a]!.deps.flatMap fun t => (leavesUnder t).toList
    (x.deps ++ x.parent.toList ++ inherited).eraseDups
  let (order, stuck) := kahnOrder combined
  let failClosed (rows : Array Dangling) : List (String × Json) :=
    [("levels", toJson ([] : List Json)), ("meceCertificates", toJson ([] : List Json)),
     ("danglingLevelRefs", toJson (rows.toList.map (·.json inp.forest)))]
  if !stuck.isEmpty then
    return failClosed (dangling.push
      { kind := "cycle", subject := "", fromKind := "", path := "",
        reference := toJson (stuck.toList.map display),
        reason := "the level dependencies are cyclic once inherited (a phase depending on its own member, or two phases depending on each other's members); no level analysis" })
  let ordered : List (Nat × List Nat) := order.toList.map fun k => (k, nodes[k]!.deps)
  let some h0 := DAG.ofOrdered ordered
    | return failClosed (dangling.push
        { kind := "internal", subject := "", fromKind := "", path := "",
          reference := Json.null, reason := "the Kahn order was rejected by DAG.ofOrdered" })
  let h := h0.tabulate
  let mut idxOfKey : Array (Option (Fin h.n)) := Array.replicate n none
  for v in List.finRange h.n do
    idxOfKey := idxOfKey.set! (h.label v) (some v)
  let nodeAt (v : Fin h.n) : Node := (nodes[h.label v]?).getD default
  let parentArr : Array (Option (Fin h.n)) := (List.finRange h.n).toArray.map fun v =>
    (nodeAt v).parent.bind fun pk => (idxOfKey[pk]?).getD none
  let parentFn : Fin h.n → Option (Fin h.n) := fun v => parentArr[v.val]?.getD none
  let some f := Forest.ofParent? parentFn
    | return failClosed (dangling.push
        { kind := "internal", subject := "", fromKind := "", path := "",
          reference := Json.null, reason := "a parent was not ordered before its child" })
  let some hd := Hier.check? { dag := h, forest := f }
    | return failClosed (dangling.push
        { kind := "internal", subject := "", fromKind := "", path := "",
          reference := Json.null, reason := "an inherited dependency was not ordered before its dependant" })
  -- per-vertex data, tabulated
  let verts := List.finRange h.n
  let leafPhaseArr : Array Phase := (verts.map fun v => (nodeAt v).leafPhase).toArray
  let leafPhase : Fin h.n → Phase := fun v => leafPhaseArr[v.val]?.getD .pending
  let durArr : Array Nat := (verts.map fun v => (nodeAt v).dur).toArray
  let dur : Fin h.n → Nat := fun v => durArr[v.val]?.getD 0
  let remArr : Array Nat := (verts.map (h.phasedDur leafPhase dur)).toArray
  let rem : Fin h.n → Nat := fun v => remArr[v.val]?.getD 0
  let heldArr : Array Bool := (verts.map fun v => (nodeAt v).held).toArray
  let held : Fin h.n → Bool := fun v => heldArr[v.val]?.getD false
  let groupArr : Array Bool := (verts.map fun v => (nodeAt v).group).toArray
  let group : Fin h.n → Bool := fun v => groupArr[v.val]?.getD false
  let estArr : Array (Option Nat) := (verts.map fun v => (nodeAt v).estimate).toArray
  let estimate : Fin h.n → Option Nat := fun v => estArr[v.val]?.getD none
  -- the flat leaf DAG, once, with O(1) fields
  let flat := hd.flatten.tabulate
  let leafArr : Array (Fin h.n) := f.leaves.toArray
  let flatRem : Fin flat.n → Nat := fun i => (leafArr[i.val]?.map rem).getD 0
  let hphaseArr : Array Phase := (verts.map (f.hphase leafPhase)).toArray
  let hphase : Fin h.n → Phase := fun v => hphaseArr[v.val]?.getD .pending
  -- a declared group with no members has nothing to start: not ready
  let readyArr : Array Bool := (verts.map fun v =>
    if group v && (f.children v).isEmpty then false else h.hreadyB f leafPhase held v).toArray
  let hready : Fin h.n → Bool := fun v => readyArr[v.val]?.getD false
  let dependantsOf (v : Fin h.n) : List (Fin h.n) := verts.filter fun u => (h.deps u).contains v
  let mut levels : Array Json := #[]
  let mut certs : Array Json := #[]
  for v in verts do
    let x := nodeAt v
    if !x.group then continue
    -- members in the order the schedule reports (`order`), not the level graph's
    let cs := ((f.children v).toArray.qsort fun a b => h.label a < h.label b).toList
    let originFields : List (String × Json) := if inp.forest then [("prdPath", toJson x.path)] else []
    let computed : Option Phase := if cs.isEmpty then none else some (hphase v)
    let storedName := x.stored.map phaseName
    let drift : Json := match computed, x.stored with
      | some c, some s => toJson (c != s)
      | _, _ => Json.null
    let childrenWork := f.hsum dur v
    let remaining := f.hsum rem v
    -- the leaves under v, in the flat DAG: `sub` on the same predicate as `HDAG.under`
    let keepV : Fin flat.n → Bool := fun i =>
      (leafArr[i.val]?.map fun l => decide (v ∈ f.ancestorsOrSelf l)).getD false
    let childrenMakespan := if cs.isEmpty then 0 else
      let subV := flat.sub keepV
      subV.makespan fun j => (((flat.kept keepV)[j.val]?).map flatRem).getD 0
    levels := levels.push (Json.mkObj (([("kind", toJson x.kind), ("id", toJson x.id)] ++ originFields ++
      [("name", toJson x.name),
       ("children", toJson (cs.map fun c => (nodeAt c).id)),
       ("done", toJson (cs.filter fun c => hphase c == .done).length),
       ("total", toJson cs.length),
       ("computedProgress", match computed with | some c => toJson (phaseName c) | none => Json.null),
       ("storedProgress", match storedName with | some s => toJson s | none => Json.null),
       ("storedStatus", match x.storedRaw with | some s => toJson s | none => Json.null),
       ("drift", drift),
       ("remainingWork", toJson remaining), ("totalWork", toJson childrenWork),
       ("ready", toJson (hready v)),
       ("readyChildren", toJson ((cs.filter hready).map fun c => (nodeAt c).id)),
       ("held", toJson x.held),
       ("deps", toJson ((h.deps v).map fun d => (nodeAt d).id)),
       ("dependants", toJson ((dependantsOf v).map fun d => (nodeAt d).id))] ++ x.extra : List (String × Json))))
    let coverage : Json := match x.estimate with
      | none => Json.null
      | some e => toJson (decide (e ≤ childrenWork + inp.tolerance))
    certs := certs.push (Json.mkObj (([("kind", toJson x.kind), ("id", toJson x.id)] ++ originFields ++
      [("nonEmpty", toJson (!cs.isEmpty)),
       ("estimate", match x.estimate with | some e => toJson e | none => Json.null),
       ("childrenWork", toJson childrenWork),
       ("tolerance", toJson inp.tolerance),
       ("coverage", coverage),
       ("gap", toJson (h.coverageGap f estimate dur v)),
       ("childrenMakespan", toJson childrenMakespan),
       ("mece", toJson (h.meceAtB f group estimate dur inp.tolerance v))] : List (String × Json))))
  return [("levels", toJson levels.toList), ("meceCertificates", toJson certs.toList),
          ("danglingLevelRefs", toJson (dangling.toList.map (·.json inp.forest)))]

end DAGlib.Tools.Levels
