/-
  prd-dag forest mode: a set of prd.json files scheduled as ONE DAG.

  Motivation: a requirement in one prd.json that
  waits on a requirement in another was written as `externalDependsOn` or as
  a blocker string; single-file prd-dag can only see its own ids, so the
  foreign id became a false external blocker. Bare ids are not globally unique
  (the same id can be defined in many files), so the forest's vertices are `(file, id)`, written
  `path#id`, and a cross-file dependency is an edge, never an ask.

  Resolution of a reference `r` written in file `f` (same for dependency keys,
  `externalDependsOn`, blocker entries, free-text blocker tokens and `blocks`):
    1. `r` is a known `path#id`            -> that requirement;
    2. `r` is `p#id` and exactly one file
       of the forest is `p` by unique path
       suffix (`sameFile`) and defines `id` -> that requirement; several such
                                              files -> `ambiguous`; none ->
                                              unresolved (dangling unless
                                              --allow-external);
    3. `f#r` exists                        -> the requirement in the same file
                                              (single-file semantics preserved);
    4. exactly one file defines `r`        -> that requirement (a cross edge);
    5. several files define `r`            -> if the same requirement also
                                              names `r` through a qualified
                                              reference (step 1 or 2), that
                                              one; else `ambiguous`: reported
                                              with the candidates, and the
                                              requirement is kept out of
                                              `ready`;
    6. nothing defines `r`                 -> unresolved.
  Step 2 exists because a vertex id is the file path AS INVOKED: `--forest-root
  projects` writes `pkg/x/prd.json#R`, an explicit absolute list
  writes `/abs/packages/pkg/x/prd.json#R`, and a reference
  written in a prd.json (`packages/pkg/x/prd.json#R`) must resolve identically
  under both (a reference could otherwise resolve in one mode and dangle in the other).
  Free text is tokenised by `refTokens`: a word holding `path#id` (the path
  ends in `.json`) is one token and is never split into a bare `id`, so the
  bare id of a qualified reference cannot become an ambiguity (a blocker text such as
  "packages/pkg/x/prd.json#REQ-015 (not-started)." could otherwise be reported
  ambiguous over every file defining REQ-015).
  In forest mode `externalDependsOn` is a dependency key (an edge), not a
  blocker key; single-file mode is untouched (it keeps `idTokens`, so its
  output is byte-identical). The schedule itself is `DAGlib.Tools.schedule`,
  the same proved definitions as single-file mode.
-/
import DAGlibTools.PrdDag

namespace DAGlib.Tools.Forest
open Lean

/-- Forest dependency keys: `externalDependsOn` joins them, so every entry must
    resolve to a requirement somewhere in the forest. -/
def dependencyKeys : List String := Tools.dependencyKeys ++ ["externalDependsOn"]

def blockerKeys : List String := Tools.blockerKeys.filter (· != "externalDependsOn")

/-- Directories `--forest-root` never enters. -/
def skipDirs : List String := [".lake", "node_modules", ".cache", ".git"]

/-- File-qualified vertex id. -/
def qualify (path id : String) : String := path ++ "#" ++ id

/-- `a` and `b` name the same file: equal, or one is a component-aligned
    suffix of the other (`pkg/x/prd.json`, `packages/pkg/x/prd.json` and
    `/abs/packages/pkg/x/prd.json` all name one file; `spkg/x/prd.json` does
    not). A vertex id depends on how the forest was invoked; a reference must
    not. -/
def sameFile (a b : String) : Bool :=
  a == b || a.endsWith ("/" ++ b) || b.endsWith ("/" ++ a)

/-- A qualified reference split at its first `#`: `(path, id)`. -/
def splitRef (r : String) : Option (String × String) :=
  match r.splitOn "#" with
  | p :: rest@(_ :: _) => some (p, "#".intercalate rest)
  | _ => none

def isPathChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_' || c == '.' || c == '/'
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_' || c == '.'

/-- The `path#id` a word of free text holds, if any: the run of path
    characters ending at its first `#` must end in `.json`, and the id is the
    run of id characters after the `#`, trailing dots dropped (a sentence may
    end there). `(packages/pkg/x/prd.json#REQ-1)` -> `packages/pkg/x/prd.json#REQ-1`. -/
def qualifiedOf (w : String) : Option String := do
  let (left, right) ← splitRef w
  let path := String.ofList (left.toList.reverse.takeWhile isPathChar).reverse
  let id := String.ofList (((right.toList.takeWhile isIdChar).reverse.dropWhile (· == '.')).reverse)
  if path.endsWith ".json" && !id.isEmpty then some (qualify path id) else none

/-- Tokens of a free-text blocker that could be references: each whitespace-
    separated word is either one qualified `path#id` token (never split, so
    its id part cannot be read as a bare id) or the bare `idTokens` of the
    word. -/
def refTokens (s : String) : List String :=
  (((s.map fun c => if c.isWhitespace then ' ' else c).splitOn " ").filter (!·.isEmpty)).flatMap fun w =>
    match qualifiedOf w with
    | some q => [q]
    | none => idTokens w

structure PrdFile where
  path : String
  name : String
  raws : List Raw
  /-- `false`: no `requirements` key. Listed in the census, contributes nothing. -/
  hasRequirements : Bool
  /-- the file's `phases[]`. -/
  levels : LevelFile

def parseFile (path : String) (root : Json) : Except String PrdFile := do
  let name := (root.getObjValAs? String "name").toOption.getD ""
  let levels := parseLevelFile path root
  match root.getObjVal? "requirements" with
  | .error _ => pure { path := path, name := name, raws := [], hasRequirements := false, levels }
  | .ok _ =>
    let raws ← parseTasksWith dependencyKeys blockerKeys root
    pure { path := path, name := name, raws := raws, hasRequirements := true, levels }

structure Index where
  /-- qualified id -> its file. -/
  files : Std.HashMap String String := {}
  /-- bare id -> (file, qualified id) for every file defining it, census order. -/
  bare  : Std.HashMap String (List (String × String)) := {}
  /-- Every file path of the forest, census order (step 2 scans it). -/
  paths : List String := []

def Index.build (fs : List PrdFile) : Index :=
  fs.foldl (init := { paths := fs.map (·.path) }) fun ix f =>
    f.raws.foldl (init := ix) fun ix r =>
      let q := qualify f.path r.task.id
      let seen := ix.bare.getD r.task.id []
      { files := ix.files.insert q f.path,
        bare := ix.bare.insert r.task.id
          (if seen.any (·.2 == q) then seen else seen ++ [(f.path, q)]),
        paths := ix.paths }

inductive Ref where
  | resolved (q file : String)
  | ambiguous (candidates : List String)
  | unknown

/-- Step 5's disambiguation: bare id -> (qualified id, file) for every
    qualified reference the same requirement resolved. -/
abbrev Hints := Std.HashMap String (String × String)

/-- The six-step rule from the module header. -/
def resolve (ix : Index) (path r : String) (hints : Hints := {}) : Ref :=
  match ix.files[r]? with
  | some f => .resolved r f
  | none =>
    match splitRef r with
    | some (rp, id) =>
      -- step 2: the files named by `rp` (unique path suffix) that define `id`
      let cands := ix.paths.filterMap fun fp =>
        if sameFile rp fp then (ix.files[qualify fp id]?).map fun f => (qualify fp id, f) else none
      match cands with
      | [] => .unknown
      | [(q, f)] => .resolved q f
      | many => .ambiguous (many.map (·.1))
    | none =>
      let q := qualify path r
      match ix.files[q]? with
      | some f => .resolved q f
      | none =>
        match ix.bare.getD r [] with
        | [] => .unknown
        | [(f, q')] => .resolved q' f
        | many =>
          match hints[r]? with
          | some (q', f) => if many.any (·.2 == q') then .resolved q' f else .ambiguous (many.map (·.2))
          | none => .ambiguous (many.map (·.2))

/-- The bare id of a qualified id `file#id`. -/
def bareOf (q file : String) : String := String.ofList (q.toList.drop (file.length + 1))

/-- The hints for one requirement: every qualified reference among its
    entries and free-text tokens that resolves (steps 1 and 2), keyed by its
    bare id. -/
def hintsOf (ix : Index) (path : String) (entries texts : List String) : Hints :=
  (entries ++ texts.flatMap refTokens).foldl (init := {}) fun h t =>
    if containsSub t "#" then
      match resolve ix path t with
      | .resolved q f => h.insert (bareOf q f) (q, f)
      | _ => h
    else h

/-- What one reference (or one free-text blocker) contributes. -/
structure Refs where
  /-- (target qualified id, target file). -/
  edges     : List (String × String) := []
  /-- (reference text, candidate qualified ids). -/
  ambiguous : List (String × List String) := []
  /-- Free text naming no requirement of the forest. -/
  free      : List String := []
  /-- A dependency-key entry naming nothing. -/
  unknown   : List String := []

def resolveDep (ix : Index) (hints : Hints) (path d : String) : Refs :=
  match resolve ix path d hints with
  | .resolved q f => { edges := [(q, f)] }
  | .ambiguous cs => { ambiguous := [(d, cs)] }
  | .unknown => { unknown := [d] }

/-- A blocker entry: an id (qualified or bare) is an edge; free text naming
    ids gives those edges; free text naming none is an external blocker. -/
def resolveBlocker (ix : Index) (hints : Hints) (path b : String) : Refs :=
  match resolve ix path b hints with
  | .resolved q f => { edges := [(q, f)] }
  | .ambiguous cs => { ambiguous := [(b, cs)] }
  | .unknown =>
    let rs := (refTokens b).map fun t => (t, resolve ix path t hints)
    let edges := rs.filterMap fun (_, r) => match r with | .resolved q f => some (q, f) | _ => none
    let amb := rs.filterMap fun (t, r) => match r with | .ambiguous cs => some (t, cs) | _ => none
    { edges := edges, ambiguous := amb, free := if edges.isEmpty && amb.isEmpty then [b] else [] }

/-- An `ambiguous` report row. `role` is `dependency` (a dependency-key entry),
    `blocker` (a blocker entry or a token of one) or `blocks` (a reverse-key
    target); only the first two keep their requirement out of `ready`. -/
structure Ambiguous where
  requirement : String
  prdPath     : String
  reqId       : String
  reference   : String
  candidates  : List String
  role        : String

def Ambiguous.json (a : Ambiguous) : Json :=
  Json.mkObj [("requirement", a.requirement), ("prdPath", a.prdPath), ("reqId", a.reqId),
    ("reference", a.reference), ("candidates", toJson a.candidates), ("role", a.role)]

/-- Analyse the forest. `files` are (path as it appears in ids, parsed JSON) in
    census order; `unreadable` lists directories the walk could not read.
    Returns the report and whether the analysis succeeded. -/
def analyseForest (o : Opts) (files : List (String × Json)) (unreadable : List String) :
    Except String (Json × Bool) := do
  let mut parsed : Array PrdFile := #[]
  for (path, root) in files do
    match parseFile path root with
    | .ok f => parsed := parsed.push f
    | .error e =>
      if e.startsWith "unrecognised-dependency-key" then
        return (Json.mkObj [("error", "unrecognised-dependency-key"), ("detail", s!"{path}: {e}"),
          ("hint", "classify the key in DAGlibTools/PrdDag.lean (dependency, blocker, reverse or annotation)")], false)
      else throw s!"{path}: {e}"
  let ix := Index.build parsed.toList
  let mut tasks : Array Task := #[]
  let mut external : Array (String × String) := #[]
  let mut freeBlockers : Array (String × String) := #[]
  let mut reverseDangling : Array (String × String) := #[]
  let mut ambiguous : Array Ambiguous := #[]
  let mut cross : Array (String × String) := #[]
  -- dependant -> the requirements that declare `blocks` on it
  let mut rev : Std.HashMap String (List String) := {}
  for f in parsed do
    for r in f.raws do
      let qid := qualify f.path r.task.id
      let amb (reference : String) (cands : List String) (role : String) : Ambiguous :=
        { requirement := qid, prdPath := f.path, reqId := r.task.id, reference := reference,
          candidates := cands, role := role }
      let hints := hintsOf ix f.path (r.task.deps ++ r.blocks) r.task.blockers
      let mut edges : Array String := #[]
      for d in r.task.deps do
        let rs := resolveDep ix hints f.path d
        for (q, tf) in rs.edges do
          edges := edges.push q
          if tf != f.path then cross := cross.push (qid, q)
        for u in rs.unknown do external := external.push (qid, u)
        for (t, cs) in rs.ambiguous do ambiguous := ambiguous.push (amb t cs "dependency")
      for b in r.task.blockers do
        let rs := resolveBlocker ix hints f.path b
        for (q, tf) in rs.edges do
          edges := edges.push q
          if tf != f.path then cross := cross.push (qid, q)
        for fb in rs.free do freeBlockers := freeBlockers.push (qid, fb)
        for (t, cs) in rs.ambiguous do ambiguous := ambiguous.push (amb t cs "blocker")
      for y in r.blocks do
        match resolve ix f.path y hints with
        | .resolved q tf =>
          rev := rev.insert q (rev.getD q [] ++ [qid])
          if tf != f.path then cross := cross.push (q, qid)
        | .ambiguous cs => ambiguous := ambiguous.push (amb y cs "blocks")
        | .unknown => reverseDangling := reverseDangling.push (qid, y)
      tasks := tasks.push { r.task with
        id := qid, deps := edges.toList, origin := some (f.path, r.task.id) }
  if (!external.isEmpty || !reverseDangling.isEmpty) && !o.allowExternal then
    return (errorJson (.dangling (external.toList ++
      reverseDangling.toList.map fun (a, b) => (a, "blocks:" ++ b))), false)
  let allTasks := tasks.toList.map fun t =>
    { t with deps := (t.deps ++ rev.getD t.id []).eraseDups }
  let waitingExternal : List String :=
    (if o.allowExternal then external.toList.map (·.1) else []) ++
    freeBlockers.toList.map (·.1) ++
    (ambiguous.toList.filter (·.role != "blocks")).map (·.requirement)
  let census := parsed.toList.map fun f =>
    Json.mkObj [("path", f.path), ("name", f.name), ("requirements", f.raws.length),
      ("hasRequirements", f.hasRequirements)]
  schedule o {
    source := o.forestRoot.getD "forest", name := "",
    tasks := allTasks, waitingExternal := waitingExternal, external := external.toList,
    freeBlockers := freeBlockers.toList, reverseDangling := reverseDangling.toList,
    extra := [
      ("mode", "forest"),
      ("root", match o.forestRoot with | some r => Json.str r | none => Json.null),
      ("files", toJson census),
      ("unreadable", toJson unreadable),
      ("crossPrdEdges", toJson (cross.toList.eraseDups.map fun (a, b) =>
        Json.mkObj [("from", a), ("to", b)])),
      ("ambiguous", toJson (ambiguous.toList.map (·.json)))],
    levelFiles := parsed.toList.map (·.levels) }

/-- Walk `root` for files named `prd.json`: `skipDirs` are not entered,
    symbolic links are not followed (a linked directory can loop), and a
    directory that cannot be read is reported, not skipped silently. Returns
    the paths relative to `root`, sorted, and the unreadable directories. -/
partial def walk (root : System.FilePath) : IO (List String × List String) := do
  let rootReal ← IO.FS.realPath root
  let (found, unreadable) ← go rootReal "" (#[], #[])
  pure ((found.qsort (· < ·)).toList, (unreadable.qsort (· < ·)).toList)
where
  go (dir : System.FilePath) (rel : String) (acc : Array String × Array String) :
      IO (Array String × Array String) := do
    match ← dir.readDir.toBaseIO with
    | .error _ => pure (acc.1, acc.2.push (if rel.isEmpty then "." else rel))
    | .ok entries =>
      let mut acc := acc
      for e in entries.qsort (fun a b => a.fileName < b.fileName) do
        let relChild := if rel.isEmpty then e.fileName else rel ++ "/" ++ e.fileName
        -- `metadata` follows links, so a link is recognised by its real path.
        match ← (IO.FS.realPath e.path).toBaseIO with
        | .error _ => continue
        | .ok real =>
          if real.toString != (dir / e.fileName).toString then continue
          match ← e.path.metadata.toBaseIO with
          | .error _ => continue
          | .ok md =>
            match md.type with
            | .dir => if !skipDirs.contains e.fileName then acc ← go real relChild acc
            | .file => if e.fileName == "prd.json" then acc := (acc.1.push relChild, acc.2)
            | _ => pure ()
      pure acc

end DAGlib.Tools.Forest
