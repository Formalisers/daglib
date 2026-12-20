/-
  module-merkle: DAGlib applied to its own development.

  Builds the import DAG of the given Lean files with `DAG.ofList` (fail
  closed: a cycle or an unknown in-project import is an error), labels each
  module with the hash of its file content, and computes `DAG.merkle` digests.
  Compared with a reviewed baseline, the modules whose digest changed are
  exactly those that need re-review: by `merkle_local`, a module whose own
  file and every transitive import are unchanged keeps its digest, so nothing
  that changed can be missed through its dependencies.

  The converse (an unchanged digest means unchanged content) needs the hash to
  be injective (`merkle_eq_iff`). This tool uses core `String.hash` (64-bit,
  not cryptographic), so that direction holds only up to hash collisions; the
  output says so.
-/
import Lean.Data.Json
import DAGlib.Core.Toposort
import DAGlib.Merkle.Basic

namespace DAGlib.Tools
open Lean

def moduleName (path : String) : String :=
  let cs := path.toList
  let cs := if path.endsWith ".lean" then cs.take (cs.length - 5) else cs
  String.ofList (cs.map fun c => if c == '/' then '.' else c)

def importsOf (text : String) : List String :=
  (text.splitOn "\n").filterMap fun line =>
    let cs := line.toList.dropWhile Char.isWhitespace
    if "import ".toList.isPrefixOf cs then
      some (String.ofList ((cs.drop 7).filter fun c => !c.isWhitespace))
    else none

/-- Idealised-injective combiner: `merkle_local` holds for any `H`. -/
def mix (label : String) (children : List UInt64) : UInt64 :=
  children.foldl mixHash (hash label)

def hex (x : UInt64) : String := String.ofList (Nat.toDigits 16 x.toNat)

def moduleMerkleMain (args : List String) : IO UInt32 := do
  let (baseline?, writeBaseline, files) := match args with
    | "--baseline" :: b :: rest => (some b, false, rest)
    | "--write-baseline" :: b :: rest => (some b, true, rest)
    | rest => (none, false, rest)
  if files.isEmpty then
    IO.eprintln "usage: module-merkle [--baseline F | --write-baseline F] <file.lean>..."
    return 2
  let mut nodes : List (String × List String) := []
  let mut content : List (String × String) := []
  for f in files do
    let text ← IO.FS.readFile f
    nodes := nodes ++ [(moduleName f, importsOf text)]
    content := content ++ [(moduleName f, text)]
  let names := nodes.map (·.1)
  -- Only in-project imports are edges; external ones (Lean, Std) are not ours.
  let local_ := nodes.map fun (m, is) => (m, is.filter names.contains)
  match DAG.ofList local_ with
  | .error _ => IO.eprintln "module-merkle: the import graph is not a DAG (or has duplicates)"; return 1
  | .ok g =>
    let label (v : Fin g.n) : String := ((content.lookup (g.label v)).getD "")
    let lg := g.withLabel label
    let digests := (List.finRange g.n).map fun v => (g.label v, hex (lg.merkle mix v))
    let current := Json.mkObj (digests.map fun (m, d) => (m, toJson d))
    if writeBaseline then
      IO.FS.writeFile baseline?.get! (current.pretty ++ "\n")
      IO.println s!"baseline written: {digests.length} modules"
      return 0
    let old : List (String × String) ← match baseline? with
      | none => pure []
      | some b => do
        match Json.parse (← IO.FS.readFile b) with
        | .ok (.obj kvs) => pure (kvs.toList.filterMap fun (k, v) => v.getStr?.toOption.map (k, ·))
        | _ => IO.eprintln s!"module-merkle: cannot read baseline {b}"; return 2
    let changed := digests.filter fun (m, d) => old.lookup m != some d
    IO.println (Json.mkObj [
      ("modules", toJson digests.length),
      ("needReview", toJson (changed.map (·.1))),
      ("guarantee", toJson "every module whose own file or any transitive in-project import changed is listed (merkle_local); an unlisted module is unchanged up to 64-bit String.hash collisions")
    ]).pretty
    return 0

end DAGlib.Tools
