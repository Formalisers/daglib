import DAGlibTools.PrdForest
import DAGlibTools.Contract
open Lean DAGlib.Tools

/-- Print the report stamped with the contract version; exit 0 if
    it passed its checks, else 1. Every document on stdout, success or
    checked failure, single-file or forest, passes through here. -/
def emit (label : String) (report : Json) (ok : Bool) : IO UInt32 := do
  IO.println (Contract.stamp report).pretty
  unless ok do
    IO.eprintln s!"prd-dag: {label}: check failed ({((report.getObjVal? "error").toOption.bind (·.getStr?.toOption)).getD "uncertified schedule"})"
  return (if ok then 0 else 1)

def runSingle (o : Opts) : IO UInt32 := do
  match ← (IO.FS.readFile o.path).toBaseIO with
  | .error e => IO.eprintln s!"cannot read {o.path}: {e}"; return 2
  | .ok text =>
  match Json.parse text >>= analyse o with
  | .error e => IO.eprintln s!"{o.path}: {e}"; return 2
  | .ok (report, ok) => emit o.path report ok

/-- Forest mode: every file is read before anything is analysed, and
    one unreadable or unparsable file fails the run (exit 2), naming it. -/
def runForest (o : Opts) : IO UInt32 := do
  let (paths, unreadable) ← match o.forestRoot with
    | some r =>
      if !(← System.FilePath.isDir r) then
        IO.eprintln s!"--forest-root {r}: not a directory"; return 2
      Forest.walk r
    | none => pure (o.forest, [])
  if paths.isEmpty then
    IO.eprintln s!"no prd.json found under {o.forestRoot.getD "--forest"}"; return 2
  let mut files : Array (String × Json) := #[]
  for p in paths do
    let full : String := match o.forestRoot with
      | some r => (System.FilePath.mk r / p).toString
      | none => p
    match ← (IO.FS.readFile full).toBaseIO with
    | .error e => IO.eprintln s!"cannot read {full}: {e}"; return 2
    | .ok text =>
      match Json.parse text with
      | .error e => IO.eprintln s!"{full}: {e}"; return 2
      | .ok j => files := files.push (p, j)
  match Forest.analyseForest o files.toList unreadable with
  | .error e => IO.eprintln s!"forest: {e}"; return 2
  | .ok (report, ok) => emit (o.forestRoot.getD "forest") report ok

/-- Exit codes: 0 analysed, 1 the PRD failed a check (cycle, dangling,
    duplicate, missing effort), 2 usage or unreadable input. -/
def main (args : List String) : IO UInt32 := do
  match parseArgs args { path := "" } with
  | .error e => IO.eprintln e; return 2
  | .ok o => if o.isForest then runForest o else runSingle o
