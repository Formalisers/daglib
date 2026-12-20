import DAGlibTools.Feynman
import DAGlibTools.Contract
open Lean DAGlib.Tools

/-- Exit codes: 0 diagram checked (verdict in the report), 2 usage error, unreadable file, bad JSON or malformed diagram. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    match ← (IO.FS.readFile path).toBaseIO with
    | .error e => IO.eprintln s!"cannot read {path}: {e}"; return 2
    | .ok text =>
    match Json.parse text >>= Feynman.analyse with
    | .error e => IO.eprintln s!"{path}: {e}"; return 2
    | .ok report => IO.println (Contract.stamp report).pretty; return 0
  | _ => IO.eprintln "usage: feynman-check <workflow.json>"; return 2
