import DAGlibTools.CheckPlan
import DAGlibTools.Contract
open Lean DAGlib.Tools DAGlib.Tools.CheckPlan

/-- Exit codes: 0 valid plan, 1 invalid plan (checked, but a check failed),
    2 usage error or a structural problem (unreadable file, bad JSON, dangling
    id, cycle, unknown slot). -/
def main (args : List String) : IO UInt32 := do
  match parseArgs args { path := "" } with
  | .error e => IO.eprintln e; return 2
  | .ok o =>
    match ← (IO.FS.readFile o.path).toBaseIO with
    | .error e => IO.eprintln s!"cannot read {o.path}: {e}"; return 2
    | .ok text =>
    match Json.parse text >>= analyse with
    | .error e => IO.eprintln s!"{o.path}: {e}"; return 2
    | .ok report =>
      IO.println (Contract.stamp report).pretty  -- schemaVersion on every report
      match report.getObjValAs? Bool "valid" with
      | .ok true => return 0
      | _ => return 1
