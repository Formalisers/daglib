/-
  the versioned CLI contract shared by `prd-dag` and `checkplan`.

  Every JSON document either tool writes to stdout carries a top-level
  `schemaVersion`. The keys and exit codes consumers may rely on are written
  as JSON Schema under `docs/contract/`, each pinning this same version as a
  `const`, and `scripts/check.sh` validates fixture output against them; so a
  bump here without a schema bump (or the reverse) fails the gate, and a key
  or exit-code change without a bump fails it too.

  Versioning rule: a change to any key or exit code the schemas document
  bumps `schemaVersion` and is listed in README "Consumer contract". Adding an
  optional key does not (the schemas allow additional properties).
-/
import Lean.Data.Json

namespace DAGlib.Tools.Contract
open Lean

/-- The contract version emitted by both tools. Bump with the schemas. -/
def schemaVersion : String := "1.0"

/-- The report with `schemaVersion` set. `Json.obj` is a map ordered by key,
    so the key's position in the printed text is fixed by its spelling, not by
    insertion; consumers read the object, never the text order. A non-object
    (never emitted today) is returned unchanged. -/
def stamp (report : Json) : Json :=
  match report with
  | .obj _ => report.setObjVal! "schemaVersion" (toJson schemaVersion)
  | _ => report

end DAGlib.Tools.Contract
