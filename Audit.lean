/- Axiom audit over EVERY theorem in the `DAGlib` namespace (no hand-kept list
   to drift). Fails the build if any theorem depends on an axiom outside Lean's
   standard three (`propext`, `Quot.sound`, `Classical.choice`): that catches
   `sorryAx`, `Lean.ofReduceBool` (native_decide) and any user `axiom`.
   Run: `lake env lean Audit.lean`. -/
import DAGlib
import DAGlibTools
import Lean
open Lean Elab Command

elab "#audit_daglib" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let mut n : Nat := 0
  let mut withChoice : Nat := 0
  let mut bad : Array (Name × Name) := #[]
  for (name, ci) in env.constants.toList do
    unless (`DAGlib).isPrefixOf name && !name.isInternal do continue
    let .thmInfo _ := ci | continue
    n := n + 1
    let axs ← liftCoreM <| collectAxioms name
    if axs.contains ``Classical.choice then withChoice := withChoice + 1
    for a in axs do
      unless allowed.contains a do bad := bad.push (name, a)
  if n == 0 then throwError "audit found no DAGlib theorems: the audit itself is broken"
  unless bad.isEmpty do
    throwError m!"non-standard axioms: {bad.toList}"
  logInfo m!"audited {n} DAGlib theorems: only standard axioms ({withChoice} use Classical.choice)"

#audit_daglib
