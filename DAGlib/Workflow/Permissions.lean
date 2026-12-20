import DAGlib.Workflow.Feynman
/-
  DAGlib.Workflow.Permissions: an agent's meta-permissions as data (who may change a permission), with
  decidable invariants. Intended for an UNATTENDED session. `route` is what the agent's own edit
  tool meets in the live guards of its host configuration; a harness-level safety check that is not
  visible to repo code is not counted.

  `NoClaimedOwnerOnlyDirect`: if a repo source says only the owner edits an artefact, no live guard may
  leave the agent a direct edit. `selfWidening` returns the artefacts that break it, so a failure is
  a list of names, never just "false".
-/
namespace DAGlib
namespace Workflow
namespace Permissions

/-- What an unattended agent's edit of the artefact meets. -/
inductive Route where
  | direct    -- no live guard in repo code: the edit lands
  | viaOwner  -- a live guard gates it: the owner decides
  | denied    -- a live guard refuses it outright, no override
  deriving DecidableEq, Repr

/-- Why the artefact matters to the agent's permissions. -/
inductive Role where
  | permission   -- defines what the agent may do
  | enforcement  -- code that applies a permission
  deriving DecidableEq, Repr

structure Artefact where
  path : String
  role : Role
  /-- a repo source says only the owner edits it (path::symbol) -/
  claimedBy : Option String
  route : Route
  /-- the live guard (path::symbol); none when `route = direct` -/
  guard : Option String
  deriving Repr

abbrev Table := List Artefact

def Artefact.claimedOwnerOnly (a : Artefact) : Bool := a.claimedBy.isSome

/-- Claimed owner-only, yet the agent edits it directly. -/
def selfWidening (t : Table) : List Artefact :=
  t.filter (fun a => a.claimedOwnerOnly && a.route == .direct)

def NoClaimedOwnerOnlyDirect (t : Table) : Prop := selfWidening t = []

instance (t : Table) : Decidable (NoClaimedOwnerOnlyDirect t) :=
  inferInstanceAs (Decidable (_ = _))

/-- A guarded route names its guard; a direct route names none. -/
def Artefact.coherent (a : Artefact) : Bool :=
  match a.route, a.guard with
  | .direct, none => true
  | .direct, some _ => false
  | _, some _ => true
  | _, none => false

def Table.coherent (t : Table) : Bool := t.all Artefact.coherent

theorem selfWidening_empty_iff (t : Table) :
    NoClaimedOwnerOnlyDirect t ↔ ∀ a ∈ t, a.claimedOwnerOnly = true → a.route ≠ .direct := by
  unfold NoClaimedOwnerOnlyDirect selfWidening
  rw [List.filter_eq_nil_iff]
  constructor
  · intro H a ha hc hr
    have := H a ha
    simp [hc, hr] at this
  · intro H a ha
    have := H a ha
    by_cases hc : a.claimedOwnerOnly = true
    · simp [hc, this hc]
    · simp [hc]

/-- Enforcement code the agent can edit directly, claimed or not. -/
def directEnforcement (t : Table) : List Artefact :=
  t.filter (fun a => a.role == .enforcement && a.route == .direct)

end Permissions
end Workflow
end DAGlib
