/-
  prd.json owner / blockerKind -> resource class.

  The class of a requirement is a `String`, the `ρ` of
  `DAGlib.Schedule.Resource`:

    owner present   the table maps the common spellings for the four
                    schema classes; any other owner
                    text is its own class VERBATIM (exact, not guessed) and
                    is reported under `nonCanonicalOwners` so the file can be
                    canonicalised.
    owner absent    from `blockerKind`: owner-gated / owner-fact ->
                    owner, partner -> partner, external -> external,
                    agent or absent -> agent.

  Rationale: a consumer that re-derives "who can act" from the blocker kind
  by hand can rank work without knowing who is able to act on it.
-/
namespace DAGlib.Tools

def ownerClasses : List (String × String) :=
  [ ("owner", "owner"), ("Owner", "owner"),
    ("agent", "agent"), ("agents", "agent"),
    ("partner", "partner"), ("Partner", "partner"),
    ("external", "external") ]

def blockerKindClasses : List (String × String) :=
  [ ("owner-gated", "owner"), ("owner-fact", "owner"), ("partner", "partner"),
    ("external", "external"), ("agent", "agent") ]

/-- No owner and no (or an `agent`) blocker kind: an agent can act. -/
def defaultClass : String := "agent"

/-- The class, and whether it came from the table (`false`: the owner text
    is used verbatim and reported). -/
def classOf (owner kind : Option String) : String × Bool :=
  match owner with
  | some o => match List.lookup o ownerClasses with
    | some c => (c, true)
    | none => (o, false)
  | none => ((kind.bind fun k => List.lookup k blockerKindClasses).getD defaultClass, true)

/-- Every table value is one of the four schema classes. -/
theorem ownerClasses_values :
    ownerClasses.all (fun r => ["owner", "agent", "partner", "external"].contains r.2) = true := by
  decide

theorem blockerKindClasses_values :
    blockerKindClasses.all (fun r => ["owner", "agent", "partner", "external"].contains r.2) = true := by
  decide

end DAGlib.Tools
