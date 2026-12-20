/-
  prd.json status vocabulary -> `DAGlib.Phase`.

  The ONLY place a status spelling means anything. Three tiers:

    canonical    the requirement `status` enum of schemas/prd.schema.json:
                 mapped silently.
    variant      every other spelling seen in practice whose meaning is plain from the word: mapped, and
                 REPORTED under `nonCanonicalStatuses` with the mapping
                 applied, so the file can be canonicalised.
    unknown      anything else: the run fails (`unknown-status`, exit 1)
                 unless `--allow-unknown-status`, which maps it to `pending`
                 (open work, the conservative reading) and reports it under
                 `nonCanonicalStatuses` with `unknown: true`.

  Nothing is inferred from case, prefix or similarity except the one prefix
  rule `superseded-by-*` (observed: `superseded-by-runtime`,
  `superseded-by-standalone-vm`). Some spellings (for example `largely-dissolved`) are
  deliberately NOT in the table because their meaning is not plain from the
  word. They are unknown until the file says what it means.

  Rationale: spellings such as `superseded-by-*` and `DONE` read as open work
  to ad-hoc string lists, which wrongly blocked their dependants.
-/
import DAGlib.Model.Phase

namespace DAGlib.Tools

/-- What a status spelling means to the scheduler. -/
structure StatusMeaning where
  phase : Phase
  /-- Held by something outside the graph: remaining work, never ready. -/
  held : Bool := false
  /-- In the schema enum, so not reported. -/
  canonical : Bool := false
  deriving Repr, DecidableEq

/-- The requirement `status` enum of schemas/prd.schema.json, verbatim. -/
def canonicalStatuses : List (String × StatusMeaning) :=
  [ ("not-started", { phase := .pending, canonical := true }),
    ("pending",     { phase := .pending, canonical := true }),
    ("planned",     { phase := .pending, canonical := true }),
    ("in-progress", { phase := .active,  canonical := true }),
    ("ongoing",     { phase := .active,  canonical := true }),
    ("completed",   { phase := .done,    canonical := true }),
    ("done",        { phase := .done,    canonical := true }),
    ("delivered",   { phase := .done,    canonical := true }),
    ("deferred",    { phase := .parked,  canonical := true }),
    ("blocked",     { phase := .pending, held := true, canonical := true }),
    ("superseded",  { phase := .dropped, canonical := true }),
    ("cancelled",   { phase := .dropped, canonical := true }) ]

/-- Spellings seen in practice (and `on-hold`, which ad-hoc string lists
    accept as parked) whose
    meaning is plain from the word. Mapped and reported. -/
def variantStatuses : List (String × StatusMeaning) :=
  [ -- open, not begun
    ("open",        { phase := .pending }),
    ("todo",        { phase := .pending }),
    ("proposed",    { phase := .pending }),
    ("decided",     { phase := .pending }),
    ("ready",       { phase := .pending }),
    ("specified",   { phase := .pending }),
    ("planning",    { phase := .pending }),
    -- begun
    ("in_progress", { phase := .active }),
    ("partial",     { phase := .active }),
    -- delivered
    ("DONE",        { phase := .done }),
    ("complete",    { phase := .done }),
    ("implemented", { phase := .done }),
    ("shipped",     { phase := .done }),
    ("resolved",    { phase := .done }),
    ("RESOLVED",    { phase := .done }),
    -- parked
    ("on-hold",             { phase := .parked }),
    ("parked",              { phase := .parked }),
    ("deferred-explicitly", { phase := .parked }),
    -- abandoned
    ("withdrawn",            { phase := .dropped }),
    ("wont-fix-v0",          { phase := .dropped }),
    ("rejected-on-analysis", { phase := .dropped }),
    -- held
    ("blocked-at-a-prior-question", { phase := .pending, held := true }) ]

/-- The one prefix rule: `superseded-by-<anything>` is superseded. -/
def supersededPrefix : String := "superseded-by-"

def statusTable : List (String × StatusMeaning) := canonicalStatuses ++ variantStatuses

/-- The meaning of a spelling, or `none` when it is unknown. -/
def statusMeaning (s : String) : Option StatusMeaning :=
  match statusTable.lookup s with
  | some m => some m
  | none => if s.startsWith supersededPrefix && s.length > supersededPrefix.length
      then some { phase := .dropped } else none

/-- The reading `--allow-unknown-status` applies to an unknown spelling. -/
def unknownStatusMeaning : StatusMeaning := { phase := .pending }

def phaseName : Phase → String
  | .pending => "pending"
  | .active => "active"
  | .done => "done"
  | .parked => "parked"
  | .dropped => "dropped"

/-- The tiers are what their names say: every schema-enum spelling is marked
    canonical and no variant is, so `canonical` decides "reported or not". -/
theorem canonical_marked : canonicalStatuses.all (fun r => r.2.canonical) = true := by decide
theorem variants_not_marked : variantStatuses.all (fun r => !r.2.canonical) = true := by decide

/-- The two tiers never disagree on a spelling: no spelling is in both. -/
theorem tiers_disjoint :
    canonicalStatuses.all (fun c => variantStatuses.all (fun v => c.1 != v.1)) = true := by decide

end DAGlib.Tools
