/-
  prd.json due dates -> due ticks.

  The tick is a day: `--today YYYY-MM-DD` is `now`, a requirement's due date
  is an absolute day number, and WSJF effort points are read as days of
  remaining duration (an interval-valued pass is a separate item). Day
  numbers count from 1970-01-01 (proleptic Gregorian, Howard Hinnant's
  `days_from_civil`), so any two dates differ by their calendar distance.

  Keys, with the same fail-closed discipline as dependency keys:

    dueKeys           read as ISO dates: `due` (the schema's canonical key),
                      `deadline`, `dueDate`, `targetDate`, `target_date`
    dueOtherUnitKeys  a due in a unit this adapter does not read (`targetGA`
                      is a gestational week, `targetDay` a relative day
                      label): reported under `dueUntranslated`, never guessed
    dueAnnotationKeys keys that look due-like but are not deadlines
                      (`targetVersion`, `targetState`, `backupTargets`)
    anything else matching `dueLike` fails the run (`unrecognised-due-key`)

  All of it only under `--today`: without a clock there is no verdict, and the
  output is byte-identical to a run that never read these keys.
-/
import Lean.Data.Json

namespace DAGlib.Tools

def dueKeys : List String := ["due", "deadline", "dueDate", "targetDate", "target_date"]

def dueOtherUnitKeys : List String := ["targetGA", "targetDay"]

def dueAnnotationKeys : List String := ["targetVersion", "targetState", "backupTargets"]

/-- Substrings (of the lower-cased key) that make a key look like a due date. -/
def dueLike : List String := ["due", "deadline", "target"]

/-! ### Calendar: proleptic Gregorian day numbers from 1970-01-01 -/

/-- Days from 1970-01-01 to the civil date `y-m-d` (may be negative). Every
    division here is on a non-negative operand, so rounding is immaterial. -/
def daysFromCivil (y m d : Int) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := (if y ≥ 0 then y else y - 399) / 400
  let yoe := y - era * 400
  let mp := (m + 9) % 12
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- The civil date `(y, m, d)` of a day number. -/
def civilFromDays (z0 : Int) : Int × Int × Int :=
  let z := z0 + 719468
  let era := (if z ≥ 0 then z else z - 146096) / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  (if m ≤ 2 then y + 1 else y, m, d)

def isLeap (y : Int) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

def daysInMonth (y m : Int) : Int :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

def pad2 (n : Int) : String := if n < 10 then s!"0{n}" else s!"{n}"

/-- `YYYY-MM-DD` of a day number. -/
def isoOfDays (z : Int) : String :=
  let (y, m, d) := civilFromDays z
  s!"{y}-{pad2 m}-{pad2 d}"

/-- Exactly `YYYY-MM-DD`, a real calendar date, on or after 1970-01-01. -/
def daysOfIso (s : String) : Option Nat := do
  let parts := s.splitOn "-"
  let [ys, ms, ds] := parts | none
  guard (ys.length == 4 && ms.length == 2 && ds.length == 2)
  guard (ys.all Char.isDigit && ms.all Char.isDigit && ds.all Char.isDigit)
  let y ← ys.toNat?
  let m ← ms.toNat?
  let d ← ds.toNat?
  guard (1 ≤ m && m ≤ 12 && 1 ≤ d && (d : Int) ≤ daysInMonth y m)
  let z := daysFromCivil y m d
  if z < 0 then none else some z.toNat

-- The calendar, checked by the kernel on the dates the tool is measured on
-- (day numbers from Python's `date.toordinal` difference to 1970-01-01).
example : daysFromCivil 1970 1 1 = 0 := by decide
example : daysFromCivil 2026 9 29 = 20725 := by decide
example : daysFromCivil 2026 3 1 = 20513 := by decide
example : daysFromCivil 2000 2 29 = 11016 := by decide
example : civilFromDays 20725 = (2026, 9, 29) := by decide
example : civilFromDays 11016 = (2000, 2, 29) := by decide
example : civilFromDays 0 = (1970, 1, 1) := by decide
-- `daysOfIso` itself works on `String`, which the kernel does not reduce;
-- tests/adapters/check.py measures it against Python's calendar at runtime.

end DAGlib.Tools
