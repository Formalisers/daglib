/-
  worked example: the width of a small plan, certified and checked by
  the kernel. `spec` comes first; `api` and `ui` can run side by side, and so
  can `docs`; `ship` needs `api` and `ui`. The largest set of tasks no one of
  which depends on another is {api, ui, docs}: width 3, so a fourth agent
  cannot help (WidthCert.check_spec), however long the tasks take.
-/
import DAGlib.Core.Build
import DAGlib.Order.Width

namespace DAGlib.Examples.Width

def plan : List (String × List String) :=
  [ ("spec", []), ("api", ["spec"]), ("ui", ["spec"]), ("docs", ["spec"]), ("ship", ["api", "ui"]) ]

def g : DAG String := (DAG.ofOrdered plan).get (by decide)

def dur : Fin g.n → Nat := fun _ => 1

def f (i : Nat) : Fin g.n := ⟨i % 5, Nat.mod_lt _ (by decide)⟩

/-- What a vertex reaches (its dependencies, transitively). -/
def down (a w : Fin g.n) : Bool :=
  match a.val, w.val with
  | 1, 0 | 2, 0 | 3, 0 | 4, 0 | 4, 1 | 4, 2 => true
  | _, _ => false

/-- Three walks (ship-api-spec, ui, docs) and the antichain {api, ui, docs}. -/
def cert : DAG.WidthCert g :=
  { antichain := [f 1, f 2, f 3], walks := [[f 4, f 1, f 0], [f 2], [f 3]], down := down }

example : cert.check g dur = true := by decide +kernel

/-- So the width is 3, and no feasible schedule runs four tasks at once. -/
example : ∀ s : g.Schedule, g.Feasible dur s → ∀ t, g.running dur s t ≤ 3 :=
  (cert.check_spec g dur (by decide +kernel)).2.2

/-- A false claim of width 4 (adding `ship`, which depends on `api`) is rejected. -/
example : ({ cert with antichain := [f 1, f 2, f 3, f 4], walks := cert.walks ++ [[f 4]] } :
    DAG.WidthCert g).check g dur = false := by decide +kernel

/-- Too few walks (two, missing `docs`) are rejected: they do not cover every task. -/
example : ({ cert with antichain := [f 1, f 2], walks := [[f 4, f 1, f 0], [f 2]] } :
    DAG.WidthCert g).check g dur = false := by decide +kernel

/-- A walk that jumps a non-edge (ship to spec directly) is rejected. -/
example : ({ cert with walks := [[f 4, f 0], [f 1], [f 2], [f 3]] } : DAG.WidthCert g).check g dur = false := by
  decide +kernel

end DAGlib.Examples.Width
