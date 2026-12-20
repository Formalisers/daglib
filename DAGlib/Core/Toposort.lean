/-
  DAGlib.Core.Toposort: from unordered id-keyed data to a DAG, where every
  outcome carries a certificate that is checked before it is returned.

  `DAG.ofList` runs Kahn's algorithm, then hands the order to the fail-closed
  `DAG.ofOrdered`. So a returned DAG is valid by construction whatever Kahn
  does. A failure is one of:
    * `duplicate`: ids that occur more than once;
    * `dangling`: (node, missing dependency) pairs;
    * `cycle`: a closed dependency walk `c₀ → c₁ → … → c₀` (checked by
      `cycleValid`) plus the stuck set Kahn could not place (checked by
      `stuckValid`; its meaning on the DAG side is `DAG.no_stuck_set`);
    * `internal`: a certificate failed its own check (never expected; reported
      rather than papered over).
-/
import DAGlib.Core.Build

namespace DAGlib

variable {β : Type} [DecidableEq β]

inductive BuildError (β : Type) where
  | duplicate (ids : List β)
  | dangling  (pairs : List (β × β))
  | cycle     (walk : List β) (stuck : List β)
  | internal  (msg : String)
  deriving Repr

/-- Kahn's algorithm, round-based: each round places every node whose
    dependencies are all placed. Returns `(placed in order, unplaceable)`. -/
def kahn (nodes : List (β × List β)) : List (β × List β) × List (β × List β) :=
  go (nodes.length + 1) [] nodes
where
  go : Nat → List (β × List β) → List (β × List β) → List (β × List β) × List (β × List β)
    | 0, placed, rest => (placed, rest)
    | fuel + 1, placed, rest =>
      let placedIds := placed.map (·.1)
      let (ready, blocked) := rest.partition fun p => p.2.all (placedIds.contains ·)
      if ready.isEmpty then (placed, rest) else go fuel (placed ++ ready) blocked

/-- Stuck-set certificate: non-empty, and every member depends on a member. -/
def stuckValid (S : List (β × List β)) : Bool :=
  !S.isEmpty && S.all fun p => p.2.any fun d => S.any (·.1 == d)

/-- Cycle certificate: a non-empty walk where each element depends on the next
    and the last depends on the first. -/
def cycleValid (nodes : List (β × List β)) (c : List β) : Bool :=
  let dependsOn (a b : β) : Bool := nodes.any fun p => p.1 == a && p.2.contains b
  match c with
  | [] => false
  | x :: _ => ((c.zip (c.drop 1 ++ [x])).all fun (a, b) => dependsOn a b)

/-- Extract a closed walk from a stuck set by following in-set dependencies
    until a node repeats. -/
def findCycle (S : List (β × List β)) : List β :=
  match S with
  | [] => []
  | (x, _) :: _ =>
    let next (v : β) : Option β :=
      (S.find? (·.1 == v)).bind fun p => p.2.find? fun d => S.any (·.1 == d)
    let rec walk : Nat → List β → β → List β
      | 0, path, _ => path.reverse
      | fuel + 1, path, v =>
        if path.contains v then
          let p := path.reverse
          p.drop (p.idxOf v)
        else match next v with
          | some w => walk fuel (v :: path) w
          | none => (v :: path).reverse
    walk (S.length + 1) [] x

def DAG.ofList (nodes : List (β × List β)) : Except (BuildError β) (DAG β) :=
  let ids := nodes.map (·.1)
  let dups := (ids.filter fun x => ids.count x > 1).eraseDups
  if !dups.isEmpty then .error (.duplicate dups) else
  let dangling := nodes.flatMap fun p => (p.2.filter (!ids.contains ·)).map (p.1, ·)
  if !dangling.isEmpty then .error (.dangling dangling) else
  let (ordered, rest) := kahn nodes
  if !rest.isEmpty then
    let walk := findCycle rest
    if stuckValid rest && cycleValid nodes walk then
      .error (.cycle walk (rest.map (·.1)))
    else .error (.internal "cycle certificate failed its own check")
  else match DAG.ofOrdered ordered with
    | some g => .ok g
    | none => .error (.internal "ofOrdered rejected the Kahn order")

end DAGlib
