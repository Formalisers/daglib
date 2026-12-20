/-
  find the width of a PRD's graph and report it
  only when DAGlib.Order.Width's proved check accepts the certificate.

  The finder is ordinary code and is not trusted:
    1. reachability rows, in index order (dependencies have smaller indices);
    2. a maximum matching between "u depends on v" pairs among tasks with work
       left (augmenting paths); |tasks| - |matching| chains cover them
       (Fulkerson's reduction of Dilworth);
    3. each chain is realised as a walk through actual dependency edges;
    4. König's construction on the same matching gives an antichain of the
       same size; each member's reachability row is its closed set.
  `WidthCert.check` then decides the certificate; `check_spec` is what makes a
  passing one the width. A failing one is reported as uncertified, never as a
  number (the same pull rule as the certified list schedule).
-/
import Lean.Data.Json
import DAGlib.Order.Width

namespace DAGlib.Tools.Width
open Lean DAGlib DAG

variable {α : Type}

/-- Row `v` has a 1 at `w` iff `v` transitively depends on `w`. -/
def downRows (g : DAG α) : Array ByteArray := Id.run do
  let n := g.n
  let mut rows : Array ByteArray := #[]
  for v in List.finRange n do
    let mut row := ByteArray.mk (Array.replicate n 0)
    for d in g.deps v do
      row := row.set! d.val 1
      let rd := rows[d.val]!
      for j in [0:n] do
        if rd.get! j != 0 then row := row.set! j 1
    rows := rows.push row
  return rows

def reachRow (rows : Array ByteArray) (v w : Nat) : Bool :=
  (rows[v]?.map fun r => r.get! w != 0).getD false

/-- One augmenting-path search from left vertex `u` (vertex numbers). `seen`
    marks right vertices tried in this round, `matchR[v]` the left partner. -/
partial def augment (adj : Array (Array Nat)) (u : Nat) (i : Nat)
    (seen : Array Bool) (matchR : Array (Option Nat)) : Bool × Array Bool × Array (Option Nat) :=
  let row := adj[u]!
  if h : i < row.size then
    let v := row[i]
    if seen[v]! then augment adj u (i + 1) seen matchR else
    let seen := seen.set! v true
    match matchR[v]! with
    | none => (true, seen, matchR.set! v (some u))
    | some u' =>
      let (ok, seen, matchR) := augment adj u' 0 seen matchR
      if ok then (true, seen, matchR.set! v (some u)) else augment adj u (i + 1) seen matchR
  else (false, seen, matchR)

/-- A dependency path from `u` down to `v` (both included), given `v` is reachable. -/
partial def pathTo (g : DAG α) (rows : Array ByteArray) (u v : Fin g.n) (acc : List (Fin g.n)) : List (Fin g.n) :=
  if u == v then (v :: acc).reverse else
  match (g.deps u).find? fun d => d == v || reachRow rows d.val v.val with
  | some d => pathTo g rows d v (u :: acc)
  | none => (u :: acc).reverse  -- unreachable when `v` is below `u`; check rejects it

/-- The certificate, from the finder above. -/
def find (g : DAG α) (dur : Fin g.n → Nat) : WidthCert g × List (List (Fin g.n)) := Id.run do
  let n := g.n
  let rows := downRows g
  let verts := List.finRange n
  let pos := verts.filter fun v => dur v > 0
  let posSet : Array Bool := (verts.map fun v => decide (dur v > 0)).toArray
  let adj : Array (Array Nat) := (verts.map fun u =>
    if dur u > 0 then ((pos.filter fun w => reachRow rows u.val w.val).map (·.val)).toArray else #[]).toArray
  let mut matchR : Array (Option Nat) := Array.replicate n none
  for u in pos do
    let (_, _, m) := augment adj u.val 0 (Array.replicate n false) matchR
    matchR := m
  let mut matchL : Array (Option Nat) := Array.replicate n none
  for v in verts do
    if let some u := matchR[v.val]! then matchL := matchL.set! u (some v.val)
  -- Chains: start where nothing is matched into the vertex, follow matchL.
  let toFin (i : Nat) : Option (Fin n) := if h : i < n then some ⟨i, h⟩ else none
  let mut chains : List (List (Fin n)) := []
  let mut walks : List (List (Fin n)) := []
  for s in pos do
    if matchR[s.val]!.isNone then
      let mut chain : List (Fin n) := [s]
      let mut walk : List (Fin n) := [s]
      let mut cur := s
      let mut fuel := n
      while fuel > 0 do
        fuel := fuel - 1
        match matchL[cur.val]!.bind toFin with
        | none => fuel := 0
        | some nxt =>
          walk := walk ++ (pathTo g rows cur nxt []).drop 1
          chain := chain ++ [nxt]
          cur := nxt
      chains := chains ++ [chain]
      walks := walks ++ [walk]
  -- König: alternating search from unmatched left vertices.
  let mut zL : Array Bool := Array.replicate n false
  let mut zR : Array Bool := Array.replicate n false
  let mut stack : List Nat := (pos.filter fun u => matchL[u.val]!.isNone).map (·.val)
  for u in stack do zL := zL.set! u true
  let mut fuel := n * n + n + 1
  while fuel > 0 do
    fuel := fuel - 1
    match stack with
    | [] => fuel := 0
    | u :: rest =>
      stack := rest
      for v in adj[u]! do
        if !zR[v]! then
          zR := zR.set! v true
          if let some u' := matchR[v]! then
            if !zL[u']! then
              zL := zL.set! u' true
              stack := u' :: stack
  let antichain := pos.filter fun x => zL[x.val]! && !zR[x.val]! && posSet[x.val]!
  return ({ antichain := antichain, walks := walks, down := fun a w => reachRow rows a.val w.val }, chains)

/-- The `width` field of the prd-dag report. -/
def report (g : DAG String) (dur : Fin g.n → Nat) : Json :=
  let (cert, chains) := find g dur
  if cert.check g dur then
    Json.mkObj [("certified", toJson true), ("width", toJson cert.antichain.length),
      ("tasksWithWorkLeft", toJson ((List.finRange g.n).filter fun v => dur v > 0).length),
      ("antichain", toJson (cert.antichain.map g.label)),
      ("chains", toJson (chains.map fun c => c.map g.label)),
      ("meaning", toJson "no schedule runs more of these tasks at once than width (WidthCert.check_spec); more agents than width cannot help")]
  else
    Json.mkObj [("certified", toJson false), ("width", Json.null),
      ("detail", toJson "the width finder's certificate failed WidthCert.check; no number is reported. Report it as a DAGlib bug.")]

end DAGlib.Tools.Width
