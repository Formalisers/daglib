/-
  DAGlib.Workflow.Feynman: a typed workflow diagram in the "Feynman diagram" notation
  .

  Time runs along the edges. An EDGE says who decides the step (`Decider`): code, the model,
  a human, or nobody (waiting). A NODE says the effect on the world (`Effect`): reads it,
  changes it reversibly, changes it irreversibly, grants temporary trust (with a duration),
  stops, or waits.

  The one invariant that carries the rule "outbound needs a person's OK":

      OutboundNeedsPerson w :
        every irreversible node is reached only through a human-decided edge since the
        last model-decided edge.

  Precisely, walking BACKWARDS from an irreversible node along every incoming path, a
  human-decided edge must appear before any model-decided edge, and the walk may not end
  at a source (a node with no incoming edge) without having met one. A `code` or `wait`
  edge is transparent: it neither grants nor removes the person's OK. The check is
  fail-closed: fuel runs out on a cycle and answers "not guarded".

  `guardedF_iff` proves the Boolean the tools run equal to "no counterexample path":
  `badPath` returns a witness (the edges from the offending start to the node), so a failure
  is explained, never just reported.
-/
namespace DAGlib
namespace Workflow

/-- What a node does to the world. `trust hours` is a temporary delegation of the person's OK. -/
inductive Effect where
  | read
  | reversible
  | irreversible
  | trust (hours : Nat)
  | stop
  | wait
  deriving DecidableEq, Repr

/-- Who decides the step an edge represents. -/
inductive Decider where
  | code
  | model
  | human
  | wait
  deriving DecidableEq, Repr

structure Node where
  id : String
  effect : Effect
  label : String
  /-- Where in the code this step is implemented: `path::symbol`. -/
  source : String
  deriving Repr

structure Edge where
  src : String
  dst : String
  decider : Decider
  label : String
  /-- Where in the code the decision is made: `path::symbol`. -/
  source : String
  deriving Repr

structure Workflow where
  name : String
  nodes : List Node
  edges : List Edge
  deriving Repr

namespace Workflow
variable (w : Workflow)

/-- Incoming edges of a node. -/
def into (n : String) : List Edge := w.edges.filter (fun e => e.dst == n)

/-- Is every path into `n` covered by a human decision before any model decision? -/
def guardedF : Nat → String → Bool
  | 0, _ => false
  | f + 1, n =>
    let ins := w.into n
    !ins.isEmpty && ins.all (fun e => e.decider == .human || (e.decider != .model && guardedF f e.src))

/-- A witness that `n` is NOT guarded: the edges (nearest the node first) from the point where
    the walk met a model decision, or ran out at a source, or ran out of fuel. -/
def badPath : Nat → String → Option (List Edge)
  | 0, _ => some []
  | f + 1, n =>
    let ins := w.into n
    if ins.isEmpty then some [] else
    ins.findSome? (fun e =>
      if e.decider == .human then none
      else if e.decider == .model then some [e]
      else (badPath f e.src).map (e :: ·))

theorem guardedF_iff (f : Nat) (n : String) : w.guardedF f n = true ↔ w.badPath f n = none := by
  induction f generalizing n with
  | zero => simp [guardedF, badPath]
  | succ f ih =>
    simp only [guardedF, badPath]
    by_cases h : (w.into n).isEmpty = true
    · simp [h]
    · simp only [h, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
        List.all_eq_true, List.findSome?_eq_none_iff]
      constructor
      · intro H e he
        have := H e he
        by_cases hh : e.decider = .human
        · simp [hh]
        · by_cases hm : e.decider = .model
          · simp [hm] at this
          · simp [hh, hm] at this ⊢
            exact (ih e.src).1 this |> fun x => by simp [x]
      · intro H e he
        have := H e he
        by_cases hh : e.decider = .human
        · simp [hh]
        · by_cases hm : e.decider = .model
          · simp [hm] at this
          · simp [hh, hm] at this ⊢
            exact (ih e.src).2 this

/-- Fuel: a path in an acyclic workflow has fewer edges than there are nodes plus one. -/
def fuel : Nat := w.nodes.length + 1

def guarded (n : String) : Bool := w.guardedF w.fuel n

/-- The irreversible nodes. -/
def irreversible : List Node := w.nodes.filter (fun n => n.effect == .irreversible)

/-- The decidable invariant: outbound needs a person's OK. -/
def outboundNeedsPerson : Bool := w.irreversible.all (fun n => w.guarded n.id)

def OutboundNeedsPerson : Prop := w.outboundNeedsPerson = true

instance : Decidable w.OutboundNeedsPerson := inferInstanceAs (Decidable (_ = true))

/-- The irreversible nodes that fail, each with its witness path. Empty iff the invariant holds. -/
def violations : List (Node × List Edge) :=
  w.irreversible.filterMap (fun n => (w.badPath w.fuel n.id).map (n, ·))

theorem outboundNeedsPerson_iff_noViolations : w.outboundNeedsPerson = true ↔ w.violations = [] := by
  simp only [outboundNeedsPerson, violations, guarded, List.all_eq_true, List.filterMap_eq_nil_iff]
  constructor
  · intro H n hn
    have := (w.guardedF_iff w.fuel n.id).1 (H n hn)
    simp [this]
  · intro H n hn
    have := H n hn
    apply (w.guardedF_iff w.fuel n.id).2
    cases h : w.badPath w.fuel n.id with
    | none => rfl
    | some p => simp [h] at this

/-! ### Well-formedness (checked by the tools before the invariant is trusted) -/

/-- Node ids are unique and every edge joins two declared nodes. -/
def wellFormed : Bool :=
  let ids := w.nodes.map (·.id)
  ids.eraseDups.length == ids.length &&
  w.edges.all (fun e => ids.contains e.src && ids.contains e.dst)

/-- A `stop` node has no outgoing edge: a bar means stop. -/
def stopsTerminal : Bool :=
  w.nodes.all (fun n => n.effect != .stop || w.edges.all (fun e => e.src != n.id))

end Workflow
end Workflow
end DAGlib
