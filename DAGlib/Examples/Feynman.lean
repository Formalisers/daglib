import DAGlib.Workflow.Feynman

/-! Kernel-checked examples for `DAGlib.Workflow.Feynman` (no `native_decide`). -/
namespace DAGlib.Examples.Feynman
open DAGlib.Workflow

private def n (id : String) (e : Effect) : Node := { id, effect := e, label := id, source := "example" }
private def e (a b : String) (d : Decider) : Edge := { src := a, dst := b, decider := d, label := "", source := "example" }

/-- Trigger, model drafts, a person decides, then the send. -/
def okFlow : Workflow :=
  { name := "ok"
    nodes := [n "t" .wait, n "draft" .reversible, n "ask" .wait, n "send" .irreversible]
    edges := [e "t" "draft" .model, e "draft" "ask" .code, e "ask" "send" .human] }

/-- The model reaches the send through code only: the person is skipped. -/
def modelSends : Workflow :=
  { name := "model-sends"
    nodes := [n "t" .wait, n "send" .irreversible]
    edges := [e "t" "send" .model] }

/-- A person decided, THEN the model decided: the person's OK is spent. -/
def modelAfterHuman : Workflow :=
  { name := "model-after-human"
    nodes := [n "t" .wait, n "h" .read, n "send" .irreversible]
    edges := [e "t" "h" .human, e "h" "send" .model] }

/-- A code-only trigger straight into the send: no person anywhere. -/
def codeOnly : Workflow :=
  { name := "code-only"
    nodes := [n "t" .wait, n "send" .irreversible]
    edges := [e "t" "send" .code] }

/-- One guarded and one unguarded path into the same send: a single bad path fails it. -/
def oneBadBranch : Workflow :=
  { name := "one-bad-branch"
    nodes := [n "t" .wait, n "a" .read, n "send" .irreversible]
    edges := [e "t" "a" .model, e "a" "send" .human, e "t" "send" .model] }

/-- A cycle: fuel runs out, fail closed. -/
def cyclic : Workflow :=
  { name := "cyclic"
    nodes := [n "a" .read, n "b" .read, n "send" .irreversible]
    edges := [e "a" "b" .code, e "b" "a" .code, e "b" "send" .code] }

/-- No irreversible node: vacuously fine. -/
def noOutbound : Workflow :=
  { name := "none", nodes := [n "t" .wait, n "d" .reversible], edges := [e "t" "d" .model] }

theorem okFlow_ok : okFlow.OutboundNeedsPerson := by decide
theorem modelSends_fails : ¬ modelSends.OutboundNeedsPerson := by decide
theorem modelAfterHuman_fails : ¬ modelAfterHuman.OutboundNeedsPerson := by decide
theorem codeOnly_fails : ¬ codeOnly.OutboundNeedsPerson := by decide
theorem oneBadBranch_fails : ¬ oneBadBranch.OutboundNeedsPerson := by decide
theorem cyclic_fails : ¬ cyclic.OutboundNeedsPerson := by decide
theorem noOutbound_ok : noOutbound.OutboundNeedsPerson := by decide

theorem okFlow_wellFormed : okFlow.wellFormed = true := by decide
theorem modelSends_witness : modelSends.violations.map (fun v => v.1.id) = ["send"] := by decide

end DAGlib.Examples.Feynman
