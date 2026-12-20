import Lake
open Lake DSL

/- DAGlib: bottom-up formal primitives for directed acyclic graphs.
   The core is deliberately dependency-free (Lean core only): computable, decidable,
   fast to build, and importable by consumers that do not want Mathlib (for example other
   Lean projects that avoid Mathlib). A Mathlib bridge, if ever needed, lives in its own lean_lib. -/
package «DAGlib» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

@[default_target]
lean_lib «DAGlib» where

/-- Tools that run the proved definitions on real data; kept out of the core
    so `DAGlib` itself never imports the `Lean` package. -/
@[default_target]
lean_lib «DAGlibTools» where

@[default_target]
lean_exe «prd-dag» where
  root := `PrdDagMain

/-- Certifies a resource-constrained slotted schedule against
    `DAGlib.Schedule.Slotted`; intended for use by an external Python planner. -/
@[default_target]
lean_exe «checkplan» where
  root := `CheckPlanMain

/-- DAGlib applied to its own import graph: which modules need re-review. -/
@[default_target]
lean_exe «module-merkle» where
  root := `ModuleMerkleMain

/-- run the proved causal checks (d-separation, back door, front door,
    smallest adjustment set) on a graph given as JSON. -/
@[default_target]
lean_exe «causal-check» where
  root := `CausalCheckMain

/-- the causal standard (DAGlib/Causal/Standard.lean) on an annotated graph. -/
@[default_target]
lean_exe «causal-standard» where
  root := `CausalStandardMain

/-- The workflow-diagram invariant (DAGlib/Workflow/Feynman.lean) on a diagram in JSON:
    every irreversible node is reached only through a human decision since the last model decision. -/
@[default_target]
lean_exe «feynman-check» where
  root := `FeynmanCheckMain
