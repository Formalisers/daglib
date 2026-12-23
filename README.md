# DAGlib

Bottom-up Lean 4 primitives for directed acyclic graphs, built so that project
plans, build systems, provenance chains and dependency structures can be reasoned
about with one shared, kernel-checked vocabulary.

## Why a DAG library, not a Gantt library

A Gantt chart is a *rendering* of a schedule. The theory underneath (precedence,
reachability, longest paths, content addressing, parallel bounds) is DAG theory,
and the same primitives serve requirement/task dependency graphs (prd-dag over any
`prd.json`-style file), build caches and Merkle provenance. Gantt output is a
view layer, not the library's identity.

DAGlib is built bottom-up: small primitives with theorems attached, each layer importing only the layers
below it (Mathlib's discipline, not its dependency).

## Layers

```
Core.Basic       DAG on Fin n, numbered topologically; acyclicity is a field,
                 so a cyclic graph is unrepresentable. Reach, down-closures.
Core.Build       Fail-closed ingestion from id-keyed ordered data: dangling
                 ids, duplicate ids and back-edges yield `none`.
Core.Complete    Completeness: unique ids and dependencies that name earlier
                 ids are always accepted (`ofOrdered_isSome`).
Core.Toposort    Unordered input via Kahn's algorithm. Every failure carries a
                 checked certificate: duplicate ids, dangling pairs, or a
                 closed dependency walk plus the stuck set (`no_stuck_set`).
Merkle.Basic     Content addressing: digest = hash of the unfolded down-closure;
                 injective hash => equal digests iff equal content; relabelling x
                 invalidates exactly x's reflexive dependants.
Schedule.Monotone Earliest start and makespan are monotone in durations, so
                 interval durations give sound interval schedules.
Schedule.Critical The critical path is a path: a computed chain of binding
                 dependencies, summing to the makespan, all zero slack.
Schedule.Parallel m workers: Graham's bound m·T ≤ W + (m−1)·L for every greedy
                 schedule, Brent's bound, and greedy within (2m−1)/m of optimal.
Schedule.ListSchedule m-worker list scheduling, critical path first; the
                 schedule is emitted only if Feasible, Capacity and Greedy
                 check, so Graham's bound and the 2x ratio apply to it.
Order.Antichain  Tasks running together form an antichain, so the DAG's width
                 caps parallelism on any number of workers.
Schedule.CPM     Critical Path Method as a certificate: earliest start is
                 feasible and pointwise-least; no feasible plan beats makespan.
                 Backward pass: latest start is feasible and finishes exactly
                 at makespan; slack is never negative (`est_le_lst`).
                 `estFast` / `lstFast`: linear-pass tables proved equal to
                 `est` / `lst` and registered `@[csimp]`, so compiled code is
                 polynomial while proofs use the simple definitions.
Schedule.Slotted Resource-constrained schedule checker: capacity, coverage and
                 precedence are decidable, each with a `Bool` checker and a
                 reflection lemma. A checker, not a solver: the NP-hard part
                 runs outside Lean; `Valid` certifies its answer.
Examples.Project A five-task plan, every number checked by `decide`.
Examples.Slotted A three-task slotted plan: one valid, one over capacity, one
                 out of precedence order, all rejected or accepted by `decide`.
Causal.Closure   Finite reachability: `closure` computed by growth rounds and
                 proved equal to the inductive `Reachable` (`mem_closure_iff`).
Causal.DSep      Read `d ∈ deps v` as the arrow d → v. d-separation as path
                 blocking (`DSep`, over trails), decided by Bayes-ball
                 (`dsepB_iff`). Descendants decided (`mem_descendants`).
Causal.Criteria  Pearl's back-door (`backDoorB_iff`) and front-door
                 (`frontDoorB_iff`) criteria, and `minAdjust`: a smallest
                 observed adjustment set, proved sound, minimal and complete
                 (`minAdjust_sound` / `_min` / `_none`).
Examples.Causal  Smoking-tar-cancer front door, M-bias, collider (and its
                 descendant), confounder, mediator: all by `decide`.
Examples.CausalCrossCheck Trail d-separation equals simple-path d-separation on
                 every pair and conditioning set of those graphs (a test).
```

## Check a causal claim

```
lake build causal-check
lake exe causal-check graph.json
```

`graph.json` lists `nodes` (`id`, `parents`, `observed`, default true) and
`queries` of kind `dsep` (`x`, `y`, `given`), `backdoor` (`x`, `y`, `given`),
`frontdoor` (`x`, `y`, `via`) or `adjust` (`x`, `y`: smallest observed
back-door set, or `identified: false`). Each answer is the proved procedure.
What is NOT proved: that the graph is right. A claim is only as good as its
arrows, so each arrow should cite its source.

## Workflow diagrams (Feynman notation)

`DAGlib/Workflow/Feynman.lean` types an agent workflow: edges say who decides (code, model, human, waiting), nodes say the effect (read, reversible, irreversible, trust with a duration, stop, wait). The decidable invariant `OutboundNeedsPerson` says every irreversible node is reached only through a human-decided edge since the last model-decided edge; `guardedF_iff` proves the Boolean equal to "no counterexample path", and `badPath` is the witness. `feynman-check <workflow.json>` (schema `docs/contract/feynman-workflow.schema.json`) runs it; `tools/feynman.py <workflow.json> -o out.html` draws it (light and dark, phone width) and refuses citations that point at no file or symbol. Every node and edge cites `path::symbol`.

## Design commitments

- **Domain-free core.**
  `DAGlib/` carries no domain nouns: a task is an index in `Fin n`, and phase,
  duration, due tick and resource class are functions on it with theorems
  attached. Adapters in `DAGlibTools/` translate a domain's vocabulary
  (`prd.json` today; a construction plan, a timeline, an HPC queue or an
  agent swarm tomorrow) into those functions and report, never guess, what
  they cannot translate.

- **Dependency-free core.** Lean core only: builds in seconds, every definition is
  computable and kernel-evaluable (`decide +kernel`), and Mathlib-averse
  consumers can import it. A Mathlib bridge
  is a separate `lean_lib` if and when a theorem needs it.
- **Certificates, not solvers.** Hard problems (resource-constrained scheduling
  is NP-hard) are solved outside Lean; DAGlib ships decidable checkers for the
  answers.
- **Hypotheses, not axioms.** Collision resistance appears as an explicit
  injectivity hypothesis on theorems that need it. `Audit.lean` checks every
  theorem in the `DAGlib` namespace and fails on anything outside Lean's
  standard three axioms (so `sorry`, `native_decide` and user axioms fail).

## What prd.json is

A `prd.json` holds a project's requirements as data: one JSON object per
requirement, in a `requirements` array. prd-dag reads these fields:

- `id` (unique) and `title` (used only as the Gantt label);
- `status`, mapped to a phase: pending, active, done (the only status that
  unblocks dependants), parked or dropped (`DAGlibTools/StatusMap.lean`);
- dependencies, of three kinds: dependency keys (`dependsOn`: ids that must
  be done first), blocker keys (`blockedBy`: an id, or free text naming no
  id, which is an external blocker, with `blockerKind` saying who can clear
  it) and the reverse key `blocks`;
- `prioritization.effort`, the duration in effort units;
- optionally `due` (an ISO date, read under `--today`), `owner`, and
  `doneCheck`: a machine-checkable done test, such as a command that exits 0
  exactly when the requirement is done. prd-dag does not run it; it is what
  makes `done` checkable rather than asserted.

The exact shape is [docs/contract/prd-input.schema.json](docs/contract/prd-input.schema.json),
and [examples/prd/example.prd.json](examples/prd/example.prd.json) is a small
invented plan that validates against it and runs through prd-dag with no
flags. Any tool, or a person, can write the file. In practice a standardiser
fills missing fields and checks that each requirement has a machine-checkable
done test before the file is analysed; a public version is planned in
Formalisers/lean-prd.

## Run it on a prd.json

```
lake build prd-dag
lake exe prd-dag path/to/prd.json [--default-duration N] [--allow-external]
```

Reports the remaining-work schedule (WSJF `effort` as duration): the ready set,
the critical tasks and critical chain, earliest/latest start and slack per
requirement, `parallelBounds` for 1-4 workers, `parked` (deferred / on-hold),
`externalBlockers`, `doneWithOpenDependencies` and `blockedByAbandonedDependency`.

`width` is the largest set of tasks with work left none of which depends
on another, reported only when its certificate passes `WidthCert.check`
(`DAGlib/Order/Width.lean`, `check_spec`): no schedule runs more of them at once,
so it is the cap on useful parallel agents. It comes with the antichain that
reaches it and chains covering every task; an uncertified result has `width: null`.

Dependencies are read from every common key: dependency keys
(`dependsOn`, `depends_on`, `dependencies`), blocker keys (`blockedBy`,
`blocked_by`, `blockedOn`, `blocker`, `blockers`, `blockedReason`,
`blockerFinding`, `prerequisite(s)`, `externalDependsOn`; free text naming no
known id is an external blocker) and the reverse key `blocks`. Any other
dependency-looking key fails the run (exit 1), so a new alias cannot be read
as "no dependencies". An unknown or external dependency is never assumed
delivered: its requirement stays out of `ready`.

It refuses, with exit 1 and the reason, on a cycle (closed walk shown), a
duplicate id, an unknown dependency id, a missing effort or an unrecognised
dependency key; `--allow-external` and `--default-duration N` make the two
middle ones explicit choices, listed in the output.

Validation: earliest/latest start, makespan, ready set and critical chain were
compared against an independent Python model of the same spec on a large
corpus of real requirement files (no mismatches). The corpus is not part of
this repository.

## Roadmap view

`tools/gantt.py <prd.json> [-o out.md]` renders prd-dag's schedule as a Mermaid
Gantt chart (bars = proved earliest starts, red = critical chain; axis in effort
units, not dates).

## DAGlib on DAGlib

`module-merkle` hashes DAGlib's own import graph with `DAG.merkle`. With a
baseline written at a release, the modules reported as changed are exactly
those whose file or transitive imports changed (`merkle_local`), so review
effort goes to what moved:

```
.lake/build/bin/module-merkle --write-baseline baseline.json $(find DAGlib DAGlibTools -name "*.lean" | sort)
.lake/build/bin/module-merkle --baseline baseline.json $(find DAGlib DAGlibTools -name "*.lean" | sort)
```

## Consumer contract

`prd-dag` and `checkplan` write JSON with a top-level `schemaVersion`
(currently `"1.0"`). The keys and exit codes a consumer may rely on are the
JSON Schemas under [docs/contract/](docs/contract/): `prd-dag-output`,
`checkplan-input`, `checkplan-output`. The input side of prd-dag is
`prd-input` (what a prd.json must look like), with
`examples/prd/example.prd.json` as its worked example; `check.sh` validates
the example against it and runs prd-dag on it. Exit codes: prd-dag 0 analysed, 1 a
check failed (a failure object with `error`, or a report whose `--workers`
schedule was uncertified or `--strict-deadlines` missed), 2 usage or
unreadable input; checkplan 0 valid, 1 invalid, 2 structural (dangling id,
cycle, unknown slot, bad JSON). Exit 2 writes nothing to stdout.

A change to a documented key or exit code bumps `schemaVersion` (in
`DAGlibTools/Contract.lean` and the three schemas together; `check.sh` fails
if they disagree) and is listed here. Adding an optional key does not: the
schemas allow additional properties, so read keys, never text order. The two
binaries link glibc only (libc, libm, libdl, libpthread, librt, the loader);
`check.sh` fails on any other shared library, so that `checkplan` can be
copied into a minimal runtime image.

| schemaVersion | Date | Change |
|---|---|---|
| 1.0 | 29/09/2026 | First versioned output. |

## Build and check

```
lake build            # library, tools and executables
./scripts/check.sh    # build + axiom audit + selftest + fixtures + contract + libc-only
```

CI (`.github/workflows/ci.yml`) runs `scripts/check.sh` and
`scripts/check_trusted_base.py` (no `sorry`, `native_decide`, `axiom`, `unsafe`).

Toolchain: `leanprover/lean4:v4.36.0`, pinned in `lean-toolchain`. Requires
[elan](https://github.com/leanprover/elan); no Mathlib.

## Licence

Apache License 2.0: see `LICENSE` and `NOTICE`.

