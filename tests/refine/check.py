#!/usr/bin/env python3
"""Refinement gate for prd-dag (prd.json levels as refinement). Run
from the repo root:

    tests/refine/check.py .lake/build/bin/prd-dag

Fixtures (tests/refine/*.json, deliberately NOT named prd.json so a
--forest-root walk of a parent tree never picks them up):
  tree      a two-level tree: two phases with members (one done, one begun
            with a stored status that drifts), an empty third phase, a
            requirement in no phase; phase.requirements agreeing with
            requirement.phase
  mece      an empty group and a group whose members under-cover its
            estimate (gap 5), covered under --mece-tolerance 5; an estimate
            key in another unit listed as unread
  dangling  requirement.phase naming no phase, a non-string phase reference,
            phase.requirements naming no requirement, a requirement claimed by
            two phases (no parent, reported), a phase without id
  cross     a requirement depending on a phase, a phase depending on a phase,
            a requirement depending on a requirement of another phase, a
            phase held by a free-text blocker: inherited dependencies decide
            readiness at the phase level
  subs      subtasks inside a requirement (objects, one without status or
            effort, a duplicate id) and an unsupported `children` shape
  cycle     a phase depending on its own member: cyclic once inherited,
            reported, no level analysis
Every expectation is a measured property of the report; the compatibility
contract (no level keys unless the input declares a level; everything else
unchanged) is checked on the canonical tests/forest and tests/adapters
fixtures.
"""
import json
import subprocess
import sys

BIN = sys.argv[1]
F = "tests/refine"
LEVEL_KEYS = {"levels", "meceCertificates", "danglingLevelRefs"}


def run(*args):
    r = subprocess.run([BIN, *args], capture_output=True, text=True)
    try:
        out = json.loads(r.stdout) if r.stdout.strip() else None
    except json.JSONDecodeError:
        out = None
    return r.returncode, out, r.stderr


def check(cond, msg):
    if not cond:
        sys.exit(f"refine check FAILED: {msg}")


def by_id(rows):
    return {r["id"]: r for r in rows}


# ------------------------------------------------------------------ tree
rc, d, err = run(f"{F}/tree.json")
check(rc == 0 and d, f"tree exit {rc}: {err}")
check(LEVEL_KEYS <= set(d), f"level keys present: {sorted(set(d) & LEVEL_KEYS)}")
lv = by_id(d["levels"])
check(list(lv) == ["P1", "P2", "P3"], f"one level row per phase, in file order: {list(lv)}")
check(all(r["kind"] == "phase" and "prdPath" not in r for r in lv.values()), "single-file rows: kind phase, no prdPath")
p1, p2, p3 = lv["P1"], lv["P2"], lv["P3"]
check(p1["children"] == ["T-001", "T-002"] and p1["done"] == 2 and p1["total"] == 2, f"P1 members: {p1}")
check(p1["computedProgress"] == "done" and p1["storedProgress"] == "done" and p1["drift"] is False, f"P1 done iff all members done: {p1}")
check(p1["remainingWork"] == 0 and p1["totalWork"] == 5 and p1["ready"] is False and p1["readyChildren"] == [], f"P1 work / readiness: {p1}")
check(sorted(p2["children"]) == ["T-003", "T-004"] and p2["done"] == 0 and p2["total"] == 2, f"P2 members via requirement.phase and phase.requirements: {p2}")
check(p2["children"] == [t for t in d["order"] if t in p2["children"]], f"members listed in the schedule's order: {p2['children']} vs {d['order']}")
check(p2["computedProgress"] == "active" and p2["storedProgress"] == "pending" and p2["storedStatus"] == "pending" and p2["drift"] is True,
      f"P2 begun (a member is active) while stored pending: drift: {p2}")
check(p2["remainingWork"] == 5 and p2["totalWork"] == 5, f"P2 remaining = sum of members' remaining: {p2}")
check(p2["ready"] is True and sorted(p2["readyChildren"]) == ["T-003", "T-004"], f"P2 ready iff some member ready: {p2}")
check(p3["children"] == [] and p3["total"] == 0 and p3["computedProgress"] is None and p3["drift"] is None and p3["storedProgress"] == "pending",
      f"an empty phase: nothing computed, stored kept: {p3}")
check(all(r["idMissing"] is False for r in lv.values()), "ids present")
mc = by_id(d["meceCertificates"])
check(list(mc) == ["P1", "P2", "P3"], f"one certificate per phase: {list(mc)}")
check(mc["P1"] == {"kind": "phase", "id": "P1", "nonEmpty": True, "estimate": 5, "childrenWork": 5, "tolerance": 0,
                   "coverage": True, "gap": 0, "childrenMakespan": 0, "mece": True}, f"P1 certificate (estimate covered exactly; nothing remains): {mc['P1']}")
check(mc["P2"]["estimate"] is None and mc["P2"]["coverage"] is None and mc["P2"]["gap"] == 0 and mc["P2"]["mece"] is True
      and mc["P2"]["childrenMakespan"] == 4, f"P2 certificate (no estimate: coverage vacuous; makespan of its members): {mc['P2']}")
check(mc["P3"]["nonEmpty"] is False and mc["P3"]["mece"] is False, f"an empty group fails MECE: {mc['P3']}")
check(d["danglingLevelRefs"] == [], f"tree has nothing dangling: {d['danglingLevelRefs']}")
# the requirement schedule is untouched by the level layer
check(sorted(d["ready"]) == ["T-003", "T-004", "T-005"] and d["remainingMakespan"] == 4, f"schedule: {d['ready']} {d['remainingMakespan']}")

# ------------------------------------------------------------------ mece
rc, m, err = run(f"{F}/mece.json")
check(rc == 0 and m, f"mece exit {rc}: {err}")
mc = by_id(m["meceCertificates"])
check(mc["P0"]["nonEmpty"] is False and mc["P0"]["mece"] is False, f"empty group: {mc['P0']}")
check(mc["P1"] == {"kind": "phase", "id": "P1", "nonEmpty": True, "estimate": 10, "childrenWork": 5, "tolerance": 0,
                   "coverage": False, "gap": 5, "childrenMakespan": 3, "mece": False}, f"under-covered estimate: {mc['P1']}")
check(by_id(m["levels"])["P1"]["estimateUnread"] == ["estimatedHours"], "an estimate in another unit is listed, not parsed")
rc, m5, err = run(f"{F}/mece.json", "--mece-tolerance", "5")
check(rc == 0 and by_id(m5["meceCertificates"])["P1"]["mece"] is True and by_id(m5["meceCertificates"])["P1"]["coverage"] is True
      and by_id(m5["meceCertificates"])["P1"]["tolerance"] == 5, f"tolerance 5 covers a gap of 5: {m5['meceCertificates']}")
check(run(f"{F}/mece.json", "--mece-tolerance", "x")[0] == 2, "a bad --mece-tolerance must exit 2")

# ------------------------------------------------------------------ dangling
rc, g, err = run(f"{F}/dangling.json")
check(rc == 0 and g, f"dangling exit {rc}: {err}")
rows = {(r["kind"], r["from"], json.dumps(r["reference"])): r["reason"] for r in g["danglingLevelRefs"]}
check(set(rows) == {("requirement.phase", "D-001", '"P9"'), ("requirement.phase", "D-002", "2"),
                    ("phase.requirements", "P2", '"D-404"'), ("requirement.phase", "D-003", '["P1", "P2"]')},
      f"every unresolved or conflicting reference is reported: {sorted(rows)}")
check("no phase" in rows[("requirement.phase", "D-001", '"P9"')] and "not a string" in rows[("requirement.phase", "D-002", "2")]
      and "conflicting" in rows[("requirement.phase", "D-003", '["P1", "P2"]')], f"reasons: {rows}")
lv = by_id(g["levels"])
check(list(lv) == ["P1", "P2", "phases[2]"], f"a phase without id is named by position: {list(lv)}")
check(lv["P1"]["children"] == ["D-005"] and lv["P2"]["children"] == [] and lv["phases[2]"]["children"] == ["D-004"],
      f"a conflicting requirement gets no parent; phase.requirements attaches D-004 to the id-less phase: {lv}")
check(lv["phases[2]"]["idMissing"] is True, "idMissing flagged")

# ------------------------------------------------------------------ cross-level dependencies
rc, c, err = run(f"{F}/cross.json")
check(rc == 1 and c["error"] == "dangling-dependencies", "a requirement depending on a phase id is dangling for the requirement graph without --allow-external")
rc, c, err = run(f"{F}/cross.json", "--allow-external")
check(rc == 0 and c, f"cross exit {rc}: {err}")
lv = by_id(c["levels"])
check(sorted(lv["P1"]["dependants"]) == ["P2", "X-002"] and lv["P2"]["deps"] == ["P1"], f"level edges: {lv['P1']['dependants']} {lv['P2']['deps']}")
check(lv["P1"]["ready"] is True and lv["P1"]["readyChildren"] == ["X-001"], f"P1 ready: {lv['P1']}")
check(lv["P2"]["ready"] is False and lv["P2"]["readyChildren"] == [], f"P2 waits on P1 (inherited by every member) and X-004 on X-001: {lv['P2']}")
check(lv["P3"]["held"] is True and lv["P3"]["ready"] is False, f"a free-text blocker holds the phase: {lv['P3']}")
check([(r["kind"], r["from"], r["reference"]) for r in c["danglingLevelRefs"]] == [("phase.dependency", "P3", "waiting on the vendor")],
      f"free-text phase blocker reported: {c['danglingLevelRefs']}")
check(c["externalDependencies"] == [{"requirement": "X-002", "dependsOn": "P1"}] and "X-002" not in c["ready"],
      "the requirement graph still treats the phase id as external (its output is unchanged)")
check("X-003" in c["ready"] and "X-006" in c["ready"], "requirement-level ready ignores phase-level edges (reported at the level layer)")

# ------------------------------------------------------------------ subtasks
rc, s, err = run(f"{F}/subs.json")
check(rc == 0 and s, f"subs exit {rc}: {err}")
lv = by_id(s["levels"])
check(list(lv) == ["S-001", "S-003"] and all(r["kind"] == "requirement" for r in lv.values()), f"requirements with members are level rows: {list(lv)}")
check(lv["S-001"]["children"] == ["S-001/a", "S-001/b", "S-001/c"] and lv["S-001"]["done"] == 1 and lv["S-001"]["total"] == 3
      and lv["S-001"]["computedProgress"] == "active" and lv["S-001"]["storedProgress"] == "active" and lv["S-001"]["drift"] is False,
      f"S-001 members: {lv['S-001']}")
check(lv["S-001"]["totalWork"] == 4 and lv["S-001"]["remainingWork"] == 2, f"c has no effort and no default: 0: {lv['S-001']}")
check(lv["S-003"]["children"] == ["S-003/x"] and lv["S-003"]["computedProgress"] == "done" and lv["S-003"]["storedProgress"] == "pending"
      and lv["S-003"]["drift"] is True, f"duplicate subtask read once; stored status drifts: {lv['S-003']}")
mc = by_id(s["meceCertificates"])
check(mc["S-001"]["estimate"] == 5 and mc["S-001"]["childrenWork"] == 4 and mc["S-001"]["mece"] is False, f"the requirement's estimate vs its members: {mc['S-001']}")
kinds = sorted((r["kind"], r["from"]) for r in s["danglingLevelRefs"])
check(kinds == [("requirement.children", "S-002"), ("requirement.subtasks", "S-003"), ("subtask.effort", "S-001/c"), ("subtask.status", "S-001/c")],
      f"unsupported shape, duplicate id, missing status and effort all reported: {kinds}")
rc, s1, err = run(f"{F}/subs.json", "--default-duration", "3")
check(by_id(s1["levels"])["S-001"]["totalWork"] == 7 and not any(r["kind"] == "subtask.effort" for r in s1["danglingLevelRefs"]),
      "--default-duration applies to a subtask without effort")

# ------------------------------------------------------------------ cycle
rc, y, err = run(f"{F}/cycle.json", "--allow-external")
check(rc == 0 and y["levels"] == [] and y["meceCertificates"] == [], f"cycle: no level analysis: {y and y.get('levels')}")
check([r["kind"] for r in y["danglingLevelRefs"]] == ["cycle"] and set(y["danglingLevelRefs"][0]["reference"]) == {"P1", "C-001", "C-002"},
      f"cycle reported with its stuck set: {y['danglingLevelRefs']}")

# ------------------------------------------------------------------ compatibility
for fx in ("tests/forest/beta.json", "tests/adapters/resource.json", "tests/forest/alpha.json"):
    rc, b, err = run(fx, "--allow-external")
    check(rc == 0 and not (set(b) & LEVEL_KEYS), f"{fx} declares no level: no level key may appear: {sorted(set(b) & LEVEL_KEYS)}")
rc, w, err = run("--forest", f"{F}/tree.json", "tests/forest/beta.json", "--allow-external")
check(rc == 0 and w, f"forest exit {rc}: {err}")
check([r["id"] for r in w["levels"]] == [f"{F}/tree.json#P1", f"{F}/tree.json#P2", f"{F}/tree.json#P3"]
      and all(r["prdPath"] == f"{F}/tree.json" for r in w["levels"]), f"forest rows file-qualified with prdPath: {w['levels']}")
check(sorted(by_id(w["levels"])[f"{F}/tree.json#P2"]["children"]) == [f"{F}/tree.json#T-003", f"{F}/tree.json#T-004"], "forest members file-qualified")
rc, w2, err = run("--forest", "tests/forest/alpha.json", "tests/forest/beta.json", "tests/forest/gamma.json")
check(rc == 0 and not (set(w2) & LEVEL_KEYS), "a forest with no levels gains no level key")

print("refine checks ok: two-level tree (done iff all done, remaining = sum, ready iff some member ready, drift), "
      "MECE (empty group, under-covered estimate, tolerance), dangling and conflicting references reported, "
      "cross-level dependencies inherited at the phase level, subtasks, cycle fails closed, level keys only when declared")
