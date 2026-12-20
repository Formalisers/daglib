#!/usr/bin/env python3
"""Adapter gate for prd-dag (phase vocabulary, clock and due
ticks, resource classes). Run from the repo root:

    tests/adapters/check.py .lake/build/bin/prd-dag

Fixtures (tests/adapters/*.json, deliberately NOT named prd.json so a
--forest-root walk of a parent tree never picks them up):
  status        canonical, variant (complete, DONE, todo, parked,
                superseded-by-*), held (blocked) and one unknown spelling
  clock         due / deadline / dueDate keys giving ok, atRisk and missed
                verdicts at --today 2026-09-29; an unparsable value, two
                disagreeing keys, a due in another unit (targetGA), an
                annotation key (targetVersion), a due on done and on parked work
  clock-badkey  a due-looking key the adapter does not classify
  resource      owner spellings (table and verbatim) and blockerKind classes
Every expectation is a measured property of the report; the compatibility
contract (no new keys unless the input or flag calls for them; the existing
fields unchanged) is checked on the canonical tests/forest fixtures.
"""
import datetime
import json
import subprocess
import sys

BIN = sys.argv[1]
F = "tests/adapters"
ST, CL, BK, RS = f"{F}/status.json", f"{F}/clock.json", f"{F}/clock-badkey.json", f"{F}/resource.json"


def run(*args):
    r = subprocess.run([BIN, *args], capture_output=True, text=True)
    try:
        out = json.loads(r.stdout) if r.stdout.strip() else None
    except json.JSONDecodeError:
        out = None
    return r.returncode, out, r.stderr


def check(cond, msg):
    if not cond:
        sys.exit(f"adapter check FAILED: {msg}")


# ---------------------------------------------------------------- status
rc, d, err = run(ST)
check(rc == 1 and d and d["error"] == "unknown-status", f"unknown spelling must fail the run: {rc} {d} {err}")
check(d["ids"] == ["S-007"] and d["statuses"] == ["whatever-unknown"], f"unknown-status payload: {d}")

rc, d, err = run(ST, "--allow-unknown-status")
check(rc == 0 and d, f"--allow-unknown-status exit {rc}: {err}")
nc = {r["status"]: r for r in d["nonCanonicalStatuses"]}
check(set(nc) == {"complete", "superseded-by-something-else", "todo", "DONE", "parked", "whatever-unknown"},
      f"non-canonical spellings reported: {sorted(nc)}")
check({s: (r["phase"], r["held"], r["unknown"]) for s, r in nc.items()} == {
    "complete": ("done", False, False), "superseded-by-something-else": ("dropped", False, False),
    "todo": ("pending", False, False), "DONE": ("done", False, False), "parked": ("parked", False, False),
    "whatever-unknown": ("pending", False, True)}, f"mappings applied: {nc}")
check(all(len(r["ids"]) == 1 and "prdPath" not in r for r in nc.values()), f"single-file rows: {nc}")
ready = set(d["ready"])
check("S-004" in ready, "todo with a `complete` dependency is ready (variant done unblocks)")
check("S-001" in ready and "S-007" in ready, "not-started and the unknown-read-as-pending are ready")
check("S-008" not in ready, "blocked is held: never ready")
check("S-009" not in ready and "S-010" not in ready, "parked is never ready and does not unblock its dependant")
check("S-006" not in ready and d["blockedByAbandonedDependency"] == ["S-006"], "a superseded-by-* dependency is abandoned")
check(d["parked"] == ["S-009"], f"parked list: {d['parked']}")
durs = {t["id"]: t["duration"] for t in d["tasks"]}
check(durs["S-009"] == 0 and durs["S-002"] == 0 and durs["S-003"] == 0 and durs["S-005"] == 0,
      f"done, dropped and parked carry zero remaining work: {durs}")
check("S-009" not in d["critical"] and "S-002" not in d["critical"], "closed and parked are never critical")
check(d["remainingMakespan"] == 1, f"remaining makespan: {d['remainingMakespan']}")
statuses = {t["id"]: t["status"] for t in d["tasks"]}
check(statuses["S-002"] == "complete", "task rows keep the raw status string")
check(d["unblock"] and {u["requirement"] for u in d["unblock"]} == {"S-006", "S-008", "S-010"}, f"unblock rows: {d['unblock']}")

# canonical-only input: no new keys beyond readyBy / waitingOnBy
rc, b, err = run("tests/forest/beta.json")
check(rc == 0 and "nonCanonicalStatuses" not in b and "nonCanonicalOwners" not in b and "deadlines" not in b
      and "today" not in b and "dueUntranslated" not in b, "canonical input must not gain reporting keys")
check("readyBy" in b and "waitingOnBy" in b, "readyBy / waitingOnBy are always present")
check(b["readyBy"] == {"agent": ["B-001", "SHARED-001"]} and b["waitingOnBy"] == {}, f"beta classes: {b['readyBy']} {b['waitingOnBy']}")

# ------------------------------------------------------------------ clock
TODAY = datetime.date(2026, 9, 29)


def iso(days):
    return (TODAY + datetime.timedelta(days=days)).isoformat()


rc, c0, err = run(CL)
check(rc == 0 and "deadlines" not in c0 and "today" not in c0 and "deadlineCounts" not in c0 and "dueUntranslated" not in c0,
      "without --today no due key is read and no deadline key appears")
rc, c, err = run(CL, "--today", "2026-09-29")
check(rc == 0 and c, f"--today exit {rc}: {err}")
check(c["today"] == "2026-09-29", f"today echoed: {c['today']}")
rows = {r["task"]: r for r in c["deadlines"]}
check(set(rows) == {"C-001", "C-003", "C-004"}, f"deadline rows only for remaining work with one agreed date: {sorted(rows)}")
check(rows["C-001"] == {"task": "C-001", "due": "2026-10-01", "finishNoEarlierThan": iso(2), "finishNoLaterThan": iso(2), "verdict": "ok"}, rows["C-001"])
check(rows["C-003"] == {"task": "C-003", "due": "2026-10-03", "finishNoEarlierThan": iso(6), "finishNoLaterThan": iso(6), "verdict": "missed"}, rows["C-003"])
check(rows["C-004"] == {"task": "C-004", "due": "2026-10-02", "finishNoEarlierThan": iso(1), "finishNoLaterThan": iso(6), "verdict": "atRisk"}, rows["C-004"])
check(c["deadlineCounts"] == {"ok": 1, "atRisk": 1, "missed": 1}, f"counts: {c['deadlineCounts']}")
un = {(u["requirement"], u.get("key", "+".join(u.get("keys", [])))): u for u in c["dueUntranslated"]}
check(set(un) == {("C-006", "deadline"), ("C-007", "due+targetDate"), ("C-008", "targetGA")}, f"untranslated dues: {sorted(un)}")
check("not a YYYY-MM-DD" in un[("C-006", "deadline")]["reason"] and un[("C-006", "deadline")]["value"] == "TBC", un)
check(any(u["requirement"] == "C-007" and "different dates" in u["reason"] for u in c["dueUntranslated"]), "disagreeing due keys are reported, not resolved")
check(un[("C-008", "targetGA")]["value"] == 30 and "unit" in un[("C-008", "targetGA")]["reason"], un)
check(not any(u["requirement"] == "C-009" for u in c["dueUntranslated"]), "an annotation key is not a due")
c2 = {k: v for k, v in c.items() if k not in ("today", "deadlines", "deadlineCounts", "dueUntranslated")}
check(json.dumps(c2, sort_keys=True) == json.dumps(c0, sort_keys=True), "--today changes nothing but the deadline keys")
rc, cs, err = run(CL, "--today", "2026-09-29", "--strict-deadlines")
check(rc == 1 and cs["deadlineCounts"]["missed"] == 1, f"--strict-deadlines must exit 1 on a miss: {rc}")
rc, cl, err = run(CL, "--today", "2026-10-06", "--strict-deadlines")
check(rc == 1 and {r["task"]: r["verdict"] for r in cl["deadlines"]} == {"C-001": "missed", "C-003": "missed", "C-004": "missed"},
      f"missed is monotone in now: {cl['deadlines']}")
rc, cl, err = run(CL, "--today", "2026-09-20")
check(rc == 0 and {r["task"]: r["verdict"] for r in cl["deadlines"]} == {"C-001": "ok", "C-003": "ok", "C-004": "ok"},
      f"nine days earlier everything is ok: {cl['deadlines']}")
check(run(CL, "--today", "2026-13-01")[0] == 2 and run(CL, "--today", "2026-02-29")[0] == 2 and run(CL, "--today")[0] == 2,
      "a bad --today must exit 2")
rc, k, err = run(BK)
check(rc == 0 and "deadlines" not in k, "an unclassified due-looking key is fine without --today")
rc, k, err = run(BK, "--today", "2026-09-29")
check(rc == 1 and k["error"] == "unrecognised-due-key" and k["detail"] == [{"requirement": "K-001", "keys": ["dueBy"]}],
      f"an unclassified due-looking key must fail under --today: {rc} {k}")

# --------------------------------------------------------------- resource
rc, r, err = run(RS)
check(rc == 0 and r, f"resource exit {rc}: {err}")
check(r["readyBy"] == {"Team A + Team B": ["R-004"], "agent": ["R-003"], "owner": ["R-001", "R-002"], "external": ["R-008"]}, f"readyBy: {r['readyBy']}")
check(sorted(x for ids in r["readyBy"].values() for x in ids) == sorted(r["ready"]), "readyBy partitions ready")
check(r["waitingOnBy"] == {"Team A + Team B": ["R-005"], "owner": ["R-005", "R-006"]}, f"waitingOnBy: {r['waitingOnBy']}")
check(r["nonCanonicalOwners"] == [{"owner": "Team A + Team B", "ids": ["R-004"]}], f"verbatim owners reported: {r['nonCanonicalOwners']}")
check(r["ready"] == ["R-001", "R-002", "R-003", "R-004", "R-008"], f"ready unchanged in shape: {r['ready']}")

# forest mode: the same fields, ids file-qualified, rows carry prdPath
rc, f, err = run("--forest", ST, RS, "--allow-unknown-status")
check(rc == 0 and f, f"forest exit {rc}: {err}")
check(f["readyBy"]["owner"] == [f"{RS}#R-001", f"{RS}#R-002"], f"forest readyBy: {f['readyBy']}")
check(all(row["prdPath"] == ST for row in f["nonCanonicalStatuses"]), "forest nonCanonicalStatuses rows carry prdPath")
check(f["nonCanonicalOwners"] == [{"prdPath": RS, "reqId": "R-004", "owner": "Team A + Team B", "ids": [f"{RS}#R-004"]}], f["nonCanonicalOwners"])
rc, f, err = run("--forest", CL, RS, "--today", "2026-09-29")
check(rc == 0 and f["deadlineCounts"] == {"ok": 1, "atRisk": 1, "missed": 1} and all(row["prdPath"] == CL for row in f["deadlines"]),
      f"forest deadlines: {f.get('deadlineCounts')}")

print("adapter checks ok: status tiers (canonical silent, variants mapped and reported, unknown fails unless allowed), "
      "clock verdicts ok/atRisk/missed at --today with untranslated dues reported, strict exit, monotone miss, "
      "readyBy partition and waitingOnBy by class, forest rows file-qualified")
