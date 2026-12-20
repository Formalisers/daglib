#!/usr/bin/env python3
"""Forest-mode gate for prd-dag. Run from the repo root:

    tests/forest/check.py .lake/build/bin/prd-dag

Fixtures (tests/forest/*.json, deliberately NOT named prd.json so a
--forest-root walk of a parent tree never picks them up):
  alpha/beta/gamma  a bare unique id, a free-text token, a `path#id`, an
                    ambiguous bare id (SHARED-001 in beta AND gamma), an
                    externalDependsOn that is an edge in forest mode but still
                    an external blocker in single-file mode; and
                    a `path#id` token in free text whose bare id is ambiguous
                    (A-007), a bare token disambiguated by a qualified
                    reference on the same requirement (A-008), and a `path#id`
                    written as a path suffix (A-009)
  cycle-x/cycle-y   a cycle that only exists across the two files
  unknown           a `path#id` naming a file that is not in the forest
Generated in a temporary tree (step 5): the same three files as prd.json with
root-relative references, run three ways (`--forest-root`, an explicit
absolute list as a tracker integration might call it, an explicit relative
list), which must resolve identically; and (step 7) a `path#id` whose path
suffix names two files.
Every expectation below is a measured property of the report, so a
regression in resolution, census or exit codes fails this script.
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile

BIN = sys.argv[1]
F = "tests/forest"
A, B, G = f"{F}/alpha.json", f"{F}/beta.json", f"{F}/gamma.json"


def run(*args):
    r = subprocess.run([BIN, *args], capture_output=True, text=True)
    try:
        out = json.loads(r.stdout) if r.stdout.strip() else None
    except json.JSONDecodeError:
        out = None
    return r.returncode, out, r.stderr


def check(cond, msg):
    if not cond:
        sys.exit(f"forest check FAILED: {msg}")


# 1. a three-file forest: resolution rules, census, per-row provenance
rc, d, err = run("--forest", A, B, G)
check(rc == 0 and d is not None, f"three-file forest exit {rc}: {err}")
edges = {(e["from"], e["to"]) for e in d["crossPrdEdges"]}
check((f"{B}#B-002", f"{A}#A-001") in edges, "bare unique externalDependsOn A-001 did not resolve across files")
check((f"{A}#A-003", f"{B}#B-002") in edges, "free-text token B-002 did not resolve across files")
check((f"{A}#A-004", f"{G}#C-001") in edges, "qualified path#id in dependsOn did not resolve")
check((f"{G}#C-002", f"{A}#A-002") in edges, "qualified path#id in externalDependsOn did not resolve")
check((f"{A}#A-007", f"{G}#SHARED-001") in edges, "path#id token in free text did not resolve to its file")
check((f"{A}#A-008", f"{B}#SHARED-001") in edges, "qualified externalDependsOn on A-008 did not resolve")
check((f"{A}#A-008", f"{G}#SHARED-001") not in edges, "bare token SHARED-001 on A-008 must follow the qualified reference, not gamma")
check((f"{A}#A-009", f"{G}#C-001") in edges, "path suffix forest/gamma.json#C-001 did not resolve")
check(len(edges) == 7, f"expected exactly 7 cross edges, got {sorted(edges)}")
amb = d["ambiguous"]
check([a["requirement"] for a in amb] == [f"{A}#A-005"],
      f"only A-005 is ambiguous (A-007's token and A-008's bare id are not): {amb}")
check(sorted(amb[0]["candidates"]) == [f"{B}#SHARED-001", f"{G}#SHARED-001"], f"ambiguous candidates: {amb}")
check(amb[0]["reference"] == "SHARED-001" and amb[0]["role"] == "dependency", f"ambiguous row shape: {amb}")
ready = set(d["ready"])
check(f"{A}#A-005" not in ready, "an ambiguous reference must keep A-005 out of ready")
check(f"{B}#B-002" in ready, "B-002 must be ready: its only dependency (alpha A-001) is done")
check(f"{A}#A-003" not in ready and f"{A}#A-004" not in ready, "cross-file dependants must wait")
check(not {f"{A}#A-007", f"{A}#A-008", f"{A}#A-009"} & ready, "A-007/8/9 wait on open foreign requirements")
check(d["externalBlockers"] == [], f"forest reported external blockers: {d['externalBlockers']}")
check(d["externalDependencies"] == [], f"forest reported external dependencies: {d['externalDependencies']}")
un = {u["requirement"]: u for u in d["unblock"]}
check(un[f"{A}#A-003"]["via"] == f"{B}#B-002", "unblock.via must name the foreign requirement as path#id")
check(un[f"{A}#A-003"]["chain"][-2] == f"{B}#B-002", "unblock.chain must pass through the foreign requirement")
check(un[f"{A}#A-003"]["prdPath"] == A and un[f"{A}#A-003"]["reqId"] == "A-003", "unblock row lacks prdPath/reqId")
check([w["id"] for w in un[f"{G}#C-002"]["waitingOn"]] == [f"{A}#A-002"], "waitingOn must be file-qualified")
check(all("prdPath" in t and "reqId" in t for t in d["tasks"]), "task rows lack prdPath/reqId")
check([f["path"] for f in d["files"]] == [A, B, G], f"census order: {[f['path'] for f in d['files']]}")
check([f["requirements"] for f in d["files"]] == [9, 3, 3], "census counts")
check(d["mode"] == "forest" and d["root"] is None and d["unreadable"] == [], "forest header fields")

# 2. single-file mode is untouched: externalDependsOn is still a blocker key
rc, s, err = run(B)
check(rc == 0 and s is not None, f"single-file beta exit {rc}: {err}")
check("B-002" not in s["ready"], "single-file: B-002 must not be ready (A-001 is unknown there)")
check([(b["requirement"], b["blocker"]) for b in s["externalBlockers"]] == [("B-002", "A-001")],
      f"single-file: externalDependsOn must remain an external blocker: {s['externalBlockers']}")
check(all("prdPath" not in t and "reqId" not in t for t in s["tasks"]), "single-file rows must not carry prdPath")
check("crossPrdEdges" not in s and "files" not in s and "ambiguous" not in s, "single-file report gained forest fields")

# 3. a cycle that exists only across files fails loudly, paths shown
rc, c, err = run("--forest", f"{F}/cycle-x.json", f"{F}/cycle-y.json")
check(rc == 1 and c is not None and c["error"] == "cycle", f"cross-file cycle: rc {rc} {c} {err}")
check(set(c["cycle"]) == {f"{F}/cycle-x.json#X-001", f"{F}/cycle-y.json#Y-001"}, f"cycle walk: {c['cycle']}")

# 4. an unknown path#id is dangling unless --allow-external, and never ready
rc, u, err = run("--forest", f"{F}/unknown.json")
check(rc == 1 and u is not None and u["error"] == "dangling-dependencies", f"unknown path#id: rc {rc} {u}")
rc, u, err = run("--forest", f"{F}/unknown.json", "--allow-external")
check(rc == 0 and u["ready"] == [] and
      u["externalDependencies"] == [{"requirement": f"{F}/unknown.json#U-001", "dependsOn": f"{F}/nowhere.json#N-001"}],
      f"unknown path#id with --allow-external: {rc} {u}")

# 5. --forest-root: walk, skipped directories, symlink not followed, ids relative
#    to the root; and the same tree by an explicit absolute list and
#    an explicit relative list must resolve identically to the walk and to the
#    tests/forest run above. References in the copies are root-relative
#    (`ws/dev/gamma/prd.json#C-001`) while the walk's vertex ids are
#    `dev/gamma/prd.json#C-001` and the absolute list's are `/tmp/.../prd.json#C-001`.
PLACE = {A: "dev/alpha/prd.json", B: "work/beta/prd.json", G: "dev/gamma/prd.json"}


def resolution(report, prefix):
    """The resolution-dependent parts of a report with `prefix` stripped from
    every vertex id, so runs that differ only in how files were named compare equal."""
    def n(x):
        check(x is None or x.startswith(prefix), f"vertex id {x!r} lacks the expected prefix {prefix!r}")
        return None if x is None else x[len(prefix):]
    return {
        "cross": sorted((n(e["from"]), n(e["to"])) for e in report["crossPrdEdges"]),
        "ambiguous": sorted((n(a["requirement"]), a["reference"], a["role"], tuple(sorted(map(n, a["candidates"]))))
                            for a in report["ambiguous"]),
        "ready": sorted(map(n, report["ready"])),
        "externalDependencies": sorted((n(x["requirement"]), x["dependsOn"]) for x in report["externalDependencies"]),
        "externalBlockers": sorted((n(x["requirement"]), x["blocker"]) for x in report["externalBlockers"]),
        "unblock": sorted((n(u["requirement"]), n(u["via"]), tuple(map(n, u["chain"]))) for u in report["unblock"]),
        "tasks": sorted((n(t["id"]), t["status"], t["duration"], t["est"], t["lst"]) for t in report["tasks"]),
        "makespan": report["remainingMakespan"],
    }


tmp = tempfile.mkdtemp(prefix="prd-dag-forest-")
try:
    root = f"{tmp}/ws"
    for src, sub in PLACE.items():
        os.makedirs(f"{root}/{os.path.dirname(sub)}")
        txt = open(src).read()
        for s2, p2 in PLACE.items():
            txt = txt.replace(f"{s2}#", f"ws/{p2}#")
        txt = txt.replace("forest/gamma.json#", "gamma/prd.json#")  # A-009's suffix form
        open(f"{root}/{sub}", "w").write(txt)
    os.makedirs(f"{root}/node_modules/x")
    shutil.copy(f"{F}/cycle-x.json", f"{root}/node_modules/x/prd.json")
    os.makedirs(f"{root}/.lake/y")
    shutil.copy(f"{F}/cycle-y.json", f"{root}/.lake/y/prd.json")
    os.symlink(root, f"{root}/loop")
    rc, w, err = run("--forest-root", root)
    check(rc == 0 and w is not None, f"--forest-root exit {rc}: {err}")
    check([f["path"] for f in w["files"]] == ["dev/alpha/prd.json", "dev/gamma/prd.json", "work/beta/prd.json"],
          f"walk census (skips and symlink): {[f['path'] for f in w['files']]}")
    check(len(w["crossPrdEdges"]) == 7 and w["root"] == root, "walk: cross edges / root")
    check(w["tasks"][0]["id"].startswith("dev/alpha/prd.json#"), "walk: ids must be relative to the root")
    rc, _, err = run("--forest-root", f"{tmp}/does-not-exist")
    check(rc == 2, f"missing root must exit 2, got {rc}")
    rel = sorted(f"ws/{p2}" for p2 in PLACE.values())
    rc, xa, err = run("--forest", *[f"{tmp}/{p2}" for p2 in rel])
    check(rc == 0 and xa is not None, f"explicit absolute list exit {rc}: {err}")
    cwd = os.getcwd()
    os.chdir(tmp)
    try:
        r2 = subprocess.run([os.path.join(cwd, BIN) if not os.path.isabs(BIN) else BIN, "--forest", *rel],
                            capture_output=True, text=True)
    finally:
        os.chdir(cwd)
    check(r2.returncode == 0, f"explicit relative list exit {r2.returncode}: {r2.stderr}")
    xr = json.loads(r2.stdout)
    walk_res = resolution(w, "")
    check(walk_res == resolution(xa, f"{tmp}/ws/"), "explicit absolute list resolves differently from --forest-root")
    check(walk_res == resolution(xr, "ws/"), "explicit relative list resolves differently from --forest-root")
    check(xa["tasks"][0]["id"].startswith(f"{tmp}/ws/dev/alpha/prd.json#") and
          xr["tasks"][0]["id"].startswith("ws/dev/alpha/prd.json#"), "explicit lists keep ids as given")
    # ... and identically to the tests/forest run, where every reference was exact
    def relabel(x):
        """The tests/forest report with its vertex ids renamed to the tree's."""
        if isinstance(x, str):
            for s2, p2 in PLACE.items():
                if x.startswith(s2 + "#"):
                    return p2 + x[len(s2):]
            return x
        if isinstance(x, list):
            return [relabel(y) for y in x]
        if isinstance(x, dict):
            return {k: relabel(v) for k, v in x.items()}
        return x
    check(resolution(relabel(d), "") == walk_res, "the root-relative tree resolves differently from the exact tests/forest run")
finally:
    shutil.rmtree(tmp)

# 7. a path#id whose path suffix names two files: ambiguous only if both define the id;
#    a suffix that is not component-aligned never matches
tmp = tempfile.mkdtemp(prefix="prd-dag-forest-")
try:
    def req(i, **kw):
        return {"id": i, "title": i, "status": "not-started", "prioritization": {"effort": 1}, **kw}
    files = {
        "p/a/b/prd.json": [req("T-001")],
        "q/a/b/prd.json": [req("T-001"), req("T-002")],
        "z/prd.json": [req("Z-001", dependsOn=["a/b/prd.json#T-001"]),
                       req("Z-002", dependsOn=["a/b/prd.json#T-002"]),
                       req("Z-003", blockedBy="see a/b/prd.json#T-001 (open)"),
                       req("Z-004", dependsOn=["ab/prd.json#T-002"])],
    }
    for path, reqs in files.items():
        os.makedirs(f"{tmp}/{os.path.dirname(path)}")
        json.dump({"name": path, "requirements": reqs}, open(f"{tmp}/{path}", "w"))
    rc, s7, err = run("--forest-root", tmp)
    check(rc == 1 and s7 is not None and s7["error"] == "dangling-dependencies", f"non-aligned suffix must dangle: {rc} {s7} {err}")
    rc, s7, err = run("--forest-root", tmp, "--allow-external")
    check(rc == 0 and s7 is not None, f"suffix forest exit {rc}: {err}")
    amb7 = {(a["requirement"], a["reference"], a["role"]): sorted(a["candidates"]) for a in s7["ambiguous"]}
    check(amb7 == {("z/prd.json#Z-001", "a/b/prd.json#T-001", "dependency"): ["p/a/b/prd.json#T-001", "q/a/b/prd.json#T-001"],
                   ("z/prd.json#Z-003", "a/b/prd.json#T-001", "blocker"): ["p/a/b/prd.json#T-001", "q/a/b/prd.json#T-001"]},
          f"suffix ambiguity rows: {amb7}")
    edges7 = {(e["from"], e["to"]) for e in s7["crossPrdEdges"]}
    check(edges7 == {("z/prd.json#Z-002", "q/a/b/prd.json#T-002")}, f"suffix edges: {edges7}")
    check(s7["externalDependencies"] == [{"requirement": "z/prd.json#Z-004", "dependsOn": "ab/prd.json#T-002"}],
          f"non-aligned suffix must be external: {s7['externalDependencies']}")
    check(not {"z/prd.json#Z-001", "z/prd.json#Z-002", "z/prd.json#Z-003", "z/prd.json#Z-004"} & set(s7["ready"]),
          "ambiguous, cross-blocked and external requirements are never ready")
finally:
    shutil.rmtree(tmp)

# 6. flag hygiene
check(run("--forest")[0] == 2, "--forest with no files must exit 2")
check(run(A, "--forest", B)[0] == 2, "a path and --forest together must exit 2")
check(run("--forest", A, "--forest-root", F)[0] == 2, "--forest and --forest-root together must exit 2")

print("forest checks ok: 3-file forest (7 cross edges, 1 ambiguous, provenance on every row), "
      "single-file report unchanged, cross-file cycle rejected, unknown path#id rejected, "
      "--forest-root walk (skips, symlink, relative ids) = explicit absolute list = explicit relative list "
      "= exact-reference run, path-suffix ambiguity, flag hygiene")
