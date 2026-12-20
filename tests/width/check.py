#!/usr/bin/env python3
"""property test: prd-dag's certified width equals the brute-force largest antichain.

Random DAGs (up to 10 tasks, some completed so they carry no work), seeded so a
failure reproduces. For each: the reported width is certified, equals the size of
the largest set of tasks with work left none of which (transitively) depends on
another, the reported antichain is one such set, and the chains cover every task
with work left. Usage: tests/width/check.py <prd-dag binary> [cases]
"""
import itertools, json, random, subprocess, sys, tempfile

def reach_sets(n, deps):
    down = [set() for _ in range(n)]
    for v in range(n):
        for d in deps[v]:
            down[v] |= {d} | down[d]
    return down

def brute_width(live, down):
    best = 0
    for k in range(len(live), 0, -1):
        for S in itertools.combinations(live, k):
            if all(b not in down[a] for a in S for b in S):
                return k
    return best

def main():
    binary, cases = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 200
    rnd, bad = random.Random(20261115), 0
    for case in range(cases):
        n = rnd.randint(0, 10)
        deps = [sorted(rnd.sample(range(v), rnd.randint(0, min(v, 3)))) for v in range(n)]
        done = [rnd.random() < 0.2 for _ in range(n)]
        reqs = [{"id": f"T{v}", "title": "t", "status": "completed" if done[v] else "not-started",
                 "dependsOn": [f"T{d}" for d in deps[v]], "prioritization": {"effort": 1}} for v in range(n)]
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
            json.dump({"name": f"case{case}", "requirements": reqs}, fh)
        r = subprocess.run([binary, fh.name], capture_output=True, text=True)
        try:
            w = json.loads(r.stdout)["width"]
        except (json.JSONDecodeError, KeyError) as e:
            print(f"case {case}: no width ({e}; exit {r.returncode}: {r.stderr.strip()[:200]})"); bad += 1; continue
        down = reach_sets(n, deps)
        live = [v for v in range(n) if not done[v]]
        want = brute_width(live, down)
        anti = [int(x[1:]) for x in w.get("antichain") or []]
        covered = {int(x[1:]) for c in w.get("chains") or [] for x in c}
        problems = []
        if w.get("certified") is not True: problems.append("not certified")
        if w.get("width") != want: problems.append(f"width {w.get('width')} != brute force {want}")
        if any(b in down[a] for a in anti for b in anti) or any(done[a] for a in anti) or len(set(anti)) != want:
            problems.append(f"antichain {anti} is not a largest antichain of live tasks")
        if not set(live) <= covered or len(w.get("chains") or []) != want: problems.append("chains do not cover live tasks with width chains")
        if problems:
            bad += 1
            print(f"case {case} (n={n}, deps={deps}, done={done}): " + "; ".join(problems))
    print(f"width property test: {cases - bad}/{cases} cases agree with brute force")
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main())
