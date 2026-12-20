#!/usr/bin/env python3
"""Fixtures for feynman-check and tools/feynman.py: expected verdicts, schema validity, renderer smoke.
   tests/feynman/check.py <feynman-check binary>"""
import json, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
bin_ = sys.argv[1]
bad = []
try:
    import jsonschema
    schema = json.loads((ROOT / "docs/contract/feynman-workflow.schema.json").read_text())
except ImportError:
    jsonschema = None
for f in sorted(HERE.glob("*.json")):
    r = subprocess.run([bin_, str(f)], capture_output=True, text=True)
    if "expect-reject" in f.name:
        if r.returncode != 2:
            bad.append(f"{f.name}: a malformed diagram must exit 2, got {r.returncode}")
        continue
    if r.returncode != 0:
        bad.append(f"{f.name}: exit {r.returncode}: {r.stderr.strip()}")
        continue
    rep = json.loads(r.stdout)
    if "expect-fail" in f.name and rep["outboundNeedsPerson"]:
        bad.append(f"{f.name}: expected a violation")
    if "expect-pass" in f.name and not rep["outboundNeedsPerson"]:
        bad.append(f"{f.name}: expected a pass: {rep['violations']}")
    if jsonschema and f.parent.name == "feynman" and f.parent.parent.name == "docs":
        jsonschema.validate(json.loads(f.read_text()), schema)
with tempfile.TemporaryDirectory() as d:
    r = subprocess.run([sys.executable, str(ROOT / "tools/feynman.py"), str(HERE / "human-gated.expect-pass.json"),
                        "-o", f"{d}/o.html", "--no-verify-sources"], capture_output=True, text=True)
    if r.returncode != 0 or "PASS" not in Path(f"{d}/o.html").read_text():
        bad.append(f"renderer smoke failed: {r.stderr}")
    r = subprocess.run([sys.executable, str(ROOT / "tools/feynman.py"), str(HERE / "human-gated.expect-pass.json"),
                        "-o", f"{d}/o.html"], capture_output=True, text=True)
    if r.returncode != 2:
        bad.append("renderer must refuse citations that point at no file")
if bad:
    sys.exit("feynman: " + "\n - ".join(bad))
print("feynman ok: fixtures, schema, renderer")
