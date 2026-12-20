#!/usr/bin/env python3
"""Contract gate for prd-dag and checkplan. Run from the repo root:

    tests/contract/check.py .lake/build/bin/prd-dag .lake/build/bin/checkplan

Every JSON document either tool writes to stdout must validate against the
schema under docs/contract/ for that tool, carry the schemaVersion the schema
pins, and exit with the documented code; a run documented as exit 2 must write
nothing to stdout. The corpus is every fixture the other gates use
(tests/forest, tests/adapters, tests/refine, examples) plus
tests/contract/plan-structural.json (a dangling dependency, exit 2).

Validation is a stdlib-only validator over the JSON Schema subset the three
schemas use (type, properties, required, additionalProperties, items, enum,
const, minimum, $ref to a local $defs entry, oneOf, if/then). It fails closed
on any other keyword, so a schema cannot grow past what is checked without
this file growing too. When the `jsonschema` package is importable the same
documents are validated a second time with its Draft 2020-12 validator and
the schemas themselves are checked against the metaschema; CI runs without it.
A planted defect (a report without `ready`, a report with the wrong version)
must be rejected, so the validator is proved non-vacuous on every run.
"""
import json
import re
import subprocess
import sys

PRD_DAG, CHECKPLAN = sys.argv[1], sys.argv[2]
SCHEMAS = "docs/contract"
IGNORED = {"$schema", "$id", "title", "description", "$defs", "examples", "$comment"}
SUPPORTED = {"type", "properties", "required", "additionalProperties", "items", "enum",
             "const", "minimum", "$ref", "oneOf", "if", "then"}


def check(cond, msg):
    if not cond:
        sys.exit(f"contract check FAILED: {msg}")


class Invalid(Exception):
    pass


def type_ok(inst, t):
    if t == "object":
        return isinstance(inst, dict)
    if t == "array":
        return isinstance(inst, list)
    if t == "string":
        return isinstance(inst, str)
    if t == "boolean":
        return isinstance(inst, bool)
    if t == "integer":
        return isinstance(inst, int) and not isinstance(inst, bool)
    if t == "number":
        return isinstance(inst, (int, float)) and not isinstance(inst, bool)
    if t == "null":
        return inst is None
    raise Invalid(f"unsupported type {t!r}")


def validate(inst, schema, root, path="$"):
    """Raise Invalid at the first violation; return None when inst conforms."""
    if schema is True:
        return
    if schema is False:
        raise Invalid(f"{path}: schema false")
    unknown = set(schema) - SUPPORTED - IGNORED
    if unknown:
        raise Invalid(f"{path}: schema uses unsupported keyword(s) {sorted(unknown)}: extend tests/contract/check.py")
    if "$ref" in schema:
        m = re.fullmatch(r"#/\$defs/([A-Za-z0-9_]+)", schema["$ref"])
        if not m or m.group(1) not in root.get("$defs", {}):
            raise Invalid(f"{path}: unresolvable $ref {schema['$ref']!r}")
        validate(inst, root["$defs"][m.group(1)], root, path)
    if "type" in schema:
        ts = schema["type"] if isinstance(schema["type"], list) else [schema["type"]]
        if not any(type_ok(inst, t) for t in ts):
            raise Invalid(f"{path}: expected type {ts}, got {type(inst).__name__}")
    if "const" in schema and inst != schema["const"]:
        raise Invalid(f"{path}: expected {schema['const']!r}, got {inst!r}")
    if "enum" in schema and inst not in schema["enum"]:
        raise Invalid(f"{path}: {inst!r} not in {schema['enum']}")
    if "minimum" in schema and isinstance(inst, (int, float)) and not isinstance(inst, bool) and inst < schema["minimum"]:
        raise Invalid(f"{path}: {inst} < minimum {schema['minimum']}")
    if isinstance(inst, dict):
        for k in schema.get("required", []):
            if k not in inst:
                raise Invalid(f"{path}: missing required key {k!r}")
        props = schema.get("properties", {})
        for k, v in inst.items():
            if k in props:
                validate(v, props[k], root, f"{path}.{k}")
            else:
                extra = schema.get("additionalProperties", True)
                if extra is False:
                    raise Invalid(f"{path}: unexpected key {k!r}")
                if extra is not True:
                    validate(v, extra, root, f"{path}.{k}")
    if isinstance(inst, list) and "items" in schema:
        for i, v in enumerate(inst):
            validate(v, schema["items"], root, f"{path}[{i}]")
    if "oneOf" in schema:
        matched, errors = 0, []
        for alt in schema["oneOf"]:
            try:
                validate(inst, alt, root, path)
                matched += 1
            except Invalid as e:
                errors.append(str(e))
        if matched != 1:
            raise Invalid(f"{path}: oneOf matched {matched} alternatives (errors: {errors})")
    if "if" in schema:
        try:
            validate(inst, schema["if"], root, path)
            holds = True
        except Invalid:
            holds = False
        if holds and "then" in schema:
            validate(inst, schema["then"], root, path)


def load_schema(name):
    return json.load(open(f"{SCHEMAS}/{name}.schema.json"))


PRD_SCHEMA = load_schema("prd-dag-output")
CP_IN_SCHEMA = load_schema("checkplan-input")
CP_OUT_SCHEMA = load_schema("checkplan-output")

try:
    import jsonschema  # optional cross-check; absent in CI
    for s in (PRD_SCHEMA, CP_IN_SCHEMA, CP_OUT_SCHEMA):
        jsonschema.Draft202012Validator.check_schema(s)
    CROSS = "stdlib validator + jsonschema Draft 2020-12 cross-check (metaschema ok)"
except ImportError:
    jsonschema = None
    CROSS = "stdlib validator only (jsonschema not importable)"


def conforms(inst, schema, what):
    try:
        validate(inst, schema, schema)
    except Invalid as e:
        sys.exit(f"contract check FAILED: {what}: {e}")
    if jsonschema is not None:
        errs = list(jsonschema.Draft202012Validator(schema).iter_errors(inst))
        if errs:
            sys.exit(f"contract check FAILED: {what}: jsonschema disagrees with the stdlib validator: {errs[0].message}")


def rejects(inst, schema, what):
    """The validator must reject a planted defect (non-vacuity)."""
    try:
        validate(inst, schema, schema)
    except Invalid:
        if jsonschema is not None:
            check(not jsonschema.Draft202012Validator(schema).is_valid(inst), f"{what}: jsonschema accepted a planted defect")
        return
    sys.exit(f"contract check FAILED: {what}: the validator accepted a planted defect; it is vacuous")


# The version pinned by the schemas must be the one the binaries emit, and the
# one Contract.lean declares (the constant, not a stale copy).
versions = {s["properties"]["schemaVersion"]["const"] for s in (CP_OUT_SCHEMA,)} | \
    {PRD_SCHEMA["$defs"][d]["properties"]["schemaVersion"]["const"] for d in ("report", "failure")}
check(len(versions) == 1, f"the schemas pin different versions: {versions}")
VERSION = versions.pop()
lean = re.search(r'def schemaVersion : String := "([^"]+)"', open("DAGlibTools/Contract.lean").read())
check(lean and lean.group(1) == VERSION, f"DAGlibTools/Contract.lean declares {lean and lean.group(1)!r}, the schemas pin {VERSION!r}")


def run(binary, *args):
    r = subprocess.run([binary, *args], capture_output=True, text=True)
    return r.returncode, r.stdout, r.stderr
# (args, expected exit code): the fixture corpus of the other gates.
PRD_RUNS = [
    (["tests/refine/tree.json"], 0),
    (["tests/forest/beta.json"], 0),
    (["--forest", "tests/forest/alpha.json", "tests/forest/beta.json", "tests/forest/gamma.json"], 0),
    (["--forest", "tests/forest/cycle-x.json", "tests/forest/cycle-y.json"], 1),
    (["--forest", "tests/forest/unknown.json"], 1),
    (["--forest", "tests/forest/unknown.json", "--allow-external"], 0),
    (["tests/adapters/status.json"], 1),
    (["tests/adapters/status.json", "--allow-unknown-status"], 0),
    (["tests/adapters/clock.json", "--today", "2026-09-29"], 0),
    (["tests/adapters/clock-badkey.json", "--today", "2026-09-29"], 1),
    (["tests/adapters/resource.json"], 0),
    (["tests/refine/tree.json"], 0),
    (["tests/refine/dangling.json"], 0),
    (["tests/refine/mece.json"], 0),
    (["tests/refine/cross.json"], 1),
    (["tests/refine/subs.json"], 0),
    (["tests/refine/cycle.json"], 0),
    (["--workers", "2", "tests/refine/tree.json"], 0),
    ([], 2),
    (["does-not-exist.json"], 2),
]
CP_RUNS = [
    (["examples/plan-sample.json"], 0),
    (["examples/plan-sample-fail.json"], 1),
    (["tests/contract/plan-structural.json"], 2),
    ([], 2),
    (["does-not-exist.json"], 2),
]

seen = {"report": 0, "failure": 0, "forest": 0, "checkplan": 0}
for args, want in PRD_RUNS:
    rc, out, err = run(PRD_DAG, *args)
    what = f"prd-dag {' '.join(args)}"
    check(rc == want, f"{what}: exit {rc}, documented {want} ({err.strip()})")
    if want == 2:
        check(out == "", f"{what}: exit 2 must write nothing to stdout")
        continue
    d = json.loads(out)
    conforms(d, PRD_SCHEMA, what)
    check(d["schemaVersion"] == VERSION, f"{what}: schemaVersion {d['schemaVersion']!r}")
    seen["failure" if "error" in d else "report"] += 1
    if d.get("mode") == "forest":
        seen["forest"] += 1
for args, want in CP_RUNS:
    rc, out, err = run(CHECKPLAN, *args)
    what = f"checkplan {' '.join(args)}"
    check(rc == want, f"{what}: exit {rc}, documented {want} ({err.strip()})")
    if args and args[0] != "does-not-exist.json":
        conforms(json.load(open(args[0])), CP_IN_SCHEMA, f"{args[0]} as checkplan input")
    if want == 2:
        check(out == "", f"{what}: exit 2 must write nothing to stdout")
        continue
    d = json.loads(out)
    conforms(d, CP_OUT_SCHEMA, what)
    check(d["schemaVersion"] == VERSION and d["valid"] == (want == 0), f"{what}: version/valid vs exit code")
    seen["checkplan"] += 1
check(all(seen.values()), f"the corpus must exercise every shape: {seen}")

# Non-vacuity: planted defects are rejected.
good = json.loads(run(PRD_DAG, "tests/refine/tree.json")[1])
rejects({k: v for k, v in good.items() if k != "ready"}, PRD_SCHEMA, "report without ready")
rejects({**good, "schemaVersion": "0.9"}, PRD_SCHEMA, "report with the wrong schemaVersion")
rejects({**good, "tasks": [{**good["tasks"][0], "slack": "0"}]}, PRD_SCHEMA, "task row with a string slack")
rejects({**good, "mode": "forest"}, PRD_SCHEMA, "forest mode without its census")
rejects({"schemaVersion": VERSION, "error": "made-up"}, PRD_SCHEMA, "failure with an unlisted error")
cp = json.loads(run(CHECKPLAN, "examples/plan-sample.json")[1])
rejects({k: v for k, v in cp.items() if k != "valid"}, CP_OUT_SCHEMA, "checkplan output without valid")
rejects({**cp, "scheduledMin": -1}, CP_OUT_SCHEMA, "checkplan output with a negative total")
plan = json.load(open("examples/plan-sample.json"))
rejects({**plan, "pieces": [{"task": "T-070", "slot": "s0"}]}, CP_IN_SCHEMA, "piece without min")

print(f"contract checks ok: schemaVersion {VERSION} on {seen['report']} reports ({seen['forest']} forest), "
      f"{seen['failure']} failures and {seen['checkplan']} checkplan certificates; exit codes as documented; "
      f"8 planted defects rejected; {CROSS}")
