#!/usr/bin/env bash
# The one gate for DAGlib: CI runs exactly this, and so should you before a push.
#   1. build every default target (library, tools, executables)
#   2. axiom audit over every DAGlib theorem (Audit.lean): sorry, native_decide
#      and user axioms all fail it
#      (and a selftest proves it still rejects a planted sorry)
#   3. (fixtures below exercise prd-dag end to end)
#   4. forest mode: tests/forest fixtures; adapters:
#      tests/adapters fixtures; refinement: tests/refine fixtures;
#      with every non-canonical status spelling listed
#   5. contract: every fixture output validates against
#      docs/contract/*.schema.json with the pinned schemaVersion and exit
#      codes; examples/prd/example.prd.json validates against
#      docs/contract/prd-input.schema.json and runs through prd-dag;
#      the built binaries link libc only (a minimal runtime image
#      that copies checkplan in has nothing else)
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== build"
lake build

echo "== axiom audit"
lake env lean Audit.lean

echo "== audit selftest: a planted sorry must be rejected"
neg=$(mktemp -d)/AuditNeg.lean
sed 's/^#audit_daglib$/theorem DAGlib.PlantedSorry : 1 = 2 := sorry\n#audit_daglib/' Audit.lean > "$neg"
if lake env lean "$neg" >/dev/null 2>&1; then
  echo "audit accepted a planted sorry: the audit is broken"; exit 1
fi
echo "planted sorry rejected"

echo "== forest mode: fixtures under tests/forest"
tests/forest/check.py .lake/build/bin/prd-dag

echo "== adapters (status, clock, classes): fixtures under tests/adapters"
tests/adapters/check.py .lake/build/bin/prd-dag

echo "== refinement (levels, MECE certificates): fixtures under tests/refine"
tests/refine/check.py .lake/build/bin/prd-dag

echo "== width: certified width equals the brute-force largest antichain on random DAGs"
tests/width/check.py .lake/build/bin/prd-dag 300

echo "== feynman: workflow-diagram invariant fixtures, schema, renderer"
tests/feynman/check.py .lake/build/bin/feynman-check

echo "== contract: docs/contract schemas against every fixture output, and the prd.json input example"
tests/contract/check.py .lake/build/bin/prd-dag .lake/build/bin/checkplan

echo "== contract: the binaries link libc only"
# A consumer may copy checkplan into a minimal image with no other shared
# library, so a new dependency here breaks that runner silently; the allowed
# set is glibc's own (libc, libm, libdl, libpthread, librt), the loader and
# the vDSO. A statically linked binary also passes.
if ! command -v ldd >/dev/null; then
  echo "SKIPPED: ldd is not available here; CI (Linux) enforces this step"
else
  for bin in prd-dag checkplan; do
    ldd ".lake/build/bin/$bin" | sed "s|^|  $bin: |"
    bad=$(ldd ".lake/build/bin/$bin" | grep -Ev "not a dynamic executable|statically linked" \
      | grep -Ev '^[[:space:]]*(linux-vdso\.so|/lib(64)?/ld-linux|libc\.so|libm\.so|libdl\.so|libpthread\.so|librt\.so)' || true)
    if [ -n "$bad" ]; then
      echo "$bin links beyond libc (the consumer image cannot load it):"; echo "$bad"; exit 1
    fi
  done
  echo "libc only"
fi

echo "== module-merkle: the tool runs over every module (no baseline is committed)"
.lake/build/bin/module-merkle $(find DAGlib DAGlibTools -name "*.lean" | sort) \
  | python3 -c "import json,sys; d=json.load(sys.stdin); print(len(d['needReview']), 'modules hashed (no baseline: all need review)')"

echo "== all checks passed"
