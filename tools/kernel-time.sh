#!/usr/bin/env bash
# kernel-time.sh <lake-module> <budget-seconds> [project-dir]
# Pull-rule sensor (DAGlib): rebuild ONE Lean module from source and fail
# if elaboration exceeds the budget. Lake rebuilds on content hash, not mtime, so
# a probe comment is appended and removed (git restores the file; the module must
# be tracked and clean, or the script refuses to touch it).
# Use from a consumer's check script, e.g.:
#   tools/kernel-time.sh My.Module.Name 30
set -euo pipefail
mod="${1:?module}"; budget="${2:?seconds}"; dir="${3:-.}"
cd "$dir"
file="$(echo "$mod" | tr . /).lean"
[ -f "$file" ] || { echo "kernel-time: $file not found"; exit 2; }
git diff --quiet -- "$file" || { echo "kernel-time: $file has local changes; commit or stash first"; exit 2; }
cleanup() { git checkout -q -- "$file"; }
trap cleanup EXIT
printf '\n-- kernel-time probe %s\n' "$(date -u +%FT%TZ)" >> "$file"
start=$(date +%s)
if ! lake build "$mod" > /dev/null 2>&1; then echo "kernel-time: $mod failed to build"; exit 1; fi
secs=$(( $(date +%s) - start ))
if [ "$secs" -gt "$budget" ]; then
  echo "kernel-time: $mod took ${secs}s > ${budget}s budget: a kernel proof has outgrown its definition shape (state it over the structural table, e.g. makespanFast, and rewrite with makespan_csimp)"
  exit 1
fi
echo "kernel-time: $mod ${secs}s <= ${budget}s"
