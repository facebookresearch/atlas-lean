#!/usr/bin/env bash
# Build every audited library and reject trust-related Lean diagnostics.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$REPO_ROOT"

LOG="$(mktemp "${TMPDIR:-/tmp}/atlas-build.XXXXXX.log")"
trap 'rm -f "$LOG"' EXIT

if ! lake build MathlibExt CSLibExt PhyslibExt Domains WantedExt OpenConjectures \
  MathlibExtTest CSLibExtTest PhyslibExtTest DomainsTest OpenConjecturesTest 2>&1 | tee "$LOG"; then
  echo "FAIL [build]: audited libraries do not build." >&2
  exit 1
fi

# grep exits 0 on a match, 1 on no match and above 1 when it cannot read the log.
grep_status=0
violations="$(grep -E \
  "declaration uses .sorry.|Using .native_decide. is not allowed in mathlib" \
  "$LOG")" || grep_status=$?
if [[ "$grep_status" -gt 1 ]]; then
  echo "FAIL [diagnostics]: could not scan the build output (grep exited $grep_status)." >&2
  exit 1
fi
if [[ "$grep_status" -eq 0 ]]; then
  echo "FAIL [diagnostics]: forbidden compiler diagnostic:" >&2
  printf '%s\n' "$violations" >&2
  exit 1
fi

echo "ok [diagnostics]: audited libraries build without proof holes or native_decide."
