#!/usr/bin/env bash
# Import every compiled module of the libraries the compiled audit checks, test
# libraries included, into one environment, and fail if they do not load together,
# which a name declared by two modules that never import each other can cause. The
# audit imports these modules in groups, and the wiki's dependency dump imports every
# v2 module at once. On pull requests and merge groups the import runs in parts, in
# bounded memory (scripts/checks/check_declaration_collisions_bounded.lean).
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$REPO_ROOT"

# Pull requests and merge groups run this check in parts, in bounded memory
# (scripts/checks/check_declaration_collisions_bounded.lean says what that covers); every
# other run, pushes to main, the RE gate and local runs included, imports every module into
# one environment. ATLAS_DECLARATION_COLLISIONS=full or =bounded chooses one explicitly.
# What the parts can miss (that file's last paragraph) is therefore detected on a push to
# main, after the merge, and fixed forward: a failure of this check there that the merge
# group's run did not show is such a case, not a flaky run.
mode="${ATLAS_DECLARATION_COLLISIONS:-auto}"
if [[ "$mode" == auto ]]; then
  case "${GITHUB_EVENT_NAME:-}" in
    pull_request|merge_group) mode=bounded ;;
    *) mode=full ;;
  esac
fi
if [[ "$mode" != full && "$mode" != bounded ]]; then
  echo "FAIL [declaration collisions]: ATLAS_DECLARATION_COLLISIONS must be auto, full or" \
    "bounded, not '$mode'" >&2
  exit 2
fi
# The number of modules each part imports in bounded mode: the compiled audit's group size.
part_size="${ATLAS_COLLISIONS_CHUNK:-1024}"
if [[ ! "$part_size" =~ ^[1-9][0-9]{0,6}$ ]]; then
  echo "FAIL [declaration collisions]: ATLAS_COLLISIONS_CHUNK must be a whole number from 1" \
    "to 9999999, not '$part_size'" >&2
  exit 2
fi

modules="$(mktemp "${TMPDIR:-/tmp}/atlas-v2-modules.XXXXXX")"
trap 'rm -f "$modules" "${roots:-}"; if [[ -n "${parts:-}" ]]; then rm -rf -- "$parts"; fi' EXIT
roots="$(mktemp "${TMPDIR:-/tmp}/atlas-audited-libraries.XXXXXX")"

# The libraries scripts/checks/audit_compiled_modules.py audits, one per line. They include the
# five that the "Dump declaration dependencies" step of .github/workflows/blueprint-pages.yml
# imports, which scripts/checks/list_v2_modules.sh lists by default.
python3 - "$roots" <<'PY' || {
import re
import sys

sys.path.insert(0, "scripts/checks")
import audit_compiled_modules as audit

libraries = audit.ROOTS
if not libraries or len(set(libraries)) != len(libraries) or not all(
        isinstance(library, str) and re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", library)
        for library in libraries):
    sys.exit(f"invalid audited libraries: {libraries!r}")
with open(sys.argv[1], "w", encoding="utf-8") as output:
    output.write("".join(library + "\n" for library in libraries))
PY
  echo "FAIL [declaration collisions]: could not read the audited libraries" >&2
  exit 1
}
libraries=()
while IFS= read -r library; do
  libraries+=("$library")
done <"$roots"
scripts/checks/list_v2_modules.sh "$modules" "${libraries[@]}" || {
  echo "FAIL [declaration collisions]: could not list the compiled modules" >&2
  exit 1
}
# The list names tracked files; the audit reads every source path that its directory walk
# finds in its libraries.
# Compare the paths themselves: `A/B.lean` and `A.B.lean` flatten to one module name, and
# the .olean of a deleted source can outlive it.
python3 - "$modules" <<'PY'
import sys
from pathlib import Path

sys.path.insert(0, "scripts/checks")
import audit_compiled_modules as audit

root = Path(".")
# The listed modules' directory and file names hold no dot, so each names one path.
# One module per LF-terminated line; `splitlines` would also split at other separators.
modules = Path(sys.argv[1]).read_text(encoding="utf-8").split("\n")
if modules[-1] == "":
    modules.pop()
listed = {module.replace(".", "/") + ".lean" for module in modules}
# The paths audit.inventory reads its module names from.
walked = {path.relative_to(root).as_posix(): path
          for library in audit.ROOTS for path in (root / library).rglob("*.lean")}
problems = [f"{path} is not tracked by Git, but the compiled audit reads it; add it, or "
            "remove it." for path in sorted(walked.keys() - listed)]
problems += [f"{path} is tracked by Git, but the compiled audit's walk of its libraries does "
             "not find it." for path in sorted(listed - walked.keys())]
problems += [f"{path} is not a regular file." for path in sorted(listed & walked.keys())
             if walked[path].is_symlink() or not walked[path].is_file()]
for problem in problems:
    print(f"FAIL [declaration collisions]: {problem}", file=sys.stderr)
if problems:
    sys.exit(1)
# The audit's own checks of its inventory, symlinks and line breaks among them.
try:
    audit.inventory(root)
except audit.AuditFailure as error:
    sys.exit(f"FAIL [declaration collisions]: {error}")
PY
# This one process imports every module of the audited libraries, over 40,000 of them, and
# Lean maps five files of each module it loads (.olean, .olean.private, .olean.server, .ir and
# .ir.sig): with Lean, Mathlib and the other dependencies, about 260,000 memory mappings in
# December 2026, growing by about 9,000 a day. Past the per-process limit (vm.max_map_count;
# Linux's default is 65,530, a GitHub runner's 262,144) the import panics, out of memory. A
# GitHub Actions runner lets the job use sudo without a password, so raise the limit there;
# elsewhere the check leaves the machine's settings alone.
if [[ "${GITHUB_ACTIONS:-}" == true ]]; then
  map_count="$(sysctl -n vm.max_map_count 2>/dev/null)" || map_count=
  if [[ ! "$map_count" =~ ^[0-9]+$ ]]; then
    echo "warning [declaration collisions]: could not read vm.max_map_count; the import may" \
      "run out of memory mappings" >&2
  elif ((map_count < 1048576)); then
    if sudo -n sysctl -q -w vm.max_map_count=1048576; then
      echo "note [declaration collisions]: raised vm.max_map_count from $map_count to" \
        "$(sysctl -n vm.max_map_count 2>/dev/null || echo unknown)"
    else
      echo "warning [declaration collisions]: could not raise vm.max_map_count from" \
        "$map_count; the import may run out of memory mappings" >&2
    fi
  fi
fi
if [[ "$mode" == full ]]; then
  lake env lean --run scripts/checks/check_declaration_collisions.lean "$modules"
else
  echo "note [declaration collisions]: ${GITHUB_EVENT_NAME:-this run}: importing the modules in" \
    "parts of at most $part_size; pushes to main and the RE gate import them all at once"
  lake env lean --run scripts/checks/check_declaration_collisions_bounded.lean names "$modules"
  parts="$(mktemp -d "${TMPDIR:-/tmp}/atlas-collision-parts.XXXXXX")"
  mkdir "$parts/index"
  # Fixed-width numeric suffixes, so that the parts' names sort in list order.
  split -l "$part_size" -d -a 7 "$modules" "$parts/part-"
  for part in "$parts"/part-*; do
    lake env lean --run scripts/checks/check_declaration_collisions_bounded.lean chunk "$part" \
      "$parts/index"
  done
  lake env lean --run scripts/checks/check_declaration_collisions_bounded.lean final "$modules" \
    "$parts/index"
fi
