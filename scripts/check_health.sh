#!/usr/bin/env bash
# Guard the declared-library list against policy drift.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

LIBRARIES=(CSLibExt CSLibExtTest MathlibExt MathlibExtTest PhyslibExt PhyslibExtTest Domains DomainsTest WantedExt)

check_build_surface() {
  PYTHONDONTWRITEBYTECODE=1 python3 scripts/check_lake_surface.py
}

check_declared_libraries() {
  local declared expected
  declared="$(awk '
    /^\[\[lean_lib\]\]/ { inlib = 1; next }
    /^\[/               { inlib = 0 }
    inlib && /^name[[:space:]]*=/ {
      match($0, /"[^"]+"/)
      print substr($0, RSTART + 1, RLENGTH - 2)
      inlib = 0
    }' lakefile.toml | LC_ALL=C sort | tr '\n' ' ')"
  expected="$(printf '%s\n' "${LIBRARIES[@]}" | LC_ALL=C sort | tr '\n' ' ')"
  if [[ "$declared" != "$expected" ]]; then
    echo "FAIL [libraries]: lakefile libraries ($declared) do not match policy ($expected)." >&2
    return 1
  fi
  echo "ok [libraries]: every declared library has a policy."
}

check_no_symlinks() {
  local hits
  if ! hits="$(find CSLibExt CSLibExtTest MathlibExt MathlibExtTest PhyslibExt PhyslibExtTest Domains DomainsTest WantedExt \
    -type l -print | LC_ALL=C sort)"; then
    echo "FAIL [symlinks]: could not enumerate symlinked paths in the audited libraries." >&2
    return 1
  fi
  if [[ -n "$hits" ]]; then
    echo "FAIL [symlinks]: audited libraries must not contain symlinked paths." >&2
    printf '%s\n' "$hits" | sed 's/^/  /' >&2
    return 1
  fi
  echo "ok [symlinks]: audited libraries contain no symlinked paths."
}

# A PR based on the old layout can reintroduce a migrated directory without an
# invalid import: a standalone new module would otherwise still build there.
check_migrated_subjects() {
  local root dest subject old first
  for root in MathlibExt MathlibExtTest; do
    dest=Domains
    [[ "$root" != MathlibExtTest ]] || dest=DomainsTest
    for subject in Biology Economics OperationsResearch Transport Urban; do
      old="$root/$subject"
      [[ -d "$old" ]] || continue
      first="$(find "$old" -type f -name '*.lean' -print -quit)" || return 1
      if [[ -n "$first" ]]; then
        echo "FAIL [placement]: move $first to $dest/${first#"$root/"}" >&2
        return 1
      fi
    done
  done
  for root in MathlibExt MathlibExtTest; do
    dest=CSLibExt
    [[ "$root" != MathlibExtTest ]] || dest=CSLibExtTest
    for subject in Algorithms Complexity ComputerScience Languages TheoryOfComputation Robotics; do
      old="$root/$subject"
      [[ -d "$old" ]] || continue
      first="$(find "$old" -type f -name '*.lean' -print -quit)" || return 1
      if [[ -n "$first" ]]; then
        echo "FAIL [placement]: move $first to $dest/${first#"$root/"}" >&2
        return 1
      fi
    done
  done
}

status=0
check_migrated_subjects || status=1
check_build_surface || status=1
check_declared_libraries || status=1
check_no_symlinks || status=1
exit "$status"
