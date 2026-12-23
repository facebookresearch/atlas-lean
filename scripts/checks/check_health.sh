#!/usr/bin/env bash
# Guard the declared-library list against policy drift.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
cd "$REPO_ROOT"

LIBRARIES=(CSLibExt CSLibExtTest MathlibExt MathlibExtTest PhyslibExt PhyslibExtTest Domains DomainsTest WantedExt Publications VerifiedSoftware)

# Each library's sources are in library/<name>, or library/tests/<name> for a test
# library (lakefile.toml's srcDir).
source_dir() {
  if [[ "$1" == Publications ]]; then
    printf 'publications/Publications'
  elif [[ "$1" == VerifiedSoftware ]]; then
    printf 'verified-software/VerifiedSoftware'
  elif [[ "$1" == *Test ]]; then
    printf 'library/tests/%s' "$1"
  else
    printf 'library/%s' "$1"
  fi
}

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
  local folders=() library
  for library in "${LIBRARIES[@]}"; do
    folders+=("$(source_dir "$library")")
  done
  if ! hits="$(find "${folders[@]}" -type l -print | LC_ALL=C sort)"; then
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
    root="$(source_dir "$root")"
    dest="$(source_dir "$dest")"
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
}

check_wanted_modules() {
  PYTHONDONTWRITEBYTECODE=1 python3 scripts/checks/check_wanted_modules.py
}

# A branch based on the layout before library/ can bring a library's folder back to
# the repository root, where Lake no longer looks for its modules: they would
# stop building without an error.
check_library_layout() {
  local library path stray
  local roots=() prune=()
  for library in "${LIBRARIES[@]}"; do
    if [[ -e "$library" || -L "$library" ]]; then
      echo "FAIL [layout]: $library/ is at the repository root; its files belong in $(source_dir "$library")/." >&2
      return 1
    fi
  done
  for path in library library/tests publications verified-software; do
    if [[ -L "$path" ]]; then
      echo "FAIL [layout]: $path is a symbolic link; make it a directory." >&2
      return 1
    fi
  done
  # A Lean file under library/ outside the libraries' folders, or under publications/ or verified-software/,
  # which no library holds yet, is built and audited by nothing.
  for path in library publications verified-software; do
    [[ -d "$path" ]] && roots+=("$path")
  done
  ((${#roots[@]})) || {
    echo "ok [layout]: every library is in its declared source directory."
    return 0
  }
  for library in "${LIBRARIES[@]}"; do
    prune+=(-path "$(source_dir "$library")" -o)
  done
  unset 'prune[${#prune[@]}-1]'
  if ! stray="$(find "${roots[@]}" \( "${prune[@]}" \) -prune -o -name '*.lean' -print)"; then
    echo "FAIL [layout]: could not list the Lean files under ${roots[*]}." >&2
    return 1
  fi
  if [[ -n "$stray" ]]; then
    echo "FAIL [layout]: these Lean files are outside the libraries' folders, so no library builds them:" >&2
    printf '%s\n' "$stray" | head -n 20 | sed 's/^/  /' >&2
    return 1
  fi
  echo "ok [layout]: every library is in its declared source directory."
}

status=0
check_library_layout || status=1
check_migrated_subjects || status=1
check_wanted_modules || status=1
check_build_surface || status=1
check_declared_libraries || status=1
check_no_symlinks || status=1
exit "$status"
