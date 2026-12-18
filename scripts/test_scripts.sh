#!/usr/bin/env bash
# Copyright (c) Meta Platforms, Inc. and affiliates.
# All rights reserved.
#
# This source code is licensed under the license found in the
# LICENSE file in the root directory of this source tree.

# Regression tests for repository-maintenance scripts. These tests need only
# Bash, Python 3.11, and standard Unix tools; they intentionally do not invoke
# Lean.
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# ATLAS_TOOL_TESTS=skip leaves out the tool tests at the end, which read only scripts, workflows and
# the pins. CI sets it on a pull request that changes none of those (scripts/ci_scope.py).
tool_tests="${ATLAS_TOOL_TESTS-run}"
case "$tool_tests" in
  run|skip) ;;
  *)
    echo "ATLAS_TOOL_TESTS must be run or skip, not '${tool_tests}'" >&2
    exit 2
    ;;
esac
TMP_ROOT="$(mktemp -d "${TMPDIR:-/tmp}/atlas-scripts.XXXXXX")"
trap 'rm -rf "$TMP_ROOT"' EXIT

fail() {
  echo "FAIL [scripts]: $*" >&2
  exit 1
}

# A library's folder: library/<name>, or library/tests/<name> for a test library.
src() {
  if [[ "$1" == *Test ]]; then
    printf 'library/tests/%s' "$1"
  else
    printf 'library/%s' "$1"
  fi
}

reset_fixture() {
  rm -rf "$TMP_ROOT/repo"
  mkdir -p "$TMP_ROOT/repo"/{library/CSLibExt,library/tests/CSLibExtTest,library/MathlibExt,library/tests/MathlibExtTest,library/PhyslibExt,library/tests/PhyslibExtTest,library/Domains,library/tests/DomainsTest,library/WantedExt,library/OpenConjectures,library/tests/OpenConjecturesTest,scripts/checks,v1}
  cp "$REPO_ROOT/lakefile.toml" "$TMP_ROOT/repo/"
  cp "$REPO_ROOT/lake-manifest.json" "$TMP_ROOT/repo/"
  cp \
    "$REPO_ROOT/scripts/checks/check_axioms.sh" \
    "$REPO_ROOT/scripts/checks/check_axioms.lean" \
    "$REPO_ROOT/scripts/checks/audit_compiled_modules.py" \
    "$REPO_ROOT/scripts/checks/audit_rebuilt_modules.py" \
    "$REPO_ROOT/scripts/checks/check_health.sh" \
    "$REPO_ROOT/scripts/checks/check_wanted_modules.py" \
    "$TMP_ROOT/repo/scripts/checks/"
  cp "$REPO_ROOT/scripts/check_lake_surface.py" "$TMP_ROOT/repo/scripts/"
  printf '%s\n' 'def archived : Nat := 1' >"$TMP_ROOT/repo/v1/Archived.lean"
}

expect_pass() {
  local description="$1"
  if ! "$TMP_ROOT/repo/scripts/checks/check_health.sh" >"$TMP_ROOT/output.log" 2>&1; then
    cat "$TMP_ROOT/output.log" >&2
    fail "$description failed"
  fi
}

expect_failure() {
  local description="$1" pattern="$2"
  if "$TMP_ROOT/repo/scripts/checks/check_health.sh" >"$TMP_ROOT/output.log" 2>&1; then
    fail "$description unexpectedly passed"
  fi
  grep -q -- "$pattern" "$TMP_ROOT/output.log" || {
    cat "$TMP_ROOT/output.log" >&2
    fail "$description produced the wrong diagnostic"
  }
}

# A check that only reports passes with each of its findings, the patterns after the first argument, listed.
expect_report() {
  local description="$1" pattern
  shift
  if ! "$TMP_ROOT/repo/scripts/checks/check_health.sh" >"$TMP_ROOT/output.log" 2>&1; then
    cat "$TMP_ROOT/output.log" >&2
    fail "$description failed, though the check only reports"
  fi
  for pattern in "$@"; do
    grep -q -- "$pattern" "$TMP_ROOT/output.log" || {
      cat "$TMP_ROOT/output.log" >&2
      fail "$description did not report: $pattern"
    }
  done
}

expect_clean() {
  local description="$1"
  expect_pass "$description"
  grep -q -- 'ok \[wanted modules\]' "$TMP_ROOT/output.log" || {
    cat "$TMP_ROOT/output.log" >&2
    fail "$description reported a wanted-modules finding"
  }
}

set_fail_closed() {
  python3 - "$TMP_ROOT/repo/scripts/checks/check_wanted_modules.py" "$1" <<'PY'
import sys
from pathlib import Path

path = Path(sys.argv[1])
old, new = "FAIL_CLOSED = " + ("False" if sys.argv[2] == "True" else "True"), "FAIL_CLOSED = " + sys.argv[2]
source = path.read_text()
if source.count(old) != 1:
    raise SystemExit(f"expected one occurrence of {old!r}")
path.write_text(source.replace(old, new))
PY
}

replace_once() {
  python3 - "$TMP_ROOT/repo/lakefile.toml" "$1" "$2" <<'PY'
import sys
from pathlib import Path

path = Path(sys.argv[1])
old, new = sys.argv[2:]
source = path.read_text()
if source.count(old) != 1:
    raise SystemExit(f"expected one occurrence of {old!r}")
path.write_text(source.replace(old, new))
PY
}

reset_fixture
expect_pass "empty scaffold"

# A WantedExt module that only imports others declares nothing: it is deleted instead.
printf '%s\n' 'module' '' 'public import MathlibExt.Basic' '' 'export MathlibExt (one)' \
  >"$TMP_ROOT/repo/library/WantedExt/Forwarding.lean"
expect_report "WantedExt module that declares nothing" 'declare nothing'
printf '%s\n' '/- theorem_wanted hidden : True -/' 'public import MathlibExt.Basic' \
  '-- def hidden : Nat := 0' 'local notation "x" => 0' >"$TMP_ROOT/repo/library/WantedExt/Forwarding.lean"
expect_report "WantedExt module whose declarations are comments or local notation" 'declare nothing'
printf '%s\n' 'module' '' 'import Batteries.Util.ProofWanted' '' 'theorem_wanted target : 1 = 1' \
  >"$TMP_ROOT/repo/library/WantedExt/Forwarding.lean"
expect_clean "WantedExt module with a wanted statement"
rm "$TMP_ROOT/repo/library/WantedExt/Forwarding.lean"

# A WantedExt module with no wanted statement stays only if a module holding one imports it,
# directly or through other WantedExt modules; otherwise it moves to a proved library.
printf '%s\n' 'module' '' 'public section' '' 'def helper : Nat := 1' >"$TMP_ROOT/repo/library/WantedExt/Helper.lean"
expect_report "WantedExt module that no wanted statement needs" 'no wanted statement needs them' \
  'library/WantedExt/Helper.lean' 'report-only \[wanted modules\]: 1 finding'
set_fail_closed True
expect_failure "WantedExt module that no wanted statement needs, failing closed" \
  'FAIL \[wanted modules\]: 1 WantedExt module(s) hold no wanted statement'
set_fail_closed False
printf '%s\n' 'module' '' 'public import WantedExt.Helper' '' 'public section' '' 'def chained : Nat := helper' \
  >"$TMP_ROOT/repo/library/WantedExt/Chained.lean"
expect_report "WantedExt module imported only by one that no wanted statement needs" 'library/WantedExt/Helper.lean' \
  'library/WantedExt/Chained.lean'
printf '%s\n' 'module' '' 'import Batteries.Util.ProofWanted' '-- public import WantedExt.Chained' '' \
  'theorem_wanted target : 1 = 1' >"$TMP_ROOT/repo/library/WantedExt/Forwarding.lean"
expect_report "WantedExt module imported only in a comment" 'library/WantedExt/Chained.lean'
printf '%s\n' 'module' '' 'import Batteries.Util.ProofWanted' 'public import' '  «WantedExt».Chained' '' \
  'theorem_wanted target : chained = 1' >"$TMP_ROOT/repo/library/WantedExt/Forwarding.lean"
expect_clean "WantedExt modules that a wanted statement needs through another one"
printf '%s\n' 'module' '' 'import Batteries.Util.ProofWanted' 'public import WantedExt.Other WantedExt.Chained' '' \
  'theorem_wanted target : chained = 1' >"$TMP_ROOT/repo/library/WantedExt/Forwarding.lean"
expect_clean "WantedExt module named second on an import line"
rm "$TMP_ROOT/repo/library/WantedExt/"{Forwarding,Chained,Helper}.lean

# A theorem_wanted that a theorem outside WantedExt proves under the same full name is retired.
wanted="$TMP_ROOT/repo/library/WantedExt/Target.lean"
proved="$TMP_ROOT/repo/library/MathlibExt/Proved.lean"
printf '%s\n' 'module' '' 'import Batteries.Util.ProofWanted' '' 'theorem_wanted Foo.bar : 1 = 1' >"$wanted"
printf '%s\n' 'module' '' '@[simp, aesop safe [constructors]] theorem Foo.bar : 1 = 1 := rfl' >"$proved"
expect_report "theorem_wanted proved under its full name" \
  'Foo.bar: wanted at library/WantedExt/Target.lean:5; proved at library/MathlibExt/Proved.lean:3'
printf '%s\n' 'module' '' 'theorem bar : 1 = 1 := rfl' 'namespace Baz' 'theorem Foo.bar : 1 = 1 := rfl' 'end Baz' \
  '-- theorem Foo.bar : 1 = 1 := rfl' '/- lemma Foo.bar : 1 = 1 := rfl -/' >"$proved"
expect_clean "theorems whose full names differ from the theorem_wanted's"
printf '%s\n' 'module' '' 'namespace A.B' 'section' '' 'theorem_wanted c : 1 = 1' '' 'end' 'end A.B' >"$wanted"
printf '%s\n' 'module' '' 'namespace A' 'noncomputable section' 'theorem B.c : 1 = 1 := rfl' 'end' 'end A' >"$proved"
expect_report "theorem_wanted proved under its full name in nested namespaces" \
  'A.B.c: wanted at library/WantedExt/Target.lean:6; proved at library/MathlibExt/Proved.lean:5'
printf '%s\n' 'module' '' 'namespace A' 'theorem c : 1 = 1 := rfl' 'end A' 'namespace B' 'lemma c : 1 = 1 := rfl' 'end B' \
  >"$proved"
expect_clean "theorems with the wanted name in other namespaces"
printf '%s\n' 'module' '' 'namespace A.B' 'private theorem c : 1 = 1 := rfl' 'end A.B' >"$proved"
expect_clean "theorem_wanted whose name only a private theorem takes"
printf '%s\n' 'module' '' 'namespace A.B' 'protected lemma c : 1 = 1 := rfl' 'end A.B' >"$proved"
expect_report "theorem_wanted proved by a protected lemma" 'A.B.c: wanted at'
printf '%s\n' 'module' '' 'namespace A.B' '' 'private theorem_wanted c : 1 = 1' '' 'end A.B' >"$wanted"
printf '%s\n' 'module' '' 'namespace Other' 'theorem _root_.A.B.c : 1 = 1 := rfl' 'end Other' >"$proved"
expect_report "private theorem_wanted proved under its full name with _root_" 'A.B.c: wanted at'
printf '%s\n' 'module' '' 'theorem_wanted «a -- b» : 1 = 1' >"$wanted"
printf '%s\n' 'module' '' 'theorem «a -- b» : 1 = 1 := rfl' >"$proved"
expect_report "theorem_wanted with a «…» name proved under it" 'a -- b: wanted at library/WantedExt/Target.lean:3'
rm "$wanted" "$proved"

# Literals, names and comments that look like comment or quote marks hide no declaration.
module="$TMP_ROOT/repo/library/WantedExt/Forwarding.lean"
# A module holding a wanted statement imports it, so that a wanted statement needs it.
holder="$TMP_ROOT/repo/library/WantedExt/Holder.lean"
printf '%s\n' 'module' '' 'import Batteries.Util.ProofWanted' 'public import WantedExt.Forwarding' '' \
  'theorem_wanted target : 1 = 1' >"$holder"
printf '%s\n' 'module' '' "#check '\"'" 'theorem_wanted after_quote : 1 = 1' >"$module"
expect_clean "WantedExt module with a declaration after a quote char literal"
printf '%s\n' 'module' '' '#eval r#"a "quoted" -- b"#' 'theorem_wanted after_raw : 1 = 1' >"$module"
expect_clean "WantedExt module with a declaration after a raw string"
printf '%s\n' 'module' '' '#eval s!"x {"}" ++ "y"} z"' '/- outer /- inner -/ still -/' 'meta def helper : Nat := 0' \
  >"$module"
expect_clean "WantedExt module with a meta definition after an interpolated string and a nested comment"
printf '%s\n' 'module' '' '#eval "unterminated' >"$module"
expect_report "WantedExt module with an unterminated string" 'could not be read'
rm "$module" "$holder"

# The findings fail the check once FAIL_CLOSED is set; until then each is listed and the check passes.
printf '%s\n' 'module' '' 'public import MathlibExt.Basic' >"$module"
printf '%s\n' 'module' '' 'import Batteries.Util.ProofWanted' '' 'theorem_wanted Foo.bar : 1 = 1' >"$wanted"
printf '%s\n' 'module' '' 'theorem Foo.bar : 1 = 1 := rfl' >"$proved"
expect_report "two findings at once" 'library/WantedExt/Forwarding.lean' \
  'Foo.bar: wanted at library/WantedExt/Target.lean:5; proved at library/MathlibExt/Proved.lean:3' \
  'report-only \[wanted modules\]: 2 finding'
set_fail_closed True
expect_failure "WantedExt module that declares nothing, failing closed" 'FAIL \[wanted modules\]: 1 WantedExt module'
rm "$module"
expect_failure "theorem_wanted proved under its full name, failing closed" 'FAIL \[wanted modules\]: 1 theorem_wanted'
printf '%s\n' 'module' '' '#eval "unterminated' >"$module"
expect_failure "WantedExt module with an unterminated string, failing closed" 'could not be read'
set_fail_closed False
rm "$module" "$wanted" "$proved"

# A declaration after `open … in` or `omit … in` on its line counts, and a file that is not UTF-8 is listed.
printf '%s\n' 'module' '' 'import Batteries.Util.ProofWanted' '' 'open Nat in theorem_wanted A.c : 1 = 1' >"$wanted"
printf '%s\n' 'module' '' 'namespace A' 'omit x in theorem c : 1 = 1 := rfl' 'end A' >"$proved"
expect_report "theorem_wanted proved by a theorem after omit … in" \
  'A.c: wanted at library/WantedExt/Target.lean:5; proved at library/MathlibExt/Proved.lean:4' 'report-only \[wanted modules\]: 1 finding'
printf 'module\n\377\n' >"$proved"
printf 'module\n\376\n' >"$module"
expect_report "files that are not UTF-8" 'library/MathlibExt/Proved.lean: not UTF-8' 'library/WantedExt/Forwarding.lean: not UTF-8' \
  '0 finding(s) and 2 unreadable file(s)'
set_fail_closed True
expect_failure "a file that is not UTF-8, failing closed" 'library/MathlibExt/Proved.lean: not UTF-8'
set_fail_closed False
rm "$module" "$wanted" "$proved"

# An older PR may add a standalone model that imports nothing from the old tree.
for roots in library/MathlibExt:library/Domains library/tests/MathlibExtTest:library/tests/DomainsTest; do
  old="${roots%:*}/Transport/NewArea"
  new="${roots#*:}/Transport/NewArea"
  mkdir -p "$TMP_ROOT/repo/$old" "$TMP_ROOT/repo/$new"
  touch "$TMP_ROOT/repo/$old/NewModel.lean"
  expect_failure "addition to a migrated subject" "move $old/NewModel.lean to $new/NewModel.lean"
  mv "$TMP_ROOT/repo/$old/NewModel.lean" "$TMP_ROOT/repo/$new/"
  expect_pass "addition at the new path"
done

# The fixture runs preflight without recursively running this test suite.
cp "$REPO_ROOT/scripts/check.sh" "$TMP_ROOT/repo/scripts/"
cp "$REPO_ROOT/scripts/checks/"{check_diagnostics.sh,check_declaration_collisions.sh,check_declaration_collisions.lean,check_declaration_collisions_bounded.lean,list_v2_modules.sh} \
  "$TMP_ROOT/repo/scripts/checks/"
mkdir -p "$TMP_ROOT/repo/docs/contributing"
touch "$TMP_ROOT/repo/"{lean-toolchain,README.md,docs/contributing/reviewing.md}
touch "$TMP_ROOT/repo/scripts/check_copyright.py" "$TMP_ROOT/repo/scripts/checks/check_quoted_passages.py" \
  "$TMP_ROOT/repo/scripts/checks/import_policy.py"
touch "$TMP_ROOT/repo/scripts/checks/check_open_conjectures_provenance.py" "$TMP_ROOT/repo/library/OpenConjectures/provenance.json"
printf '#!/usr/bin/env bash\nexit 0\n' >"$TMP_ROOT/repo/scripts/test_scripts.sh"
chmod +x "$TMP_ROOT/repo/scripts/test_scripts.sh"
# LC_ALL=C keeps bash's syntax-error messages untranslated for the greps below.
run_preflight() {
  LC_ALL=C "$TMP_ROOT/repo/scripts/check.sh" preflight \
    >"$TMP_ROOT/output.log" 2>&1
}
if ! run_preflight; then
  cat "$TMP_ROOT/output.log" >&2
  fail "preflight failed with valid shell scripts"
fi
checker="$TMP_ROOT/repo/scripts/checks/check_open_conjectures_provenance.py"
printf '%s\n' 'raise SystemExit("unreviewed conjecture fixture")' >"$checker"
if run_preflight; then
  fail "preflight ignored a failed OpenConjectures source check"
fi
grep -Fxq 'unreviewed conjecture fixture' "$TMP_ROOT/output.log" || fail "preflight did not run the source checker"
: >"$checker"
printf '\nif then\n' >>"$TMP_ROOT/repo/scripts/checks/check_diagnostics.sh"
if run_preflight; then
  fail "preflight did not detect a syntax error in check_diagnostics.sh"
fi
grep -q 'check_diagnostics.sh:.*syntax error' "$TMP_ROOT/output.log" || {
  cat "$TMP_ROOT/output.log" >&2
  fail "preflight reported the wrong shell syntax diagnostic"
}
# A script added to scripts/ is checked without being listed anywhere.
cp "$REPO_ROOT/scripts/checks/check_diagnostics.sh" "$TMP_ROOT/repo/scripts/checks/"
printf 'if then\n' >"$TMP_ROOT/repo/scripts/new_check.sh"
if run_preflight; then
  fail "preflight did not detect a syntax error in a new script"
fi
grep -q 'new_check.sh:.*syntax error' "$TMP_ROOT/output.log" || {
  cat "$TMP_ROOT/output.log" >&2
  fail "preflight reported the wrong diagnostic for a new script"
}

PHYSLIB_SOURCE='git = "https://github.com/leanprover-community/physlib"'
PHYSLIB_REV="$(python3 - "$REPO_ROOT/lakefile.toml" <<'PY'
import sys
import tomllib

with open(sys.argv[1], "rb") as source:
    config = tomllib.load(source)
print(next(dep["rev"] for dep in config["require"] if dep["name"] == "Physlib"))
PY
)"

reset_fixture
replace_once "$PHYSLIB_SOURCE" 'git = "https://github.com/example/physlib"'
expect_failure "Physlib requirement with wrong repository" 'build surface'

reset_fixture
replace_once "$PHYSLIB_SOURCE" 'scope = "leanprover-community"'
expect_failure "scoped Physlib requirement" 'build surface'

reset_fixture
replace_once "$PHYSLIB_SOURCE" "$PHYSLIB_SOURCE"$'\nscope = "leanprover-community"'
expect_failure "Physlib requirement with both git and scope" 'build surface'

reset_fixture
replace_once "$PHYSLIB_SOURCE"$'\n'"rev = \"$PHYSLIB_REV\"" "$PHYSLIB_SOURCE"$'\nrev = "main"'
expect_failure "unpinned Physlib requirement" 'build surface'

reset_fixture
replace_once "$PHYSLIB_SOURCE" 'path = "v1"'
expect_failure "redirected Physlib requirement" 'build surface'

for field in url scope rev subDir; do
  reset_fixture
  python3 - "$TMP_ROOT/repo/lake-manifest.json" "$field" <<'PY'
import json
import sys
from pathlib import Path

path = Path(sys.argv[1])
field = sys.argv[2]
manifest = json.loads(path.read_text())
physlib = next(package for package in manifest["packages"] if package["name"] == "Physlib")
value = {
    "url": "https://github.com/example/physlib",
    "scope": "leanprover-community",
    "rev": "main",
    "subDir": "v1",
}[field]
assert physlib[field] != value
physlib[field] = value
path.write_text(json.dumps(manifest))
PY
  expect_failure "Physlib manifest with altered $field" 'build surface'
done

reset_fixture
if ! (cd "$TMP_ROOT/repo" && python3 scripts/check_lake_surface.py) \
  >"$TMP_ROOT/output.log" 2>&1; then
  cat "$TMP_ROOT/output.log" >&2
  fail "valid manifest before duplicate-package check failed"
fi
python3 - "$TMP_ROOT/repo/lake-manifest.json" <<'PY'
import copy
import json
import sys
from pathlib import Path

path = Path(sys.argv[1])
manifest = json.loads(path.read_text())
packages = manifest["packages"]
names = [package["name"] for package in packages]
assert len(names) == len(set(names))
original = copy.deepcopy(packages)
duplicate = copy.deepcopy(next(package for package in packages if package["name"] == "aesop"))
packages.append(duplicate)
assert packages[:-1] == original
assert set(package["name"] for package in packages) == set(names)
assert len(packages) == len(original) + 1
path.write_text(json.dumps(manifest))
PY
status=0
(cd "$TMP_ROOT/repo" && python3 scripts/check_lake_surface.py) \
  >"$TMP_ROOT/output.log" 2>&1 || status=$?
[[ "$status" -eq 1 ]] || fail "duplicate manifest package returned $status instead of 1"
grep -Fxq 'FAIL [build surface]: root manifest dependency set does not match pinned dependencies' \
  "$TMP_ROOT/output.log" || fail "duplicate manifest package reported the wrong failure"
if grep -Fq 'ok [build surface]:' "$TMP_ROOT/output.log"; then
  fail "duplicate manifest package also reported success"
fi

reset_fixture
printf '%s\n' '@[default_target] lean_exe Archive where' '  root := `v1.Archived' \
  >"$TMP_ROOT/repo/lakefile.lean"
expect_failure "archived Lean lakefile target" 'build surface'

reset_fixture
python3 - "$TMP_ROOT/repo/lake-manifest.json" <<'PY'
import json
import sys

path = sys.argv[1]
with open(path) as source:
    manifest = json.load(source)
mathlib = next(
    package for package in manifest["packages"] if package["name"] == "mathlib"
)
mathlib.clear()
mathlib.update({
    "type": "path",
    "name": "mathlib",
    "scope": "leanprover-community",
    "dir": "v1",
    "manifestFile": "lake-manifest.json",
    "inherited": False,
    "configFile": "lakefile.toml",
})
with open(path, "w") as output:
    json.dump(manifest, output)
PY
expect_failure "archived manifest dependency" 'build surface'

reset_fixture
replace_once \
  'defaultTargets = ["MathlibExt", "CSLibExt", "PhyslibExt", "Domains", "WantedExt"]' \
  'defaultTargets = ["v1"]'
expect_failure "archived default target" 'build surface'

reset_fixture
replace_once 'testDriver = "MathlibExtTest"' 'testDriver = "v1"'
expect_failure "archived test driver" 'build surface'

reset_fixture
replace_once 'globs = ["MathlibExt.+"]' 'globs = ["v1.+"]'
expect_failure "archived library glob" 'build surface'

# Each library keeps its own srcDir line; these replace WantedExt's.
reset_fixture
replace_once $'name = "WantedExt"\nsrcDir = "library"' $'name = "WantedExt"\nsrcDir = "v1"'
expect_failure "archived library source directory" 'WantedExt must keep its sources in library/WantedExt'

reset_fixture
replace_once $'name = "WantedExt"\nsrcDir = "library"' $'name = "WantedExt"\n"srcDir" = "v1"'
expect_failure "quoted archived library source directory" 'WantedExt must keep its sources in library/WantedExt'

reset_fixture
replace_once $'name = "WantedExt"\nsrcDir = "library"' $'name = "WantedExt"\n"src\\u0044ir" = "v1"'
expect_failure "escaped archived library source directory" 'WantedExt must keep its sources in library/WantedExt'

reset_fixture
replace_once $'name = "WantedExt"\nsrcDir = "library"' $'name = "WantedExt"'
expect_failure "library without a source directory" 'WantedExt must keep its sources in library/WantedExt'

reset_fixture
replace_once $'name = "MathlibExt"\nsrcDir = "library"' $'name = "MathlibExt"\nsrcDir = "library/tests"'
expect_failure "library in the test libraries' folder" 'MathlibExt must keep its sources in library/MathlibExt'

reset_fixture
replace_once $'name = "MathlibExtTest"\nsrcDir = "library/tests"' $'name = "MathlibExtTest"\nsrcDir = "library"'
expect_failure "test library outside library/tests" 'MathlibExtTest must keep its sources in library/tests/MathlibExtTest'

# The libraries' folders are under library/, and no Lean file is anywhere else under it, nor under
# publications/ or verified-software/, which no library holds yet.
reset_fixture
mkdir "$TMP_ROOT/repo/MathlibExt"
expect_failure "library folder at the repository root" 'MathlibExt/ is at the repository root'

for stray in library/Other/Stray.lean library/MathlibExtTest/Misplaced.lean library/tests/MathlibExt/Misplaced.lean \
  publications/paper/Main.lean verified-software/program/Proof.lean; do
  reset_fixture
  mkdir -p "$TMP_ROOT/repo/$(dirname "$stray")"
  touch "$TMP_ROOT/repo/$stray"
  expect_failure "Lean file at $stray" "  $stray"
done

reset_fixture
mkdir -p "$TMP_ROOT/repo/publications/paper"
touch "$TMP_ROOT/repo/publications/README.md" "$TMP_ROOT/repo/publications/paper/paper.yaml"
expect_pass "publications without Lean"

for folder in publications verified-software; do
  reset_fixture
  mkdir -p "$TMP_ROOT/$folder-elsewhere/paper"
  touch "$TMP_ROOT/$folder-elsewhere/paper/Main.lean"
  ln -s "$TMP_ROOT/$folder-elsewhere" "$TMP_ROOT/repo/$folder"
  expect_failure "symlinked $folder" "$folder is a symbolic link"
  rm -rf "$TMP_ROOT/$folder-elsewhere"
done

reset_fixture
mv "$TMP_ROOT/repo/library/tests" "$TMP_ROOT/tests-elsewhere"
ln -s "$TMP_ROOT/tests-elsewhere" "$TMP_ROOT/repo/library/tests"
expect_failure "symlinked test libraries' folder" 'library/tests is a symbolic link'
rm -rf "$TMP_ROOT/tests-elsewhere"

reset_fixture
printf '%s\n' "'roots' = ['v1']" >>"$TMP_ROOT/repo/lakefile.toml"
expect_failure "quoted archived library roots" 'build surface'

reset_fixture
printf '%s\n' '[[require]]' 'name = "archive"' 'path = "v1"' \
  >>"$TMP_ROOT/repo/lakefile.toml"
expect_failure "archived local requirement" 'build surface'

reset_fixture
printf '%s\n' '[[require]]' 'name = "archive"' 'path = "././v1/dependency"' \
  >>"$TMP_ROOT/repo/lakefile.toml"
expect_failure "nested archived local requirement" 'build surface'

reset_fixture
printf '%s\n' '[[require]]' 'name = "archive"' '"path" = "v1/dependency"' \
  >>"$TMP_ROOT/repo/lakefile.toml"
expect_failure "quoted archived local requirement" 'build surface'

reset_fixture
printf '%s\n' \
  '[[require]]' \
  'name = "archive"' \
  'source = { type = "path", dir = "v1" }' \
  >>"$TMP_ROOT/repo/lakefile.toml"
expect_failure "archived source-table requirement" 'build surface'

reset_fixture
printf '%s\n' '[[ "lean_lib" ]]' 'name = "Archive"' 'globs = ["v1.+"]' \
  >>"$TMP_ROOT/repo/lakefile.toml"
expect_failure "quoted archived library table" 'build surface'

reset_fixture
printf '%s\n' \
  'needs = ["Archive"]' \
  '[[lean_exe]]' \
  'name = "Archive"' \
  'root = "v1.Archived"' \
  >>"$TMP_ROOT/repo/lakefile.toml"
expect_failure "archived dependency target" 'build surface'

reset_fixture
printf '%s\n' '[[lean_lib]]' 'name = "Undocumented"' >>"$TMP_ROOT/repo/lakefile.toml"
expect_failure "library without policy" 'do not match policy'

reset_fixture
printf '%s\n' 'axiom hidden : Prop' >"$TMP_ROOT/linked.lean"
ln -s "$TMP_ROOT/linked.lean" "$TMP_ROOT/repo/library/MathlibExt/Linked.lean"
expect_failure "symlinked Lean source" 'symlinked paths'

reset_fixture
ln -s "$TMP_ROOT/linked.lean" "$TMP_ROOT/repo/library/CSLibExt/Linked.lean"
expect_failure "symlinked CSLibExt source" 'symlinked paths'

reset_fixture
ln -s "$TMP_ROOT/linked.lean" "$TMP_ROOT/repo/library/tests/CSLibExtTest/Linked.lean"
expect_failure "symlinked CSLibExtTest source" 'symlinked paths'

reset_fixture
ln -s "$TMP_ROOT/linked.lean" "$TMP_ROOT/repo/library/PhyslibExt/Linked.lean"
expect_failure "symlinked PhyslibExt source" 'symlinked paths'

# OpenConjectures and its test library are declared and audited, but OpenConjectures is no default
# target: the graph, the wiki and the Autoform index never read it.
for library in OpenConjectures OpenConjecturesTest; do
  reset_fixture
  ln -s "$TMP_ROOT/linked.lean" "$TMP_ROOT/repo/$(src "$library")/Linked.lean"
  expect_failure "symlinked $library source" 'symlinked paths'
done

reset_fixture
python3 - "$TMP_ROOT/repo/lakefile.toml" <<'PY'
import sys
from pathlib import Path

path = Path(sys.argv[1])
marker = "\n# Tests and diagnostics for OpenConjectures.\n"
source = path.read_text()
if source.count(marker) != 1 or source.count("[[lean_lib]]") != source.split(marker)[0].count("[[lean_lib]]") + 1:
    raise SystemExit("expected OpenConjecturesTest to be the last library")
path.write_text(source.split(marker)[0] + "\n")
PY
expect_failure "undeclared OpenConjecturesTest library" 'build surface'

reset_fixture
replace_once '"Domains", "WantedExt"]' '"Domains", "WantedExt", "OpenConjectures"]'
expect_failure "OpenConjectures as a default target" 'build surface'

reset_fixture
replace_once 'globs = ["OpenConjectures.+"]' 'globs = ["OpenConjectures.+", "OpenConjecturesTest.+"]'
expect_failure "OpenConjectures glob over its test library" 'build surface'

FAKE_BIN="$TMP_ROOT/bin"
FAKE_LAKE_LOG="$TMP_ROOT/lake.log"
mkdir -p "$FAKE_BIN"
cat >"$FAKE_BIN/lake" <<'SH'
#!/usr/bin/env bash
printf '%s\n' "$*" >>"$FAKE_LAKE_LOG"
if [[ "${1:-}" == "env" && "${2:-}" == "lean" ]]; then
  cp "${@: -1}" "$FAKE_LEAN_INPUT"
elif [[ "${1:-}" == "env" && $# -gt 1 ]]; then
  # Any other command runs in the workspace environment, whose Lean is the fake one.
  shift
  LEAN="$FAKE_BIN/fake-lean" exec "$@"
fi
printf '%s\n' "${FAKE_LAKE_OUTPUT:-Build completed successfully.}"
exit "${FAKE_LAKE_STATUS:-0}"
SH
cat >"$FAKE_BIN/fake-lean" <<'SH'
#!/usr/bin/env bash
printf 'lean %s\n' "$*" >>"$FAKE_LAKE_LOG"
cp "${@: -1}" "$FAKE_LEAN_INPUT"
exit "${FAKE_LAKE_STATUS:-0}"
SH
chmod +x "$FAKE_BIN/lake" "$FAKE_BIN/fake-lean"
FAKE_LEAN_INPUT="$TMP_ROOT/lean-input.lean"
export FAKE_BIN FAKE_LAKE_LOG FAKE_LEAN_INPUT
# The collision check raises the memory-map limit on GitHub Actions. These read the limit as
# $FAKE_MAP_COUNT gives it (1048576 by default, empty for an unreadable one) until a write sets
# it in $FAKE_MAP_COUNT_FILE, and log what sudo is asked to run; $FAKE_SUDO_STATUS makes sudo fail.
cat >"$FAKE_BIN/sysctl" <<'SH'
#!/usr/bin/env bash
if [[ "$*" == "-n vm.max_map_count" ]]; then
  if [[ -f "$FAKE_MAP_COUNT_FILE" ]]; then
    cat "$FAKE_MAP_COUNT_FILE"
  else
    [[ -n "${FAKE_MAP_COUNT-1048576}" ]] || exit 1
    printf '%s\n' "${FAKE_MAP_COUNT-1048576}"
  fi
elif [[ "${1:-}" == -q && "${2:-}" == -w && "${3:-}" == vm.max_map_count=* ]]; then
  printf '%s\n' "${3#vm.max_map_count=}" >"$FAKE_MAP_COUNT_FILE"
fi
SH
cat >"$FAKE_BIN/sudo" <<'SH'
#!/usr/bin/env bash
printf '%s\n' "$*" >>"$FAKE_SUDO_LOG"
if [[ "${FAKE_SUDO_STATUS:-0}" != 0 ]]; then
  echo "sudo: a password is required" >&2
  exit "$FAKE_SUDO_STATUS"
fi
[[ "${1:-}" == -n ]] && shift
exec "$@"
SH
chmod +x "$FAKE_BIN/sysctl" "$FAKE_BIN/sudo"
FAKE_SUDO_LOG="$TMP_ROOT/sudo.log"
FAKE_MAP_COUNT_FILE="$TMP_ROOT/max_map_count"
export FAKE_SUDO_LOG FAKE_MAP_COUNT_FILE

if ! PATH="$FAKE_BIN:$PATH" "$REPO_ROOT/scripts/checks/check_diagnostics.sh" \
  >"$TMP_ROOT/output.log" 2>&1; then
  cat "$TMP_ROOT/output.log" >&2
  fail "clean compiler diagnostics failed"
fi
grep -qx 'build MathlibExt CSLibExt PhyslibExt Domains WantedExt OpenConjectures MathlibExtTest CSLibExtTest PhyslibExtTest DomainsTest OpenConjecturesTest' "$FAKE_LAKE_LOG" ||
  fail "compiler diagnostics built the wrong targets"
[[ "$(wc -l <"$FAKE_LAKE_LOG")" -eq 1 ]] ||
  fail "compiler diagnostics invoked Lake more than once"
grep -q 'Build completed successfully' "$TMP_ROOT/output.log" ||
  fail "compiler diagnostics hid live build output"

if env PATH="$FAKE_BIN:$PATH" FAKE_LAKE_STATUS=17 \
  "$REPO_ROOT/scripts/checks/check_diagnostics.sh" >"$TMP_ROOT/output.log" 2>&1; then
  fail "failed Lake build unexpectedly passed"
fi
grep -q 'FAIL \[build\]' "$TMP_ROOT/output.log" ||
  fail "failed Lake build produced the wrong diagnostic"

if env PATH="$FAKE_BIN:$PATH" \
  FAKE_LAKE_OUTPUT="warning: library/MathlibExt/Bad.lean:1:1: declaration uses 'sorry'" \
  "$REPO_ROOT/scripts/checks/check_diagnostics.sh" >"$TMP_ROOT/output.log" 2>&1; then
  fail "sorry diagnostic unexpectedly passed"
fi
grep -q 'forbidden compiler diagnostic' "$TMP_ROOT/output.log" ||
  fail "sorry diagnostic produced the wrong failure"

if env PATH="$FAKE_BIN:$PATH" \
  FAKE_LAKE_OUTPUT='warning: Using `native_decide` is not allowed in mathlib' \
  "$REPO_ROOT/scripts/checks/check_diagnostics.sh" >"$TMP_ROOT/output.log" 2>&1; then
  fail "native_decide diagnostic unexpectedly passed"
fi
grep -q 'forbidden compiler diagnostic' "$TMP_ROOT/output.log" ||
  fail "native_decide diagnostic produced the wrong failure"

reset_fixture
for library in CSLibExt CSLibExtTest MathlibExt MathlibExtTest PhyslibExt PhyslibExtTest Domains DomainsTest WantedExt \
  OpenConjectures OpenConjecturesTest; do
  printf '%s\n' 'def sentinel : Nat := 1' \
    >"$TMP_ROOT/repo/$(src "$library")/Sentinel.lean"
done
: >"$FAKE_LAKE_LOG"
if ! PATH="$FAKE_BIN:$PATH" "$TMP_ROOT/repo/scripts/checks/check_axioms.sh" \
  >"$TMP_ROOT/output.log" 2>&1; then
  cat "$TMP_ROOT/output.log" >&2
  fail "scoped axiom input failed"
fi
for module in \
  CSLibExt.Sentinel CSLibExtTest.Sentinel \
  MathlibExt.Sentinel MathlibExtTest.Sentinel \
  PhyslibExt.Sentinel PhyslibExtTest.Sentinel Domains.Sentinel DomainsTest.Sentinel WantedExt.Sentinel \
  OpenConjectures.Sentinel OpenConjecturesTest.Sentinel; do
  grep -qx "import $module" "$FAKE_LEAN_INPUT" ||
    fail "axiom input omitted $module"
done
if grep -q '^import v1\.' "$FAKE_LEAN_INPUT"; then
  fail "axiom input included archived v1 source"
fi

# A pull request audits only the modules whose .olean is missing, new,
# rewritten or not audited at the restored commit, and only under its policy.
OLEANS="$TMP_ROOT/repo/.lake/build/lib/lean"
for library in CSLibExt CSLibExtTest MathlibExt MathlibExtTest PhyslibExt PhyslibExtTest Domains DomainsTest WantedExt \
  OpenConjectures OpenConjecturesTest; do
  mkdir -p "$OLEANS/$library" && : >"$OLEANS/$library/Sentinel.olean"
done
# The restored commit has no WantedExt.Sentinel, which left a stale .olean.
git -C "$TMP_ROOT/repo" init -q && git -C "$TMP_ROOT/repo" add scripts \
  library/CSLibExt library/tests/CSLibExtTest library/MathlibExt library/tests/MathlibExtTest library/PhyslibExt library/tests/PhyslibExtTest library/Domains library/tests/DomainsTest \
  library/OpenConjectures library/tests/OpenConjecturesTest &&
  git -C "$TMP_ROOT/repo" -c user.name=t -c user.email=t@t commit -qm restored
python3 "$TMP_ROOT/repo/scripts/checks/audit_rebuilt_modules.py" record "$TMP_ROOT/restored.json" HEAD
printf 'x' >"$OLEANS/MathlibExt/Sentinel.olean"
rm "$OLEANS/DomainsTest/Sentinel.olean"
if ! env PATH="$FAKE_BIN:$PATH" ATLAS_AUDIT_RESTORED="$TMP_ROOT/restored.json" \
  "$TMP_ROOT/repo/scripts/checks/check_axioms.sh" >"$TMP_ROOT/output.log" 2>&1; then
  cat "$TMP_ROOT/output.log" >&2
  fail "scoped compiled audit failed"
fi
grep -q 'compiled audit: 3 modules rebuilt since the restored build, 3 with their importers, 11 modules in their batches' \
  "$TMP_ROOT/output.log" || fail "scoped compiled audit found the wrong rebuilt modules"
[[ "$(grep -c -x 'import [A-Za-z]*\.Sentinel' "$FAKE_LEAN_INPUT")" == 11 ]] ||
  fail "scoped compiled audit did not run the whole batch"
PYTHONPATH="$TMP_ROOT/repo/scripts/checks" python3 -c '
import audit_rebuilt_modules as scoped
assert scoped.batches_with(list("abcde"), {"d"}, 2) == list("cd")
assert scoped.batches_with(list("abcde"), {"a", "e"}, 2) == list("abe")
assert scoped.batches_with(list("abcde"), set(), 2) == []' || fail "scoped compiled audit chose the wrong batches"
mkdir -p "$TMP_ROOT/graph/library/MathlibExt" "$TMP_ROOT/graph/library/WantedExt"
printf 'module\n' >"$TMP_ROOT/graph/library/MathlibExt/A.lean"
printf 'module\nimport MathlibExt.A\n' >"$TMP_ROOT/graph/library/MathlibExt/B.lean"
printf 'module\npublic import\n  MathlibExt.B--note\n' >"$TMP_ROOT/graph/library/WantedExt/C.lean"
printf 'module\nimport MathlibExt.D\n' >"$TMP_ROOT/graph/library/WantedExt/E.lean"
printf 'module\nimport «WantedExt».C\n' >"$TMP_ROOT/graph/library/WantedExt/F.lean"
printf 'module\nimport /- a /- nested -/ note -/ WantedExt.F -- why\n' >"$TMP_ROOT/graph/library/WantedExt/G.lean"
PYTHONPATH="$TMP_ROOT/repo/scripts/checks" python3 -c '
import sys; from pathlib import Path
import audit_rebuilt_modules as scoped
assert scoped.importers(Path(sys.argv[1]), {"MathlibExt.A"}) == {"MathlibExt.A", "MathlibExt.B", "WantedExt.C", "WantedExt.F", "WantedExt.G"}
assert scoped.importers(Path(sys.argv[1]), set()) == set()' "$TMP_ROOT/graph" ||
  fail "scoped compiled audit missed an importer"
: >"$OLEANS/DomainsTest/Sentinel.olean"
git -C "$TMP_ROOT/repo" add library/WantedExt && git -C "$TMP_ROOT/repo" -c user.name=t -c user.email=t@t commit -qm audited
python3 "$TMP_ROOT/repo/scripts/checks/audit_rebuilt_modules.py" record "$TMP_ROOT/restored.json" HEAD
: >"$FAKE_LAKE_LOG"
if ! env PATH="$FAKE_BIN:$PATH" ATLAS_AUDIT_RESTORED="$TMP_ROOT/restored.json" \
  "$TMP_ROOT/repo/scripts/checks/check_axioms.sh" >"$TMP_ROOT/output.log" 2>&1 || [[ -s "$FAKE_LAKE_LOG" ]]; then
  fail "scoped compiled audit of an unchanged build ran Lean or failed"
fi
for policy in audit_compiled_modules.py check_axioms.lean audit_rebuilt_modules.py; do
  cp "$TMP_ROOT/repo/scripts/checks/$policy" "$TMP_ROOT/$policy"
  printf '\n' >>"$TMP_ROOT/repo/scripts/checks/$policy"
  if python3 "$TMP_ROOT/repo/scripts/checks/audit_rebuilt_modules.py" record "$TMP_ROOT/changed.json" HEAD \
    >/dev/null || [[ -e "$TMP_ROOT/changed.json" ]]; then
    fail "a restored build audited under another $policy was recorded"
  fi
  cp "$TMP_ROOT/$policy" "$TMP_ROOT/repo/scripts/checks/$policy"
done

# The cases below test the full import that pushes to main and local runs make: pin it,
# since the script imports in parts when GITHUB_EVENT_NAME is a pull request or a merge
# group, and a CI run's own event would otherwise reach it.
export ATLAS_DECLARATION_COLLISIONS=full

# Declaration collisions: every tracked module of the audited libraries, and nothing
# else, is imported into one environment; a module without its .olean, or a failing
# `git ls-files`, fails before Lean runs; and the module list is the one the wiki's
# dependency dump imports, extended to the libraries the compiled audit checks.
reset_fixture
cp "$REPO_ROOT/scripts/checks/"{check_declaration_collisions.sh,list_v2_modules.sh} "$TMP_ROOT/repo/scripts/checks/"
for library in CSLibExt CSLibExtTest MathlibExt MathlibExtTest PhyslibExt PhyslibExtTest Domains DomainsTest WantedExt \
  OpenConjectures OpenConjecturesTest; do
  mkdir -p "$TMP_ROOT/repo/$(src "$library")/Nested" "$TMP_ROOT/repo/.lake/build/lib/lean/$library/Nested"
  printf '%s\n' 'def sentinel : Nat := 1' >"$TMP_ROOT/repo/$(src "$library")/Nested/Sentinel.lean"
  : >"$TMP_ROOT/repo/.lake/build/lib/lean/$library/Nested/Sentinel.olean"
done
git -C "$TMP_ROOT/repo" init -q
git -C "$TMP_ROOT/repo" add library/CSLibExt library/tests/CSLibExtTest library/MathlibExt library/tests/MathlibExtTest library/PhyslibExt library/tests/PhyslibExtTest library/Domains library/tests/DomainsTest library/WantedExt \
  library/OpenConjectures library/tests/OpenConjecturesTest v1
# A non-ASCII path is read literally, not as Git's quoted form.
printf '%s\n' 'def accented : Nat := 1' >"$TMP_ROOT/repo/library/MathlibExt/Nested/Étale.lean"
: >"$TMP_ROOT/repo/.lake/build/lib/lean/MathlibExt/Nested/Étale.olean"
git -C "$TMP_ROOT/repo" add library/MathlibExt/Nested/Étale.lean
# The compiled audit imports untracked sources too, so the check refuses to leave one out.
printf '%s\n' 'def untracked : Nat := 1' >"$TMP_ROOT/repo/library/MathlibExt/Untracked.lean"
: >"$FAKE_LAKE_LOG"
if PATH="$FAKE_BIN:$PATH" "$TMP_ROOT/repo/scripts/checks/check_declaration_collisions.sh" \
  >"$TMP_ROOT/output.log" 2>&1; then
  fail "collision check passed with an untracked audited source"
fi
grep -qF 'FAIL [declaration collisions]: library/MathlibExt/Untracked.lean is not tracked by Git, but the compiled audit reads it; add it, or remove it.' \
  "$TMP_ROOT/output.log" ||
  { cat "$TMP_ROOT/output.log" >&2; fail "collision check reported an untracked source wrongly"; }
[[ ! -s "$FAKE_LAKE_LOG" ]] || fail "collision check ran Lean without an untracked source"
rm "$TMP_ROOT/repo/library/MathlibExt/Untracked.lean"
if ! PATH="$FAKE_BIN:$PATH" "$TMP_ROOT/repo/scripts/checks/check_declaration_collisions.sh" \
  >"$TMP_ROOT/output.log" 2>&1; then
  cat "$TMP_ROOT/output.log" >&2
  fail "collision check failed on distinct modules"
fi
grep -Eqx 'env lean --run scripts/checks/check_declaration_collisions\.lean .+' "$FAKE_LAKE_LOG" ||
  fail "collision check did not run its Lean checker"
printf '%s\n' CSLibExt.Nested.Sentinel CSLibExtTest.Nested.Sentinel Domains.Nested.Sentinel \
  DomainsTest.Nested.Sentinel MathlibExt.Nested.Sentinel MathlibExt.Nested.Étale \
  MathlibExtTest.Nested.Sentinel PhyslibExt.Nested.Sentinel PhyslibExtTest.Nested.Sentinel \
  WantedExt.Nested.Sentinel OpenConjectures.Nested.Sentinel OpenConjecturesTest.Nested.Sentinel |
  LC_ALL=C sort >"$TMP_ROOT/expected-modules"
LC_ALL=C sort "$FAKE_LEAN_INPUT" | diff -u "$TMP_ROOT/expected-modules" - >&2 ||
  fail "collision check imported the wrong modules"
# On GitHub Actions the check raises a memory-map limit below 1,048,576 to that before Lean
# runs, and says so with both values; elsewhere, or with a limit that high, it changes nothing.
# When it cannot read or raise the limit, it warns and runs the check anyway, which then passes
# or fails as Lean does.
map_count_run() {
  local actions="$1" limit="$2" sudo_status="$3" lake_status="${4:-0}"
  : >"$FAKE_LAKE_LOG"
  : >"$FAKE_SUDO_LOG"
  rm -f "$FAKE_MAP_COUNT_FILE"
  local -a setting=(GITHUB_ACTIONS="$actions")
  [[ "$actions" != unset ]] || setting=(-u GITHUB_ACTIONS)
  map_count_status=0
  env "${setting[@]}" FAKE_MAP_COUNT="$limit" FAKE_SUDO_STATUS="$sudo_status" \
    FAKE_LAKE_STATUS="$lake_status" PATH="$FAKE_BIN:$PATH" \
    "$TMP_ROOT/repo/scripts/checks/check_declaration_collisions.sh" >"$TMP_ROOT/output.log" 2>&1 ||
    map_count_status=$?
  grep -Eqx 'env lean --run scripts/checks/check_declaration_collisions\.lean .+' "$FAKE_LAKE_LOG" ||
    fail "collision check did not run its Lean checker with GITHUB_ACTIONS=$actions and a memory-map limit of '$limit'"
  if [[ "$lake_status" == 0 && "$map_count_status" != 0 ]]; then
    cat "$TMP_ROOT/output.log" >&2
    fail "collision check failed with GITHUB_ACTIONS=$actions and a memory-map limit of '$limit'"
  fi
}
for limit in 65530 262144 1048575; do
  map_count_run true "$limit" 0
  [[ "$(cat "$FAKE_SUDO_LOG")" == "-n sysctl -q -w vm.max_map_count=1048576" ]] ||
    fail "collision check did not raise a memory-map limit of $limit on GitHub Actions"
  grep -qxF "note [declaration collisions]: raised vm.max_map_count from $limit to 1048576" \
    "$TMP_ROOT/output.log" || { cat "$TMP_ROOT/output.log" >&2; fail "collision check did not report raising a memory-map limit of $limit"; }
  ! grep -q 'warning \[declaration collisions\]' "$TMP_ROOT/output.log" ||
    fail "collision check warned after raising a memory-map limit of $limit"
done
for limit in 1048576 2097152; do
  map_count_run true "$limit" 0
  [[ ! -s "$FAKE_SUDO_LOG" ]] || fail "collision check changed a memory-map limit of $limit"
  ! grep -q 'vm.max_map_count' "$TMP_ROOT/output.log" ||
    fail "collision check reported a memory-map limit of $limit it left alone"
done
for actions in unset "" false; do
  map_count_run "$actions" 262144 0
  [[ ! -s "$FAKE_SUDO_LOG" ]] ||
    fail "collision check changed the memory-map limit with GITHUB_ACTIONS=$actions"
done
map_count_run true 262144 1
[[ -s "$FAKE_SUDO_LOG" ]] || fail "collision check did not try to raise a memory-map limit of 262144"
grep -qF 'warning [declaration collisions]: could not raise vm.max_map_count from 262144' \
  "$TMP_ROOT/output.log" || fail "collision check did not warn when it could not raise the memory-map limit"
map_count_run true "" 0
[[ ! -s "$FAKE_SUDO_LOG" ]] || fail "collision check ran sudo with an unreadable memory-map limit"
grep -qF 'warning [declaration collisions]: could not read vm.max_map_count' "$TMP_ROOT/output.log" ||
  fail "collision check did not warn when it could not read the memory-map limit"
# Raising the limit, or failing to, leaves the check's own failure its result.
for sudo_status in 0 1; do
  map_count_run true 262144 "$sudo_status" 1
  [[ "$map_count_status" != 0 ]] ||
    fail "collision check passed a failing Lean run after trying to raise the memory-map limit"
done
# Pathspec settings in the caller's environment do not change which sources are listed. An
# index entry under a library name in another case would match only case-insensitively.
blob="$(git -C "$TMP_ROOT/repo" hash-object -w library/MathlibExt/Nested/Sentinel.lean)"
git -C "$TMP_ROOT/repo" update-index --add --cacheinfo "100644,$blob,library/mathlibext/Nested/Sentinel.lean"
for setting in GIT_GLOB_PATHSPECS GIT_NOGLOB_PATHSPECS GIT_LITERAL_PATHSPECS GIT_ICASE_PATHSPECS; do
  : >"$FAKE_LAKE_LOG"
  env "$setting=1" PATH="$FAKE_BIN:$PATH" "$TMP_ROOT/repo/scripts/checks/check_declaration_collisions.sh" \
    >"$TMP_ROOT/output.log" 2>&1 ||
    { cat "$TMP_ROOT/output.log" >&2; fail "collision check failed with $setting=1"; }
  LC_ALL=C sort "$FAKE_LEAN_INPUT" | diff -u "$TMP_ROOT/expected-modules" - >&2 ||
    fail "collision check listed the wrong modules with $setting=1"
done
git -C "$TMP_ROOT/repo" rm -q --cached library/mathlibext/Nested/Sentinel.lean
# The module list is split at line feeds only: a path holding U+2028 stays one path, as the
# audit reads it (Lean then rejects its name).
separated="WantedExt/Nested/Line"$'\xe2\x80\xa8'"Separator"
printf '%s\n' 'def separated : Nat := 1' >"$TMP_ROOT/repo/library/$separated.lean"
: >"$TMP_ROOT/repo/.lake/build/lib/lean/$separated.olean"
git -C "$TMP_ROOT/repo" add "library/$separated.lean"
: >"$FAKE_LAKE_LOG"
PATH="$FAKE_BIN:$PATH" "$TMP_ROOT/repo/scripts/checks/check_declaration_collisions.sh" \
  >"$TMP_ROOT/output.log" 2>&1 ||
  { cat "$TMP_ROOT/output.log" >&2; fail "collision check split a module path at U+2028"; }
grep -qxF "${separated//\//.}" "$FAKE_LEAN_INPUT" ||
  fail "collision check did not list a module whose path holds U+2028 as one line"
git -C "$TMP_ROOT/repo" rm -q --cached "library/$separated.lean"
rm "$TMP_ROOT/repo/library/$separated.lean" "$TMP_ROOT/repo/.lake/build/lib/lean/$separated.olean"
# A passing check leaves no temporary file behind.
mkdir -p "$TMP_ROOT/collision-tmp-pass"
TMPDIR="$TMP_ROOT/collision-tmp-pass" PATH="$FAKE_BIN:$PATH" \
  "$TMP_ROOT/repo/scripts/checks/check_declaration_collisions.sh" >"$TMP_ROOT/output.log" 2>&1 ||
  { cat "$TMP_ROOT/output.log" >&2; fail "collision check failed with its own TMPDIR"; }
# Other tools may write there too; the check's own files all start with `atlas-`.
! compgen -G "$TMP_ROOT/collision-tmp-pass/atlas-*" >/dev/null ||
  fail "a passing collision check left a temporary file behind"
# A tracked source missing from the working tree is not imported by the audit either.
mv "$TMP_ROOT/repo/library/WantedExt/Nested/Sentinel.lean" "$TMP_ROOT/Sentinel.lean"
: >"$FAKE_LAKE_LOG"
if PATH="$FAKE_BIN:$PATH" "$TMP_ROOT/repo/scripts/checks/check_declaration_collisions.sh" \
  >"$TMP_ROOT/output.log" 2>&1; then
  fail "collision check passed without a tracked source"
fi
grep -qF "FAIL [declaration collisions]: library/WantedExt/Nested/Sentinel.lean is tracked by Git, but the compiled audit's walk of its libraries does not find it." \
  "$TMP_ROOT/output.log" ||
  { cat "$TMP_ROOT/output.log" >&2; fail "collision check reported a missing source wrongly"; }
[[ ! -s "$FAKE_LAKE_LOG" ]] || fail "collision check ran Lean without a tracked source"
mv "$TMP_ROOT/Sentinel.lean" "$TMP_ROOT/repo/library/WantedExt/Nested/Sentinel.lean"
# Nor is one under a symlinked directory, which the audit's walk does not enter.
mv "$TMP_ROOT/repo/library/WantedExt/Nested" "$TMP_ROOT/repo/library/WantedExt/Linked"
ln -s Linked "$TMP_ROOT/repo/library/WantedExt/Nested"
: >"$FAKE_LAKE_LOG"
if PATH="$FAKE_BIN:$PATH" "$TMP_ROOT/repo/scripts/checks/check_declaration_collisions.sh" \
  >"$TMP_ROOT/output.log" 2>&1; then
  fail "collision check passed a source under a symlinked directory"
fi
grep -qF "FAIL [declaration collisions]: library/WantedExt/Nested/Sentinel.lean is tracked by Git, but the compiled audit's walk of its libraries does not find it." \
  "$TMP_ROOT/output.log" ||
  { cat "$TMP_ROOT/output.log" >&2; fail "collision check reported a symlinked directory wrongly"; }
[[ ! -s "$FAKE_LAKE_LOG" ]] || fail "collision check ran Lean with a symlinked directory"
rm "$TMP_ROOT/repo/library/WantedExt/Nested"
mv "$TMP_ROOT/repo/library/WantedExt/Linked" "$TMP_ROOT/repo/library/WantedExt/Nested"
# A path with the flattened module name of a tracked source is a different module, both
# beside that source and in its place.
cp "$TMP_ROOT/repo/library/WantedExt/Nested/Sentinel.lean" "$TMP_ROOT/repo/library/WantedExt/Nested.Sentinel.lean"
: >"$FAKE_LAKE_LOG"
if PATH="$FAKE_BIN:$PATH" "$TMP_ROOT/repo/scripts/checks/check_declaration_collisions.sh" \
  >"$TMP_ROOT/output.log" 2>&1; then
  fail "collision check passed a source beside one with its module name"
fi
grep -qF 'FAIL [declaration collisions]: library/WantedExt/Nested.Sentinel.lean is not tracked by Git' \
  "$TMP_ROOT/output.log" ||
  { cat "$TMP_ROOT/output.log" >&2; fail "collision check reported a same-name source wrongly"; }
[[ ! -s "$FAKE_LAKE_LOG" ]] || fail "collision check ran Lean with a same-name source"
rm "$TMP_ROOT/repo/library/WantedExt/Nested/Sentinel.lean"
: >"$FAKE_LAKE_LOG"
if PATH="$FAKE_BIN:$PATH" "$TMP_ROOT/repo/scripts/checks/check_declaration_collisions.sh" \
  >"$TMP_ROOT/output.log" 2>&1; then
  fail "collision check passed a renamed source"
fi
grep -qF 'FAIL [declaration collisions]: library/WantedExt/Nested.Sentinel.lean is not tracked by Git' \
  "$TMP_ROOT/output.log" ||
  { cat "$TMP_ROOT/output.log" >&2; fail "collision check reported a renamed source wrongly"; }
[[ ! -s "$FAKE_LAKE_LOG" ]] || fail "collision check ran Lean with a renamed source"
mv "$TMP_ROOT/repo/library/WantedExt/Nested.Sentinel.lean" "$TMP_ROOT/repo/library/WantedExt/Nested/Sentinel.lean"
# When its second temporary file cannot be made, the check leaves the first one behind
# neither.
FAKE_MKTEMP="$TMP_ROOT/fake-mktemp"
mkdir -p "$FAKE_MKTEMP" "$TMP_ROOT/collision-tmp"
printf '#!/usr/bin/env bash\ncase "$*" in *atlas-audited-libraries*) exit 1 ;; esac\nexec %q "$@"\n' \
  "$(command -v mktemp)" >"$FAKE_MKTEMP/mktemp"
chmod +x "$FAKE_MKTEMP/mktemp"
: >"$FAKE_LAKE_LOG"
if TMPDIR="$TMP_ROOT/collision-tmp" PATH="$FAKE_MKTEMP:$FAKE_BIN:$PATH" \
  "$TMP_ROOT/repo/scripts/checks/check_declaration_collisions.sh" >"$TMP_ROOT/output.log" 2>&1; then
  fail "collision check passed without its temporary files"
fi
! compgen -G "$TMP_ROOT/collision-tmp/atlas-*" >/dev/null ||
  fail "collision check left a temporary file behind"
[[ ! -s "$FAKE_LAKE_LOG" ]] || fail "collision check ran Lean without its temporary files"
# The audited libraries are read from the audit; a malformed list fails before Lean runs.
cp "$TMP_ROOT/repo/scripts/checks/audit_compiled_modules.py" "$TMP_ROOT/audit_compiled_modules.py"
for roots in '()' "('MathlibExt\\nMathlibExtTest',)" "('MathlibExt', 'MathlibExt')" \
  "('MathlibExt', 'Bad/Name')" "('MathlibExt', 1)"; do
  cp "$TMP_ROOT/audit_compiled_modules.py" "$TMP_ROOT/repo/scripts/checks/"
  printf 'ROOTS = %s\n' "$roots" >>"$TMP_ROOT/repo/scripts/checks/audit_compiled_modules.py"
  : >"$FAKE_LAKE_LOG"
  if PATH="$FAKE_BIN:$PATH" "$TMP_ROOT/repo/scripts/checks/check_declaration_collisions.sh" \
    >"$TMP_ROOT/output.log" 2>&1; then
    fail "collision check accepted ROOTS = $roots"
  fi
  grep -q 'could not read the audited libraries' "$TMP_ROOT/output.log" ||
    { cat "$TMP_ROOT/output.log" >&2; fail "collision check reported ROOTS = $roots wrongly"; }
  [[ ! -s "$FAKE_LAKE_LOG" ]] || fail "collision check ran Lean with ROOTS = $roots"
done
# Other valid libraries are imported as given.
cp "$TMP_ROOT/audit_compiled_modules.py" "$TMP_ROOT/repo/scripts/checks/"
printf '%s\n' "ROOTS = ('WantedExt', 'MathlibExt')" >>"$TMP_ROOT/repo/scripts/checks/audit_compiled_modules.py"
: >"$FAKE_LAKE_LOG"
PATH="$FAKE_BIN:$PATH" "$TMP_ROOT/repo/scripts/checks/check_declaration_collisions.sh" \
  >"$TMP_ROOT/output.log" 2>&1 ||
  { cat "$TMP_ROOT/output.log" >&2; fail "collision check failed on other audited libraries"; }
printf '%s\n' MathlibExt.Nested.Sentinel MathlibExt.Nested.Étale WantedExt.Nested.Sentinel |
  LC_ALL=C sort >"$TMP_ROOT/expected-modules"
LC_ALL=C sort "$FAKE_LEAN_INPUT" | diff -u "$TMP_ROOT/expected-modules" - >&2 ||
  fail "collision check ignored the audited libraries"
cp "$TMP_ROOT/audit_compiled_modules.py" "$TMP_ROOT/repo/scripts/checks/"
if env PATH="$FAKE_BIN:$PATH" FAKE_LAKE_STATUS=1 \
  "$TMP_ROOT/repo/scripts/checks/check_declaration_collisions.sh" >"$TMP_ROOT/output.log" 2>&1; then
  fail "collision check passed a failed Lean import"
fi
rm "$TMP_ROOT/repo/.lake/build/lib/lean/Domains/Nested/Sentinel.olean"
: >"$FAKE_LAKE_LOG"
if PATH="$FAKE_BIN:$PATH" "$TMP_ROOT/repo/scripts/checks/check_declaration_collisions.sh" \
  >"$TMP_ROOT/output.log" 2>&1; then
  fail "collision check passed without a compiled module"
fi
grep -q 'Missing compiled module: library/Domains/Nested/Sentinel.lean' "$TMP_ROOT/output.log" ||
  fail "collision check reported a missing compiled module wrongly"
[[ ! -s "$FAKE_LAKE_LOG" ]] || fail "collision check ran Lean without every compiled module"
: >"$TMP_ROOT/repo/.lake/build/lib/lean/Domains/Nested/Sentinel.olean"
# A `git ls-files` that fails after listing some modules must not pass a partial list.
FAKE_GIT="$TMP_ROOT/fake-git"
mkdir -p "$FAKE_GIT"
cat >"$FAKE_GIT/git" <<'SH'
#!/usr/bin/env bash
printf 'library/MathlibExt/Nested/Sentinel.lean\0'
exit 74
SH
chmod +x "$FAKE_GIT/git"
: >"$FAKE_LAKE_LOG"
if PATH="$FAKE_GIT:$FAKE_BIN:$PATH" "$TMP_ROOT/repo/scripts/checks/check_declaration_collisions.sh" \
  >"$TMP_ROOT/output.log" 2>&1; then
  fail "collision check passed a partial module list"
fi
grep -q 'could not list the compiled modules' "$TMP_ROOT/output.log" ||
  fail "collision check reported a failed module listing wrongly"
[[ ! -s "$FAKE_LAKE_LOG" ]] || fail "collision check ran Lean on a partial module list"
# The list fails, and leaves no list behind, on a missing .olean, and on a directory or
# file name with a dot or a line break, which would change the module name read back.
printf '%s\n' stale >"$TMP_ROOT/repo/modules.txt"
rm "$TMP_ROOT/repo/.lake/build/lib/lean/WantedExt/Nested/Sentinel.olean"
if (cd "$TMP_ROOT/repo" && scripts/checks/list_v2_modules.sh modules.txt) >"$TMP_ROOT/output.log" 2>&1; then
  fail "module list passed without a compiled module"
fi
[[ ! -e "$TMP_ROOT/repo/modules.txt" ]] || fail "failed module list left a list behind"
: >"$TMP_ROOT/repo/.lake/build/lib/lean/WantedExt/Nested/Sentinel.olean"
for name in 'Dotted.Name' $'Line\nBreak' $'Carriage\rReturn'; do
  printf '%s\n' 'def odd : Nat := 1' >"$TMP_ROOT/repo/library/MathlibExt/Nested/$name.lean"
  : >"$TMP_ROOT/repo/.lake/build/lib/lean/MathlibExt/Nested/$name.olean"
  git -C "$TMP_ROOT/repo" add "library/MathlibExt/Nested/$name.lean"
  if (cd "$TMP_ROOT/repo" && scripts/checks/list_v2_modules.sh modules.txt) >"$TMP_ROOT/output.log" 2>&1; then
    fail "module list accepted the file name ${name@Q}"
  fi
  grep -qF "Module path is not a Lean module name (a directory or file name contains a dot or a line break): library/MathlibExt/Nested/${name%%[$'\n\r']*}" \
    "$TMP_ROOT/output.log" || { cat "$TMP_ROOT/output.log" >&2; fail "module list reported ${name@Q} wrongly"; }
  [[ ! -e "$TMP_ROOT/repo/modules.txt" ]] || fail "failed module list left a list behind"
  git -C "$TMP_ROOT/repo" rm -q --cached "library/MathlibExt/Nested/$name.lean"
done
(cd "$TMP_ROOT/repo" && scripts/checks/list_v2_modules.sh modules.txt) >"$TMP_ROOT/output.log" 2>&1 ||
  { cat "$TMP_ROOT/output.log" >&2; fail "module list failed on valid modules"; }
grep -qx 'MathlibExt.Nested.Étale' "$TMP_ROOT/repo/modules.txt" ||
  fail "module list dropped a non-ASCII module"
# Without libraries, the list is the wiki's: the five v2 libraries, without the tests and without
# OpenConjectures, whose sentinel the fixture holds.
printf '%s\n' CSLibExt.Nested.Sentinel Domains.Nested.Sentinel MathlibExt.Nested.Sentinel \
  MathlibExt.Nested.Étale PhyslibExt.Nested.Sentinel WantedExt.Nested.Sentinel |
  LC_ALL=C sort >"$TMP_ROOT/expected-modules"
LC_ALL=C sort "$TMP_ROOT/repo/modules.txt" | diff -u "$TMP_ROOT/expected-modules" - >&2 ||
  fail "module list does not default to the five v2 libraries"
(cd "$TMP_ROOT/repo" && scripts/checks/list_v2_modules.sh modules.txt DomainsTest WantedExt) \
  >"$TMP_ROOT/output.log" 2>&1 ||
  { cat "$TMP_ROOT/output.log" >&2; fail "module list failed on named libraries"; }
printf '%s\n' DomainsTest.Nested.Sentinel WantedExt.Nested.Sentinel |
  diff -u - <(LC_ALL=C sort "$TMP_ROOT/repo/modules.txt") >&2 || fail "module list ignored the named libraries"
for library in 'MathlibExt/Nested' '*' '' '-x' tests; do
  if (cd "$TMP_ROOT/repo" && scripts/checks/list_v2_modules.sh modules.txt "$library") \
    >"$TMP_ROOT/output.log" 2>&1; then
    fail "module list accepted the library name ${library@Q}"
  fi
  grep -qF "Not a library name: " "$TMP_ROOT/output.log" ||
    { cat "$TMP_ROOT/output.log" >&2; fail "module list reported ${library@Q} wrongly"; }
  [[ ! -e "$TMP_ROOT/repo/modules.txt" ]] || fail "failed module list left a list behind"
done
# A named library that is not a directory of its own fails instead of listing nothing.
ln -s MathlibExt "$TMP_ROOT/repo/library/Linked"
for library in NotALibrary Linked; do
  if (cd "$TMP_ROOT/repo" && scripts/checks/list_v2_modules.sh modules.txt MathlibExt "$library") \
    >"$TMP_ROOT/output.log" 2>&1; then
    fail "module list accepted the missing library $library"
  fi
  grep -qx "No library directory: library/$library" "$TMP_ROOT/output.log" ||
    { cat "$TMP_ROOT/output.log" >&2; fail "module list reported $library wrongly"; }
  [[ ! -e "$TMP_ROOT/repo/modules.txt" ]] || fail "failed module list left a list behind"
done
rm "$TMP_ROOT/repo/library/Linked"
grep -qx '          scripts/checks/list_v2_modules.sh v2-modules.txt' \
  "$REPO_ROOT/.github/workflows/ci.yml" ||
  fail "wiki dump does not use the shared module list"
grep -qx 'scripts/checks/list_v2_modules.sh "$modules" "${libraries\[@\]}" || {' \
  "$REPO_ROOT/scripts/checks/check_declaration_collisions.sh" ||
  fail "collision check does not use the shared module list"
grep -qx '  run_check "declaration collisions" scripts/checks/check_declaration_collisions.sh' \
  "$REPO_ROOT/scripts/check.sh" || fail "build checks do not run the collision check"

unset ATLAS_DECLARATION_COLLISIONS

# Build checks run diagnostics, then the OpenConjectures statement binding, then collisions, then
# the compiled audit, which takes longer than the collision check. By default every check runs and every failure is
# reported; with ATLAS_CHECK_FAIL_FAST=1, which CI sets for merge groups only, check.sh
# stops at the first failing check.
ORDER="$TMP_ROOT/build-order"
rm -rf "$ORDER" && mkdir -p "$ORDER/scripts/checks"
cp "$REPO_ROOT/scripts/check.sh" "$ORDER/scripts/"
for check in check_diagnostics check_declaration_collisions check_axioms; do
  printf '#!/usr/bin/env bash\necho %s >>"$CHECK_LOG"\nexit "${FAIL_%s:-0}"\n' "$check" "$check" \
    >"$ORDER/scripts/checks/$check.sh"
  chmod +x "$ORDER/scripts/checks/$check.sh"
done
printf '%s\n' 'import os, sys' 'assert sys.argv[1:] == ["--compiled"], sys.argv' \
  'open(os.environ["CHECK_LOG"], "a").write("check_open_conjectures_provenance\n")' \
  'sys.exit(int(os.environ.get("FAIL_check_open_conjectures_provenance", "0")))' \
  >"$ORDER/scripts/checks/check_open_conjectures_provenance.py"
run_build_checks() {
  : >"$TMP_ROOT/check-calls"
  env -u ATLAS_CHECK_FAIL_FAST -u FAIL_check_diagnostics -u FAIL_check_declaration_collisions \
    -u FAIL_check_axioms -u FAIL_check_open_conjectures_provenance CHECK_LOG="$TMP_ROOT/check-calls" "$@" "$ORDER/scripts/check.sh" build \
    >"$TMP_ROOT/output.log" 2>&1
}
expect_calls() {
  printf '%s\n' "$@" | diff -u - "$TMP_ROOT/check-calls" >&2 ||
    fail "build checks ran the wrong checks or in the wrong order"
}
run_build_checks || { cat "$TMP_ROOT/output.log" >&2; fail "build checks failed when every check passed"; }
expect_calls check_diagnostics check_open_conjectures_provenance check_declaration_collisions check_axioms
for failing in check_diagnostics check_open_conjectures_provenance check_declaration_collisions check_axioms; do
  for mode in "" ATLAS_CHECK_FAIL_FAST=0; do
    if run_build_checks ${mode:+"$mode"} "FAIL_$failing=1"; then
      fail "build checks passed when $failing failed"
    fi
    expect_calls check_diagnostics check_open_conjectures_provenance check_declaration_collisions check_axioms
  done
done
if run_build_checks ATLAS_CHECK_FAIL_FAST=1 FAIL_check_diagnostics=1; then
  fail "fail-fast build checks passed when the diagnostics failed"
fi
expect_calls check_diagnostics
if run_build_checks ATLAS_CHECK_FAIL_FAST=1 FAIL_check_declaration_collisions=1; then
  fail "fail-fast build checks passed when the collision check failed"
fi
expect_calls check_diagnostics check_open_conjectures_provenance check_declaration_collisions
grep -q 'Stopped at the first failing check, declaration collisions' "$TMP_ROOT/output.log" ||
  fail "fail-fast build checks did not name the check they stopped at"
run_build_checks ATLAS_CHECK_FAIL_FAST=1 ||
  { cat "$TMP_ROOT/output.log" >&2; fail "fail-fast build checks failed when every check passed"; }
expect_calls check_diagnostics check_open_conjectures_provenance check_declaration_collisions check_axioms
if run_build_checks ATLAS_CHECK_FAIL_FAST=1 FAIL_check_open_conjectures_provenance=1; then
  fail "fail-fast build checks passed when the statement binding failed"
fi
expect_calls check_diagnostics check_open_conjectures_provenance
for value in true ""; do
  fail_fast_status=0
  run_build_checks "ATLAS_CHECK_FAIL_FAST=$value" || fail_fast_status=$?
  [[ "$fail_fast_status" -eq 2 && ! -s "$TMP_ROOT/check-calls" ]] ||
    fail "build checks accepted ATLAS_CHECK_FAIL_FAST='$value'"
done
# CI stops a merge group's build checks at the first failure: the step that runs them sets
# ATLAS_CHECK_FAIL_FAST in its own env, to exactly this expression. The step is read by its
# layout, from its `- name:` line to the next line at or left of its dash, so its other keys
# (timeout-minutes, ...) may sit anywhere in it; the setting may not leave the step's env, be
# given twice, or change.
merge_group_fails_fast() {
  python3 - "$1" <<'PY'
import sys

STEP = "Build extension libraries"
SETTING = "ATLAS_CHECK_FAIL_FAST: ${{ github.event_name == 'merge_group' && '1' || '0' }}"
lines = open(sys.argv[1], encoding="utf-8").read().split("\n")


def indent(line: str) -> int:
    return len(line) - len(line.lstrip(" "))


starts = [n for n, line in enumerate(lines) if line.strip() == f"- name: {STEP}"]
if len(starts) != 1:
    raise SystemExit(f"{len(starts)} steps are named {STEP!r}, not one")
dash = indent(lines[starts[0]])
in_env, found = False, []
for line in lines[starts[0] + 1:]:
    if not line.strip() or line.strip().startswith("#"):
        continue
    if indent(line) <= dash:
        break
    if indent(line) == dash + 2:
        in_env = line.strip() == "env:"
    elif in_env and indent(line) == dash + 4 and line.strip().split(":", 1)[0] == "ATLAS_CHECK_FAIL_FAST":
        found.append(line.strip())
if found != [SETTING]:
    raise SystemExit(f"the env of the step {STEP!r} sets {found!r}, not [{SETTING!r}]")
PY
}
merge_group_fails_fast "$REPO_ROOT/.github/workflows/ci.yml" >"$TMP_ROOT/output.log" 2>&1 || {
  cat "$TMP_ROOT/output.log" >&2
  fail "CI does not stop a merge group's build checks at the first failure"
}
# The check passes the step as it is, as it was before timeout-minutes, and with other keys
# anywhere in the step or its env; it fails the setting removed, given twice, changed, under
# another key of the step, in the next step, or in the job's env.
FAST="$TMP_ROOT/fail-fast"
rm -rf "$FAST" && mkdir -p "$FAST"
python3 - "$REPO_ROOT/.github/workflows/ci.yml" "$FAST" <<'PY' || fail "the fail-fast fixtures cannot be made"
import re
import sys
from pathlib import Path

text = Path(sys.argv[1]).read_text(encoding="utf-8")
step = "      - name: Build extension libraries\n"
setting = "          ATLAS_CHECK_FAIL_FAST: ${{ github.event_name == 'merge_group' && '1' || '0' }}\n"
run = "        run: scripts/check.sh build\n"
start = text.index(step)
end = text.index("\n      - ", start) + 1
head, block, tail = text[:start], text[start:end], text[end:]
job = head.rindex("\n", 0, head.rindex("\n    steps:\n")) + 1
assert block.count(setting) == block.count(run) == 1 and head.count("\n    steps:\n")
without = block.replace(setting, "")
following = tail.split("\n", 1)[0] + "\n"
cases = {
    "pass-as-is": block,
    "pass-before-timeout": re.sub(r"(?m)^        timeout-minutes:.*\n", "", block),
    "pass-other-keys": block.replace(step, step + "        continue-on-error: false\n")
    .replace("        env:\n", "        env:\n          OTHER: '1'\n")
    .replace(setting, setting + "          LATER: '0'\n").replace(run, run + "        working-directory: .\n"),
    "fail-removed": without,
    "fail-twice": block.replace(setting, setting * 2),
    "fail-changed": block.replace("&& '1' || '0'", "&& '1' || '1'"),
    "fail-respaced": block.replace("== 'merge_group'", "==  'merge_group'"),
    "fail-other-key": without.replace(run, run + "        with:\n" + setting),
}
for name, changed in cases.items():
    Path(sys.argv[2], f"{name}.yml").write_text(head + changed + tail, encoding="utf-8")
Path(sys.argv[2], "fail-next-step.yml").write_text(
    head + without + tail.replace(following, following + "        env:\n" + setting, 1), encoding="utf-8")
Path(sys.argv[2], "fail-job-env.yml").write_text(
    head[:job] + "    env:\n  " + setting + head[job:] + without + tail, encoding="utf-8")
PY
for fixture in "$FAST"/*.yml; do
  case="$(basename "$fixture" .yml)"
  if merge_group_fails_fast "$fixture" >"$TMP_ROOT/output.log" 2>&1; then
    [[ "$case" == pass-* ]] || fail "the fail-fast check passed a ci.yml it should refuse: $case"
  elif [[ "$case" == pass-* ]]; then
    cat "$TMP_ROOT/output.log" >&2
    fail "the fail-fast check refused a ci.yml that sets it: $case"
  fi
done

if grep -q 'github\.event\.pull_request\.draft' \
  "$REPO_ROOT/.github/workflows/ci.yml"; then
  fail "CI build excludes draft pull requests"
fi

# Copyright headers: the Meta header or another project's copyright and license
# header passes, anything else fails, and --base checks only changed files.
COPY="$TMP_ROOT/copyright"
rm -rf "$COPY" && mkdir -p "$COPY"
python3 - "$REPO_ROOT/scripts/check_copyright.py" "$COPY" <<'PY'
import importlib.util, sys
from pathlib import Path
spec = importlib.util.spec_from_file_location("c", sys.argv[1]); c = importlib.util.module_from_spec(spec); spec.loader.exec_module(c)
d = Path(sys.argv[2]); body = "import Mathlib\n\ndef x : Nat := 1\n"
apache = "/-\nCopyright 2026 The Formal Conjectures Authors.\n\nLicensed under the Apache License, Version 2.0.\n-/\n"
(d / "Meta.lean").write_text(c.META + "\n" + body)
(d / "Apache.lean").write_text(apache + "\n" + body)
(d / "None.lean").write_text(body)
(d / "Doc.lean").write_text("/-! module doc -/\n" + body)
(d / "Altered.lean").write_text(c.META.replace("All rights reserved.\n", "") + "\n" + body)
PY
check_copyright() { (cd "$COPY" && python3 "$REPO_ROOT/scripts/check_copyright.py" "$@") >"$TMP_ROOT/output.log" 2>&1; }
check_copyright Meta.lean Apache.lean || { cat "$TMP_ROOT/output.log" >&2; fail "valid copyright headers were rejected"; }
for case in "None.lean:missing copyright header" "Doc.lean:missing copyright header" \
    "Altered.lean:differs from the standard text"; do
  if check_copyright "${case%%:*}"; then fail "${case%%:*} passed the copyright check"; fi
  grep -q -- "${case#*:}" "$TMP_ROOT/output.log" || { cat "$TMP_ROOT/output.log" >&2; fail "${case%%:*}: wrong diagnostic"; }
done
check_copyright --fix None.lean && check_copyright None.lean ||
  fail "--fix did not add an accepted header"
grep -q '^def x : Nat := 1$' "$COPY/None.lean" || fail "--fix changed the file body"
(cd "$COPY" && git init -q && git add Meta.lean Doc.lean && git -c user.name=t -c user.email=t@t commit -qm base &&
  printf 'def y : Nat := 2\n' >New.lean && git add New.lean && git -c user.name=t -c user.email=t@t commit -qm new)
if check_copyright --base HEAD~1; then fail "--base passed a new file without a header"; fi
grep -q 'New.lean' "$TMP_ROOT/output.log" || fail "--base did not report the new file"
if grep -q 'Doc.lean' "$TMP_ROOT/output.log"; then fail "--base checked an unchanged file"; fi
if check_copyright --all; then fail "--all passed a repository with a file without a header"; fi
grep -q 'New.lean' "$TMP_ROOT/output.log" || fail "--all did not report the file without a header"
(cd "$COPY" && git rm -q --cached Doc.lean New.lean && rm -f Doc.lean New.lean)
check_copyright --all || { cat "$TMP_ROOT/output.log" >&2; fail "--all rejected a repository whose files all have headers"; }
grep -q 'check_copyright.py --all' "$REPO_ROOT/scripts/check.sh" ||
  fail "preflight does not check every file's copyright header"
grep -q 'check_quoted_passages.py' "$REPO_ROOT/scripts/check.sh" ||
  fail "preflight does not report the quoted passages a change adds"

# Every skill's front matter parses as YAML: `key: value` lines, and a value holding ": " or " #" is
# double-quoted (YAML reads such a string as JSON does).
python3 - "$REPO_ROOT/.agents/skills" <<'PY' || fail "a skill's front matter does not parse as YAML"
import json, pathlib, re, sys
for path in sorted(pathlib.Path(sys.argv[1]).glob("*/SKILL.md")):
    parts = path.read_text(encoding="utf-8").split("---\n", 2)
    assert parts[0] == "" and len(parts) == 3, path
    for line in parts[1].splitlines():
        key, value = line.split(": ", 1)
        assert re.fullmatch(r"[a-z-]+", key), path
        if value.startswith('"'):
            json.loads(value)
        else:
            assert ": " not in value and " #" not in value and value[:1] not in "\"'[]{}&*!|>%@`#", path
PY

# These suites always run: they read more than scripts, workflows and the pins (the required checks
# and their list in CONTRIBUTING.md, the build's cache inputs, the task list's graph data, the
# queue preflight, which follows this repository's own files, and the merge area of every tracked
# path), or have not been shown to read only those.
python3 -m unittest discover -s "$REPO_ROOT/scripts/checks" -p test_check_diagnostics_scan.py -v
python3 -m unittest discover -s "$REPO_ROOT/scripts/checks" -p test_check_health_enumeration.py -v
python3 -m unittest discover -s "$REPO_ROOT/scripts" -p test_ci_scope.py -v
python3 -m unittest discover -s "$REPO_ROOT/scripts/checks" -p test_ci_build_trims.py -v
python3 -m unittest discover -s "$REPO_ROOT/scripts/graph" -p test_next_task.py -v
python3 -m unittest discover -s "$REPO_ROOT/scripts/graph" -p test_work_tasks.py -v
python3 -m unittest discover -s "$REPO_ROOT/scripts/graph" -p test_work_in_progress.py -v
python3 -m unittest discover -s "$REPO_ROOT/scripts/landing" -p test_merge_queue_checks.py -v
python3 -m unittest discover -s "$REPO_ROOT/scripts/landing" -p test_preflight.py -v
python3 -m unittest discover -s "$REPO_ROOT/scripts/landing" -p test_merge_areas.py -v
python3 -m unittest discover -s "$REPO_ROOT/scripts/landing" -p test_merge_tasks.py -v
python3 -m unittest discover -s "$REPO_ROOT/scripts/checks" -p test_import_policy.py -v
python3 -m unittest discover -s "$REPO_ROOT/scripts/checks" -p test_open_conjectures_provenance.py -v

# The tool tests read only scripts, workflows and the pins (scripts/ci_scope.py): a suite that reads
# anything else belongs above.
if [[ "$tool_tests" == run ]]; then
  python3 -m unittest discover -s "$REPO_ROOT/scripts/redteam" -p test_redteam_port.py -v
  python3 -m unittest discover -s "$REPO_ROOT/scripts/checks" -p test_audit_parallel.py -v
  python3 -m unittest discover -s "$REPO_ROOT/scripts/checks" -p test_public_references.py -v
  python3 -m unittest discover -s "$REPO_ROOT/scripts/checks" -p test_public_reference_workflow.py -v
  python3 -m unittest discover -s "$REPO_ROOT/scripts/checks" -p test_bump_cache_workflow.py -v
  python3 -m unittest discover -s "$REPO_ROOT/scripts/graph" -p test_graph_folder.py -v
  python3 -m unittest discover -s "$REPO_ROOT/scripts/graph" -p test_control_board.py -v
  python3 -m unittest discover -s "$REPO_ROOT/scripts/checks" -p test_check_quoted_passages.py -v
  python3 "$REPO_ROOT/scripts/bump/test_pinned_bump.py"
  python3 "$REPO_ROOT/scripts/bump/test_bump_branch.py"
else
  echo "skipped [scripts]: the tool tests (ATLAS_TOOL_TESTS=skip)."
fi

echo "ok [scripts]: repository policy regression tests passed."
