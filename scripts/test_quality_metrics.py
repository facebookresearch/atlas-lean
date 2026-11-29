#!/usr/bin/env python3
# Copyright (c) Meta Platforms, Inc. and affiliates.
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Tests for scripts/quality_metrics.py. They need Git and Python only; no Lean."""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import quality_metrics as qm  # noqa: E402
from source_diagnostics import ScanError  # noqa: E402

LONG_PROOF = "\n".join(f"  have h{i} : {i} = {i} := rfl" for i in range(45))

BASIC = f"""import Mathlib

/-! # A module doc, not a declaration doc -/

namespace Foo

/-- The doubling map. -/
def double (n : Nat) : Nat := 2 * n

def undocumented (n : Nat) : Nat := n

private theorem helper (n : Nat) : n = n := rfl

-- `simp only` with eight lemmas, an `erw`, and a heartbeat option
set_option maxHeartbeats 400000 in
/-- A documented theorem. -/
@[simp]
theorem double_eq (n : Nat) : double n = 2 * n := by
  have h : n = n := rfl
  suffices 2 * n = 2 * n by exact this
  simp only [double, Nat.mul_comm, Nat.add_comm, Nat.mul_one, Nat.one_mul, Nat.zero_add, Nat.add_zero, h]
  erw [double]

theorem long_one : True := by
{LONG_PROOF}
  trivial

end Foo
"""

OTHER = """import Mathlib

theorem uses_double (n : Nat) : Foo.double n = 2 * n := by
  unfold Foo.double
  rfl

theorem uses_again (n : Nat) : Foo.double n = 2 * n := by
  simp [Foo.double, Foo.double.eq_def]
"""


MODULE = """module

public import Mathlib

theorem hidden_by_module : True := trivial

/-- Documented, but private by module visibility. -/
def hiddenDef : Nat := 0

@[expose] public section

/-- Public. -/
theorem shown : True := trivial

private theorem written_private : True := trivial

namespace A.B

theorem in_dotted_namespace : True := trivial

end B

end A

mutual
theorem in_mutual_a : True := trivial
theorem in_mutual_b : True := trivial
end

section Inner

theorem in_nested_section : True := trivial

end Inner

theorem still_public : True := trivial

end

noncomputable section

theorem in_plain_section : True := trivial

public theorem written_public : True := trivial

end
"""


class MeasureFileTest(unittest.TestCase):
    def test_counts(self) -> None:
        f = qm.measure_file(BASIC)
        c = f["counts"]
        self.assertEqual(c["theorems"], 3)
        self.assertEqual(c["definitions"], 2)
        self.assertEqual(c["private"], 1)
        self.assertEqual(c["public"], 4)  # double, undocumented, double_eq, long_one
        self.assertEqual(c["public_documented"], 2)  # double, double_eq (attribute line skipped)
        self.assertEqual(c["long_simp_only"], 1)
        self.assertEqual(c["erw"], 1)
        self.assertEqual(c["maxHeartbeats"], 1)
        self.assertEqual(c["long_proofs_40"], 1)
        self.assertEqual(c["long_proofs_100"], 0)
        self.assertEqual(c["claims"], 2 + 45)  # have + suffices in double_eq, 45 haves in long_one
        self.assertEqual(f["documented_names"], ["double", "double_eq"])

    def test_comments_and_strings_are_not_counted(self) -> None:
        text = 'theorem t : True := by\n  -- erw [x]\n  /- set_option maxHeartbeats 1 in -/\n  trivial\n'
        c = qm.measure_file(text)["counts"]
        self.assertEqual((c["erw"], c["maxHeartbeats"], c["theorems"]), (0, 0, 1))

    def test_unterminated_comment_is_a_scan_error(self) -> None:
        with self.assertRaises(ScanError):
            qm.measure_file("theorem t : True := by\n  /- never closed\n  trivial\n")


class VisibilityTest(unittest.TestCase):
    def test_module_visibility(self) -> None:
        f = qm.measure_file(MODULE)
        c = f["counts"]
        # Private: hidden_by_module and hiddenDef, outside every public section; written_private;
        # in_plain_section. A dotted namespace closed one component at a time, a mutual block and
        # a nested section all stay inside the public section.
        self.assertEqual((c["declarations"], c["private"], c["public"], c["public_documented"]), (11, 4, 7, 1))
        self.assertEqual(f["documented_names"], ["shown"])

    def test_module_after_a_long_header(self) -> None:
        header = "/-\n" + "Copyright and licence text.\n" * 50 + "-/\n"
        self.assertEqual(qm.measure_file(header + MODULE)["counts"]["private"], 4)

    def test_only_written_private_outside_a_balanced_module(self) -> None:
        self.assertEqual(qm.measure_file(MODULE.replace("module\n", "", 1))["counts"]["private"], 1)
        # An `end` with nothing to close: the scopes cannot be followed, so module visibility is not used.
        self.assertEqual(qm.measure_file(MODULE + "end\n")["counts"]["private"], 1)


class ProofStartTest(unittest.TestCase):
    def test_absolute_value_in_the_statement(self) -> None:
        text = "theorem t (x : Int) :\n    |x| = |x| ∧\n    True := by\n  exact ⟨rfl, trivial⟩\n"
        self.assertEqual(text[qm.proof_offset(text):].split(), ["by", "exact", "⟨rfl,", "trivial⟩"])

    def test_match_arms(self) -> None:
        text = "theorem u : ∀ n : Nat, n = n\n  | 0 => rfl\n  | n + 1 => rfl\n"
        self.assertTrue(text[qm.proof_offset(text):].startswith("| 0 => rfl"))


class SummaryTest(unittest.TestCase):
    def test_summary_across_files(self) -> None:
        files = {"A.lean": qm.measure_file(BASIC), "B.lean": qm.measure_file(OTHER)}
        s = qm.summarize(files)
        self.assertEqual(s["theorems"], 5)
        self.assertEqual(s["long_proofs_40_per_1000"], round(1000 * 1 / 5, 2))
        # No line of 40 or more characters occurs in both files.
        self.assertEqual(s["repeated_line_share"], 0)
        self.assertEqual(s["debt"]["erw"], 1)

    def test_repeated_line_in_another_file(self) -> None:
        line = "  simp only [double, Nat.mul_comm, Nat.add_comm, Nat.mul_one, Nat.one_mul, Nat.zero_add, Nat.add_zero, h]"
        copy = f"theorem copy (n : Nat) (h : n = n) : Foo.double n = 2 * n := by\n{line}\n"
        files = {"A.lean": qm.measure_file(BASIC), "C.lean": qm.measure_file(copy)}
        keylines = sum(len(f["keylines"]) for f in files.values())
        # The simp line appears once in each file, so it counts once in each.
        self.assertEqual(qm.summarize(files)["repeated_line_share"], round(2 / keylines, 4))


def git(repo: Path, *args: str) -> str:
    return subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True, text=True).stdout


def make_repo(tmp: Path) -> Path:
    """A repository whose one commit holds BASIC in MathlibExt and OTHER in Domains."""
    repo = tmp / "repo"
    (repo / "MathlibExt").mkdir(parents=True)
    (repo / "Domains").mkdir()
    git(tmp, "init", "-q", str(repo))
    git(repo, "config", "user.email", "t@example.com")
    git(repo, "config", "user.name", "t")
    (repo / "MathlibExt" / "A.lean").write_text(BASIC)
    (repo / "Domains" / "B.lean").write_text(OTHER)
    git(repo, "add", "-A")
    git(repo, "commit", "-q", "-m", "base")
    return repo


class RunTest(unittest.TestCase):
    def test_run_and_change(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = make_repo(Path(tmp))
            base = git(repo, "rev-parse", "HEAD").strip()
            # The change drops the docstring of `double` and adds a second erw.
            (repo / "MathlibExt" / "A.lean").write_text(
                BASIC.replace("/-- The doubling map. -/\n", "").replace("  erw [double]", "  erw [double]\n  erw [double]"))
            git(repo, "commit", "-q", "-am", "change")
            out = Path(tmp) / "out"
            s = qm.run(argparse.Namespace(out=str(out), ref="HEAD", base=base, mathlib=None), repo=repo)
            self.assertEqual(s["libraries"]["MathlibExt"]["theorems"], 3)
            self.assertEqual(s["libraries"]["Domains"]["theorems"], 2)
            self.assertEqual(s["libraries"]["CSLibExt"]["files"], 0)
            self.assertEqual(s["all"]["theorems"], 5)
            ch = s["change"]
            self.assertEqual(ch["files"], 1)
            self.assertIn(dict(path="MathlibExt/A.lean", measure="erw", added=1), ch["added"])
            self.assertEqual(ch["removed_documented"], ["MathlibExt/A.lean: double"])
            written = json.loads((out / "summary.json").read_text())
            self.assertEqual(written["commit"], git(repo, "rev-parse", "HEAD").strip())
            self.assertEqual(written["version"], qm.VERSION)
            self.assertIn("removes documented `MathlibExt/A.lean: double`", (out / "summary.md").read_text())
            with self.assertRaises(SystemExit):  # never overwrite a previous run
                qm.run(argparse.Namespace(out=str(out), ref="HEAD", base=None, mathlib=None), repo=repo)

    def test_change_is_counted_from_the_merge_base_and_follows_renames(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = make_repo(Path(tmp))
            start = git(repo, "rev-parse", "--abbrev-ref", "HEAD").strip()
            branch_point = git(repo, "rev-parse", "HEAD").strip()
            # The branch moves A.lean unchanged and adds an erw to B.lean.
            git(repo, "checkout", "-q", "-b", "feature")
            (repo / "MathlibExt" / "Sub").mkdir()
            git(repo, "mv", "MathlibExt/A.lean", "MathlibExt/Sub/A.lean")
            with open(repo / "Domains" / "B.lean", "a") as f:
                f.write("\ntheorem uses_erw (n : Nat) : Foo.double n = 2 * n := by\n  erw [Foo.double]\n")
            git(repo, "commit", "-q", "-am", "feature")
            # Meanwhile the base gains a documented declaration and loses A.lean's erw.
            git(repo, "checkout", "-q", start)
            (repo / "MathlibExt" / "New.lean").write_text("/-- Fresh. -/\ntheorem fresh : True := trivial\n")
            (repo / "MathlibExt" / "A.lean").write_text(BASIC.replace("  erw [double]\n", ""))
            git(repo, "add", "-A")
            git(repo, "commit", "-q", "-m", "the base moves on")
            ch = qm.change(repo, start, "feature")
            self.assertEqual(ch["merge_base"], branch_point)
            self.assertEqual((ch["files"], ch["renamed"]), (2, 1))
            self.assertEqual(ch["added"], [dict(path="Domains/B.lean", measure="erw", added=1)])
            self.assertEqual(ch["removed_documented"], [])

    def test_moved_documented_declaration_is_not_removed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = make_repo(Path(tmp))
            base = git(repo, "rev-parse", "HEAD").strip()
            doc = "/-- The doubling map. -/\ndef double (n : Nat) : Nat := 2 * n\n"
            (repo / "MathlibExt" / "A.lean").write_text(BASIC.replace(doc, ""))
            with open(repo / "Domains" / "B.lean", "a") as f:
                f.write("\n" + doc)
            git(repo, "commit", "-q", "-am", "move double")
            self.assertEqual(qm.change(repo, base, "HEAD")["removed_documented"], [])


if __name__ == "__main__":
    unittest.main()
