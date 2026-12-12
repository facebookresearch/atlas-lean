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
"""Tests for the statement-quality metric of scripts/metrics/llm_metrics.py; no model calls."""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import llm_metrics as lm  # noqa: E402

MODULE = """module

public import Mathlib.Data.Nat.Basic

theorem hidden_by_module : True := trivial

@[expose] public section

namespace A

/-- An example that must not be scanned:
```
theorem in_docstring : True := trivial
end A
```
-/
theorem documented : True := trivial

/-- **Doubling.** -/
@[simp]
theorem same (n : ℕ) : 2 * n = n + n := by
  omega

private lemma helper : True := trivial

end A

namespace B

theorem same : True := trivial

/- a comment
theorem in_comment : True := trivial
-/

theorem _root_.rooted : True := trivial

private section

theorem in_private_section : True := trivial

end

theorem after_private_section : True := trivial

end B

end
"""

PLAIN = """namespace C

lemma moved : 1 = 1 := rfl

end C
"""


def good(score: int = 5) -> str:
    return json.dumps({r: dict(score=score, reason="because") for r in lm.SQ_RUBRICS})


def git(repo: Path, *args: str, date: str = "") -> None:
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
               GIT_COMMITTER_EMAIL="t@t")
    if date:
        env.update(GIT_AUTHOR_DATE=date, GIT_COMMITTER_DATE=date)
    subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True, env=env)


class StatementsTest(unittest.TestCase):
    def test_uses_this_checkouts_source_diagnostics(self):
        scripts = Path(lm.__file__).resolve().parent
        with tempfile.TemporaryDirectory() as other:
            Path(other, "source_diagnostics.py").write_text("def clean_source(text):\n    return ''\n")
            code = ("import sys; before = list(sys.path); import llm_metrics; unchanged = sys.path == before; "
                    "import source_diagnostics; "   # another checkout's helper, imported before first use
                    "rows = llm_metrics.sq_statements('/- theorem hidden : True := trivial -/\\ntheorem t : True := trivial', "
                    "'Domains/A.lean'); print([r['id'] for r in rows], unchanged, source_diagnostics.__file__)")
            out = subprocess.run([sys.executable, "-P", "-c", code], capture_output=True, text=True,
                                 env={**os.environ, "PYTHONPATH": f"{other}{os.pathsep}{scripts}"})
            self.assertEqual(out.returncode, 0, out.stderr)
            names, unchanged, shadow = out.stdout.rsplit(" ", 2)
            self.assertEqual((names, unchanged), ("['t']", "True"))   # the comment was cleaned, not scanned
            self.assertTrue(shadow.strip().startswith(str(Path(other).resolve())) or other in shadow)

    def test_qualified_names_and_module_visibility(self):
        rows = lm.sq_statements(MODULE, "MathlibExt/X.lean")
        self.assertEqual([r["id"] for r in rows], ["A.documented", "A.same", "B.same", "rooted", "B.after_private_section"])
        self.assertTrue(rows[1]["text"].startswith("/-- **Doubling.**"))
        self.assertIn("omega", rows[1]["text"])
        self.assertNotIn("helper", rows[1]["text"])

    def test_non_module_files_are_public_by_default(self):
        self.assertEqual([r["id"] for r in lm.sq_statements(PLAIN, "MathlibExt/C.lean")], ["C.moved"])


class AddedSinceTest(unittest.TestCase):
    def test_a_statement_the_move_to_library_relocates_is_not_new(self):
        # A base from before the libraries moved under library/: the file the move relocates is read at its earlier
        # path, so only the statement added since counts as new.
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            git(repo, "init", "-q")
            (repo / "MathlibExt").mkdir()
            (repo / "MathlibExt" / "X.lean").write_text("theorem kept : True := trivial\n")
            (repo / "MathlibExt" / "C.lean").write_text("theorem moved : True := trivial\n")
            git(repo, "add", "-A"); git(repo, "commit", "-qm", "base")
            base = subprocess.run(["git", "-C", str(repo), "rev-parse", "HEAD"], capture_output=True,
                                  text=True, check=True).stdout.strip()
            (repo / "library").mkdir()
            (repo / "MathlibExt").rename(repo / "library" / "MathlibExt")
            (repo / "library" / "MathlibExt" / "Y.lean").write_text("theorem fresh : True := trivial\n")
            # A statement the same change moves into another file is not new either.
            (repo / "library" / "MathlibExt" / "C.lean").rename(repo / "library" / "MathlibExt" / "D.lean")
            git(repo, "add", "-A"); git(repo, "commit", "-qm", "move")
            current = lm.sq_population(repo, "HEAD")
            self.assertEqual(sorted(r["id"] for r in current), ["fresh", "kept", "moved"])
            self.assertEqual([r["id"] for r in lm.sq_added_since(repo, base, "HEAD", current)], ["fresh"])


class VerdictTest(unittest.TestCase):
    def test_only_complete_valid_verdicts_count(self):
        verdict, error = lm.sq_parse_verdict(0, good(4))
        self.assertIsNone(error)
        self.assertEqual(verdict["scores"]["tactics"]["score"], 4)
        self.assertIsNone(verdict["cost_usd"])
        bad = json.loads(good())
        del bad["faithfulness"]
        cases = {
            "exit": (1, good()),
            "json": (0, "not json"),
            "array": (0, "[]"),
            "missing": (0, json.dumps(bad)),
            "extra": (0, json.dumps(dict(json.loads(good()), note="unrequested"))),
            "range": (0, good(6)),
            "bool": (0, good().replace('"score": 5', '"score": true')),
            "reason": (0, good().replace('"because"', '"  "')),
        }
        for name, (code, stdout) in cases.items():
            with self.subTest(name):
                self.assertIsNone(lm.sq_parse_verdict(code, stdout)[0])


    def test_codex_call_pins_sol_and_uses_the_read_only_profile(self):
        row = lm.sq_statements(PLAIN, "MathlibExt/C.lean")[0]
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)

            def fake_codex(cmd, **kwargs):
                self.assertEqual(cmd[:4], ["codex", "-a", "never", "exec"])
                self.assertEqual(cmd[cmd.index("--model") + 1], "gpt-6.2-sol")
                self.assertIn('default_permissions="quality_review"', cmd)
                self.assertIn("permissions.quality_review.network.enabled=false", cmd)
                self.assertIn("mcp_servers={}", cmd)
                self.assertIn('web_search="disabled"', cmd)
                self.assertEqual(kwargs["cwd"], out / "source")
                self.assertIn("C.moved", kwargs["input"])
                schema = Path(cmd[cmd.index("--output-schema") + 1])
                self.assertEqual(json.loads(schema.read_text()), lm.SQ_SCHEMA)
                Path(cmd[cmd.index("--output-last-message") + 1]).write_text(good(4))
                return subprocess.CompletedProcess(cmd, 0)

            with mock.patch.object(lm.subprocess, "run", side_effect=fake_codex) as proc:
                verdict, error = lm.sq_judge(row, out, "rubrics")
            proc.assert_called_once()
        self.assertIsNone(error)
        self.assertEqual(verdict["scores"]["faithfulness"]["score"], 4)


class RunTest(unittest.TestCase):
    def setUp(self):
        boundary = mock.patch.object(lm, "sq_verify_codex_boundary")
        self.boundary = boundary.start()
        self.addCleanup(boundary.stop)
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name)
        self.mathlib = root / "mathlib"
        self.mathlib.mkdir()
        git(self.mathlib, "init", "-q")
        (self.mathlib / "Mathlib").mkdir()
        (self.mathlib / "Mathlib" / "Basic.lean").write_text("theorem m : True := trivial\n")
        git(self.mathlib, "add", "-A"); git(self.mathlib, "commit", "-qm", "m")
        pin = subprocess.run(["git", "-C", str(self.mathlib), "rev-parse", "HEAD"],
                             capture_output=True, text=True).stdout.strip()
        self.repo = root / "repo"
        (self.repo / "library" / "MathlibExt").mkdir(parents=True)
        git(self.repo, "init", "-q")
        (self.repo / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "mathlib", "rev": pin}]}))
        (self.repo / "library" / "MathlibExt" / "X.lean").write_text(MODULE)
        (self.repo / "library" / "MathlibExt" / "C.lean").write_text(PLAIN)
        git(self.repo, "add", "-A"); git(self.repo, "commit", "-qm", "base", date="2020-01-01T00:00:00")
        # Move C.moved to another file and add a new statement in an existing namespace.
        (self.repo / "library" / "MathlibExt" / "C.lean").unlink()
        (self.repo / "library" / "MathlibExt" / "D.lean").write_text(PLAIN + "\nnamespace C\n\ntheorem fresh : True := trivial\n\nend C\n")
        git(self.repo, "add", "-A"); git(self.repo, "commit", "-qm", "more")
        self.out = root / "out"

    def tearDown(self):
        self.tmp.cleanup()

    def args(self, **kw):
        base = dict(out=str(self.out), mathlib=str(self.mathlib), random=0, new=10, since="2021-01-01", jobs=2)
        base.update(kw)
        return argparse.Namespace(**base)

    def test_run_freezes_sources_and_finds_new_by_qualified_name(self):
        with mock.patch.object(lm, "sq_judge", lambda *a: lm.sq_parse_verdict(0, good())):
            summary = lm.sq_run(self.args(), self.repo)
        samples = [json.loads(line) for line in (self.out / "samples.jsonl").read_text().splitlines()]
        self.assertEqual([(s["stratum"], s["id"]) for s in samples], [("new", "C.fresh")])
        self.assertEqual((summary["status"], summary["population"]), ("complete", 7))
        self.assertTrue((self.out / "source" / "library" / "MathlibExt" / "D.lean").is_file())
        self.assertTrue((self.out / "mathlib" / "Mathlib" / "Basic.lean").is_file())
        self.assertFalse((self.out / "source" / ".git").exists())
        self.assertFalse((self.out / "source" / "lake-manifest.json").exists())
        with self.assertRaises(SystemExit):  # one run per directory
            lm.sq_run(self.args(), self.repo)

    def test_run_rejects_unpinned_mathlib(self):
        (self.mathlib / "x").write_text("x")
        git(self.mathlib, "add", "-A"); git(self.mathlib, "commit", "-qm", "drift")
        with self.assertRaises(SystemExit):
            lm.sq_run(self.args(), self.repo)
        self.assertFalse(self.out.exists())

    def test_failed_boundary_stops_before_judging(self):
        self.boundary.side_effect = SystemExit("source-only profile unavailable")
        with mock.patch.object(lm, "sq_judge") as judge, self.assertRaisesRegex(SystemExit, "source-only"):
            lm.sq_run(self.args(random=1, new=0), self.repo)
        judge.assert_not_called()
        self.assertFalse((self.out / "summary.json").exists())

    def test_summary_records_sol_and_unknown_cost(self):
        with mock.patch.object(lm, "sq_judge", lambda *a: lm.sq_parse_verdict(0, good(3))):
            summary = lm.sq_run(self.args(random=2, new=0), self.repo)
        self.assertEqual((summary["status"], summary["judged"], summary["cost_usd"]), ("complete", 2, None))
        self.assertEqual(summary["model"], "gpt-6.2-sol")
        self.assertEqual(summary["strata"]["random"]["all"]["mean"]["tactics"], 3.0)

    def test_run_aborts_if_a_checkout_moves_while_freezing(self):
        real = lm.snapshot
        for moved in ("source", "mathlib"):
            with self.subTest(moved):
                out = Path(str(self.out) + "-" + moved)

                def snap(repo, dest, roots, moved=moved):
                    row = real(repo, dest, roots)
                    return dict(row, commit="0" * 40) if dest.name == moved else row

                with mock.patch.object(lm, "snapshot", snap), \
                        mock.patch.object(lm, "sq_judge", lambda *a: self.fail("judged after a moved checkout")), \
                        self.assertRaisesRegex(SystemExit, "moved while freezing"):
                    lm.sq_run(self.args(out=str(out)), self.repo)
                self.assertFalse((out / "summary.json").exists())

    def test_run_rejects_uncommitted_sources(self):
        (self.repo / "library" / "MathlibExt" / "D.lean").write_text("theorem edited : True := trivial\n")
        with self.assertRaisesRegex(SystemExit, "uncommitted"):
            lm.sq_run(self.args(), self.repo)
        self.assertFalse(self.out.exists())

    def test_failed_and_malformed_judgments_make_the_run_incomplete(self):
        responses = iter([(0, good(4)), (0, "[]")])

        def fake(*a):
            code, stdout = next(responses)
            return lm.sq_parse_verdict(code, stdout)

        with mock.patch.object(lm, "sq_judge", fake):
            summary = lm.sq_run(self.args(random=2, new=0, jobs=1), self.repo)
        self.assertEqual(summary["status"], "incomplete")
        self.assertEqual((summary["sampled"], summary["judged"], summary["missing"]), (2, 1, 1))
        block = summary["strata"]["random"]["all"]
        self.assertEqual((block["sampled"], block["judged"], block["missing"]), (2, 1, 1))
        self.assertEqual(block["mean"]["faithfulness"], 4.0)
        self.assertEqual(json.loads((self.out / "summary.json").read_text()), summary)
        self.assertEqual(len((self.out / "results.jsonl").read_text().splitlines()), 1)
        self.assertEqual(len((self.out / "failures.jsonl").read_text().splitlines()), 1)
        with mock.patch.object(lm, "sq_judge", lambda *a: (_ for _ in ()).throw(RuntimeError("boom"))):
            summary = lm.sq_run(self.args(out=str(self.out) + "-2", random=2, new=0), self.repo)
        self.assertEqual((summary["status"], summary["judged"]), ("incomplete", 0))
        with mock.patch.object(lm, "SQ_REPO", self.repo), \
                mock.patch.object(lm, "sq_judge", lambda *a: lm.sq_parse_verdict(0, "[]")), \
                self.assertRaisesRegex(SystemExit, "lack a valid verdict"):
            lm.main(["statement-quality", "--out", str(self.out) + "-3", "--mathlib", str(self.mathlib), "--random", "1", "--new", "0"])

if __name__ == "__main__":
    unittest.main()
