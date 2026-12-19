#!/usr/bin/env python3
"""Tests for scripts/bump/bump_branch.py.

Run with: python3 scripts/bump/test_bump_branch.py
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import bump_branch as bb  # noqa: E402

TOOL = HERE / "bump_branch.py"


class MergeAdjacentTest(unittest.TestCase):
    BASE = "import A\n\n/-- doc -/\ndef x := 1\n\ntheorem t := rfl\n"

    def test_neighbouring_lines_merge(self):
        ours = self.BASE.replace("def x", "noncomputable def x")
        theirs = self.BASE.replace("/-- doc -/", "/-- A restated\ndocstring. -/")
        expected = "import A\n\n/-- A restated\ndocstring. -/\nnoncomputable def x := 1\n\ntheorem t := rfl\n"
        self.assertEqual(bb.merge_adjacent(self.BASE, ours, theirs), expected)
        self.assertEqual(bb.merge_conflicts_adjacent(self.BASE, ours, theirs), expected)

    def test_what_needs_a_person(self):
        same_line = (self.BASE.replace("def x := 1", "noncomputable def x := 1"),
                     self.BASE.replace("def x := 1", "def x : Nat := 1"))
        # The bump inserts a theorem before `def f`; main inserts the same theorem and renames `f`.
        base = "a\ndef f := 0\nb\n"
        duplicate = ("a\ntheorem t : True := trivial\ndef f := 0\nb\n",
                     "a\ntheorem t : True := trivial\ndef g := 0\nb\n")
        insertion_by_a_deletion = ("a\nX\ndef f := 0\nb\n", "a\nb\n")
        for ours, theirs in (same_line, duplicate, insertion_by_a_deletion):
            with self.subTest(ours=ours):
                b = self.BASE if ours in same_line else base
                self.assertIsNone(bb.merge_conflicts_adjacent(b, ours, theirs))
        self.assertIsNone(bb.merge_adjacent("a\nb\n", "a\nX\nb\n", "a\nY\nb\n"))
        self.assertIsNone(bb.merge_adjacent("a\nb\nc\n", "a\nB\nc\n", "a\nb\nX\nc\n"))
        self.assertIsNone(bb.merge_adjacent("a\nb\nc\n", "a\nY\nc\n", "a\nb\nY\n"), "both sides write the same line")
        # Both replacements grow into their seam: two versions of `ready` would come out.
        base = "def f := 0\ndef g := 0\n"
        ours = "def f := 1\ntheorem ready : True := trivial\ndef g := 0\n"
        theirs = "def f := 0\ntheorem ready : True := by trivial\ndef g := 1\n"
        self.assertIsNone(bb.merge_conflicts_adjacent(base, ours, theirs))
        # The same with equal line counts: the bump also drops a comment above `f`.
        base = "-- Old comment\ndef f := 0\ndef g := 0\n"
        ours = "def f := 1\ntheorem ready : True := trivial\ndef g := 0\n"
        theirs = "-- Old comment\ndef f := 0\ntheorem ready : True := by trivial\ndef g := 1\n"
        self.assertIsNone(bb.merge_conflicts_adjacent(base, ours, theirs))
        # Only a whole doc comment beside one edited code line merges.
        self.assertIsNone(bb.merge_adjacent("/-- a\nb -/\ndef x := 1\n", "/-- a\nb -/\nnoncomputable def x := 1\n",
                                            "/-- a\nc\n"))
        self.assertIsNone(bb.merge_adjacent("-- note\ndef x := 1\n", "-- note\ndef y := 1\n", "-- better note\ndef x := 1\n"))

    def test_clean_regions_keep_gits_merge(self):
        lines = [f"line {i}\n" for i in range(30)]
        lines[4] = "/-- doc -/\n"
        base = "".join(lines)
        ours = "".join(lines[:5] + ["ours\n"] + lines[6:20] + ["far ours\n"] + lines[20:])
        theirs = "".join(lines[:4] + ["/-- new doc -/\n"] + lines[5:])
        self.assertEqual(bb.merge_conflicts_adjacent(base, ours, theirs),
                         "".join(lines[:4] + ["/-- new doc -/\n", "ours\n"] + lines[6:20] + ["far ours\n"] + lines[20:]))

    def test_marker_lines_in_the_file_are_left_alone(self):
        example = "".join(f"{c * 40} example\n" for c in "<|=>")
        base = example + "/-- doc -/\ndef x := 1\n"
        ours = example + "/-- doc -/\nnoncomputable def x := 1\n"
        theirs = example + "/-- new doc -/\ndef x := 1\n"
        self.assertEqual(bb.marker_size(base, ours, theirs), 41)
        self.assertEqual(bb.merge_conflicts_adjacent(base, ours, theirs),
                         example + "/-- new doc -/\nnoncomputable def x := 1\n")

    def test_only_lf_ends_a_line(self):
        # Git sees one line here, changed on both sides; U+2028 or a form feed must not split it.
        for sep in ("\u2028", "\x0c", "\x0b", "\x85"):
            base = f"/-- doc -/{sep}def x := 1\nrest\n"
            ours = f"/-- doc -/{sep}noncomputable def x := 1\nrest\n"
            theirs = f"/-- new doc -/{sep}def x := 1\nrest\n"
            self.assertIsNone(bb.merge_conflicts_adjacent(base, ours, theirs), repr(sep))
        self.assertEqual(bb.lines_of("a\r\nb\u2028c\nd"), ["a\r\n", "b\u2028c\n", "d"])
        self.assertEqual(bb.lines_of(""), [])

    def test_line_endings_are_kept(self):
        base = "a\r\n/-- doc -/\r\ndef x := 1\r\nb\r\n"
        ours = base.replace("def x", "noncomputable def x")
        theirs = base.replace("/-- doc -/", "/-- new -/")
        self.assertEqual(bb.merge_conflicts_adjacent(base, ours, theirs),
                         "a\r\n/-- new -/\r\nnoncomputable def x := 1\r\nb\r\n")


class GitTest(unittest.TestCase):
    """End to end on a scratch repository: main and a bump branch diverge from a common base."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Test")
        self.git("config", "user.email", "test@example.com")

    def tearDown(self):
        self.tmp.cleanup()

    def git(self, *args, check=True):
        return subprocess.run(["git", *args], cwd=self.repo, check=check, capture_output=True, text=True)

    def tool(self, *args):
        env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
        return subprocess.run([sys.executable, str(TOOL), *args], cwd=self.repo, capture_output=True,
                              text=True, env=env)

    def write(self, files: dict[str, str], message: str = "edit") -> None:
        for path, text in files.items():
            target = self.repo / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text)
        self.git("add", "-A")
        self.git("commit", "-q", "-m", message)

    def base_tree(self):
        files = {f"library/MathlibExt/{n}.lean": f"/-- {n} doc -/\ndef {n.lower()} := 1\n\n\ntheorem {n.lower()}_eq := rfl\n"
                 for n in "ABCD"}
        self.write(files, "base")
        return files

    def diverge(self, bump_edits, main_edits, main_message="Restate docstrings (#961)"):
        """Commit the bump's and main's edits on top of the base tree; end on the bump branch."""
        files = self.base_tree()
        self.git("checkout", "-q", "-b", "bump")
        self.write({path: files[path].replace(old, new) for path, (old, new) in bump_edits.items()}, "bump")
        self.git("checkout", "-q", "main")
        self.write({path: files[path].replace(old, new) for path, (old, new) in main_edits.items()}, main_message)
        self.git("checkout", "-q", "bump")
        return files

    def test_status_and_a_clean_merge(self):
        a, b, c = (f"library/MathlibExt/{n}.lean" for n in "ABC")
        self.diverge({a: ("theorem a_eq := rfl", "theorem a_eq : a = 1 := rfl"),
                      c: ("def c", "noncomputable def c")},
                     {a: ("/-- A doc -/", "/-- A, restated -/"), b: ("/-- B doc -/", "/-- B, restated -/")})
        status = json.loads(self.tool("status", "--main", "main", "--json").stdout)
        self.assertEqual((status["conflicts_with_main"], status["main_prs_since"]), ([], [961]))
        self.assertEqual((status["files_changed"], status["lean_files_changed"]), (2, 2))
        proc = self.tool("merge-main", "--main", "main")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("committed", proc.stdout)
        self.assertEqual(self.git("rev-list", "--count", "--merges", "HEAD").stdout.strip(), "1")
        self.assertEqual(self.git("status", "--porcelain").stdout, "")
        merged_a = (self.repo / a).read_text()
        self.assertIn("/-- A, restated -/", merged_a)
        self.assertIn("a_eq : a = 1", merged_a)
        self.assertEqual(self.tool("merge-main", "--main", "main").stdout.strip(), "main is already merged")

    def test_lean_conflict_is_left_to_the_user(self):
        d = "library/MathlibExt/D.lean"
        self.diverge({d: ("def d := 1", "noncomputable def d := 1")}, {d: ("def d := 1", "def d : Nat := 1")},
                     "Type d (#5)")
        status = json.loads(self.tool("status", "--main", "main", "--json").stdout)
        self.assertEqual(status["conflicts_with_main"], [d])
        head = self.git("rev-parse", "HEAD").stdout
        proc = self.tool("merge-main", "--main", "main", "--adjacent")
        self.assertEqual(proc.returncode, 3, proc.stdout + proc.stderr)
        self.assertIn(f"  {d}", proc.stdout)
        self.assertNotEqual(self.git("ls-files", "-u", "--", d).stdout, "")
        self.assertEqual(self.git("rev-parse", "HEAD").stdout, head)
        proc = self.tool("merge-main", "--main", "main")
        self.assertEqual(proc.returncode, 2)
        self.assertIn("already in progress", proc.stderr)

    def test_adjacent_resolves_neighbouring_edits(self):
        d = "library/MathlibExt/D.lean"
        self.diverge({d: ("def d := 1", "noncomputable def d := 1")}, {d: ("/-- D doc -/", "/-- D, restated -/")},
                     "Restate docstrings (#7)")
        self.assertEqual(self.tool("merge-main", "--main", "main", "--no-commit").returncode, 3)
        self.git("merge", "--abort")
        proc = self.tool("merge-main", "--main", "main", "--adjacent")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn(f"{d}: merged changes to neighbouring lines", proc.stdout)
        self.assertIn("/-- D, restated -/\nnoncomputable def d := 1", (self.repo / d).read_text())
        self.assertEqual(self.git("rev-list", "--count", "--merges", "HEAD").stdout.strip(), "1")
        self.assertEqual(self.git("status", "--porcelain").stdout, "")

    def test_adjacent_leaves_a_file_without_a_final_newline(self):
        self.base_tree()
        e = "library/MathlibExt/E.lean"
        self.write({e: "/-- E doc -/\ndef e := 1"}, "add E")
        self.git("checkout", "-q", "-b", "bump")
        self.write({e: "/-- E doc -/\nnoncomputable def e := 1"}, "bump")
        self.git("checkout", "-q", "main")
        self.write({e: "/-- E, restated -/\ndef e := 1"}, "Restate (#8)")
        self.git("checkout", "-q", "bump")
        proc = self.tool("merge-main", "--main", "main", "--adjacent")
        self.assertEqual(proc.returncode, 3, proc.stdout + proc.stderr)
        self.assertIn(e, proc.stdout)

    def test_a_bracketed_file_name_is_not_a_pattern(self):
        self.base_tree()
        fancy, plain = "library/MathlibExt/Notes[1].lean", "library/MathlibExt/Notes1.lean"
        self.write({fancy: "/-- doc -/\ndef n := 1\n", plain: "def m := 1\n"}, message="notes")
        self.git("checkout", "-q", "-b", "bump")
        self.write({fancy: "/-- doc -/\nnoncomputable def n := 1\n", plain: "def m := 2\n"}, message="bump")
        self.git("checkout", "-q", "main")
        self.write({fancy: "/-- new doc -/\ndef n := 1\n", plain: "def m := 3\n"}, message="Notes (#4)")
        self.git("checkout", "-q", "bump")
        head = self.git("rev-parse", "HEAD").stdout
        proc = self.tool("merge-main", "--main", "main", "--adjacent")
        self.assertEqual(proc.returncode, 3, proc.stdout + proc.stderr)
        self.assertIn(f"{fancy}: merged changes to neighbouring lines", proc.stdout)
        self.assertNotEqual(self.git("ls-files", "-u", "--", plain).stdout, "", "the other file must stay unmerged")
        self.assertEqual(self.git("rev-parse", "HEAD").stdout, head)

    def test_a_merge_can_be_aborted_and_retried(self):
        a = "library/MathlibExt/A.lean"
        self.diverge({a: ("theorem a_eq := rfl", "theorem a_eq : a = 1 := rfl")},
                     {a: ("/-- A doc -/", "/-- A, restated -/")})
        head = self.git("rev-parse", "HEAD").stdout
        self.assertEqual(self.tool("merge-main", "--main", "main", "--no-commit").returncode, 0)
        self.assertEqual(self.git("rev-parse", "HEAD").stdout, head)
        self.git("merge", "--abort")
        proc = self.tool("merge-main", "--main", "main", "--no-commit")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_refuses_a_dirty_tree(self):
        self.base_tree()
        self.git("checkout", "-q", "-b", "bump")
        (self.repo / "library/MathlibExt/A.lean").write_text("changed\n")
        proc = self.tool("merge-main", "--main", "main")
        self.assertEqual(proc.returncode, 2)
        self.assertIn("uncommitted changes", proc.stderr)

    def test_breakage_names_candidate_pull_requests(self):
        files = self.base_tree()
        self.git("checkout", "-q", "-b", "bump")
        self.write({"library/MathlibExt/A.lean": files["library/MathlibExt/A.lean"] + "-- bump\n"}, message="bump")
        log = self.repo.parent / f"{self.repo.name}-build.log"
        log.write_text("✖ [2/3] Building MathlibExt.B (2.0s)\n")
        proc = self.tool("breakage", str(log), "--main", "main")
        self.assertEqual(proc.returncode, 2, "no merge of main on the branch yet")
        self.assertIn("--since", proc.stderr)
        self.git("checkout", "-q", "main")
        self.write({"library/MathlibExt/B.lean": files["library/MathlibExt/B.lean"] + "theorem new := rfl\n"},
                   message="Prove a new theorem (#123)")
        self.git("checkout", "-q", "bump")
        self.git("merge", "-q", "--no-edit", "main")
        log.write_text("✔ [1/3] Built MathlibExt.A (1.0s)\n"
                       "✖ [2/3] Building MathlibExt.B (2.0s)\n"
                       "✖ [3/4] Building MathlibExt.Étale (2.0s)\n"
                       "error: ././././library/MathlibExt/C.lean:3:4: unknown identifier\n")
        self.assertEqual(bb.failing_modules(log.read_text()), ["MathlibExt.B", "MathlibExt.Étale", "MathlibExt.C"])
        proc = self.tool("breakage", str(log), "--main", "main")
        log.unlink()
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("candidate pull requests", proc.stdout)
        self.assertIn("Prove a new theorem (#123)", proc.stdout)
        self.assertIn("MathlibExt.C\n  not changed on main", proc.stdout)
        self.assertIn("MathlibExt.Étale\n  not a file of this repository", proc.stdout)

    def test_breakage_during_a_merge_sees_files_main_added(self):
        files = self.base_tree()
        self.git("checkout", "-q", "-b", "bump")
        self.write({"library/MathlibExt/A.lean": files["library/MathlibExt/A.lean"] + "-- bump\n"}, message="bump")
        self.git("checkout", "-q", "main")
        self.write({"library/MathlibExt/New.lean": "theorem new := rfl\n"}, message="Add a new module (#124)")
        self.git("checkout", "-q", "bump")
        self.git("merge", "-q", "--no-commit", "main")
        log = self.repo.parent / f"{self.repo.name}-merge.log"
        log.write_text("✖ [2/3] Building MathlibExt.New (2.0s)\n")
        proc = self.tool("breakage", str(log), "--main", "main")
        log.unlink()
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("MathlibExt.New\n  ", proc.stdout)
        self.assertIn("Add a new module (#124)", proc.stdout)


if __name__ == "__main__":
    unittest.main()
