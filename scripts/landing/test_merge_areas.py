#!/usr/bin/env python3
"""Tests for scripts/landing/merge_areas.py and .github/merge-areas.json: the file parses, every path tracked here
lies in one area, the build inputs and the graph's data lie where the tools put them, a merge task's branch names its
areas, and the command line.

    python3 -m unittest discover -s scripts/landing -p test_merge_areas.py -v
"""

from __future__ import annotations

import contextlib
import io
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(ROOT / "scripts"))

import ci_scope  # noqa: E402
import merge_areas  # noqa: E402

ENTRIES = merge_areas.load((ROOT / merge_areas.FILE).read_text(encoding="utf-8"))
# Files that are no merge-areas file: preflight and the in-progress list refuse them as this does.
INVALID = ('{"schema": "atlas-merge-areas/v1", "areas": {"lean": ["A/"], "lean": ["B/"]}}',  # a key twice
           '{"schema": "atlas-merge-areas/v1", "areas": {"lean": ["A/"], "docs": ["A/"]}}',  # an entry twice
           '{"schema": "atlas-merge-areas/v1", "areas": {"lean": "A/"}}',  # not a list
           '{"schema": "atlas-merge-areas/v1", "areas": {"lean": [3]}}',  # not a path
           '{"schema": "atlas-merge-areas/v1", "areas": {"other": ["A/"]}}',  # `other` is what no entry matches
           '{"schema": "atlas-merge-areas/v1", "areas": {"Lean files": ["A/"]}}',  # no branch can name it
           '{"schema": "atlas-merge-areas/v2", "areas": {"lean": ["A/"]}}', "[]", "not json")


class File(unittest.TestCase):
    def test_a_file_that_is_no_list_of_merge_areas_is_refused(self):
        for text in INVALID:
            with self.subTest(text=text), self.assertRaises(ValueError):
                merge_areas.load(text)

    def test_every_tracked_path_lies_in_one_area(self):
        listed = subprocess.run(["git", "-C", str(ROOT), "ls-files", "-z"], capture_output=True, check=False)
        if listed.returncode:
            self.skipTest("not in a checkout of the repository")
        paths = [path for path in listed.stdout.decode("utf-8", "surrogateescape").split("\0") if path]
        self.assertLessEqual({merge_areas.area_of(path, ENTRIES) for path in paths},
                             set(ENTRIES.values()) | {merge_areas.OTHER})

    def test_the_build_inputs_and_the_graphs_data_lie_where_the_tools_put_them(self):
        # Each library keeps its sources in library/<name>/, library/tests/<name>/ for a test library (lakefile.toml).
        sources = [f"library/{'tests/' if library.endswith('Test') else ''}{library}/A.lean"
                   for library in ci_scope.LIBRARIES]
        for path in sources + ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]:
            self.assertEqual(merge_areas.area_of(path, ENTRIES), "lean", path)
        for path in sorted(ci_scope.GRAPH_FILES) + ["graph/roadmap/A.md", "scripts/card-moves.d/A.jsonl"]:
            self.assertEqual(merge_areas.area_of(path, ENTRIES), "graph", path)
        self.assertEqual(merge_areas.area_of("scripts/graph/sync_wiki.py", ENTRIES), "scripts")
        self.assertEqual(merge_areas.area_of(merge_areas.FILE, ENTRIES), "workflows")  # the core maintainers' own
        self.assertEqual(merge_areas.area_of("NOTICE", ENTRIES), merge_areas.OTHER)

    def test_a_merge_tasks_head_branch_names_its_areas(self):
        for branch, areas in (("merge/lean+graph/adam-1", ["lean", "graph"]), ("merge/docs/a/b", ["docs"]),
                              ("merge/other+lean+other/x", ["other", "lean"]), ("merge/lean", None),
                              ("merge/lean/", None), ("merge/lean+nowhere/x", None), ("merges/lean/x", None),
                              ("feature/merge/lean/x", None), ("merge/Lean/x", None), (None, None)):
            self.assertEqual(merge_areas.task_areas(branch, ENTRIES), areas, branch)


class Command(unittest.TestCase):
    @staticmethod
    def run_main(*args: str, given: str = "") -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err), \
                mock.patch("sys.stdin", io.StringIO(given)):
            code = merge_areas.main(list(args))
        return code, out.getvalue(), err.getvalue()

    def test_it_prints_the_paths_outside_the_areas(self):
        self.assertEqual(self.run_main("lean", "graph", "--", "library/MathlibExt/A.lean", "graph/a.md"), (0, "", ""))
        self.assertEqual(self.run_main("lean", "--", "library/MathlibExt/A.lean", "docs/a.md", "NOTICE", "a\nb"),
                         (1, "docs/a.md\tdocs\nNOTICE\tother\na\\nb\tother\n", ""))
        self.assertEqual(self.run_main("other", "--", "NOTICE"), (0, "", ""))
        # With no path after `--`, they come from its input, one a line, as `gh pr diff N --name-only` gives them.
        self.assertEqual(self.run_main("lean", "--", given="library/MathlibExt/A.lean\ndocs/a.md\n"),
                         (1, "docs/a.md\tdocs\n", ""))
        for args in ((), ("lean",), ("--", "x"), ("nowhere", "--", "x"), ("lean", "--")):  # no path at all: refused
            self.assertEqual(self.run_main(*args)[0], 2, args)

    def test_it_reads_the_file_it_is_given_mains_copy(self):
        with tempfile.TemporaryDirectory() as temp:
            base = Path(temp) / "merge-areas.json"
            base.write_text(json.dumps({"schema": merge_areas.SCHEMA, "areas": {"lean": ["docs/"]}}))
            self.assertEqual(self.run_main("--file", str(base), "lean", "--", "docs/a.md"), (0, "", ""))
            base.write_text(INVALID[0])
            self.assertEqual(self.run_main("--file", str(base), "lean", "--", "docs/a.md")[0], 2)
        done = subprocess.run([sys.executable, "-I", str(HERE / "merge_areas.py"), "lean", "--", "docs/a.md"],
                              capture_output=True, text=True, check=False)
        self.assertEqual((done.returncode, done.stdout), (1, "docs/a.md\tdocs\n"))


if __name__ == "__main__":
    unittest.main()
