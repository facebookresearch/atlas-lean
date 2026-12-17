"""Tests of scripts/graph/work_tasks.py, the writer of tasks.json.gz. No network."""

import contextlib
import copy
import gzip
import io
import json
import os
import sys
import tempfile
import unittest
from datetime import datetime, timezone
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import work_tasks  # noqa: E402


def setUpModule():
    # In GitHub Actions, the failure paths these tests take would print error annotations on the run; the tests of
    # those annotations set GITHUB_ACTIONS themselves.
    patch = mock.patch.dict(os.environ)
    patch.start()
    unittest.addModuleCleanup(patch.stop)
    os.environ.pop("GITHUB_ACTIONS", None)

FIXTURES = Path(__file__).resolve().parent / "fixtures" / "work"
COMMIT = "c" * 40
WHEN = datetime(2026, 12, 15, 12, tzinfo=timezone.utc)


def lists():
    return (json.loads((FIXTURES / "work-list.json").read_text()),
            json.loads((FIXTURES / "graph-tasks.json").read_text()))


class Build(unittest.TestCase):
    def test_the_lists_become_tasks_and_nodes_with_their_areas(self):
        work_list, graph_tasks = lists()
        tasks = work_tasks.build(work_list, graph_tasks, COMMIT, "2026-12-15T07:00:00+01:00", WHEN)
        self.assertEqual(work_tasks.check(tasks), tasks)
        self.assertEqual((tasks["commit"], tasks["commit_date"], tasks["built_at"]),
                         (COMMIT, "2026-12-15T06:00:00Z", "2026-12-15T12:00:00Z"))
        self.assertEqual(tasks["tasks"][1], {"id": "af_" + f"{2:024x}",
                                             "node": "Biology/population-genetics/hardy-weinberg", "phase": "statement",
                                             "lean": ["Domains.Biology.hardyWeinberg"],
                                             "area": "Biology/population-genetics"})
        self.assertEqual([node["id"] for node in tasks["nodes"]],
                         ["Algebra/rings/noetherian", "Combinatorics/graphs/turan, extremal"])
        # Nothing else from Autoform's lists is carried: no title, no revision.
        self.assertNotIn("title", json.dumps(tasks))

    def test_refusals(self):
        work_list, graph_tasks = lists()
        cases = {
            "another format": (dict(work_list, schema="autoform-work/v1"), graph_tasks),
            "no task": (dict(work_list, items=[]), graph_tasks),
            "a proof without declarations": (
                dict(work_list, items=[dict(work_list["items"][2], lean_targets=[])]), graph_tasks),
            "a task not ready": (dict(work_list, items=[dict(work_list["items"][0], ready=False)]), graph_tasks),
            "two tasks with one id": (
                dict(work_list, items=[work_list["items"][0], dict(work_list["items"][1],
                                                                    article_id=work_list["items"][0]["article_id"])]),
                graph_tasks),
            "a node in both lists": (work_list, dict(graph_tasks, items=[{"node_id": "Algebra/groups/sylow"}])),
            "a node id on two lines": (work_list, dict(graph_tasks, items=[{"node_id": "A/b\nc"}])),
            "a node twice": (work_list, dict(graph_tasks, items=graph_tasks["items"] * 2)),
            "the site's format of the nodes": (work_list, {"schema": "atlas-graph-tasks/v1", "nodes": []}),
            "lists of two graphs": (work_list, dict(graph_tasks, source_revision="e" * 64)),
            "nodes without a source_revision": (work_list, {k: v for k, v in graph_tasks.items()
                                                            if k != "source_revision"}),
        }
        for name, (one, two) in cases.items():
            with self.subTest(name):
                with self.assertRaises(work_tasks.Failure):
                    work_tasks.build(copy.deepcopy(one), copy.deepcopy(two), COMMIT, "2026-12-15T06:00:00Z", WHEN)
        for commit, date in (("HEAD", "2026-12-15T06:00:00Z"), (COMMIT, "2026-12-15"), (COMMIT, "")):
            with self.subTest(commit=commit, date=date), self.assertRaises(work_tasks.Failure):
                work_tasks.build(work_list, graph_tasks, commit, date, WHEN)

    def test_check_refuses_anything_more_or_less(self):
        work_list, graph_tasks = lists()
        tasks = work_tasks.build(work_list, graph_tasks, COMMIT, "2026-12-15T06:00:00Z", WHEN)
        for broken in (dict(tasks, title="x"), dict(tasks, tasks=[dict(tasks["tasks"][0], title="x")]),
                       dict(tasks, tasks=[]), dict(tasks, nodes=[{"id": "A/b", "area": "B"}])):
            with self.assertRaises(work_tasks.Failure):
                work_tasks.check(broken)


class Command(unittest.TestCase):
    def test_writes_the_same_bytes_and_checks_them(self):
        with tempfile.TemporaryDirectory() as temp:
            out = Path(temp) / "tasks.json.gz"
            args = ["--list", str(FIXTURES / "work-list.json"), "--nodes", str(FIXTURES / "graph-tasks.json"),
                    "--commit", COMMIT, "--commit-date", "2026-12-15T07:00:00+01:00", "--output", str(out)]
            self.assertEqual(work_tasks.main(args), 0)
            tasks = json.loads(gzip.decompress(out.read_bytes()))
            self.assertEqual(len(tasks["tasks"]), 4)
            self.assertEqual(work_tasks.main(["--check", str(out)]), 0)
            self.assertEqual(out.read_bytes()[4:8], b"\0\0\0\0")  # no time in the gzip header
            out.write_bytes(gzip.compress(b'{"schema": "atlas-work-tasks/v1"}'))
            self.assertEqual(work_tasks.main(["--check", str(out)]), 1)
            # In GitHub Actions the failure shows as an annotation too.
            printed, said = io.StringIO(), io.StringIO()
            with mock.patch.dict(work_tasks.os.environ, {"GITHUB_ACTIONS": "true"}), \
                    contextlib.redirect_stdout(printed), contextlib.redirect_stderr(said):
                self.assertEqual(work_tasks.main(["--check", str(out)]), 1)
            message = said.getvalue().removeprefix("error: ").rstrip("\n")
            self.assertEqual(printed.getvalue(), f"::error title=work-tasks::{message}\n")


if __name__ == "__main__":
    unittest.main()
