#!/usr/bin/env python3
"""Edge cases of merge tasks (docs/infra/merging.md#merge-tasks), against the code that decides them: the areas of
scripts/landing/merge_areas.py, preflight's --merge-task, and the in-progress list and picker of scripts/graph. A fake
GitHub and fixed clocks; no network.

    python3 -m unittest discover -s scripts/landing -p test_merge_tasks.py -v

"""

from __future__ import annotations

import contextlib
import datetime as dt
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "graph"))

import merge_areas  # noqa: E402
import next_task  # noqa: E402
import preflight  # noqa: E402
import test_preflight as tp  # noqa: E402
import work_in_progress  # noqa: E402

ENTRIES = merge_areas.load((HERE.parents[1] / merge_areas.FILE).read_text(encoding="utf-8"))  # this checkout's map
MAIN = "4" * 40
UTC = dt.timezone.utc
OWNERS = {"author", "other", "reviewer", "outsider"}  # test_preflight's: outsider is named, with read access alone
OPENED = dt.datetime(2026, 11, 23, 17, tzinfo=UTC)  # when held_task's #7100 opened, an hour before tp.NOW
SECOND = dt.timedelta(seconds=1)


def pull(login: str, opened: str, branch: str, state: str = "open", draft: bool = False) -> dict:
    return {"state": state, "draft": draft, "user": {"login": login}, "created_at": opened, "head": {"ref": branch}}


def github(*others: tuple[int, dict], own: dict | None = None, listed: dict | None = None, caller: str = "author",
           closures: dict | None = None) -> tp.FakeGitHub:
    """GitHub as merge_task reads it: #7100 (held_task's, from merge/lean+graph/adam, unless `own` changes it), the
    other pull requests from merge branches, each listed by its author's search unless `listed` says what each
    author's search lists, and each one's closings and reopenings (none by default)."""
    found = {"author": [7100]}
    for number, other in others:
        found.setdefault(other["user"]["login"], []).append(number)
    responses = tp.task_github(listed if listed is not None else found, **(own or {}))
    responses.update({f"/repos/{tp.REPO}/pulls/{number}": other for number, other in others})
    responses["/user"] = {"login": caller}
    responses["closures"] = closures or {}
    return tp.FakeGitHub(responses)


def problem(gh: tp.FakeGitHub, number: int = 7100, now: dt.datetime = tp.NOW) -> str | None:
    """Why merge task `number` holds nothing at `now`, as preflight says it; None when it holds its areas."""
    found = preflight.task_problem(preflight.merge_task(gh, number, MAIN, now, OWNERS), now)
    return found and found[0]


def holders(rows: list[tuple[int, str, str, list[str]]], now: dt.datetime, onboarded=OWNERS) -> dict:
    """Each area's holder as the in-progress list computes it, from rows (number, author, opened, areas)."""
    listed = [{"pr": n, "author": a, "created": c, "merge_task": {"areas": areas}} for n, a, c, areas in rows]
    found = work_in_progress.merge_holders(listed, {"lean", "graph", "docs", "other"}, onboarded, now)
    return {area: row and row["pr"] for area, row in found.items()}


class Branches(unittest.TestCase):
    """A merge task holds the areas its head branch names, merge/<area>[+<area>...]/<suffix>, among main's."""

    def test_branches_that_name_areas(self):
        for branch, areas in (("merge/lean/a", ["lean"]), ("merge/graph+lean/a", ["graph", "lean"]),
                              ("merge/lean+lean/a", ["lean"]), ("merge/lean+graph+lean/a", ["lean", "graph"]),
                              ("merge/other/a", ["other"]), ("merge/lean/a/b", ["lean"]),
                              ("merge/lean/merge/docs/a", ["lean"])):
            with self.subTest(branch=branch):
                self.assertEqual(merge_areas.task_areas(branch, ENTRIES), areas)

    def test_branches_that_name_none(self):
        """Wrong case, a missing or empty suffix, empty or doubled separators, an area main does not name (which
        voids the whole branch), anything around the name, and what is no branch name."""
        for branch in ("merge/Lean/a", "Merge/lean/a", "MERGE/LEAN/A", "merge/lean", "merge/lean/", "merge//a",
                       "merge/+lean/a", "merge/lean+/a", "merge/lean++graph/a", "merge/lean graph/a",
                       "merge/lean,graph/a", "merge/lean+nowhere/a", "merge/nowhere/a", "merge/lean-/a",
                       "merge/1lean/a", "refs/heads/merge/lean/a", " merge/lean/a", "merge/lean/a\n",
                       "merge/lean\n/a", "merges/lean/a", "fix/merge/lean/a", "", None, 7):
            with self.subTest(branch=branch):
                self.assertIsNone(merge_areas.task_areas(branch, ENTRIES))

    def test_a_merge_task_whose_branch_names_no_area_holds_nothing_and_blocks_nothing(self):
        for branch in ("merge/Lean/a", "merge/lean/", "merge/lean+nowhere/a", "merge/lean++graph/a"):
            with self.subTest(branch=branch):
                self.assertIn("names no merge areas", problem(github(own={"head": {"ref": branch}})))
                earlier = (7050, pull("other", "2026-11-23T16:00:00Z", branch))
                self.assertIsNone(problem(github(earlier)))


class Paths(unittest.TestCase):
    """A path lies in the area of the longest entry that matches it, a folder entry matching whole folders."""

    def test_the_area_of_a_path(self):
        for path, area in (("library/MathlibExt/A.lean", "lean"), ("library/tests/MathlibExtTest/A.lean", "lean"),
                           ("library/MathlibExtX/A.lean", "other"), ("library/MathlibExt", "other"),
                           ("MathlibExt/A.lean", "other"), ("lakefile.toml", "lean"),
                           ("sub/lakefile.toml", "other"), ("lakefile.toml.orig", "other"),
                           ("scripts/card-moves.jsonl", "graph"), ("scripts/card-moves.jsonl.orig", "scripts"),
                           ("scripts/card-moves.d/a.jsonl", "graph"), ("scripts/card-moves.dx/a", "scripts"),
                           ("scripts/graph/a.py", "scripts"), ("graph/a/b/c.md", "graph"),
                           (".github/merge-areas.json", "workflows"), (".github", "other"),
                           (".agents/skills/a/SKILL.md", "skills"), ("AGENTS.md", "skills"), ("docs", "other"),
                           ("docs/infra/merging.md", "docs"), ("README.md", "docs"), ("web/a.html", "web"),
                           ("autoform/a.py", "autoform"), ("NOTICE", "other"), ("formalization.yaml", "other")):
            with self.subTest(path=path):
                self.assertEqual(merge_areas.area_of(path, ENTRIES), area)

    def test_an_entry_that_no_path_can_match_is_refused(self):
        """area_of compares whole leading folders of a relative path, so an entry with a leading or doubled slash, a
        `.` or `..` part, or a wildcard matches nothing: its paths would fall into `other` without a word."""
        for entry in ("/docs/", "./docs/", "docs//", "docs/../web/", "docs/*", "docs/**/a.md"):
            with self.subTest(entry=entry), self.assertRaises(ValueError):
                merge_areas.load(json.dumps({"schema": merge_areas.SCHEMA, "areas": {"docs": [entry]}}))

    def test_a_blank_line_of_the_input_is_no_path(self):
        """With no PATH after `--` the paths come one a line: a blank line names no path (the command already says
        so when every line is blank), so it is not reported as a path in `other`."""
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()), \
                mock.patch("sys.stdin", io.StringIO("library/MathlibExt/A.lean\n\ngraph/a.md\n")):
            code = merge_areas.main(["lean", "graph", "--"])
        self.assertEqual((code, out.getvalue()), (0, ""))

    def test_a_path_of_spaces_is_a_path(self):
        """Git allows a name of spaces, or one with spaces around it: such a path, given as an argument or on a line
        of the input, is checked as it is, never trimmed into another or dropped; only an empty line names none."""
        for argv, given in ((["lean", "graph", "--", " ", " docs/x"], ""), (["lean", "graph", "--"], " \n\n docs/x\n")):
            out = io.StringIO()
            with self.subTest(argv=argv), contextlib.redirect_stdout(out), \
                    contextlib.redirect_stderr(io.StringIO()), mock.patch("sys.stdin", io.StringIO(given)):
                code = merge_areas.main(argv)
                self.assertEqual((code, out.getvalue()), (1, " \tother\n docs/x\tother\n"))


class Holding(unittest.TestCase):
    """Which live merge task holds an area: the earliest opened naming it, then the lowest number, area by area."""

    def test_overlapping_merge_tasks_hold_area_by_area(self):
        """#7010 names lean and graph, #7020 graph and docs, #7100 docs. #7020 waits on #7010 for graph alone, and
        holds docs meanwhile, though it lands nothing: #7100 waits on #7020. The in-progress list agrees."""
        first = (7010, pull("other", "2026-11-23T15:00:00Z", "merge/lean+graph/a"))
        second = (7020, pull("reviewer", "2026-11-23T16:00:00Z", "merge/graph+docs/b"))
        task = preflight.merge_task(github(first, second, own={"head": {"ref": "merge/docs/c"}}), 7100, MAIN, tp.NOW,
                                    OWNERS)
        self.assertEqual(task["earlier"], [{"number": 7020, "author": "reviewer", "areas": ["docs"]}])
        self.assertIn("#7020, a merge task reviewer opened earlier, holds docs", preflight.task_problem(task, tp.NOW)[0])
        task = preflight.merge_task(github(first, second, caller="reviewer"), 7020, MAIN, tp.NOW, OWNERS)
        self.assertEqual(task["earlier"], [{"number": 7010, "author": "other", "areas": ["graph"]}])
        self.assertEqual(holders([(7010, "other", "2026-11-23T15:00:00Z", ["lean", "graph"]),
                                  (7020, "reviewer", "2026-11-23T16:00:00Z", ["graph", "docs"]),
                                  (7100, "author", "2026-11-23T17:00:00Z", ["docs"])], tp.NOW),
                         {"lean": 7010, "graph": 7010, "docs": 7020, "other": None})

    def test_two_merge_tasks_opened_in_the_same_second_go_to_the_lower_number(self):
        rival = (7050, pull("other", "2026-11-23T17:00:00Z", "merge/graph/a"))
        self.assertIn("#7050, a merge task other opened earlier, holds graph", problem(github(rival)))
        self.assertIsNone(problem(github(rival, caller="other"), 7050))  # and #7050 holds graph: one holder
        self.assertEqual(holders([(7100, "author", "2026-11-23T17:00:00Z", ["lean", "graph"]),
                                  (7050, "other", "2026-11-23T17:00:00Z", ["graph"])], tp.NOW)["graph"], 7050)

    def test_while_the_search_lags_two_merge_tasks_hold_one_area_until_the_next_enqueue(self):
        """Advisory admission's documented race: #7050 opened a second before #7100, both naming graph. While
        GitHub's search lists #7100 but not yet #7050, #7100 finds no earlier merge task and holds graph, and
        #7050, the earlier, holds it too. Once the search lists #7050, #7100 holds nothing at its next enqueue."""
        rival = (7050, pull("reviewer", "2026-11-23T16:59:59Z", "merge/graph/a"))
        self.assertIsNone(problem(github(rival, listed={"author": [7100], "reviewer": []})))  # #7100's run
        self.assertIsNone(problem(github(rival, caller="reviewer"), 7050))  # #7050's run: both hold graph
        result = preflight.evaluate(tp.ready_facts(merge_task=tp.held_task()), tp.NOW)
        gh = tp.enqueue_github()
        gh.responses.update(github(rival).responses)
        outcome = preflight.enqueue(gh, result, lambda: tp.NOW)
        self.assertEqual((outcome["ok"], gh.mutations), (False, []))
        self.assertIn("#7050, a merge task reviewer opened earlier, holds graph", outcome["error"])

    def test_a_merge_task_lapses_exactly_24_hours_after_it_opened(self):
        lapse = OPENED + preflight.MERGE_LAPSE
        self.assertIsNone(problem(github(), now=lapse - SECOND))
        self.assertIn("has lapsed", problem(github(), now=lapse))
        # An earlier merge task stops holding at its own lapse, to the second, for preflight and the list alike.
        rival = (7050, pull("other", "2026-11-23T16:00:00Z", "merge/graph/a"))
        rows = [(7050, "other", "2026-11-23T16:00:00Z", ["graph"]),
                (7100, "author", "2026-11-23T17:00:00Z", ["lean", "graph"])]
        before, at = lapse - dt.timedelta(hours=1) - SECOND, lapse - dt.timedelta(hours=1)
        self.assertIn("#7050", problem(github(rival), now=before))
        self.assertIsNone(problem(github(rival), now=at))
        self.assertEqual((holders(rows, before)["graph"], holders(rows, at)["graph"]), (7050, 7100))

    def test_the_request_is_judged_by_a_fresh_clock_up_to_the_last_second(self):
        result = preflight.evaluate(tp.ready_facts(merge_task=tp.held_task()), tp.NOW)
        lapse = OPENED + preflight.MERGE_LAPSE
        for clocks, queued in (((lapse - 2 * SECOND, lapse - SECOND), True), ((lapse - SECOND, lapse), False)):
            with self.subTest(clocks=clocks):
                times = iter(clocks)
                gh = tp.enqueue_github()
                outcome = preflight.enqueue(gh, result, lambda: next(times))
                self.assertEqual((outcome["ok"], len(gh.mutations)), (queued, int(queued)))

    def test_a_merge_task_closed_once_holds_nothing_even_reopened(self):
        self.assertIn("was closed once", problem(github(closures={7100: 2})))
        for state, closures in (("open", 2), ("closed", 1)):  # reopened, or closed now
            with self.subTest(state=state):
                rival = (7050, pull("other", "2026-11-23T16:00:00Z", "merge/graph/a", state=state))
                self.assertIsNone(problem(github(rival, closures={7050: closures})))

    def test_a_draft_merge_task_holds_and_blocks(self):
        self.assertIsNone(problem(github(own={"draft": True})))
        rival = (7050, pull("other", "2026-11-23T16:00:00Z", "merge/graph/a", draft=True))
        self.assertIn("#7050", problem(github(rival)))

    def test_the_list_names_candidates_and_preflight_decides_on_write_access(self):
        """An onboarded author without write access holds nothing for preflight, which reads GitHub live; the
        in-progress list, which asks no one's permissions, still names them: its holders are candidates, and
        next_task.py --merge says so, and that preflight decides."""
        rival = (7060, pull("outsider", "2026-11-23T16:00:00Z", "merge/graph/a"))
        self.assertIsNone(problem(github(rival)))  # preflight: #7100 holds graph
        rows = [(7060, "outsider", "2026-11-23T16:00:00Z", ["graph"]),
                (7100, "author", "2026-11-23T17:00:00Z", ["lean", "graph"])]
        self.assertEqual(holders(rows, tp.NOW)["graph"], 7060)  # the list's candidate
        now, stamp = dt.datetime.now(UTC), work_in_progress.stamp
        since = stamp(now - dt.timedelta(hours=1))
        progress = {"indexed_through": stamp(now), "rows": [],
                    "merge_tasks": {"graph": {"pr": 7060, "author": "author", "since": since}}}
        for as_json in (False, True):
            out = io.StringIO()
            with self.subTest(as_json=as_json), contextlib.redirect_stdout(out):
                next_task.merge_tasks(progress, as_json, False)
                self.assertIn("snapshot: preflight --merge-task decides, live, at each enqueue", out.getvalue())

    def test_the_picker_names_no_holder_that_has_lapsed_since_the_list_was_built(self):
        """A list built 30 minutes ago (fresh enough to print no note) named #20, opened 24 hours and 10 minutes
        ago, as lean's holder: it has lapsed since, and preflight would give lean to the next merge task."""
        now = dt.datetime.now(UTC)
        stamp = work_in_progress.stamp
        progress = {"indexed_through": stamp(now - dt.timedelta(minutes=30)), "rows": [],
                    "merge_tasks": {"lean": {"pr": 20, "author": "author",
                                             "since": stamp(now - dt.timedelta(hours=24, minutes=10))}}}
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            next_task.merge_tasks(progress, True, False)
        self.assertIsNone(json.loads(out.getvalue())["merge_tasks"]["lean"])


class Landing(unittest.TestCase):
    """A pull request lands under a merge task only if every path that landing it changes lies in its areas, and a
    change to .github/ never through the queue."""

    @staticmethod
    def verdict(areas: list[str], **facts) -> dict:
        task = tp.held_task(branch=f"merge/{'+'.join(areas)}/a", areas=areas)
        return preflight.evaluate(tp.ready_facts(merge_task=task, **facts), tp.NOW)

    def failed(self, areas: list[str], **facts) -> dict:
        return {c["name"]: c for c in self.verdict(areas, **facts)["checks"] if not c["ok"]}

    def test_a_pull_request_across_lean_and_docs_needs_both(self):
        files = ["library/MathlibExt/X.lean", "docs/a.md"]
        failed = self.failed(["lean"], files=files)
        self.assertEqual((list(failed), failed["merge task"]["items"]), (["merge task"], ["docs/a.md (docs)"]))
        self.assertEqual(self.verdict(["lean", "docs"], files=files)["verdict"], "READY")

    def test_a_path_that_no_entry_matches_needs_other(self):
        files = ["library/MathlibExt/X.lean", "NOTICE"]
        self.assertEqual(self.failed(["lean"], files=files)["merge task"]["items"], ["NOTICE (other)"])
        self.assertEqual(self.verdict(["lean", "other"], files=files)["verdict"], "READY")

    def test_a_change_to_github_is_push_only_even_under_a_merge_task_holding_it(self):
        result = self.verdict(["workflows"], files=[".github/workflows/a.yml"])
        failed = {c["name"] for c in result["checks"] if not c["ok"]}
        self.assertEqual((result["verdict"], failed), ("NOT READY", {"push only"}))
        self.assertIn("by their push", result["next"])
        gh = tp.enqueue_github()
        self.assertEqual((preflight.enqueue(gh, result, lambda: tp.NOW)["ok"], gh.mutations), (False, []))


class Renames(unittest.TestCase):
    """What landing a pull request changes, by its own diff and by its merges, read in a clone of a repository
    standing in for GitHub: a rename counts in both areas."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name)
        self.remote = tp.Remote(root)
        self.git = preflight.Git(root / "cache" / "repo.git", f"file://{self.remote.path}")
        self.text = "namespace N\n" + "".join(f"def d{i} := {i}\n" for i in range(8)) + "end N\n"

    def tearDown(self):
        self.tmp.cleanup()

    def landed(self, number: int, head: str, entries: list[dict]) -> list[str]:
        self.git.ensure()
        self.git.fetch(["+refs/heads/main:refs/preflight/main", f"+refs/pull/{number}/head:refs/preflight/pr/{number}"]
                       + [f"+refs/pull/{e['number']}/head:refs/preflight/pr/{e['number']}" for e in entries])
        facts = {"base": "main", "queue": {"entries": entries}}
        preflight.compute(self.git, facts, number, head, self.git.rev_parse("refs/preflight/main"),
                          frozenset({"conflicts"}))
        return sorted(set(facts["files"]) | set(facts["merge_files"]))

    def moved(self, number: int, old: str, new: str) -> str:
        r = self.remote
        tp.git(r.path, "checkout", "-q", "--detach", r.main)
        Path(r.path, new).parent.mkdir(parents=True, exist_ok=True)
        tp.git(r.path, "mv", old, new)
        sha = r.commit(f"move {old}")
        tp.git(r.path, "update-ref", f"refs/pull/{number}/head", sha)
        tp.git(r.path, "checkout", "-q", "main")
        return sha

    def test_its_own_rename_across_areas_counts_in_both(self):
        r = self.remote
        r.write({"docs/Note.md": self.text})
        r.main = r.commit("Merge pull request #400 from x")
        head = self.moved(401, "docs/Note.md", "library/MathlibExt/Note.lean")
        paths = self.landed(401, head, [])
        self.assertEqual(paths, ["docs/Note.md", "library/MathlibExt/Note.lean"])
        failed = {c["name"]: c for c in Landing.verdict(["lean"], files=paths)["checks"] if not c["ok"]}
        self.assertEqual(failed["merge task"]["items"], ["docs/Note.md (docs)"])
        self.assertEqual(Landing.verdict(["lean", "docs"], files=paths)["verdict"], "READY")

    def test_a_rename_ahead_in_the_queue_carries_its_edit_into_another_area(self):
        """#411, queued, moves the file to docs/; #412 edits it where it was: merged onto the queue, its edit lands
        in docs/."""
        r = self.remote
        r.write({"library/MathlibExt/M.lean": self.text})
        r.main = r.commit("Merge pull request #410 from x")
        ahead = self.moved(411, "library/MathlibExt/M.lean", "docs/M.lean")
        head = r.pull(412, {"library/MathlibExt/M.lean": self.text.replace("d0 := 0", "d0 := 10")}, base=r.main)
        paths = self.landed(412, head, [{"number": 411, "position": 1, "head": ahead}])
        self.assertEqual(paths, ["docs/M.lean", "library/MathlibExt/M.lean"])
        failed = {c["name"]: c for c in Landing.verdict(["lean"], files=paths)["checks"] if not c["ok"]}
        self.assertEqual(failed["merge task"]["items"], ["docs/M.lean (docs)"])


if __name__ == "__main__":
    unittest.main()
