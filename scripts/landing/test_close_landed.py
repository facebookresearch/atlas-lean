#!/usr/bin/env python3
"""Tests for scripts/landing/close_landed.py, with a fake `gh`, and for the form of landed-prs.tsv.

    python3 -m unittest discover -s scripts/landing -p test_close_landed.py -v
"""

from __future__ import annotations

import contextlib
import io
import itertools
import json
import re
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import close_landed  # noqa: E402

OTHER = "f" * 40
LONG_AGO = "2020-01-01T00:00:00Z"
CLOSED = {"state": "CLOSED", "closed": LONG_AGO}


def listed(count: int, note: str = "") -> list[close_landed.Row]:
    """The rows of pull requests 1 to *count*."""
    return [close_landed.Row(str(n), f"a{n:039}", f"b{n:039}", note) for n in range(1, count + 1)]


class GitHub:
    """What `gh api` answers. Every row is due until a test changes that. `after_look` runs after each query for pull
    requests, `on_close` right before each close. `now` is the time in seconds, and each request takes `lasts`."""

    def __init__(self, rows: list[close_landed.Row]) -> None:
        self.rows = rows
        self.pulls = {row.pr: {"state": "OPEN", "draft": False, "head": row.head, "reopened": "", "comments": [],
                               "closed": None} for row in rows}  # `reopened` and `closed` say when, if ever
        self.commits = {row.commit: {"status": "behind", "base": row.commit, "parents": 1} for row in rows
                        if row.commit != "-"}
        self.looks: list[list[str]] = []  # the pull requests that each query asks for
        self.writes: list[str] = []
        self.after_look = self.on_close = lambda: None
        self.now, self.lasts = 1_800_000_000, 0

    def run(self, argv: list[str], **options: object) -> subprocess.CompletedProcess:
        assert isinstance(argv, list) and argv[:2] == ["gh", "api"] and options["check"] and "shell" not in options
        self.now += self.lasts
        path, given = argv[2].removeprefix(close_landed.REPO), argv[3:]
        if path == "graphql":
            answer = self.look(given[1])
        elif path.startswith("/compare/main..."):
            commit = self.commits[path.removeprefix("/compare/main...")]
            answer = {"status": commit["status"],
                      "merge_base_commit": {"sha": commit["base"], "parents": [{}] * commit["parents"]}}
        else:
            answer = self.write(path, given)
        return subprocess.CompletedProcess(argv, 0, json.dumps(answer).encode())

    def look(self, query: str) -> dict:
        self.looks.append(re.findall(r"p(\d+): pullRequest\(number: \1\)", query))
        last = int((re.search(r"comments\(last: (\d+)\)", query) or [0, 0])[1])
        assert not last or len(self.looks[-1]) == 1 or all(self.pulls[number]["reopened"] for number in self.looks[-1])
        found = {}
        for number in self.looks[-1]:
            pull = self.pulls.get(number)
            found[f"p{number}"] = pull and {
                "state": pull["state"], "isDraft": pull["draft"], "headRefOid": pull["head"],
                "closedAt": pull["closed"],
                "timelineItems": {"nodes": [{"createdAt": pull["reopened"]}] if pull["reopened"] else []},
                "comments": last and {"nodes": [{"body": body} for body in pull["comments"][-last:]]}}
        self.after_look()
        return {"data": {"repository": found}}

    def write(self, path: str, given: list[str]) -> dict:
        _, kind, number, *_ = path.split("/")
        pull = self.pulls[number]
        if kind == "issues":
            assert path.endswith("/comments") and given[0] == "-f"
            pull["comments"].append(given[1].removeprefix("body="))
            self.writes.append(f"comment {number}")
            return {}
        assert given[:3] == ["-X", "PATCH", "-f"]
        state = given[3].removeprefix("state=")
        if state == "closed":
            self.on_close()
        now = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(self.now))
        if state == "open":
            pull["reopened"] = pull["reopened"] or now
        pull["closed"] = now if state == "closed" else None
        pull["state"] = state.upper()
        self.writes.append(f"{state} {number}")
        return {"state": state, "head": {"sha": pull["head"]}}


class CloseLanded(unittest.TestCase):
    def run_script(self, github: GitHub) -> list[str]:
        """The changes that one run of the script makes, each followed by a second's pause. A second also passes before
        each hundred rows but the first, and so where it asks for the comments of the reopened ones."""
        github.looks, github.writes = [], []
        numbers = [row.pr for row in github.rows]
        again = [number for number in numbers if github.pulls.get(number, {}).get("reopened")]
        with tempfile.TemporaryDirectory() as temp, contextlib.redirect_stdout(io.StringIO()), \
                mock.patch.object(subprocess, "run", github.run), mock.patch("time.sleep") as sleep, \
                mock.patch("time.time", lambda: github.now), mock.patch("time.monotonic", lambda: github.now), \
                mock.patch.object(close_landed, "LIST", Path(temp) / "list.tsv"):
            lines = ["\t".join(row) for row in [close_landed.Row._fields, *github.rows]]
            close_landed.LIST.write_text("".join(f"{line}\n" for line in lines), encoding="utf-8")
            close_landed.main()
        later = [part[start:start + 100] for part in (numbers, again) for start in range(100, len(part), 100)]
        paused = len(github.writes) + sum(look in later for look in github.looks)
        self.assertEqual(sleep.mock_calls, [mock.call(1)] * paused)
        return github.writes

    def test_the_comment_says_how_the_change_got_on_main(self):
        [row] = listed(1)
        landed = f"This change has landed on main as {row.commit}."
        for commit, note, comment in (
                (row.commit, "", landed), (row.commit, "Except one page.", f"{landed} Except one page."),
                ("-", "See A.lean.", "The content of this change is already on main. See A.lean.")):
            github = GitHub([row._replace(commit=commit, note=note)])
            self.assertEqual(self.run_script(github), ["comment 1", "closed 1"])
            self.assertEqual(github.pulls["1"]["comments"], [comment])
            self.assertEqual(self.run_script(github), [])

    def test_a_pull_request_that_is_not_due_is_left_alone(self):
        first, last = listed(2, "Except one page.")
        for row, change in itertools.product((first, first._replace(commit="-")), (
                {"state": "CLOSED"}, {"state": "MERGED"}, {"draft": True}, {"head": OTHER}, {"reopened": LONG_AGO})):
            with self.subTest(row=row, change=change):
                github = GitHub([row, last])
                github.pulls["1"].update(change)
                self.assertEqual(self.run_script(github), ["comment 2", "closed 2"])
            # The script looks three times: with the batch, before the comment and before the close.
            for looks, writes in ((1, []), (2, ["comment 1"])):
                with self.subTest(row=row, change=change, after_looks=looks):
                    github = GitHub([row, last])
                    github.after_look = lambda: len(github.looks) == looks and github.pulls["1"].update(change)
                    self.assertEqual(self.run_script(github), writes + ["comment 2", "closed 2"])

    def test_the_commit_must_be_on_main_with_one_parent(self):
        for change in ({"status": "ahead"}, {"status": "diverged"}, {"base": OTHER}, {"parents": 0}, {"parents": 2}):
            with self.subTest(change=change):
                github = GitHub(listed(2))
                github.commits[github.rows[0].commit].update(change)
                self.assertEqual(self.run_script(github), ["comment 2", "closed 2"])
        github = GitHub(listed(1))
        github.commits[github.rows[0].commit]["status"] = "identical"  # it is the tip of main
        self.assertEqual(self.run_script(github), ["comment 1", "closed 1"])

    def test_a_bad_row_anywhere_stops_the_run_before_its_first_request(self):
        for bad in ({"pr": "0"}, {"pr": "1x"}, {"head": "a" * 39}, {"head": "A" * 40}, {"commit": "b" * 41},
                    {"commit": "g" * 40}, {"commit": "", "note": "See A.lean."}, {"commit": "-"},
                    {"commit": "-", "note": " "}, {"note": "x" * 601}, {"note": "One.\nTwo."}, {"note": "One.\tTwo."},
                    {"note": "Thanks, @someone."}, {"note": "See https://example.invalid."},
                    {"note": "See www.example.invalid."}, {"note": "See [A](/A)."}, {"note": "See #1."},
                    {"note": "See GH-1."}, {"note": "One zero-width\u200bspace."}):
            with self.subTest(bad=bad):
                first, last = listed(2)
                github = GitHub([first, last._replace(**bad)])
                with self.assertRaises(SystemExit):
                    self.run_script(github)
                self.assertEqual(github.looks, [])
        github = GitHub(listed(1, "#GH-" + "x" * 596))
        self.assertEqual(self.run_script(github), ["comment 1", "closed 1"])

    def test_a_list_over_the_limit_stops_the_run_before_its_first_request(self):
        github = GitHub(listed(3))
        with mock.patch.object(close_landed, "MOST", 2):
            with self.assertRaises(SystemExit):
                self.run_script(github)
            self.assertEqual(github.looks, [])
            github.rows.pop()
            self.assertEqual(self.run_script(github)[:2], ["comment 1", "closed 1"])

    def test_a_run_closes_50_at_most(self):
        github = GitHub(listed(55 + 5))
        for n in range(1, 6):
            github.pulls[str(n)].update(CLOSED)
        for closes in (50, 5, 0):
            self.assertEqual(sum(write.startswith("closed") for write in self.run_script(github)), closes)

    def test_no_close_starts_after_eight_minutes(self):
        for lasts, closes in ((30, 4), (32, 3)):  # one request reads the list, and each close takes five
            github = GitHub(listed(5))
            github.lasts = lasts
            self.assertEqual(sum(write.startswith("closed") for write in self.run_script(github)), closes)

    def test_the_first_five_go_alone_and_the_others_an_hour_later(self):
        github = GitHub(listed(6))
        github.pulls["1"].update(CLOSED)
        self.assertEqual(self.run_script(github), [f"{did} {n}" for n in range(2, 6) for did in ("comment", "closed")])
        github.now += 60 * 60 - 1
        self.assertEqual(self.run_script(github), [])
        github.now += 1
        self.assertEqual(self.run_script(github), ["comment 6", "closed 6"])
        github = GitHub(listed(6))
        self.run_script(github)
        github.now += 30 * 60
        for n in range(1, 6):  # somebody reopens all five
            github.write(f"/pulls/{n}", ["-X", "PATCH", "-f", "state=open"])
        github.now += 60 * 60 - 1
        self.assertEqual(self.run_script(github), [])
        github.now += 1
        self.assertEqual(self.run_script(github), ["comment 6", "closed 6"])

    def test_the_others_wait_while_none_of_the_first_five_was_closed_or_reopened(self):
        for change in ({"draft": True}, {"head": OTHER}, "their commits are not on main"):
            for first in (CLOSED, {"reopened": LONG_AGO}):
                with self.subTest(change=change, first=first):
                    github = GitHub(listed(6))
                    for row in github.rows[:5]:
                        if isinstance(change, dict):
                            github.pulls[row.pr].update(change)
                        else:
                            github.commits[row.commit]["status"] = "ahead"
                    self.assertEqual(self.run_script(github), [])
                    github.pulls["1"].update(first)
                    self.assertEqual(self.run_script(github), ["comment 6", "closed 6"])

    def test_ten_pull_requests_that_were_reopened_after_the_comment_stop_the_script(self):
        for reopened in (9, 10):
            with self.subTest(reopened=reopened):
                github = GitHub(listed(5 + 11))
                for n in range(1, 6):
                    github.pulls[str(n)].update(CLOSED)
                github.pulls["16"]["draft"] = True
                self.run_script(github)
                github.pulls["16"]["draft"] = False
                for n in range(6, 6 + reopened):  # every other one has been closed again since
                    github.pulls[str(n)].update(state="OPEN" if n % 2 else "CLOSED", reopened=LONG_AGO)
                    github.pulls[str(n)]["comments"] += ["Thanks!"] * 19
                if reopened == 9:
                    self.assertEqual(self.run_script(github), ["comment 16", "closed 16"])
                    continue
                with self.assertRaises(SystemExit):
                    self.run_script(github)
                self.assertEqual(github.writes, [])
        github = GitHub(listed(11))
        for n in range(1, 11):  # these don't have the comment
            github.pulls[str(n)]["reopened"] = LONG_AGO
        self.assertEqual(self.run_script(github), ["comment 11", "closed 11"])

    def test_the_list_is_read_100_at_a_time_and_only_as_far_as_the_run_needs(self):
        github = GitHub(listed(503))
        for n in range(1, 81):
            github.pulls[str(n)].update(CLOSED)
        for n in range(201, 261):
            github.pulls[str(n)]["draft"] = True  # so the third hundred has only 40 that are due
        github.pulls["350"]["reopened"] = "2026-12-30T23:59:59Z"  # before the first run
        for looks in ([100] * 2, [100] * 4, [100] * 4, [100] * 4, [100] * 5):
            self.assertEqual(sum(write.startswith("closed") for write in self.run_script(github)), 50)
            self.assertEqual([len(look) for look in github.looks if len(look) != 1], looks)
        github.pulls["350"]["reopened"] = ""
        for pull in github.pulls.values():
            pull.update(CLOSED)
        self.assertEqual(self.run_script(github), [])
        self.assertEqual([len(look) for look in github.looks], [100] * 5 + [3])
        self.assertEqual(sum(github.looks, []), [row.pr for row in github.rows])

    def test_the_comments_are_read_100_at_a_time(self):
        github = GitHub(listed(150))
        for n in range(1, 111):
            github.pulls[str(n)]["reopened"] = LONG_AGO
        self.assertEqual(sum(write.startswith("closed") for write in self.run_script(github)), 40)
        self.assertEqual([len(look) for look in github.looks if len(look) != 1], [100, 50, 100, 10])

    def test_all_that_the_script_ever_closed_are_counted_before_the_next_close(self):
        github = GitHub(listed(400))
        for n in range(1, 6):
            github.pulls[str(n)].update(CLOSED)
        github.pulls["30"]["draft"] = True
        for _ in range(4):
            self.run_script(github)
        self.assertEqual([github.pulls[n]["state"] for n in ("29", "30", "31", "206", "207")],
                         ["CLOSED", "OPEN", "CLOSED", "CLOSED", "OPEN"])
        github.pulls["30"]["draft"] = False  # so the first row that is due is far above the last closed ones
        for n in range(197, 207):
            github.write(f"/pulls/{n}", ["-X", "PATCH", "-f", "state=open"])
        with self.assertRaises(SystemExit):
            self.run_script(github)
        self.assertEqual(github.writes, [])

    def test_a_run_that_failed_halfway_never_comments_twice(self):
        github = GitHub(listed(1))
        github.on_close = mock.Mock(side_effect=[subprocess.CalledProcessError(1, "gh"), None])
        with self.assertRaises(subprocess.CalledProcessError):
            self.run_script(github)
        self.assertEqual(github.writes, ["comment 1"])
        github.pulls["1"]["comments"] += ["Thanks!"] * 19
        self.assertEqual(self.run_script(github), ["closed 1"])

    def test_a_head_that_moves_during_the_close_reopens_the_pull_request_for_good(self):
        github = GitHub(listed(1))
        github.on_close = lambda: github.pulls["1"].update(head=OTHER)
        self.assertEqual(self.run_script(github), ["comment 1", "closed 1", "open 1"])
        github.pulls["1"]["head"] = github.rows[0].head
        self.assertEqual(self.run_script(github), [])

    def test_an_unexpected_answer_stops_the_run(self):
        github = GitHub(listed(2))
        del github.pulls["1"]  # GitHub knows no such pull request
        with self.assertRaises(TypeError):
            self.run_script(github)
        self.assertEqual(github.writes, [])
        github = GitHub(listed(2))
        with mock.patch.object(github, "write", return_value={"state": "open"}), self.assertRaises(SystemExit):
            self.run_script(github)


class List(unittest.TestCase):
    def test_the_list_is_well_formed(self):
        header = close_landed.LIST.read_text(encoding="utf-8").splitlines()[0]
        self.assertEqual(header.split("\t"), list(close_landed.Row._fields))
        numbers = [row.pr for row in close_landed.read_list()]
        self.assertEqual(len(set(numbers)), len(numbers), "a pull request is listed twice")
        self.assertEqual(close_landed.MOST, len(numbers))


if __name__ == "__main__":
    unittest.main()
