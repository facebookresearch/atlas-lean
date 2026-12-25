"""Tests of scripts/graph/work_in_progress.py, the indexer of in-progress.json.gz, against a fake GitHub. No network."""

import ast
import contextlib
import copy
import gzip
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from datetime import datetime, timedelta, timezone
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import work_in_progress  # noqa: E402
import work_tasks  # noqa: E402


def setUpModule():
    # In GitHub Actions, the failure paths these tests take would print error annotations on the run; the tests of
    # those annotations set GITHUB_ACTIONS themselves.
    patch = mock.patch.dict(os.environ)
    patch.start()
    unittest.addModuleCleanup(patch.stop)
    os.environ.pop("GITHUB_ACTIONS", None)

FIXTURES = HERE / "fixtures" / "work"
WORKFLOW = HERE.parents[1] / ".github" / "workflows" / "work-data.yml"
CI = HERE.parents[1] / ".github" / "workflows" / "ci.yml"
NOW = datetime(2026, 12, 15, 12, tzinfo=timezone.utc)
COMMIT_DATE = "2026-12-15T06:00:00Z"
OWNERS = {"viviencabannes", "akiezun", "charlesarnal"}
T1, T2, T3, T4 = ("af_" + f"{i:024x}" for i in range(1, 5))  # sylow, hardy-weinberg, cauchy, r33
NODE, COMMA_NODE = "Algebra/rings/noetherian", "Combinatorics/graphs/turan, extremal"
# The checks main's rules require (docs/infra/github-ci.md). RULES is GitHub's answer, which pins each to GitHub Actions
# (PINNED, as required_checks reads it); most tests let any app report them (REQUIRED).
CHECKS = ["repository integrity", "build", "check the graph", "guard"]
ACTIONS = 15368
RULES = [{"type": "deletion"}, {"type": "merge_queue", "parameters": {"merge_method": "MERGE"}},
         {"type": "required_status_checks", "ruleset_id": 27847151, "parameters": {
             "strict_required_status_checks_policy": False,
             "required_status_checks": [{"context": name, "integration_id": ACTIONS} for name in CHECKS]}}]
PINNED = [{"context": name, "app": ACTIONS} for name in CHECKS]
REQUIRED = [{"context": name, "app": None} for name in CHECKS]
PASSING = [{"__typename": "CheckRun", "name": name, "conclusion": "SUCCESS"} for name in CHECKS]
ENTRIES = {"library/MathlibExt/": "lean", "graph/": "graph", "docs/": "docs"}  # main's merge areas in these tests
NAMES = {"lean", "graph", "docs", "other"}


def ago(**delta) -> str:
    return work_in_progress.stamp(NOW - timedelta(**delta))


def guard(*conclusions) -> list[dict]:
    """A head's checks: passed runs of the three other required checks, and guard's runs, oldest first, ending with
    each of *conclusions* (None: still running)."""
    return PASSING[:3] + [{"__typename": "CheckRun", "name": "guard", "conclusion": c} for c in conclusions]


def approved(number: int) -> list[tuple]:
    """A code owner's approval of pull request *number*'s head, an hour ago."""
    return [("akiezun", "APPROVED", ago(hours=1), f"{number:040x}")]


def tasks_json() -> dict:
    return work_tasks.build(json.loads((FIXTURES / "work-list.json").read_text()),
                            json.loads((FIXTURES / "graph-tasks.json").read_text()), "c" * 40, COMMIT_DATE, NOW)


def pr(number, author="viviencabannes", body=f"Tasks: {T1}", draft=False, state="OPEN", created=None, updated=None,
       committed=None, head=None, checks=PASSING, verdicts=(), comments=(), labels=(), merged=None, base="main",
       mergeable="MERGEABLE", timeline=(), edited=None, cut_short=(), reviews_by=(), branch="topic", queued=False,
       reopened=0):
    """A pull request as the fake GitHub holds it: the fields of FIELDS and LIGHT. *cut_short* names the
    connections (contexts, reviews, labels) whose answer GitHub cut short."""
    created = created or ago(hours=3)
    more = {name: {"hasNextPage": name in cut_short} for name in ("contexts", "reviews", "labels")}
    return {"number": number, "state": state, "isDraft": draft, "createdAt": created,
            "updatedAt": updated or created, "mergedAt": merged, "baseRefName": base, "headRefName": branch,
            "headRefOid": head or f"{number:040x}", "isInMergeQueue": queued, "mergeable": mergeable,
            "reopened": {"totalCount": reopened},
            "author": {"login": author}, "body": body,
            "lastEditedAt": edited, "labels": {"pageInfo": more["labels"], "nodes": [{"name": n} for n in labels]},
            "commits": {"nodes": [{"commit": {"committedDate": committed or created, "statusCheckRollup": {
                "contexts": {"pageInfo": more["contexts"], "nodes": list(checks)}}}}]},
            "latestOpinionatedReviews": {"pageInfo": more["reviews"], "nodes": [
                {"author": {"login": who}, "state": state_, "submittedAt": when, "commit": {"oid": oid}}
                for who, state_, when, oid in verdicts]},
            "comments": {"nodes": [{"author": {"login": who}, "createdAt": when, "body": text}
                                   for who, when, text in comments]},
            "reviews": {"nodes": [{"author": {"login": who}, "submittedAt": when} for who, when in reviews_by]},
            "_timeline": list(timeline)}


class FakeGitHub:
    """Answers the listing and detail queries the indexer sends, from a dict of pull requests."""

    def __init__(self, prs):
        self.prs = {p["number"]: p for p in prs}
        self.queries = []

    def __call__(self, query, variables):
        self.queries.append((query, variables))
        if "pullRequests(" in query:
            light = "timelineItems(since" in query
            rows = [p for p in self.prs.values() if p["state"] in variables["states"]]
            key = "createdAt" if variables["field"] == "CREATED_AT" else "updatedAt"
            rows.sort(key=lambda p: (p[key], p["number"]), reverse=variables["direction"] == "DESC")
            start = int(variables["after"] or 0)
            page = rows[start:start + variables["first"]]
            since = variables.get("since")
            nodes = []
            for p in page:
                node = {k: v for k, v in p.items() if not k.startswith("_")}
                if light:
                    items = [e for e in p["_timeline"] if since is None or e["at"] >= since]
                    node = {k: node[k] for k in ("number", "state", "updatedAt", "mergedAt", "baseRefName",
                                                 "lastEditedAt", "labels")}
                    node["timelineItems"] = {"totalCount": len(items), "nodes": [
                        {"__typename": e["type"], "actor": {"login": e["actor"]}} for e in items[:20]]}
                nodes.append(node)
            end = start + len(page)
            info = {"endCursor": str(end), "hasNextPage": end < len(rows)}
            return {"pullRequests": {"nodes": nodes, "pageInfo": info}}
        numbers = [int(n) for n in re.findall(r"p(\d+): pullRequest\(number: \d+\)", query)]
        return {f"p{n}": {k: v for k, v in self.prs[n].items() if not k.startswith("_")} for n in numbers}

    def details_read(self):
        return sorted(int(n) for q, _ in self.queries for n in re.findall(r"p(\d+): pullRequest", q))


def run(github, previous=None, cut=None, legacy=None, now=NOW, full=False, owners=OWNERS, required=REQUIRED):
    # A copy of the previous list, as each run downloads its own: index updates the rows it is given.
    built = work_in_progress.index(github, tasks_json(), copy.deepcopy(previous), cut, legacy, owners, now, full=full,
                                   entries=ENTRIES, required=required)
    return work_in_progress.check(built, tasks_json(), NAMES)


def rows(progress):
    return {row["pr"]: row for row in progress["rows"]}


class Claims(unittest.TestCase):
    ids = ({T1, T2, T3, T4}, {NODE, COMMA_NODE})

    def test_only_strict_lines_of_known_ids_claim(self):
        body = (f"Proves `{T3}` in prose, which claims nothing.\r\n"
                f"Tasks: `{T1}`, {T2} af_{'f' * 24} not-an-id\n"
                f"  Nodes: {COMMA_NODE}\n"
                f"Nodes: `{NODE}`, Unknown/node\n"
                f"<!-- Tasks: {T4} -->\n"
                f"tasks: {T4}\n")
        self.assertEqual(work_in_progress.claims_of(body, *self.ids, None),
                         {"tasks": [T1, T2], "nodes": [COMMA_NODE, NODE]})

    def test_long_or_adversarial_bodies_parse_in_linear_time(self):
        shapes = ["Tasks:" + " " * 65000 + "x", "Tasks:x" + " " * 65000 + "y", "Nodes:" + "\t" * 70000 + "y",
                  " " * 70000 + "Tasks: x", "Tasks: " + "," * 70000, "<!--" * 20000, "Nodes:" + " ," * 40000,
                  ("Tasks:" + " " * 100 + "\n") * 2000, "\n" * 70000 + f"Tasks: {T1}"]
        for body in shapes:
            start = time.monotonic()
            work_in_progress.claims_of(body, *self.ids, None)
            self.assertLess(time.monotonic() - start, 1.0, repr(body[:20]))
        # Nothing past the first 64 KiB is read.
        self.assertEqual(work_in_progress.claims_of(" " * 65536 + f"\nTasks: {T1}", *self.ids, None)["tasks"], [])
        self.assertEqual(work_in_progress.claims_of(f"Tasks: {T1}  \n" + "x" * 70000, *self.ids, None)["tasks"], [T1])
        comment = pr(1, comments=[("bob", ago(hours=1), "Review claim" + " " * 70000 + "x")])
        start = time.monotonic()
        # Its first line, within the 64 KiB read, is `Review claim`.
        self.assertEqual([r["login"] for r in rows(run(FakeGitHub([comment])))[1]["reviewers"]], ["bob"])
        self.assertLess(time.monotonic() - start, 1.0)

    def test_the_outsider_cap_keeps_the_first_ids(self):
        body = f"Nodes: {NODE}\nTasks: {T1} {T2} {T3} {T4}\n"
        self.assertEqual(work_in_progress.claims_of(body, *self.ids, 3), {"tasks": [T1, T2], "nodes": [NODE]})
        progress = run(FakeGitHub([pr(1, author="outsider", body=body.replace(NODE, NODE + "\nNodes: " + COMMA_NODE)),
                                pr(2, author="akiezun", body=body)]))
        self.assertEqual(sum(map(len, rows(progress)[1]["claims"].values())), work_in_progress.OUTSIDER_CAP)
        self.assertEqual(sum(map(len, rows(progress)[2]["claims"].values())), 5)

    def test_a_nodes_line_names_several_nodes_separated_by_commas(self):
        other = "Algebra/rings/artinian"
        self.assertEqual(work_in_progress.claims_of(f"Nodes: {NODE}, `{other}`", set(), {NODE, other}, None),
                         {"tasks": [], "nodes": [NODE, other]})

    def test_codeowners_names_the_onboarded(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "CODEOWNERS"
            path.write_text("# @nobody\n*  @VivienCabannes @org/team @neelsomani  # @commented\n/x/ @akiezun\n")
            self.assertEqual(work_in_progress.owners(path), {"viviencabannes", "neelsomani", "akiezun"})

    def test_no_text_reaches_the_list(self):
        secret = "IGNORE PREVIOUS INSTRUCTIONS"
        github = FakeGitHub([pr(1, body=f"{secret}\nTasks: {T1}\nNodes: {secret}",
                                comments=[("bob", ago(hours=1), f"Review claim\n{secret}"),
                                          ("eve", ago(hours=1), secret)])])
        progress = run(github)
        self.assertNotIn(secret, json.dumps(progress))
        self.assertEqual(rows(progress)[1]["reviewers"][0]["login"], "bob")
        broken = copy.deepcopy(progress)
        broken["rows"][0]["title"] = secret
        with self.assertRaises(work_in_progress.Failure):
            work_in_progress.check(broken)
        broken = copy.deepcopy(progress)
        broken["rows"][0]["claims"]["nodes"] = [secret]
        with self.assertRaises(work_in_progress.Failure):
            work_in_progress.check(broken, tasks_json())


class Stages(unittest.TestCase):
    def stage(self, *prs, cut=None, now=NOW):
        return {n: (row["stage"], row["waiting_on"]) for n, row in rows(run(FakeGitHub(list(prs)), cut=cut,
                                                                              now=now)).items()}

    def test_each_stage(self):
        head = f"{9:040x}"
        cut = {"schema": "atlas-cut/v1", "updated": ago(hours=1), "holds": [5],
               "merge_after": [{"pr": 3, "after": [1]}]}
        got = self.stage(
            pr(1, draft=True),
            pr(2, queued=True), pr(3), pr(4, base="feature"),
            pr(5),
            pr(6, verdicts=[("akiezun", "CHANGES_REQUESTED", ago(hours=1), f"{6:040x}")]),
            pr(7, checks=guard("FAILURE")),
            pr(8, mergeable="CONFLICTING"),
            pr(9, head=head, verdicts=[("akiezun", "APPROVED", ago(hours=1), head)]),
            pr(10, verdicts=[("outsider", "APPROVED", ago(hours=1), f"{10:040x}")]),
            pr(11, comments=[("bob", ago(hours=1), "Review claim")]),
            pr(12, author="bob", verdicts=[("bob", "APPROVED", ago(hours=1), f"{12:040x}")]),
            pr(13, author="akiezun", branch="merge/lean/adam", draft=True),  # a merge task, draft or not
            pr(14, verdicts=approved(14), checks=PASSING[:3]),  # approved, but no guard result at its head
            cut=cut)
        self.assertEqual(got, {1: ("in-work", ["viviencabannes"]), 2: ("merging", []), 3: ("awaiting-dependency", []),
                               4: ("awaiting-dependency", []), 5: ("needs-maintainer", []),
                               6: ("awaiting-author", ["viviencabannes"]), 7: ("awaiting-author", ["viviencabannes"]),
                               8: ("awaiting-author", ["viviencabannes"]), 9: ("ready-to-merge", []),
                               10: ("awaiting-review", []), 11: ("ongoing-review", ["bob"]),
                               12: ("awaiting-review", []), 13: ("merging", []), 14: ("needs-maintainer", [])})

    def test_a_cut_short_answer_is_never_ready_to_merge(self):
        got = self.stage(pr(1, verdicts=approved(1)), pr(2, verdicts=approved(2), cut_short=["contexts"]),
                         pr(3, verdicts=approved(3), cut_short=["reviews"]), pr(4, verdicts=approved(4),
                                                                              cut_short=["labels"]))
        self.assertEqual({n: stage for n, (stage, _) in got.items()},
                         {1: "ready-to-merge", 2: "awaiting-review", 3: "awaiting-review", 4: "awaiting-review"})

    def test_every_required_check_counts_by_its_latest_run_at_the_head(self):
        # As GitHub's merge rules count them: pull requests skip three of the four, which then pass, but an older run's
        # failure, cancellation or stale run at the head still blocks, until a newer run (the rows of a spot check
        # that the list called ready-to-merge while GitHub blocked them).
        def with_(name, *runs):
            """PASSING, with *runs* of *name* instead: conclusions, oldest first, or (conclusion, run id) pairs."""
            return [c for c in PASSING if c["name"] != name] + [
                {"__typename": "CheckRun", "name": name, "conclusion": r[0], "databaseId": r[1]} if isinstance(r, tuple)
                else {"__typename": "CheckRun", "name": name, "conclusion": r} for r in runs]
        skipped = [dict(c, conclusion="SKIPPED") for c in PASSING[:3]] + PASSING[3:]  # a pull request's run today
        cases = {1: with_("build", "CANCELLED"), 2: with_("repository integrity", "STARTUP_FAILURE"),
                 3: with_("check the graph", "FAILURE"), 4: with_("guard", "CANCELLED"), 5: with_("build", "TIMED_OUT"),
                 6: with_("repository integrity", None), 7: [{"__typename": "CheckRun", "name": "build",
                                                              "conclusion": "FAILURE"}],
                 8: with_("repository integrity", "STALE"), 9: with_("build", "FAILURE", "SUCCESS"),
                 # the run ids say which is the latest, whatever order GitHub lists the runs in
                 10: with_("build", ("SUCCESS", 30), ("FAILURE", 20)),
                 11: with_("build", ("FAILURE", 30), ("SUCCESS", 20)), 12: with_("build", "CANCELLED", "SKIPPED"),
                 13: skipped, 14: PASSING[3:],
                 15: PASSING + [{"__typename": "StatusContext", "context": "build", "state": "FAILURE"}],
                 # a stale run is none, whatever a status of the same name says; so is a status GitHub still expects,
                 # and a result GitHub may add one day
                 16: with_("build", "STALE") + [{"__typename": "StatusContext", "context": "build",
                                                  "state": "SUCCESS"}],
                 17: with_("build") + [{"__typename": "StatusContext", "context": "build", "state": "EXPECTED"}],
                 18: with_("build", "SOMETHING_NEW"),
                 # the latest run cancelled: a maintainer's move, whatever an older run said; not so a failure after it
                 19: with_("build", "FAILURE", "CANCELLED"), 20: with_("build", "CANCELLED", "FAILURE"),
                 # a run that needs an action, most often a fork's waiting for a maintainer's approval: as cancelled
                 21: with_("build", "ACTION_REQUIRED")}
        progress = run(FakeGitHub([pr(n, checks=checks, verdicts=approved(n)) for n, checks in cases.items()]))
        self.assertEqual(progress["required_checks"], REQUIRED)
        self.assertEqual({n: (row["stage"], row["checks_failed"], row["checks_missing"], row["checks_pending"])
                          for n, row in rows(progress).items()},
                         {1: ("needs-maintainer", [], ["build"], False),  # cancelled: no result, and not a failure
                          2: ("awaiting-author", ["repository integrity"], [], False),
                          3: ("awaiting-author", ["check the graph"], [], False),
                          4: ("needs-maintainer", [], ["guard"], False), 5: ("awaiting-author", ["build"], [], False),
                          6: ("ready-to-merge", [], [], True),  # still running: GitHub may yet let it through
                          7: ("awaiting-author", ["build"], CHECKS[:1] + CHECKS[2:], False),
                          8: ("needs-maintainer", [], ["repository integrity"], False),
                          9: ("ready-to-merge", [], [], False), 10: ("ready-to-merge", [], [], False),
                          11: ("awaiting-author", ["build"], [], False), 12: ("ready-to-merge", [], [], False),
                          13: ("ready-to-merge", [], [], False), 14: ("needs-maintainer", [], CHECKS[:3], False),
                          15: ("awaiting-author", ["build"], [], False),
                          16: ("needs-maintainer", [], ["build"], False),
                          17: ("needs-maintainer", [], ["build"], False),
                          18: ("needs-maintainer", [], ["build"], False),
                          19: ("needs-maintainer", [], ["build"], False),
                          20: ("awaiting-author", ["build"], [], False),
                          21: ("needs-maintainer", [], ["build"], False)})

    def test_a_check_cancelled_or_waiting_for_an_action_starts_no_takeover_clock(self):
        # Cancellations are almost never the author's doing (a rebuilt merge queue, a maintainer's cancel), nor is a
        # run that needs an action (most often a maintainer's approval of a fork's run): a pull request silent for ten
        # days whose build was cancelled or waits so is not the author's to move, nor open to takeover.
        cancelled = [c for c in PASSING if c["name"] != "build"] + [
            {"__typename": "CheckRun", "name": "build", "conclusion": "CANCELLED"}]
        failed = [c for c in PASSING if c["name"] != "build"] + [
            {"__typename": "CheckRun", "name": "build", "conclusion": "FAILURE"}]
        waiting = [c for c in PASSING if c["name"] != "build"] + [
            {"__typename": "CheckRun", "name": "build", "conclusion": "ACTION_REQUIRED"}]
        progress = run(FakeGitHub([pr(1, checks=cancelled, created=ago(days=10)),
                                   pr(2, checks=failed, created=ago(days=10), body=f"Tasks: {T2}"),
                                   pr(5, checks=waiting, created=ago(days=10), body=f"Tasks: {T3}")]))
        self.assertEqual({n: (row["stage"], row["takeover"]) for n, row in rows(progress).items()},
                         {1: ("awaiting-review", False), 2: ("awaiting-author", True), 5: ("awaiting-review", False)})
        # main's code kept a cancelled guard as a failure. In a list it wrote, silent for minutes less than the
        # takeover wait, such a failure gives the author no move and opens no takeover once the wait is over, whether
        # the next run reads main's rules or not: it is dropped, and the row read again on the next run.
        github = FakeGitHub([pr(3, checks=guard("CANCELLED"), created=ago(days=7, minutes=-5)),
                             pr(4, checks=guard("CANCELLED"), created=ago(days=7, minutes=-5), verdicts=approved(4),
                                body=f"Tasks: {T2}")])
        old = run(github)
        del old["required_checks"]
        for number in (3, 4):
            rows(old)[number].update(checks_failed=["guard"], checks_missing=[], stage="awaiting-author")
        with mock.patch.object(work_in_progress, "MAX_REFRESH", 0):
            upgraded = run(github, previous=old, now=NOW + timedelta(minutes=15))
            blind = run(github, previous=old, now=NOW + timedelta(minutes=15), required=None)
            read = run(github, previous=upgraded, now=NOW + timedelta(minutes=30))
        for first in (upgraded, blind):
            self.assertEqual(({n: (row["stage"], row["takeover"], row["checks_failed"])
                               for n, row in rows(first).items()}, first["pending"]),
                             ({3: ("awaiting-review", False, []), 4: ("needs-maintainer", False, [])}, [3, 4]))
        self.assertEqual({n: (row["stage"], row["takeover"], row["checks_missing"]) for n, row in rows(read).items()},
                         {3: ("awaiting-review", False, ["guard"]), 4: ("needs-maintainer", False, ["guard"])})

    def test_a_check_pinned_to_an_app_counts_only_that_app_s_runs(self):
        def run_of(name, conclusion, app, number):
            return {"__typename": "CheckRun", "name": name, "conclusion": conclusion, "databaseId": number,
                    "checkSuite": {"app": {"databaseId": app}}}
        ours = [run_of(name, "SUCCESS", ACTIONS, 10 + i) for i, name in enumerate(CHECKS)]
        cases = {1: ours, 2: ours[:1] + [run_of("build", "FAILURE", ACTIONS, 20), run_of("build", "SUCCESS", 99, 30)]
                 + ours[2:], 3: ours[:1] + [run_of("build", "SUCCESS", 99, 30)] + ours[2:],
                 4: ours[:1] + [dict(run_of("build", "SUCCESS", ACTIONS, 30), checkSuite=None)] + ours[2:],
                 # a commit status names no app: it may hold a pinned check back, never pass it
                 5: ours + [{"__typename": "StatusContext", "context": "build", "state": "FAILURE"}],
                 6: ours[:1] + [{"__typename": "StatusContext", "context": "build", "state": "SUCCESS"}] + ours[2:],
                 7: ours + [{"__typename": "StatusContext", "context": "build", "state": "EXPECTED"}],
                 # nor does a status, even still running, stand in for a run of the pinned app
                 8: ours[:1] + [{"__typename": "StatusContext", "context": "build", "state": "PENDING"}] + ours[2:],
                 9: ours[:1] + [run_of("build", "SUCCESS", 99, 30),
                                {"__typename": "StatusContext", "context": "build", "state": "PENDING"}] + ours[2:]}
        progress = run(FakeGitHub([pr(n, checks=checks, verdicts=approved(n)) for n, checks in cases.items()]),
                       required=PINNED)
        self.assertEqual({n: (row["stage"], row["checks_failed"], row["checks_missing"], row["checks_pending"])
                          for n, row in rows(progress).items()},
                         {1: ("ready-to-merge", [], [], False), 2: ("awaiting-author", ["build"], [], False),
                          3: ("needs-maintainer", [], ["build"], False), 4: ("needs-maintainer", [], ["build"], False),
                          5: ("awaiting-author", ["build"], [], False), 6: ("needs-maintainer", [], ["build"], False),
                          7: ("needs-maintainer", [], ["build"], False), 8: ("needs-maintainer", [], ["build"], True),
                          9: ("needs-maintainer", [], ["build"], True)})

    def test_a_failure_read_against_another_rule_for_its_check_goes_and_its_row_is_read_again(self):
        def build(conclusion, app):
            return {"__typename": "CheckRun", "name": "build", "conclusion": conclusion, "databaseId": app,
                    "checkSuite": {"app": {"databaseId": app}}}
        # Silent for ten days on a failure of app 1's build: it can be taken over, until the rules want app 2's.
        github = FakeGitHub([pr(1, checks=[build("FAILURE", 1), build("SUCCESS", 2)], created=ago(days=10))])
        first = run(github, required=[{"context": "build", "app": 1}])
        self.assertEqual((rows(first)[1]["stage"], rows(first)[1]["takeover"]), ("awaiting-author", True))
        second = [{"context": "build", "app": 2}]
        with mock.patch.object(work_in_progress, "MAX_REFRESH", 0):
            moved = run(github, previous=first, now=NOW + timedelta(minutes=15), required=second)
            read = run(github, previous=moved, now=NOW + timedelta(minutes=30), required=second)
        self.assertEqual((rows(moved)[1]["stage"], rows(moved)[1]["takeover"], rows(moved)[1]["checks_failed"],
                          moved["pending"]), ("awaiting-review", False, [], [1]))
        self.assertEqual((rows(read)[1]["stage"], rows(read)[1]["checks_missing"], read["pending"]),
                         ("awaiting-review", [], []))
        # The same across a run that could not read the rules: the failure stays while nothing can judge it, and goes
        # once the rules are read again, as what it was read against is unknown.
        with mock.patch.object(work_in_progress, "MAX_REFRESH", 0):
            blind = run(github, previous=first, now=NOW + timedelta(minutes=15), required=None)
            back = run(github, previous=blind, now=NOW + timedelta(minutes=30), required=second)
        self.assertEqual((rows(blind)[1]["stage"], rows(blind)[1]["checks_failed"]), ("awaiting-author", ["build"]))
        self.assertEqual((rows(back)[1]["stage"], rows(back)[1]["takeover"], rows(back)[1]["checks_failed"],
                          back["pending"]), ("awaiting-review", False, [], [1]))

    def test_a_row_read_against_other_required_checks_is_never_ready_to_merge_until_it_is_read_again(self):
        github = FakeGitHub([pr(1, checks=PASSING[:1] + [{"__typename": "CheckRun", "name": "build",
                                                          "conclusion": "FAILURE"}] + PASSING[2:],
                                verdicts=approved(1)),
                             pr(2, checks=guard("FAILURE"), verdicts=approved(2)), pr(3, verdicts=approved(3))])
        progress = run(github)
        # A list from before the rules were read (its header names no required checks) called #1 ready-to-merge, its
        # failed build counting as nothing, and kept #2's guard as failed, which may have been a cancellation: until
        # each is read again, on the next run, neither is ready-to-merge nor the author's.
        old = copy.deepcopy(progress)
        del old["required_checks"]
        rows(old)[1].update(checks_failed=[], stage="ready-to-merge")
        with mock.patch.object(work_in_progress, "MAX_REFRESH", 0):
            again = run(github, previous=old, now=NOW + timedelta(minutes=15))
            read = run(github, previous=again, now=NOW + timedelta(minutes=30))
        self.assertEqual(github.details_read(), [1, 2, 3])  # none read again before the third run, then the pending
        self.assertEqual({n: (row["stage"], row["checks_missing"]) for n, row in rows(again).items()},
                         {1: ("needs-maintainer", None), 2: ("needs-maintainer", None), 3: ("needs-maintainer", None)})
        self.assertEqual(again["pending"], [1, 2, 3])
        self.assertEqual({n: row["stage"] for n, row in rows(read).items()},
                         {1: "awaiting-author", 2: "awaiting-author", 3: "ready-to-merge"})
        # A check main's rules no longer require counts no more: guard's failure goes from the rows read against the
        # old rules, which are read again on the next run.
        fewer = REQUIRED[:3]
        with mock.patch.object(work_in_progress, "MAX_REFRESH", 0):
            changed = run(github, previous=read, now=NOW + timedelta(minutes=45), required=fewer)
            after = run(github, previous=changed, now=NOW + timedelta(hours=1), required=fewer)
        self.assertEqual({n: (row["stage"], row["checks_failed"]) for n, row in rows(changed).items()},
                         {1: ("awaiting-author", ["build"]), 2: ("needs-maintainer", []), 3: ("needs-maintainer", [])})
        self.assertEqual({n: row["stage"] for n, row in rows(after).items()},
                         {1: "awaiting-author", 2: "ready-to-merge", 3: "ready-to-merge"})
        # The same checks pinned to an app are other rules too.
        with mock.patch.object(work_in_progress, "MAX_REFRESH", 0):
            pinned = run(github, previous=after, now=NOW + timedelta(minutes=75), required=PINNED[:3])
        self.assertEqual({n: row["checks_missing"] for n, row in rows(pinned).items()}, {1: None, 2: None, 3: None})

    def test_while_main_s_rules_cannot_be_read_no_row_is_ready_to_merge(self):
        github = FakeGitHub([pr(1, verdicts=approved(1)), pr(2, checks=guard("FAILURE")), pr(3)])
        first = run(github)
        github.prs[3] = pr(3, checks=guard("FAILURE"), updated=work_in_progress.stamp(NOW + timedelta(minutes=5)))
        with mock.patch.object(work_in_progress, "MAX_REFRESH", 0):
            blind = run(github, previous=first, now=NOW + timedelta(minutes=15), required=None)
            seen = run(github, previous=blind, now=NOW + timedelta(minutes=30))
            again = run(github, previous=seen, now=NOW + timedelta(minutes=45))
        # The rows read before keep their failures, one read now (#3) knows none, none is ready-to-merge, and the
        # approved ones are read again on the next run.
        self.assertEqual((blind["required_checks"], blind["pending"]), (None, [1]))
        self.assertEqual({n: (row["stage"], row["checks_failed"], row["checks_missing"])
                          for n, row in rows(blind).items()},
                         {1: ("needs-maintainer", [], None), 2: ("awaiting-author", ["guard"], None),
                          3: ("awaiting-review", [], None)})
        # Once the rules are read again, a failure kept while they could not be goes, until its row is read again.
        self.assertEqual(({n: row["stage"] for n, row in rows(seen).items()}, seen["pending"]),
                         ({1: "ready-to-merge", 2: "awaiting-review", 3: "awaiting-review"}, [2]))
        self.assertEqual(rows(again)[2]["stage"], "awaiting-author")
        broken = copy.deepcopy(blind)
        rows(broken)[2]["checks_failed"] = ["guard\n"]
        known = copy.deepcopy(blind)  # a row that says its checks are known, while the rules are not
        rows(known)[1]["checks_missing"] = []
        ready = copy.deepcopy(blind)  # a row ready-to-merge on unknown checks
        rows(ready)[1]["stage"] = "ready-to-merge"
        for wrong in (broken, known, ready, dict(first, required_checks=CHECKS),
                      dict(first, required_checks=REQUIRED * 2), dict(first, required_checks=[])):
            with self.assertRaises(work_in_progress.Failure):
                work_in_progress.check(wrong, None, NAMES)

    def test_open_review_claims_are_capped_for_logins_not_in_codeowners(self):
        def claimed(number, who):
            return pr(number, comments=[(who, ago(hours=10 - number), "Review claim")])
        got = self.stage(*[claimed(n, "outsider") for n in range(1, 6)],
                         *[claimed(n, "akiezun") for n in range(6, 11)],
                         pr(11, verdicts=[("outsider", "CHANGES_REQUESTED", ago(hours=12), "e" * 40)],
                            committed=ago(hours=1), updated=ago(hours=1)))
        # The outsider's three earliest open claims hold (#11's old change request, #1, #2); #3 to #5 are open
        # again. A maintainer's claims are not capped.
        self.assertEqual({n: got[n] for n in (11, 1, 2, 3, 4, 5)},
                         {11: ("ongoing-review", ["outsider"]), 1: ("ongoing-review", ["outsider"]),
                          2: ("ongoing-review", ["outsider"]), 3: ("awaiting-review", []),
                          4: ("awaiting-review", []), 5: ("awaiting-review", [])})
        self.assertTrue(all(got[n] == ("ongoing-review", ["akiezun"]) for n in range(6, 11)))

    def test_a_guard_still_running_beside_a_skipped_one_is_read_again_once_it_finishes(self):
        # A run that finishes does not change the pull request's update time: the list reads it again because it was
        # pending, whatever the head's other results said.
        first = run(FakeGitHub([pr(1, checks=guard("SKIPPED", None), verdicts=approved(1))]))
        self.assertEqual((rows(first)[1]["stage"], rows(first)[1]["checks_pending"], first["pending"]),
                         ("ready-to-merge", True, [1]))
        with mock.patch.object(work_in_progress, "MAX_REFRESH", 0):
            second = run(FakeGitHub([pr(1, checks=guard("SKIPPED", "FAILURE"), verdicts=approved(1))]),
                         previous=first, now=NOW + timedelta(minutes=15))
        self.assertEqual((rows(second)[1]["stage"], rows(second)[1]["checks_failed"]), ("awaiting-author", ["guard"]))

    def test_guard_s_latest_run_decides_and_a_skipped_run_passes(self):
        progress = run(FakeGitHub([pr(1, checks=guard("FAILURE", "SKIPPED"), verdicts=approved(1)),
                                   pr(2, checks=guard("SKIPPED")), pr(3, checks=guard("FAILURE", "SUCCESS")),
                                   # a stale run is finished too, but passes nothing and keeps nothing pending
                                   pr(4, checks=guard("SUCCESS", "STALE")), pr(5, checks=guard("STALE", None)),
                                   pr(6, checks=guard("SUCCESS", "FAILURE"), verdicts=approved(6))]))
        self.assertEqual({n: (row["checks_failed"], row["checks_missing"], row["checks_pending"], row["stage"])
                          for n, row in rows(progress).items()},
                         {1: ([], [], False, "ready-to-merge"), 2: ([], [], False, "awaiting-review"),
                          3: ([], [], False, "awaiting-review"), 4: ([], ["guard"], False, "awaiting-review"),
                          5: ([], [], True, "awaiting-review"), 6: (["guard"], [], False, "awaiting-author")})

    def test_a_change_request_on_an_older_head_hands_back_to_the_reviewer(self):
        old = "e" * 40
        got = self.stage(pr(1, verdicts=[("akiezun", "CHANGES_REQUESTED", ago(hours=2), old)], committed=ago(hours=1),
                            updated=ago(hours=1)))
        self.assertEqual(got[1], ("ongoing-review", ["akiezun"]))

    def test_a_malformed_cut_holds_nothing_and_frozen_rows_are_no_longer_read(self):
        self.assertEqual(self.stage(pr(1), cut={"schema": "atlas-cut/v1", "updated": ago(hours=1),
                                                "frozen": [{"pr": 1, "head": f"{1:040x}"}]})[1][0], "awaiting-review")
        with mock.patch("sys.stderr"):
            self.assertEqual(self.stage(pr(1), cut={"schema": "atlas-cut/v1", "updated": ago(hours=1),
                                                    "holds": ["1"]})[1][0], "awaiting-review")

    def test_ready_to_merge_needs_a_result_of_each_required_check_that_the_queue_lets_through(self):
        # Passed, skipped or still running: ready. None at all, or only a stale one: a maintainer starts or approves
        # the run.
        cases = {1: guard("SUCCESS"), 2: guard("NEUTRAL"), 3: guard("SKIPPED"), 4: guard(None), 5: guard(), 6: [],
                 7: guard("STALE")}
        github = FakeGitHub([pr(n, checks=checks, verdicts=approved(n)) for n, checks in cases.items()]
                            + [pr(8, checks=[])])
        progress = run(github)
        self.assertEqual({n: (row["stage"], row["checks_missing"]) for n, row in rows(progress).items()},
                         {1: ("ready-to-merge", []), 2: ("ready-to-merge", []), 3: ("ready-to-merge", []),
                          4: ("ready-to-merge", []), 5: ("needs-maintainer", ["guard"]),
                          6: ("needs-maintainer", CHECKS), 7: ("needs-maintainer", ["guard"]),
                          8: ("awaiting-review", CHECKS)})  # not approved: no maintainer's move yet
        # A row of an older list, which kept no results of the required checks, is no ready-to-merge on missing
        # evidence: it is read again on the next run.
        old = copy.deepcopy(progress)
        del old["required_checks"]
        for row in old["rows"]:
            del row["checks_missing"]
        with mock.patch.object(work_in_progress, "MAX_REFRESH", 0):
            again = run(github, previous=old, now=NOW + timedelta(minutes=15))
        self.assertEqual((rows(again)[1]["stage"], rows(again)[1]["checks_missing"], again["pending"]),
                         ("needs-maintainer", None, [1, 2, 3, 4, 5, 6, 7]))
        self.assertEqual(rows(again)[8]["stage"], "awaiting-review")
        with mock.patch.object(work_in_progress, "MAX_REFRESH", 0):
            read = run(github, previous=again, now=NOW + timedelta(minutes=30))
        self.assertEqual((rows(read)[1]["stage"], rows(read)[1]["checks_missing"]), ("ready-to-merge", []))

    def test_pending_and_failed_checks(self):
        running = PASSING[:3] + [{"__typename": "CheckRun", "name": "guard", "conclusion": None}]
        rerun = PASSING + [{"__typename": "CheckRun", "name": "build", "conclusion": "FAILURE"}]
        progress = run(FakeGitHub([pr(1, checks=running), pr(2, checks=rerun), pr(3, checks=PASSING[:2]),
                                pr(4, checks=PASSING[:2], committed=ago(days=2), created=ago(days=2))]))
        got = {n: (row["checks_failed"], row["checks_pending"]) for n, row in rows(progress).items()}
        self.assertEqual(got, {1: ([], True), 2: (["build"], False), 3: ([], False), 4: ([], False)})
        self.assertEqual(progress["pending"], [1])


class MergeTasks(unittest.TestCase):
    def test_a_merge_tasks_areas_come_from_its_head_branch_and_the_earliest_holds_them(self):
        github = FakeGitHub([
            pr(20, author="akiezun", branch="merge/lean/adam", created=ago(hours=5)),
            # names lean, which #20 holds: it holds docs, and lands nothing until it holds lean too
            pr(21, author="charlesarnal", branch="merge/lean+docs/charles", created=ago(hours=4), draft=True),
            pr(22, author="viviencabannes", branch="merge/graph/v", created=ago(hours=24)),  # lapsed
            pr(23, author="outsider", branch="merge/graph/x"),  # not onboarded: no merge task
            pr(24, author="akiezun", branch="merge/nowhere/x"),  # no area main names
            pr(25, author="akiezun", body="Merge: graph"),  # a line of its description names nothing
            pr(26, queued=True),  # GitHub's merge queue holds it
            pr(27, author="akiezun", branch="merge/graph/again", reopened=1)])  # closed once: holds nothing
        first = run(github)
        # A lapsed merge task (#22) is its author's to close: never offered for review, never merging again.
        self.assertEqual({n: row["stage"] for n, row in rows(first).items()},
                         {20: "merging", 21: "merging", 22: "in-work", 23: "awaiting-review",
                          24: "awaiting-review", 25: "awaiting-review", 26: "merging", 27: "awaiting-review"})
        self.assertEqual(first["merge_tasks"], {"lean": {"pr": 20, "author": "akiezun", "since": ago(hours=5)},
                                                "docs": {"pr": 21, "author": "charlesarnal", "since": ago(hours=4)},
                                                "graph": None, "other": None})
        self.assertEqual({n: rows(first)[n].get("merge_task") for n in (20, 23, 24, 25, 27)},
                         {20: {"areas": ["lean"]}, 23: {"areas": ["graph"]}, 24: None, 25: None, 27: None})
        self.assertEqual(rows(first)[20]["claims"], {"tasks": [], "nodes": []})  # a merge task claims no task
        self.assertEqual(rows(first)[23]["claims"], {"tasks": [T1], "nodes": []})  # an outsider's branch is no task
        # CODEOWNERS is read again every run: without akiezun, #20 is no merge task, and #21 holds lean.
        later = run(github, previous=first, now=NOW + timedelta(minutes=15), owners=OWNERS - {"akiezun"})
        self.assertEqual((rows(later)[20]["stage"], later["merge_tasks"]["lean"]["pr"]), ("awaiting-review", 21))
        # Opened in the same second, the lower number holds.
        tie = run(FakeGitHub([pr(31, author="akiezun", branch="merge/graph/a", created=ago(hours=1)),
                              pr(30, author="charlesarnal", branch="merge/graph/b", created=ago(hours=1))]))
        self.assertEqual(tie["merge_tasks"]["graph"]["pr"], 30)

    def test_a_cached_merge_task_whose_area_main_renamed_holds_nothing(self):
        github = FakeGitHub([pr(20, author="akiezun", branch="merge/lean/adam")])
        first = run(github)
        renamed = {"library/MathlibExt/": "lean4", "graph/": "graph", "docs/": "docs"}
        with mock.patch.object(work_in_progress, "MAX_REFRESH", 0):  # #20 is not read again
            later = work_in_progress.index(github, tasks_json(), first, None, None, OWNERS, NOW + timedelta(minutes=15),
                                           entries=renamed)
        work_in_progress.check(later, tasks_json(), {"lean4", "graph", "docs", "other"})  # the run publishes
        self.assertEqual(github.details_read(), [])  # the first run's full pass read it; this one did not
        self.assertNotIn("merge_task", rows(later)[20])
        self.assertEqual((later["merge_tasks"]["lean4"], rows(later)[20]["stage"]), (None, "awaiting-review"))

    def test_only_main_s_area_names_are_published(self):
        progress = run(FakeGitHub([pr(20, author="akiezun", branch="merge/lean/adam")]))
        for broken in (dict(progress, merge_tasks={"Lean files": None}),
                       dict(progress, merge_tasks={"lean": {"pr": 20, "author": "a b", "since": ago(hours=1)}})):
            with self.assertRaises(work_in_progress.Failure):
                work_in_progress.check(broken, None, NAMES)
        unknown = copy.deepcopy(progress)
        rows(unknown)[20]["merge_task"] = {"areas": ["autoform"]}
        for names in (NAMES, frozenset()):  # an area main does not name, or no areas at all
            with self.assertRaises(work_in_progress.Failure):
                work_in_progress.check(unknown if names else progress, None, names)

    def test_the_areas_come_from_mains_files(self):
        entries, names = work_in_progress.main_areas()  # this checkout's, which the workflow takes from main
        self.assertEqual(names, set(entries.values()) | {"other"})
        with mock.patch.object(work_in_progress, "CHECKOUT", Path("/nonexistent")), \
                self.assertRaises(work_in_progress.Failure):
            work_in_progress.main_areas()
        text = WORKFLOW.read_text()
        for job, end in (("in-progress", "publish"), ("publish", None)):
            part = text.split(f"\n  {job}:\n", 1)[1]
            part = part.split(f"\n  {end}:\n", 1)[0] if end else part
            self.assertIn("/.github/merge-areas.json\n", part)
            self.assertIn("/scripts/landing/merge_areas.py\n", part)


class Takeovers(unittest.TestCase):
    @staticmethod
    def asked(number, **fields):
        """A pull request created 10 days ago, with a change request at its head 9 days ago."""
        return pr(number, created=ago(days=10), verdicts=[("akiezun", "CHANGES_REQUESTED", ago(days=9),
                                                           f"{number:040x}")], **fields)

    def test_an_author_silent_for_a_week_on_a_change_request_can_be_taken_over(self):
        full = [("bob", ago(days=8, hours=n), "ping") for n in range(20)]
        progress = run(FakeGitHub([
            self.asked(1),  # silent since its push, 10 days ago
            self.asked(2, committed=ago(days=6), updated=ago(days=6)),  # pushed 6 days ago
            self.asked(3, comments=[("viviencabannes", ago(days=3), "on it")]),
            self.asked(4, reviews_by=[("viviencabannes", ago(days=2))]),  # replied in a review thread
            self.asked(5, comments=full),  # the last 20 comments are others', all older than a week
            self.asked(6, comments=[("bob", ago(days=1, minutes=n), "ping") for n in range(20)]),
            pr(7, created=ago(days=10))]))  # silent, but awaiting review
        got = {n: (row["takeover"], row["author_acted"]) for n, row in rows(progress).items()}
        self.assertEqual({n: takeover for n, (takeover, _) in got.items()},
                         {1: True, 2: False, 3: False, 4: False, 5: True, 6: False, 7: False})
        # Never earlier than proven: with a full window of others' comments, the author may have spoken just before.
        self.assertEqual(got[5][1], ago(days=8, hours=19))
        self.assertEqual(got[6][1], ago(days=1, minutes=19))
        self.assertEqual(progress["stats"]["takeover"], 2)

    def test_another_author_s_claim_takes_a_stalled_pull_request_over(self):
        # The stalled pull request's claims yield: the first open pull request by another author that claims one of
        # its ids takes it over, and it is no longer a takeover.
        stalled = self.asked(1, body=f"Tasks: {T1} {T2}")
        progress = run(FakeGitHub([stalled, pr(2, author="akiezun", draft=True, body=f"Tasks: {T2}"),
                                   pr(3, author="charlesarnal", body=f"Tasks: {T1}", created=ago(hours=1))]))
        got = rows(progress)
        self.assertEqual((got[1]["takeover"], got[1]["taken_over_by"]), (False, 2))
        self.assertEqual((got[2]["taken_over_by"], got[3]["taken_over_by"]), (None, None))
        self.assertEqual(progress["stats"]["takeover"], 0)
        # A merged one counts too, until the next job list drops the tasks it did.
        merged = pr(4, author="akiezun", state="MERGED", merged=ago(hours=1), updated=ago(hours=1),
                    body=f"Tasks: {T1}")
        self.assertEqual(rows(run(FakeGitHub([stalled, merged])))[1]["taken_over_by"], 4)
        # Not by the author's own pull request, a lapsed draft, or another stalled pull request.
        for other in (pr(2, body=f"Tasks: {T1}"),
                      pr(2, author="akiezun", draft=True, body=f"Tasks: {T1}", created=ago(days=8)),
                      dict(self.asked(2, body=f"Tasks: {T1}"), author={"login": "charlesarnal"})):
            with self.subTest(other=other["number"]):
                got = rows(run(FakeGitHub([stalled, other])))
                self.assertEqual((got[1]["takeover"], got[1]["taken_over_by"]), (True, None))

    def test_a_pull_request_whose_author_is_active_keeps_its_claim(self):
        active = pr(1, created=ago(days=10), committed=ago(days=1), updated=ago(days=1), body=f"Tasks: {T1}",
                    verdicts=[("akiezun", "CHANGES_REQUESTED", ago(hours=12), f"{1:040x}")])
        got = rows(run(FakeGitHub([active, pr(2, author="akiezun", body=f"Tasks: {T1}")])))
        self.assertEqual((got[1]["stage"], got[1]["takeover"], got[1]["taken_over_by"]),
                         ("awaiting-author", False, None))

    def test_a_stalled_pull_request_claiming_no_work_is_not_offered(self):
        got = rows(run(FakeGitHub([self.asked(1, body="no claim line")])))
        self.assertEqual((got[1]["stage"], got[1]["takeover"]), ("awaiting-author", False))
        broken = run(FakeGitHub([self.asked(1)]))
        broken["rows"][0]["taken_over_by"] = "#2"
        with self.assertRaises(work_in_progress.Failure):
            work_in_progress.check(broken)

    def test_stats_count_stages_and_their_median_ages(self):
        progress = run(FakeGitHub([pr(1, draft=True), pr(2, draft=True, created=ago(hours=5)), pr(3),
                                   pr(4, created=ago(hours=30)), pr(5, created=ago(hours=40)), self.asked(6)]))
        stats = progress["stats"]
        self.assertEqual({k: v for k, v in stats["count"].items() if v},
                         {"in-work": 2, "awaiting-review": 3, "awaiting-author": 1})
        self.assertEqual((stats["median_age_hours"]["in-work"], stats["median_age_hours"]["awaiting-review"],
                          stats["median_age_hours"]["awaiting-author"], stats["median_age_hours"]["merging"]),
                         (4.0, 30.0, 240.0, None))
        self.assertEqual(stats["takeover"], 1)
        for broken in ({k: v for k, v in stats.items() if k != "takeover"}, dict(stats, count={"in-work": 1})):
            with self.assertRaises(work_in_progress.Failure):
                work_in_progress.check(dict(progress, stats=broken))

    def test_rows_of_an_older_list_are_never_taken_over_before_they_are_read(self):
        first = run(FakeGitHub([self.asked(1)]))
        old = copy.deepcopy(first)
        for row in old["rows"]:
            del row["author_acted"], row["takeover"]
            row["updated"] = ago(hours=1)
        with mock.patch.object(work_in_progress, "MAX_REFRESH", 0):
            again = run(FakeGitHub([self.asked(1)]), previous=old, now=NOW + timedelta(minutes=15))
        self.assertEqual((rows(again)[1]["author_acted"], rows(again)[1]["takeover"]), (ago(hours=1), False))


class Lapses(unittest.TestCase):
    def test_a_draft_with_no_push_for_seven_days_holds_nothing(self):
        progress = run(FakeGitHub([pr(1, draft=True, created=ago(days=8)),
                                pr(2, draft=True, created=ago(days=8), committed=ago(days=6), updated=ago(days=6)),
                                pr(3, draft=True, created=ago(days=8), committed="2099-01-01T00:00:00Z",
                                   updated=ago(days=7, minutes=1))]))
        self.assertEqual({n: row["lapsed"] for n, row in rows(progress).items()}, {1: True, 2: False, 3: True})

    def test_a_review_claim_idle_for_a_day_while_waiting_lapses_and_the_next_claim_holds(self):
        claims = [("bob", ago(hours=30), "Review claim"), ("carol", ago(hours=20), "Review claim")]
        progress = run(FakeGitHub([pr(1, created=ago(hours=40), comments=claims)]))
        self.assertEqual(rows(progress)[1]["review"]["claimed_by"], "carol")
        progress = run(FakeGitHub([pr(1, created=ago(hours=40), comments=claims[:1])]))
        self.assertEqual((rows(progress)[1]["stage"], rows(progress)[1]["review"]), ("awaiting-review", None))
        # A reviewer whose verdict is at the head is waited on by no one: its claim stands.
        head = f"{1:040x}"
        progress = run(FakeGitHub([pr(1, created=ago(hours=60), verdicts=[("bob", "CHANGES_REQUESTED", ago(hours=50),
                                                                         head)])]))
        self.assertEqual(rows(progress)[1]["review"], {"claimed_by": "bob", "verdict": "changes_requested", "at": head})


class Legacy(unittest.TestCase):
    def test_old_pull_requests_keep_today_s_claims_new_ones_do_not(self):
        legacy = json.loads((FIXTURES / "legacy-claims.json").read_text())
        old = work_in_progress.stamp(work_in_progress.LEGACY_CUTOVER - timedelta(days=1))
        new = work_in_progress.stamp(work_in_progress.LEGACY_CUTOVER + timedelta(hours=1))
        progress = run(FakeGitHub([pr(101, body="no claim line", created=old), pr(102, author="outsider", created=old,
                                                                              body=f"Tasks: {T1} {T2} {T4}"),
                                pr(103, body="", created=new)]), legacy=legacy,
                    now=work_in_progress.LEGACY_CUTOVER + timedelta(hours=2))
        got = rows(progress)
        self.assertEqual(got[101]["legacy"], {"tasks": [T3], "nodes": [NODE]})
        self.assertEqual(got[102]["legacy"], {"tasks": [T3], "nodes": []})  # capped at 5 with its own 3
        self.assertNotIn("legacy", got[103])
        self.assertEqual(progress["legacy_open"], 2)
        with self.assertRaises(work_in_progress.Failure):
            run(FakeGitHub([]), legacy={"taken_by": [{"node_id": "x", "pull_requests": ["1"]}]})


class Incremental(unittest.TestCase):
    def test_merges_with_an_overlap_and_a_dropped_run_caught_up(self):
        first = run(FakeGitHub([pr(1), pr(2), pr(3, body=f"Tasks: {T2}")]), now=NOW)
        github = FakeGitHub([
            pr(1, state="MERGED", merged=work_in_progress.stamp(NOW + timedelta(minutes=1)),
               updated=work_in_progress.stamp(NOW + timedelta(minutes=1))),
            pr(2, state="CLOSED", updated=work_in_progress.stamp(NOW - timedelta(minutes=5))),  # in the overlap
            pr(3, body=f"Tasks: {T2}"),
            pr(4, created=work_in_progress.stamp(NOW + timedelta(minutes=50)), body=f"Tasks: {T3}")])
        later = NOW + timedelta(hours=1)  # the run at +15 minutes was dropped: this one covers its window
        second = run(github, previous=first, now=later)
        self.assertEqual(sorted(rows(second)), [3, 4])
        self.assertEqual([(m["pr"], m["claims"]["tasks"]) for m in second["merged"]], [(1, [T1])])
        # #2 closed and is not read; #3 did not change, but is the row least recently read, so it is read again.
        self.assertEqual(github.details_read(), [1, 3, 4])
        self.assertEqual(second["indexed_through"], work_in_progress.stamp(later))
        stops = [v["since"] for q, v in github.queries if "since" in v]
        self.assertEqual(stops, [work_in_progress.stamp(NOW - work_in_progress.OVERLAP)])

    def test_a_run_that_changes_nothing_publishes_nothing(self):
        first = run(FakeGitHub([]))
        self.assertTrue(work_in_progress.unchanged(run(FakeGitHub([]), previous=first), first))
        # A list from before the header named the required checks is always replaced, even while they are unknown.
        older = {key: value for key, value in first.items() if key != "required_checks"}
        for required in (REQUIRED, None):
            self.assertFalse(work_in_progress.unchanged(run(FakeGitHub([]), previous=older, required=required), older))
        # A row read again changes `verified_at`, which must be published for the refresh to move on.
        first = run(FakeGitHub([pr(1)]))
        again = run(FakeGitHub([pr(1)]), previous=first, now=NOW + timedelta(minutes=15))
        self.assertFalse(work_in_progress.unchanged(again, first))

    def test_merged_rows_go_once_tasks_json_moves_past_them(self):
        progress = run(FakeGitHub([pr(1, state="MERGED", merged=ago(hours=1), updated=ago(hours=1))]))
        self.assertEqual(len(progress["merged"]), 1)
        newer = dict(tasks_json(), commit="d" * 40, commit_date=work_in_progress.stamp(NOW))
        progress = work_in_progress.index(FakeGitHub([]), newer, progress, None, None, OWNERS,
                                          NOW + timedelta(minutes=15))
        self.assertEqual(progress["merged"], [])

    def test_pending_checks_are_read_again_and_label_writes_are_not(self):
        running = PASSING[:3] + [{"__typename": "CheckRun", "name": "guard", "conclusion": None}]
        first = run(FakeGitHub([pr(1, checks=running), pr(2)]))
        self.assertEqual(first["pending"], [1])
        label_time = work_in_progress.stamp(NOW + timedelta(minutes=2))
        github = FakeGitHub([pr(1), pr(2, labels=["stage:awaiting-review"], updated=label_time,
                                     timeline=[{"type": "LabeledEvent", "actor": "github-actions", "at": label_time}])])
        with mock.patch.object(work_in_progress, "MAX_REFRESH", 0):  # no row read again just for its age
            second = run(github, previous=first, now=NOW + timedelta(minutes=15))
        self.assertEqual(github.details_read(), [1])
        self.assertEqual((rows(second)[1]["checks_pending"], rows(second)[2]["labels"]),
                         (False, ["stage:awaiting-review"]))
        # A label someone else wrote is a change: the pull request is read again.
        github = FakeGitHub([pr(1), pr(2, labels=["stage:merging"], updated=label_time,
                                     timeline=[{"type": "LabeledEvent", "actor": "mallory", "at": label_time}])])
        with mock.patch.object(work_in_progress, "MAX_REFRESH", 0):
            run(github, previous=first, now=NOW + timedelta(minutes=15))
        self.assertEqual(github.details_read(), [1, 2])

    def test_a_full_pass_resumes_across_runs_and_rows_are_read_again_oldest_first(self):
        github = FakeGitHub([pr(n, created=ago(hours=20 - n)) for n in range(1, 6)])  # before tasks.json's commit
        with mock.patch.object(work_in_progress, "HEAVY", 2), mock.patch.object(work_in_progress, "FULL_PAGES", 1):
            first = run(github)  # no previous list: a full pass starts
            self.assertEqual((sorted(rows(first)), first["cursor"]), ([1, 2], "2"))
            second = run(github, previous=first, now=NOW + timedelta(minutes=15))
            third = run(github, previous=second, now=NOW + timedelta(minutes=30))
        self.assertEqual((sorted(rows(second)), second["cursor"]), ([1, 2, 3, 4], "4"))
        self.assertEqual((sorted(rows(third)), third["cursor"]), ([1, 2, 3, 4, 5], None))
        # Each run also reads again the row least recently read: #1 at the second run, #2 at the third.
        self.assertEqual(rows(second)[1]["verified_at"], work_in_progress.stamp(NOW + timedelta(minutes=15)))
        self.assertEqual(rows(third)[2]["verified_at"], work_in_progress.stamp(NOW + timedelta(minutes=30)))
        # A full pass on request starts again, keeping the rows it has not reached yet.
        with mock.patch.object(work_in_progress, "HEAVY", 2), mock.patch.object(work_in_progress, "FULL_PAGES", 1):
            again = run(github, previous=third, now=NOW + timedelta(minutes=45), full=True)
        self.assertEqual((sorted(rows(again)), again["cursor"]), ([1, 2, 3, 4, 5], "2"))
        self.assertEqual(rows(again)[1]["since"], rows(first)[1]["since"])

    def test_queries_reading_bodies_comments_and_checks_ask_for_ten_pull_requests_at_most(self):
        github = FakeGitHub([pr(n, created=ago(hours=30 - n)) for n in range(1, 26)])
        first = run(github)  # a full pass
        later = work_in_progress.stamp(NOW + timedelta(minutes=5))
        again = FakeGitHub([pr(n, created=ago(hours=30 - n), updated=later) for n in range(1, 26)])
        run(again, previous=first, now=NOW + timedelta(minutes=15))  # all 25 read again by number
        heavy = [(q, v) for q, v in github.queries + again.queries if "comments(last: 20)" in q]
        sizes = [v["first"] if "pullRequests(" in q else len(re.findall(r"p\d+: pullRequest\(", q)) for q, v in heavy]
        self.assertEqual(sizes, [10, 10, 10, 10, 10, 5])
        self.assertEqual(again.details_read(), list(range(1, 26)))

    def test_a_merged_pull_request_keeps_only_the_claims_the_job_list_still_has(self):
        merged = pr(4, state="MERGED", merged=ago(hours=1), updated=ago(hours=1), body=f"Tasks: {T1} {T2}")
        first = run(FakeGitHub([pr(1), merged]))
        self.assertEqual(first["merged"][0]["claims"]["tasks"], [T1, T2])
        # A later job list without T2 (done by another pull request, say): the row drops it, and the list holds.
        smaller = tasks_json()
        smaller["tasks"] = [task for task in smaller["tasks"] if task["id"] != T2]
        built = work_in_progress.index(FakeGitHub([pr(1), merged]), smaller, first, None, None, OWNERS,
                                       NOW + timedelta(minutes=15))
        self.assertEqual(work_in_progress.check(built, smaller)["merged"][0]["claims"]["tasks"], [T1])

    def test_no_previous_list_means_a_full_rebuild(self):
        github = FakeGitHub([pr(1)])
        run(github, previous=None)
        self.assertTrue(any(v["field"] == "CREATED_AT" for _, v in github.queries))


class Labels(unittest.TestCase):
    class Repository:
        """GitHub's REST label calls on pull requests, keeping each one's labels, listing at most `per_page`.
        *refuse* (rank, status) answers that status to the mutating request of that rank, from 1; a (number, label)
        of *gone* is listed but already gone when removed; *answer* replaces every read's answer; *remaining*, the REST
        budget left before the first request, of a limit of 1,000, falls by one with each."""

        def __init__(self, labels, refuse=None, gone=(), answer=None, remaining=None):
            self.labels = {number: set(names) for number, names in labels.items()}
            self.refuse, self.gone, self.answer, self.calls = refuse, set(gone), answer, []
            self.remaining = remaining

        def __call__(self, url, token=None, data=None, method=None, received=None):
            number, label, query = re.fullmatch(r".*/issues/(\d+)/labels(?:/([^?]+))?(?:\?(.*))?", url).groups()
            number, label = int(number), label and work_in_progress.urllib.parse.unquote(label)
            have = self.labels.setdefault(number, set())
            self.calls.append((number, method or "GET", label))
            if self.remaining is not None and received is not None:
                self.remaining -= 1
                received.update({"x-ratelimit-limit": "1000", "x-ratelimit-remaining": str(self.remaining)})
            if method is None:  # with a label the workflow does not own
                if self.answer is not None:
                    return self.answer
                size = int(dict(work_in_progress.urllib.parse.parse_qsl(query))["per_page"])
                listed = sorted(have | {name for n, name in self.gone if n == number} | {"CLA Signed"})
                return json.dumps([{"name": name} for name in listed[:size]]).encode()
            if self.refuse and sum(call[1] != "GET" for call in self.calls) == self.refuse[0]:
                raise work_in_progress.urllib.error.HTTPError(url, self.refuse[1], "refused", {}, None)
            if method == "POST":
                have.update(json.loads(data)["labels"])
            elif label in have:
                have.discard(label)
            else:
                raise work_in_progress.urllib.error.HTTPError(url, 404, "Not Found", {}, None)
            return b"{}"

    @staticmethod
    def sync(plan, repository):
        """The writes sync_labels makes against *repository*, and the pauses it takes."""
        with mock.patch.object(work_in_progress, "request", repository), \
                mock.patch.object(work_in_progress.time, "sleep") as pause:
            writes = work_in_progress.sync_labels(plan, "t")
        return writes, pause.call_count

    @staticmethod
    def sync_step(plan, repository):
        """What `--sync-labels` exits with and prints in GitHub Actions, writing *plan* against *repository*."""
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "labels.json"
            path.write_text(json.dumps(plan))
            printed = io.StringIO()
            with mock.patch.dict(work_in_progress.os.environ, {"GITHUB_TOKEN": "t", "GITHUB_ACTIONS": "true"}), \
                    mock.patch.object(work_in_progress, "request", repository), \
                    mock.patch.object(work_in_progress.time, "sleep"), contextlib.redirect_stdout(printed), \
                    mock.patch("sys.stderr"):
                return work_in_progress.main(["--sync-labels", str(path)]), printed.getvalue()

    def test_every_wrong_label_is_planned_actionable_stages_first_within_the_budget(self):
        github = FakeGitHub([pr(1, draft=True, labels=["stage:awaiting-review"]),
                             pr(2, labels=["stage:merging"], created=ago(hours=5)),
                             pr(3, labels=["stage:awaiting-review", "stage:ongoing-work"]),
                             pr(4, verdicts=approved(4)), pr(5, created=ago(hours=6))])
        first = run(github)
        # stage:ongoing-work, which is set by hand, is no stage label: #3's labels are right.
        self.assertEqual(rows(first)[3]["labels"], ["stage:awaiting-review"])
        # Ready-to-merge first, then awaiting-review, the longest waiting first, then the draft.
        plan = [{"pr": 4, "label": "stage:ready-to-merge"}, {"pr": 5, "label": "stage:awaiting-review"},
                {"pr": 2, "label": "stage:awaiting-review"}, {"pr": 1, "label": None}]
        self.assertEqual(work_in_progress.label_plan(first), plan)
        # A plan holds what LABEL_WRITES writes put right; the next run reads back the labels written, from the
        # listing alone, and plans only what is left.
        with mock.patch.object(work_in_progress, "LABEL_WRITES", 3):
            self.assertEqual(work_in_progress.label_plan(first), plan[:2])
            written = work_in_progress.stamp(NOW + timedelta(minutes=2))
            for number, label in ((4, "stage:ready-to-merge"), (5, "stage:awaiting-review")):
                github.prs[number]["labels"]["nodes"] = [{"name": label}]
                github.prs[number].update(updatedAt=written, _timeline=[
                    {"type": "LabeledEvent", "actor": "github-actions", "at": written}])
            with mock.patch.object(work_in_progress, "MAX_REFRESH", 0):
                second = run(github, previous=first, now=NOW + timedelta(minutes=15))
            self.assertEqual(github.details_read(), [])  # the listing gave #4's and #5's labels: no read in full
            self.assertEqual(work_in_progress.label_plan(second), plan[2:])

    def test_the_writer_sends_only_what_is_still_to_change(self):
        plan = [{"pr": 4, "label": "stage:ready-to-merge"}, {"pr": 2, "label": "stage:awaiting-review"},
                {"pr": 1, "label": None}]
        # stage:ongoing-work, which is set by hand, is no stage label: it stays.
        repository = self.Repository({1: {"stage:awaiting-review", "stage:ongoing-work"}, 2: {"stage:merging"}})
        self.assertEqual(self.sync(plan, repository), (4, 4))  # four writes, a pause after each
        self.assertEqual([call for call in repository.calls if call[1] != "GET"],
                         [(4, "POST", None), (2, "POST", None), (2, "DELETE", "stage:merging"),
                          (1, "DELETE", "stage:awaiting-review")])
        self.assertEqual(repository.labels, {4: {"stage:ready-to-merge"}, 2: {"stage:awaiting-review"},
                                             1: {"stage:ongoing-work"}})
        # Two plans made before either was applied: the second finds its labels written and sends nothing.
        self.assertEqual(self.sync(plan, repository), (0, 0))
        self.assertEqual(sum(call[1] != "GET" for call in repository.calls), 4)
        # A stage label added since the list read them goes too; one already gone (404) is no refusal, and is paced and
        # counted like any write.
        repository = self.Repository({4: {"stage:merging"}}, gone={(4, "stage:awaiting-author")})
        self.assertEqual(self.sync(plan[:1], repository), (3, 3))
        self.assertEqual(repository.labels[4], {"stage:ready-to-merge"})
        # The budget holds at write time, whatever the plan expected.
        with mock.patch.object(work_in_progress, "LABEL_WRITES", 2):
            self.assertEqual(self.sync(plan[:1], self.Repository({4: {"stage:merging", "stage:ongoing-review"}})),
                             (2, 2))
        # Refused: any label but the seven (CLA Signed, a stage's bare name, stage:ongoing-work), another shape, and
        # more entries than LABEL_WRITES.
        for bad in ([{"pr": 1, "label": "CLA Signed"}], [{"pr": 1, "label": "merging"}],
                    [{"pr": 1, "label": "stage:ongoing-work"}], [{"pr": 1, "add": ["stage:merging"], "remove": []}],
                    [{"pr": n, "label": None} for n in range(1, work_in_progress.LABEL_WRITES + 2)]):
            with self.assertRaises(work_in_progress.Failure):
                self.sync(bad, self.Repository({}))

    def test_the_writer_stops_passing_once_the_shared_rest_budget_falls_below_half(self):
        plan = [{"pr": n, "label": "stage:merging"} for n in (1, 2, 3)]
        # A read and a write each: 502, 501, 500, then 499 left after the second write, below half of 1,000.
        repository = self.Repository({}, remaining=503)
        with self.assertRaisesRegex(work_in_progress.Paused, r"below half \(499 of 1000 left\): stopped after 2 label"):
            self.sync(plan, repository)
        self.assertEqual(repository.calls, [(1, "GET", None), (1, "POST", None), (2, "GET", None), (2, "POST", None)])
        with self.assertRaisesRegex(work_in_progress.Paused, "stopped after 0 label writes"):  # no write once below
            self.sync(plan, self.Repository({}, remaining=500))
        self.assertEqual(self.sync(plan, self.Repository({}, remaining=507)), (3, 3))  # 501 left at the end: no stop
        said = "GitHub's REST budget is below half (499 of 1000 left): stopped after 2 label writes; the next " \
               "scheduled run goes on"
        self.assertEqual(self.sync_step(plan, self.Repository({}, remaining=503)),
                         (0, f"labels: {said}\n::notice title=work-in-progress::{said}\n"))

    def test_a_refusal_stops_the_writer_and_fails_its_step_with_a_warning(self):
        plan = [{"pr": n, "label": "stage:merging"} for n in (1, 2, 3)]
        for refuse, said in (((1, 403), "HTTP 403 on #1 after 0 label writes"),
                             ((3, 429), "HTTP 429 on #3 after 2 label writes")):
            with self.assertRaisesRegex(work_in_progress.Failure, said):
                self.sync(plan, self.Repository({}, refuse=refuse))
        # A malformed read is a refusal too, as is a full page of 100 labels, which may not hold them all: nothing is
        # written.
        full = json.dumps([{"name": f"a{n:03}"} for n in range(100)]).encode()
        for answer in (b"{}", b"[1]", b"not json", b"[{}]", b'[{"name": []}]', full):
            repository = self.Repository({}, answer=answer)
            with self.assertRaisesRegex(work_in_progress.Failure, r"#1's labels could not be read \(a malformed"):
                self.sync(plan, repository)
            self.assertEqual(repository.calls, [(1, "GET", None)])
        self.assertEqual(self.sync_step(plan, self.Repository({}, refuse=(2, 429))),
                         (1, "::warning title=work-in-progress::GitHub answered HTTP 429 on #2 after 1 label writes\n"))


class Redirects(unittest.TestCase):
    def test_the_token_goes_to_the_api_only_and_redirects_away_drop_it(self):
        handler = work_in_progress.SameOriginRedirects()
        req = work_in_progress.urllib.request.Request("https://api.github.com/x",
                                                      headers={"Authorization": "Bearer t0ken"})
        away = handler.redirect_request(req, None, 302, "Found", {}, "https://objects.githubusercontent.com/y")
        home = handler.redirect_request(req, None, 302, "Found", {}, "https://api.github.com/z")
        self.assertEqual((away.has_header("Authorization"), home.has_header("Authorization")), (False, True))
        sent = []
        with mock.patch.object(work_in_progress.OPENER, "open",
                               lambda req, timeout: sent.append(req) or contextlib.nullcontext(io.BytesIO(b"x"))):
            work_in_progress.request("https://api.github.com/graphql", "t0ken", b"{}")
            work_in_progress.request("https://github.com/o/r/releases/download/work-data/x.json.gz", "t0ken")
        self.assertEqual([req.get_header("Authorization") for req in sent], ["Bearer t0ken", None])


class RequiredChecks(unittest.TestCase):
    def read(self, answer, actions=""):
        """required_checks against an API answering *answer* (bytes, or an error it raises): what it returns, prints
        on stdout (annotations) and on stderr."""
        calls = []

        def request(url, token=None, *more):
            calls.append((url, token))
            if isinstance(answer, Exception):
                raise answer
            return answer
        printed, said = io.StringIO(), io.StringIO()
        with mock.patch.object(work_in_progress, "request", request), \
                mock.patch.dict(work_in_progress.os.environ, {"GITHUB_ACTIONS": actions}), \
                contextlib.redirect_stdout(printed), contextlib.redirect_stderr(said):
            found = work_in_progress.required_checks("t0ken")
        self.assertEqual(calls, [("https://api.github.com/repos/facebookresearch/atlas-lean/rules/branches/main"
                                  "?per_page=100", "t0ken")])
        return found, printed.getvalue(), said.getvalue()

    def test_main_s_rules_name_the_required_checks_once_each_in_their_order(self):
        more = {"type": "required_status_checks", "parameters": {"required_status_checks": [
            {"context": "guard", "integration_id": ACTIONS}, {"context": "Public references"}]}}  # from any app
        self.assertEqual(self.read(json.dumps(RULES + [more]).encode()),
                         (PINNED + [{"context": "Public references", "app": None}], "", ""))

    def test_rules_that_cannot_be_read_or_name_no_check_give_none_with_a_warning(self):
        refused = work_in_progress.urllib.error.HTTPError("u", 403, "Forbidden", {}, None)
        named = {"type": "required_status_checks", "parameters": {"required_status_checks": [{"context": "x\ny"}]}}
        unlisted = {"type": "required_status_checks", "parameters": {"required_status_checks": {}}}
        app = {"type": "required_status_checks", "parameters": {"required_status_checks": [
            {"context": "build", "integration_id": "15368"}]}}
        cases = [("HTTP 403", refused), ("URLError", work_in_progress.urllib.error.URLError("down")),
                 ("IncompleteRead", work_in_progress.http.client.IncompleteRead(b"[")),
                 ("JSONDecodeError", b"<html>"), ("ValueError", b'{"message": "Not Found"}'),
                 ("ValueError", json.dumps([RULES[0]] * 99 + [RULES[2]]).encode()),  # a full page: maybe not all
                 ("ValueError", json.dumps(RULES[:2]).encode()), ("ValueError", json.dumps([named]).encode()),
                 ("ValueError", json.dumps(RULES + [unlisted]).encode()), ("ValueError", json.dumps([app]).encode()),
                 ("KeyError", json.dumps([{"type": "required_status_checks"}]).encode()),
                 ("TypeError", json.dumps(["required_status_checks"]).encode())]
        for why, answer in cases:
            with self.subTest(why=why, answer=answer):
                message = f"main's required checks could not be read ({why}): no pull request is ready-to-merge in " \
                          "this list"
                self.assertEqual(self.read(answer), (None, "", f"warning: {message}\n"))
        found, printed, _ = self.read(refused, actions="true")
        self.assertEqual((found, printed), (None, "::warning title=work-in-progress::main's required checks could "
                                                  "not be read (HTTP 403): no pull request is ready-to-merge in this "
                                                  "list\n"))

    def test_an_indexing_run_reads_them_once_the_job_list_is_read(self):
        given = {}

        def index(*args, **kwargs):
            given.update(kwargs)
            raise work_in_progress.Failure("indexed")

        def request(url, token=None, *more):
            if url.startswith(work_in_progress.RELEASE):  # no previous list, cut or legacy claims
                raise work_in_progress.urllib.error.HTTPError(url, 404, "Not Found", {}, None)
            return json.dumps(RULES).encode()  # main's rules: the API's one read before index's
        token = mock.patch.dict(work_in_progress.os.environ, {"GITHUB_TOKEN": "t"})
        with tempfile.TemporaryDirectory() as temp, token, mock.patch.object(work_in_progress, "request", request), \
                mock.patch.object(work_in_progress, "index", index), mock.patch("sys.stderr"):
            tasks = Path(temp) / "tasks.json.gz"
            tasks.write_bytes(work_tasks.dump(tasks_json()))
            self.assertEqual(work_in_progress.main(["--output", str(Path(temp) / "out.gz"), "--tasks", str(tasks)]), 1)
        self.assertEqual(given["required"], PINNED)


class Command(unittest.TestCase):
    def test_no_job_list_yet_waits_quietly_and_a_malformed_one_fails(self):
        def answer(url, *args):
            if url.startswith(work_in_progress.RELEASE):  # no asset published yet
                raise work_in_progress.urllib.error.HTTPError(url, 404, "Not Found", {}, None)
            raise AssertionError(f"called {url}: GitHub's API is read only once there is a job list")
        token = mock.patch.dict(work_in_progress.os.environ, {"GITHUB_TOKEN": "t"})
        with tempfile.TemporaryDirectory() as temp, token, mock.patch.object(work_in_progress, "request", answer):
            out = Path(temp) / "in-progress.json.gz"
            printed = io.StringIO()
            with contextlib.redirect_stdout(printed):
                self.assertEqual(work_in_progress.main(["--output", str(out)]), 0)
            self.assertEqual(printed.getvalue(), "no job list yet: nothing to index\n")
            self.assertFalse(out.exists())
            bad = Path(temp) / "tasks.json.gz"
            # Not a job list, one whose commit time is no time, or one with no commit: refused before GitHub is read.
            for broken in ({"schema": "atlas-work-tasks/v1"}, dict(tasks_json(), commit_date="yesterday"),
                           {key: value for key, value in tasks_json().items() if key != "commit"}):
                bad.write_bytes(gzip.compress(json.dumps(broken).encode()))
                with mock.patch("sys.stderr"):
                    self.assertEqual(work_in_progress.main(["--output", str(out), "--tasks", str(bad)]), 1)
            self.assertFalse(out.exists())

    def test_a_failure_shows_as_an_annotation_in_github_actions(self):
        for actions, shown in (("true", "::error title=work-in-progress::50%25 done%0D%0Anext\n"), ("", "")):
            printed = io.StringIO()
            with mock.patch.dict(work_in_progress.os.environ, {"GITHUB_ACTIONS": actions}), \
                    contextlib.redirect_stdout(printed):
                work_in_progress.annotate("50% done\r\nnext")
            self.assertEqual(printed.getvalue(), shown)
        # A failing run says why on stderr and, in GitHub Actions, as an annotation with the same words.
        with tempfile.TemporaryDirectory() as temp:
            bad = Path(temp) / "in-progress.json.gz"
            bad.write_bytes(gzip.compress(b"{}"))
            printed, said = io.StringIO(), io.StringIO()
            with mock.patch.dict(work_in_progress.os.environ, {"GITHUB_ACTIONS": "true"}), \
                    contextlib.redirect_stdout(printed), contextlib.redirect_stderr(said):
                self.assertEqual(work_in_progress.main(["--check", str(bad)]), 1)
        message = said.getvalue().removeprefix("error: ").rstrip("\n")
        self.assertEqual(printed.getvalue(), f"::error title=work-in-progress::{message}\n")

    def test_check_and_plan_from_files(self):
        progress = run(FakeGitHub([pr(1)]))
        with tempfile.TemporaryDirectory() as temp:
            path, tasks = Path(temp) / "in-progress.json.gz", Path(temp) / "tasks.json.gz"
            path.write_bytes(gzip.compress(json.dumps(progress).encode()))
            tasks.write_bytes(work_tasks.dump(tasks_json()))
            with mock.patch("sys.stdout"):
                self.assertEqual(work_in_progress.main(["--check", str(path), "--tasks", str(tasks)]), 0)
                legacy = FIXTURES / "legacy-claims.json"
                self.assertEqual(work_in_progress.main(["--check", str(path), "--tasks", str(tasks), "--legacy",
                                                        str(legacy)]), 0)
                bad = Path(temp) / "legacy.json"
                bad.write_text('{"taken_by": [{"node_id": "x", "pull_requests": ["1"]}]}')
                with mock.patch("sys.stderr"):
                    self.assertEqual(work_in_progress.main(["--check", str(path), "--tasks", str(tasks), "--legacy",
                                                            str(bad)]), 1)


def evaluate(text: str, context: dict, functions: dict) -> object:
    """A GitHub Actions expression with what ci.yml's conditions use: `!`, `==` and `!=` (strings compared without
    regard to case), `&&` and `||` (which give one of their operands), parentheses, strings, function calls and
    contexts (a missing one is null, here '')."""
    tokens = re.findall(r"\|\||&&|==|!=|[!(),]|'(?:[^']|'')*'|[A-Za-z_][A-Za-z0-9_.-]*|\S", text)
    at = 0

    def take(expected: str | None = None) -> str:
        nonlocal at
        if at == len(tokens) or expected not in (None, tokens[at]):
            raise ValueError(f"{text!r}: expected {expected or 'more'} at token {at}")
        at += 1
        return tokens[at - 1]

    def primary() -> object:
        token = take()
        if token == "!":
            return not primary()
        if token == "(":
            value = either()
            take(")")
            return value
        if token.startswith("'"):
            return token[1:-1].replace("''", "'")
        if at < len(tokens) and tokens[at] == "(":
            take("(")
            arguments = []
            while tokens[at] != ")":
                arguments.append(either())
                if tokens[at] == ",":
                    take(",")
            take(")")
            return functions[token.lower()](*arguments)
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.-]*", token):
            raise ValueError(f"{text!r}: unexpected {token!r}")
        value: object = context
        for part in token.split("."):
            value = value.get(part, "") if isinstance(value, dict) else ""
        return value

    def compared() -> object:
        left = primary()
        while at < len(tokens) and tokens[at] in ("==", "!="):
            operator, right = take(), primary()
            same = (left.casefold() == right.casefold() if isinstance(left, str) and isinstance(right, str)
                    else left == right)
            left = same if operator == "==" else not same
        return left

    def both() -> object:
        left = compared()
        while at < len(tokens) and tokens[at] == "&&":
            take()
            right = compared()
            left = right if left else left
        return left

    def either() -> object:
        left = both()
        while at < len(tokens) and tokens[at] == "||":
            take()
            right = both()
            left = left if left else right
        return left

    value = either()
    if at != len(tokens):
        raise ValueError(f"{text!r}: unexpected {tokens[at]!r}")
    return value


def ci_jobs(text: str) -> dict:
    """ci.yml's jobs with what the wiring uses (needs, if, outputs, and each step's id, if and run), read at the
    indentation ci.yml writes them: plain values, and `>-` and `|` blocks."""
    def scalar(lines: list[str], start: int, indent: int) -> str:
        head = lines[start].split(":", 1)[1].strip()
        if head not in (">-", "|"):
            return head
        body = []
        for line in lines[start + 1:]:
            if line.strip() and len(line) - len(line.lstrip()) <= indent:
                break
            body.append(line[indent + 2:])
        while body and not body[-1].strip():
            body.pop()
        return " ".join(part.strip() for part in body) if head == ">-" else "\n".join(body) + "\n"

    jobs = {}
    section = text.split("\njobs:\n", 1)[1]
    for name, block in re.findall(r"(?ms)^  ([\w-]+):\n(.*?)(?=^  [\w-]+:\n|\Z)", section):
        lines = block.split("\n")
        job: dict = {"outputs": {}, "steps": []}
        for at, line in enumerate(lines):
            if re.match(r"    (needs|if): ", line):
                job[line.split(":", 1)[0].strip()] = scalar(lines, at, 4)
        if "    outputs:" in lines:
            for line in lines[lines.index("    outputs:") + 1:]:
                if line.strip() and len(line) - len(line.lstrip()) <= 4:
                    break
                if re.fullmatch(r"      [\w-]+: .+", line):
                    key, value = line.strip().split(": ", 1)
                    job["outputs"][key] = value
        if "    steps:" in lines:
            for chunk in re.split(r"(?m)^      - ", "\n".join(lines[lines.index("    steps:") + 1:]))[1:]:
                step_lines = ("        " + chunk).split("\n")
                job["steps"].append({line.split(":", 1)[0].strip(): scalar(step_lines, at, 8)
                                     for at, line in enumerate(step_lines) if re.match(r"        (id|if|run): ", line)})
        jobs[name] = job
    return jobs


def job_results(jobs: dict, github: dict, outputs: dict, failed: frozenset = frozenset()) -> dict:
    """Each job's result in a run with the *github* context, as GitHub decides it: a job runs when its `if` holds, and
    an `if` without a status check (success, always, cancelled, failure) holds only with success() too, which is true
    when every job before it in its chain of needs succeeded. A job that runs succeeds unless *failed* names it;
    *outputs* are the jobs' outputs."""
    def needs_of(name: str) -> list[str]:
        needs = jobs[name].get("needs", "").strip("[]")
        return [need.strip() for need in needs.split(",") if need.strip()]

    results: dict[str, str] = {}

    def result(name: str) -> str:
        if name not in results:
            chain, stack = set(), needs_of(name)
            while stack:
                need = stack.pop()
                if need not in chain:
                    chain.add(need)
                    stack += needs_of(need)
            statuses = [result(need) for need in sorted(chain)]
            condition = str(jobs[name].get("if", "")).strip()
            if condition.startswith("${{") and condition.endswith("}}"):
                condition = condition[3:-2]
            if not re.search(r"\b(success|always|cancelled|failure)\(", condition):
                condition = f"success() && ({condition})" if condition else "success()"
            context = {"github": github, "needs": {need: {"result": result(need), "outputs": outputs.get(need, {})}
                                                   for need in needs_of(name)}}
            functions = {"success": lambda: all(status == "success" for status in statuses),
                         "always": lambda: True, "cancelled": lambda: False,
                         "failure": lambda: "failure" in statuses}
            ran = bool(evaluate(condition, context, functions))
            results[name] = ("failure" if name in failed else "success") if ran else "skipped"
        return results[name]

    return {name: result(name) for name in jobs}


class CIWorkLists(unittest.TestCase):
    """The work lists work-data.yml publishes: ci.yml's build job decides whether a run makes them, and its work-lists
    job makes them from the build it saved, reusing a dependency dump of the same inputs."""

    def test_the_work_lists_have_their_own_job_and_reuse_a_dump_made_on_main(self):
        text = CI.read_text()
        build, work = text.split("\n  build:\n", 1)[1].split("\n  work-lists:\n", 1)

        def steps_of(job: str) -> dict[str, str]:
            chunks = re.split(r"\n(?=      - )", job.split("\n    steps:\n", 1)[1])
            return {re.search(r"(?m)^      - (?:name: )?(.*)$", chunk).group(1): chunk for chunk in chunks
                    if chunk.startswith("      - ")}
        built, made = steps_of(build), steps_of(work)
        # The build job decides and says so in an output; it neither makes the lists nor times them any more.
        self.assertIn("      work_lists: ${{ steps.decide.outputs.run }}\n", build)
        self.assertIn("Decide whether the work lists run", built)
        self.assertNotIn("JOB_STARTED", text)
        self.assertNotIn("NEEDED_MINUTES", text)
        chain = ["List the Mathlib declarations the graph credits", "Restore the dependency dump",
                 "Dump the declarations' dependencies", "Save the dependency dump",
                 "Collapse the dependencies onto the graph's articles", "Add the Lean-owned facts to the graph",
                 "List the ready tasks and the nodes still to expand", "Upload the work lists"]
        self.assertFalse(set(chain) & set(built))
        names = list(made)
        self.assertEqual(names[names.index(chain[0]):], chain)
        # After the build, on main only, when decided; it cannot fail the run, and its limit covers its steps'.
        self.assertIn("    needs: build\n", work)
        self.assertIn("    continue-on-error: true\n", work)
        limits = [int(n) for n in re.findall(r"(?m)^        timeout-minutes: (\d+)$", work)]
        self.assertGreaterEqual(int(re.search(r"(?m)^    timeout-minutes: (\d+)$", work).group(1)), sum(limits))
        # A dispatch chooses the runner; a push takes the 16-core one.
        self.assertIn("    runs-on: ${{ github.event_name == 'workflow_dispatch' && inputs.work_lists_runner || "
                      "'16-core-ubuntu' }}\n", work)
        self.assertIn("      work_lists_runner:\n        description: ", text)
        self.assertIn("        type: choice\n        options:\n          - 16-core-ubuntu\n          - ubuntu-latest\n"
                      "        default: 16-core-ubuntu\n", text)
        # This commit's build and the upstream packages, as the build job saved them.
        self.assertIn("key: lake-build-${{ runner.os }}-${{ hashFiles('lean-toolchain', 'lake-manifest.json') }}-"
                      "${{ github.sha }}", made["Restore this commit's build"])
        for name in ("Restore this commit's build", "Restore package builds"):
            self.assertIn("fail-on-cache-miss: true", made[name])
        # Then Lake builds what they lack (the package modules imported since the packages' builds were saved), so
        # that every module the dump imports exists.
        gap = "Build the package modules the saved builds lack"
        self.assertEqual(made[gap].strip().split("\n")[-1].strip(), "run: lake build")
        self.assertLess(max(names.index("Restore package builds"), names.index("Restore this commit's build")),
                        names.index(gap))
        self.assertLess(names.index(gap), names.index("Dump the declarations' dependencies"))
        # A dump is reused when what it reads is the same: those libraries' Lean (in library/<name>, or
        # library/tests/<name> for a test library), the pins, its scripts and the declarations listed before it.
        # Only a dump made here is saved, under the key it was looked up by.
        script = (HERE.parent / "checks" / "list_v2_modules.sh").read_text()
        libraries = re.search(r"libraries=\(([A-Za-z][A-Za-z0-9 ]*)\)", script)  # its default list
        roots = {"Publications": "publications", "VerifiedSoftware": "verified-software"}
        globs = ", ".join(f"'{roots.get(library, 'library')}/{library}/**/*.lean'"
                          for library in libraries.group(1).split())
        self.assertIn("key: work-lists-dump-${{ github.event_name == 'workflow_dispatch' && "
                      "inputs.work_lists_runner || '16-core-ubuntu' }}-${{ hashFiles('lean-toolchain', "
                      "'lake-manifest.json', "
                      "'lakefile.toml', 'scripts/graph/dump_v2_dependencies.lean', "
                      "'scripts/checks/list_v2_modules.sh', 'build/mathlib-names.txt', "
                      f"{globs}) }}}}", " ".join(made["Restore the dependency dump"].split()))
        dump = made["Dump the declarations' dependencies"]
        self.assertIn("if: steps.dump-cache.outputs.cache-hit != 'true'", dump)
        self.assertIn("scripts/checks/list_v2_modules.sh v2-modules.txt", dump)
        self.assertIn("lake env lean --run scripts/graph/dump_v2_dependencies.lean v2-modules.txt", dump)
        self.assertIn("if: steps.dump.outcome == 'success'", made["Save the dependency dump"])
        self.assertIn("key: ${{ steps.dump-cache.outputs.cache-primary-key }}", made["Save the dependency dump"])

    def test_github_starts_the_work_lists_job_exactly_when_the_build_job_decides_so(self):
        # The wiring as GitHub evaluates it: the decision step's `if`, what its script writes, the build job's output
        # that names the step by its id, and the work-lists job's `if`, with GitHub's rule for a job after a skipped
        # one (the build job needs `changes`, which pushes and dispatches skip).
        jobs = ci_jobs(CI.read_text())
        named = re.fullmatch(r"\$\{\{ steps\.([\w-]+)\.outputs\.(\w+) \}\}", jobs["build"]["outputs"]["work_lists"])
        self.assertIsNotNone(named)
        step = [step for step in jobs["build"]["steps"] if step.get("id") == named.group(1)]
        self.assertEqual(len(step), 1)
        step = step[0]

        def decision(github: dict) -> dict:
            """The build job's outputs: what the decision step writes when its `if` holds (run here with no network:
            a dispatch reads nothing, and a push whose job list cannot be read runs the lists)."""
            if not evaluate(step["if"], {"github": github}, {"success": lambda: True}):
                return {}
            with tempfile.TemporaryDirectory() as temp:
                (Path(temp) / "curl").write_text("#!/bin/sh\nexit 22\n")
                (Path(temp) / "curl").chmod(0o755)
                written = Path(temp) / "output"
                subprocess.run(["bash", "-c", step["run"]], check=True, capture_output=True, env={
                    "PATH": f"{temp}:{os.environ['PATH']}", "EVENT": github["event_name"],
                    "GITHUB_OUTPUT": str(written),
                    "RUNNER_TEMP": temp, "JOB_LIST": "https://example.invalid/tasks.json.gz", "LIST_AGE_HOURS": "3"})
                found = dict(line.split("=", 1) for line in written.read_text().splitlines())
            return {"work_lists": found.get(named.group(2), "")}

        main = "refs/heads/main"
        for event, ref, declined, failed, runs in (
                ("workflow_dispatch", main, False, (), True), ("push", main, False, (), True),
                ("push", main, True, (), False), ("workflow_dispatch", main, False, ("build",), False),
                ("workflow_dispatch", "refs/heads/other", False, (), False),
                ("pull_request", "refs/pull/1/merge", False, (), False),
                ("merge_group", "refs/heads/gh-readonly-queue/main/pr-1", False, (), False)):
            with self.subTest(event=event, ref=ref, declined=declined, failed=failed):
                github = {"event_name": event, "ref": ref}
                outputs = {"build": {} if declined else decision(github)}
                results = job_results(jobs, github, outputs, frozenset(failed))
                self.assertEqual(results["work-lists"], "success" if runs else "skipped")
                if event in ("push", "workflow_dispatch"):
                    self.assertEqual(results["changes"], "skipped")  # the case that hid the job

    @unittest.skipUnless(all(shutil.which(tool) for tool in ("bash", "jq", "gunzip", "timeout"))
                         and subprocess.run(["date", "-d", "2026-12-15T00:00:00Z", "+%s"], capture_output=True,
                                            check=False).returncode == 0, "needs bash, jq, gunzip, timeout, GNU date")
    def test_the_decision_runs_them_when_due_and_always_on_a_dispatch_or_an_unreadable_list(self):
        step = CI.read_text().split("      - name: Decide whether the work lists run\n", 1)[1]
        env = dict(re.findall(r"(?m)^          (LIST_AGE_HOURS): (\d+)$", step))
        self.assertEqual(env, {"LIST_AGE_HOURS": "3"})
        lines = []
        for line in step.split("        run: |\n", 1)[1].split("\n"):
            if line.strip() and not line.startswith(" " * 10):
                break
            lines.append(line[10:])
        script = "\n".join(lines)
        commit = "c" * 40
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "bin").mkdir()
            for name, body in (("curl", 'echo "curl" >> "$FAKE_LOG"\nwhile (( $# )); do [[ $1 == -o ]] && out=$2; '
                                        'shift; done\n[[ -n "${FAKE_LIST:-}" ]] || exit 22\ncp "$FAKE_LIST" "$out"'),
                               ("git", 'echo "git $*" >> "$FAKE_LOG"\ncase $1 in fetch) exit "${FAKE_FETCH:-0}";; '
                                       'diff) exit "${FAKE_DIFF:-1}";; esac\nexit 2')):
                (root / "bin" / name).write_text("#!/bin/bash\n" + body + "\n")
                (root / "bin" / name).chmod(0o755)

            def listed(hours_old: float) -> str:
                made = work_in_progress.stamp(datetime.now(timezone.utc) - timedelta(hours=hours_old))
                # Its age runs from when it was built, whatever its commit's date.
                answer = json.dumps({"commit": commit, "commit_date": "2026-12-01T00:00:00Z", "built_at": made}).encode()
                (root / "list.gz").write_bytes(gzip.compress(answer))
                return str(root / "list.gz")

            def decide(event="push", **fake):
                for name in ("log", "out"):
                    (root / name).write_text("")
                done = subprocess.run(["bash", "-c", script], capture_output=True, text=True, check=False, env={
                    **{k: v for k, v in os.environ.items() if not k.startswith(("FAKE_", "GIT"))}, **env,
                    "PATH": f"{root / 'bin'}:{os.environ['PATH']}", "EVENT": event,
                    "JOB_LIST": "https://example.invalid",
                    "RUNNER_TEMP": temp, "GITHUB_OUTPUT": str(root / "out"),
                    "FAKE_LOG": str(root / "log"), **fake})
                return ((root / "out").read_text() == "run=true\n", done.stdout, (root / "log").read_text())

            # Always run: a dispatch (no download), a job list that cannot be read, and a failed fetch.
            self.assertEqual(decide(event="workflow_dispatch"), (True, "", ""))
            self.assertEqual(decide()[0], True)  # no job list published
            (root / "junk.gz").write_bytes(b"not gzip")
            self.assertEqual(decide(FAKE_LIST=str(root / "junk.gz"))[0], True)
            self.assertEqual(decide(FAKE_LIST=listed(5), FAKE_FETCH="1")[0], True)
            # Due: built 3 hours ago or more and changed since its commit; the inputs are exactly what the steps read.
            ran, _, log = decide(FAKE_LIST=listed(5), FAKE_DIFF="1")
            self.assertTrue(ran)
            inputs = ("graph scripts/card-moves.jsonl scripts/mathgraph-map.jsonl "
                      "scripts/card-moves.d library/MathlibExt library/CSLibExt library/PhyslibExt library/Domains "
                      "library/WantedExt lakefile.toml lake-manifest.json lean-toolchain autoform scripts/graph "
                      "scripts/checks/list_v2_modules.sh .github/workflows/ci.yml")
            self.assertIn(f"git diff --quiet {commit} HEAD -- {inputs}\n", log)
            # The graph's files outside graph/, as sync_wiki.py names them, are among them, so the two cannot drift.
            names = {}
            for node in ast.parse((HERE / "sync_wiki.py").read_text()).body:
                if isinstance(node, ast.Assign) and getattr(node.targets[0], "id", None) in ("GRAPH_FILES",
                                                                                            "GRAPH_FOLDERS"):
                    names[node.targets[0].id] = ast.literal_eval(node.value)
            self.assertEqual(set(names), {"GRAPH_FILES", "GRAPH_FOLDERS"})
            self.assertLessEqual({path.rstrip("/") for paths in names.values() for path in paths},
                                 set(inputs.split()))
            # A build time in the future (clock skew), or one that does not parse, runs them.
            self.assertEqual(decide(FAKE_LIST=listed(-2), FAKE_DIFF="0")[:2], (True, ""))
            (root / "bad.gz").write_bytes(gzip.compress(json.dumps(
                {"commit": commit, "built_at": "2026-02-30T25:61:61Z"}).encode()))
            self.assertEqual(decide(FAKE_LIST=str(root / "bad.gz"), FAKE_DIFF="0")[:2], (True, ""))
            # Skipped, saying why: a younger job list, or nothing changed.
            ran, said, log = decide(FAKE_LIST=listed(1), FAKE_DIFF="1")
            self.assertEqual((ran, "git" in log), (False, False))
            self.assertIn(f"work lists skipped::the last job list, from {commit[:12]}, was built 1 h ago; the next is "
                          "due at 3 h", said)
            ran, said, _ = decide(FAKE_LIST=listed(5), FAKE_DIFF="0")
            self.assertEqual(ran, False)
            self.assertIn("nothing the work lists read has changed since", said)


@unittest.skipUnless(WORKFLOW.exists(), "the workflow lands through its own route (github.patch)")
class Workflow(unittest.TestCase):
    """The shape that keeps the workflow safe: no pull request, issue or comment trigger, read-only jobs for
    everything but publishing and labels, actions pinned by commit."""

    text = WORKFLOW.read_text() if WORKFLOW.exists() else ""

    def jobs(self):
        return dict(re.findall(r"(?ms)^  ([a-z-]+):\n(.*?)(?=^  [a-z-]+:\n|\Z)", self.text.split("\njobs:\n", 1)[1]))

    def test_triggers(self):
        on = self.text.split("\non:\n", 1)[1].split("\npermissions:", 1)[0]
        self.assertEqual(re.findall(r"(?m)^  ([a-z_]+):", on), ["schedule", "workflow_dispatch", "workflow_run"])
        for word in ("pull_request", "issue", "comment"):
            self.assertNotIn(word, on)
        self.assertIn("cancel-in-progress: false", self.text)

    def test_permissions(self):
        self.assertIn("\npermissions: {}\n", self.text)
        writes = {name: sorted(re.findall(r"(?m)^      ([a-z-]+): write", body)) for name, body in self.jobs().items()}
        self.assertEqual(writes, {"tasks": [], "in-progress": [], "publish": ["contents"],
                                  "labels": ["pull-requests"]})
        # Only the repository variable turns the labels on: no dispatch input can. Only a scheduled run's first attempt
        # writes them (a re-run keeps its event), so that four runs an hour at most do.
        self.assertIn("vars.WORK_DATA_LABELS == 'true' && github.event_name == 'schedule' && github.run_attempt == 1",
                      self.jobs()["labels"])
        self.assertNotIn("inputs.labels", self.text)
        for body in self.jobs().values():
            self.assertNotIn("id-token", body)
            if "actions/checkout@" in body:
                self.assertEqual(body.count("persist-credentials: false"), body.count("actions/checkout@"))

    def test_every_job_runs_main_s_scripts_one_at_a_time(self):
        # Job-level concurrency groups, never a workflow-level one that the runs CI's pull requests start could
        # take; every job runs on main only and checks out main, whatever triggered it.
        self.assertIsNone(re.search(r"(?m)^concurrency:", self.text))
        groups = []
        for name, body in self.jobs().items():
            with self.subTest(job=name):
                groups += re.findall(r"(?m)^    concurrency:\n      group: (\S+)\n      cancel-in-progress: false$",
                                     body)
                self.assertIn("github.ref == 'refs/heads/main'", body.split("\n    runs-on:", 1)[0])
                self.assertEqual(body.count("          ref: main\n"), body.count("actions/checkout@"))
        self.assertEqual(len(set(groups)), len(self.jobs()))

    def test_actions_are_pinned_and_no_event_text_reaches_a_shell(self):
        for line in re.findall(r"(?m)^ +(?:- )?uses: (\S+)", self.text):
            self.assertRegex(line, r"@[0-9a-f]{40}$")
        self.assertNotIn("github.event.comment", self.text)
        self.assertNotIn("head_commit.message", self.text)

    @unittest.skipUnless(all(shutil.which(tool) for tool in ("bash", "git", "jq", "gunzip", "timeout")),
                         "needs bash, git, jq, gunzip and timeout")
    def test_a_job_list_older_than_the_published_one_is_never_published(self):
        # The publish step's own script, against a local stand-in for GitHub: a repository where B is A's child, C is
        # B's and D starts another history, a gh that lists the release's files, serves the published job list and
        # records uploads, and checks that pass. The copy to work-data-files follows only what was published.
        publish = self.jobs()["publish"]
        self.assertIn("      - name: Check and upload\n        id: upload\n", publish)
        mirror = publish.split("      - name: Put the published files on work-data-files\n", 1)[1]
        self.assertTrue(mirror.startswith("        if: steps.upload.outputs.published == 'true'\n"))
        lines = []
        for line in publish.split("      - name: Check and upload\n", 1)[1].split("        run: |\n", 1)[1].split("\n"):
            if line.strip() and not line.startswith(" " * 10):
                break
            lines.append(line[10:])
        script = "\n".join(lines)
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            hub, work, tools = root / "hub.git", root / "work", root / "bin"
            git = ["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false"]
            subprocess.run([*git, "init", "-q", "--bare", str(hub)], check=True)
            for setting in ("uploadpack.allowFilter", "uploadpack.allowAnySHA1InWant"):
                subprocess.run(["git", "-C", str(hub), "config", setting, "true"], check=True)
            subprocess.run([*git, "init", "-q", str(work)], check=True)
            commits = []
            for name in "ABCD":
                if name == "D":
                    subprocess.run(["git", "-C", str(work), "checkout", "-q", "--orphan", "other"], check=True)
                subprocess.run([*git, "-C", str(work), "commit", "-q", "--allow-empty", "-m", name], check=True)
                commits.append(subprocess.run(["git", "-C", str(work), "rev-parse", "HEAD"], check=True,
                                              capture_output=True, text=True).stdout.strip())
                subprocess.run(["git", "-C", str(work), "push", "-q", str(hub), f"HEAD:refs/heads/{name}"], check=True)
            a, b, c, other = commits
            tools.mkdir()
            gh = ['echo "gh $*" >> "$FAKE_LOG"', 'case "$1 $2" in',
                  '  "release view") [[ "$*" == *--json* ]] || exit 0',
                  '    [[ -z "${FAKE_UNLISTED:-}" ]] || exit 1',
                  "    printf '%s\\n' $FAKE_FILES; exit 0 ;;",
                  '  "release download") [[ -n "${FAKE_PUBLISHED:-}" ]] || exit 1',
                  '    exec cat "$FAKE_PUBLISHED" ;;',
                  '  "release upload") exit 0 ;;', "esac", "exit 2"]
            for name, body in (("gh", "\n".join(gh)), ("python3", "exit 0")):
                (tools / name).write_text("#!/bin/bash\n" + body + "\n")
                (tools / name).chmod(0o755)

            def listed(commit: str) -> bytes:
                return gzip.compress(json.dumps({"commit": commit}).encode())

            def publish_run(candidate: str, published: bytes | None, files: str = "in-progress.json.gz tasks.json.gz",
                            **fake: str) -> tuple[list[str], str, str]:
                run = Path(tempfile.mkdtemp(dir=temp))
                (run / "build").mkdir()
                (run / "build" / "tasks.json.gz").write_bytes(listed(candidate))
                (run / "build" / "in-progress.json.gz").write_bytes(b"made against that job list")
                (run / ".gitconfig").write_text(f'[url "file://{hub}"]\n\tinsteadOf = https://github.com/owner/repo\n')
                for name in ("log", "env", "output"):
                    (run / name).write_text("")
                if published is not None:
                    (run / "published.gz").write_bytes(published)
                    fake["FAKE_PUBLISHED"] = str(run / "published.gz")
                done = subprocess.run(["bash", "-c", script], cwd=run, capture_output=True, text=True, check=False, env={
                    **{k: v for k, v in os.environ.items() if not k.startswith(("FAKE_", "GIT", "GH_"))},
                    "PATH": f"{tools}:{os.environ['PATH']}", "HOME": str(run), "RUNNER_TEMP": str(run),
                    "GITHUB_ENV": str(run / "env"), "GITHUB_OUTPUT": str(run / "output"),
                    "GITHUB_REPOSITORY": "owner/repo", "FAKE_LOG": str(run / "log"), "FAKE_FILES": files, **fake})
                self.assertEqual(done.returncode, 0, done.stderr)
                uploads = [line.split()[4] for line in (run / "log").read_text().splitlines()
                           if line.startswith("gh release upload ")]
                return uploads, done.stdout, (run / "output").read_text()

            both, nothing = (["build/tasks.json.gz", "build/in-progress.json.gz"], "published=true\n"), ([], "")
            held = "::notice title=work data not published::"
            # B is published, then a run at A, its parent, finishes (a dispatch started before the push): nothing goes,
            # neither its job list nor the in-progress list made against it.
            uploads, said, output = publish_run(a, listed(b))
            self.assertEqual((uploads, output), nothing)
            self.assertIn(f"{held}this run's job list, from {a[:12]}, is older than the published one, from {b[:12]}",
                          said)
            # The same commit again, and a later one, replace it; so does a first job list, the release's files listed
            # without one.
            for candidate, published in ((b, listed(b)), (c, listed(a))):
                with self.subTest(candidate=candidate, published=published):
                    self.assertEqual(publish_run(candidate, published)[::2], both)
            uploads, said, output = publish_run(b, None, files="in-progress.json.gz")
            self.assertEqual((uploads, output), both)
            self.assertIn("::notice title=work data::the release has no job list yet: this one is the first", said)
            # B is there but cannot be read (no answer, a cut-short file), or the release's files cannot be listed:
            # nothing goes, and the copy is left alone.
            for published, fake, reason in ((None, {}, "the published job list exists but cannot be read"),
                                            (listed(b)[:20], {}, "the published job list exists but cannot be read"),
                                            (listed(b), {"FAKE_UNLISTED": "1"}, "the release's files cannot be listed")):
                with self.subTest(reason=reason, published=published):
                    uploads, said, output = publish_run(a, published, **fake)
                    self.assertEqual((uploads, output), nothing)
                    self.assertIn(held + reason, said)
            # An order that cannot be shown: a commit GitHub does not have, or one from another history.
            for candidate, why in (("e" * 40, "the two commits could not be fetched"),
                                   (other, "neither is an ancestor of the other within 1000 commits")):
                with self.subTest(why=why):
                    uploads, said, output = publish_run(candidate, listed(b))
                    self.assertEqual((uploads, output), nothing)
                    self.assertIn(f"{held}could not verify that {candidate[:12]}, this run's commit, descends from "
                                  f"{b[:12]}, the published job list's: {why}", said)


class ClaimsListedLater(unittest.TestCase):
    """A claim line naming an id that only a later job list lists can count before the daily read, with no update to
    the pull request: after the daily reads, each run reads again, CATCH_UP at most, the recent rows that claim
    nothing and were read at or before the job list was built. A row that claims something is never read for this."""
    NEW = "Algebra/rings/artinian"  # a node only the later job list lists

    @staticmethod
    def job_list(*nodes, built=NOW + timedelta(minutes=10)):
        """The test job list with *nodes* too, of a later commit, built at *built* (a time, or a text as it is; None:
        it does not say when)."""
        data = dict(tasks_json(), commit="d" * 40)
        data["nodes"] = data["nodes"] + [{"id": node, "area": work_tasks.area(node)} for node in nodes]
        data.pop("built_at")
        if built is not None:
            data["built_at"] = built if isinstance(built, str) else work_in_progress.stamp(built)
        return data

    @staticmethod
    def build(github, tasks, previous, now, catch_up=None):
        """A run on *tasks*, with CATCH_UP set to *catch_up* unless it is None."""
        patch = contextlib.nullcontext() if catch_up is None else mock.patch.object(work_in_progress, "CATCH_UP",
                                                                                   catch_up)
        with patch:
            built = work_in_progress.index(github, tasks, copy.deepcopy(previous), None, None, OWNERS, now,
                                           entries=ENTRIES, required=REQUIRED)
        return work_in_progress.check(built, tasks, NAMES)

    def test_a_node_listed_after_the_read_is_claimed_at_the_next_run_in_the_same_format(self):
        github = FakeGitHub([pr(1), pr(2, body=f"Nodes: {self.NEW}")])
        first = self.build(github, tasks_json(), None, NOW, catch_up=0)  # as a list from before these reads
        self.assertEqual(rows(first)[2]["claims"], {"tasks": [], "nodes": []})
        github.queries.clear()
        second = self.build(github, self.job_list(self.NEW), first, NOW + timedelta(minutes=15))
        self.assertEqual(rows(second)[2]["claims"], {"tasks": [], "nodes": [self.NEW]})
        self.assertEqual(github.details_read(), [1, 2])  # #1, the daily read; #2, as it claimed nothing
        # The same keys, so that a reader or writer without these reads takes the list as its own and keeps the claim.
        self.assertEqual((set(second), [set(row) for row in second["rows"]]),
                         (set(first), [set(row) for row in first["rows"]]))
        third = self.build(github, self.job_list(self.NEW), second, NOW + timedelta(minutes=30), catch_up=0)
        self.assertEqual(rows(third)[2]["claims"]["nodes"], [self.NEW])

    def test_the_reads_are_bounded_follow_the_daily_ones_and_skip_rows_read_since_the_build(self):
        github = FakeGitHub([pr(n, body="No claim.") for n in range(1, 20)] + [pr(20, body=f"Nodes: {self.NEW}")])
        first = progress = self.build(github, tasks_json(), None, NOW)
        tasks, read = self.job_list(self.NEW), []
        for minutes in range(15, 91, 15):  # one daily read a run (20 rows), and five more at most
            github.queries.clear()
            progress = self.build(github, tasks, progress, NOW + timedelta(minutes=minutes), catch_up=5)
            read.append(github.details_read())
        # Least recently read first, then by number; a row read since the build, for this or daily, is not read again.
        self.assertEqual(read, [list(range(1, 7)), list(range(7, 13)), list(range(13, 19)), [19, 20], [1], [2]])
        self.assertEqual(rows(progress)[20]["claims"]["nodes"], [self.NEW])
        github.queries.clear()
        with mock.patch.object(work_in_progress, "MAX_REFRESH", 3):  # which bounds the daily and these reads together
            self.build(github, tasks, first, NOW + timedelta(minutes=15), catch_up=5)
            self.assertEqual(github.details_read(), list(range(1, 1 + work_in_progress.MAX_REFRESH)))

    def test_without_a_build_time_to_trust_no_row_is_read_for_this(self):
        github = FakeGitHub([pr(1, body="No claim."), pr(2, body=f"Nodes: {self.NEW}")])
        first = self.build(github, tasks_json(), None, NOW)
        later = NOW + timedelta(minutes=15)
        for built, read in ((None, [1]), ("not a time", [1]), ("2026-12-15T12:10:00", [1]),
                            (NOW - timedelta(days=1), [1]), (later + timedelta(seconds=1), [1]), (later, [1, 2])):
            with self.subTest(built=built):  # none, malformed, without its offset, before the commit, after the run
                github.queries.clear()
                self.build(github, self.job_list(self.NEW, built=built), first, later)
                self.assertEqual(github.details_read(), read)

    def test_a_row_read_or_wanted_already_is_read_once_and_the_next_one_takes_its_turn(self):
        github = FakeGitHub([pr(n, body="No claim.") for n in range(1, 5)])
        first = self.build(github, tasks_json(), None, NOW)
        github.prs[2]["updatedAt"] = work_in_progress.stamp(NOW + timedelta(minutes=5))  # read again as updated
        github.queries.clear()
        self.build(github, self.job_list(), first, NOW + timedelta(minutes=15), catch_up=1)
        numbers = [int(n) for query, _ in github.queries for n in re.findall(r"p(\d+): pullRequest", query)]
        self.assertEqual(sorted(numbers), [1, 2, 3])  # #2 once, as updated; #1, the daily read; #3, the next one

    def test_older_rows_and_rows_that_claim_something_are_left_to_their_daily_read(self):
        github = FakeGitHub([pr(1, body="No claim."), pr(2, body=f"Nodes: {self.NEW}", created=ago(days=4)),
                             pr(3, body=f"Tasks: {T1}\nNodes: {self.NEW}")])
        first = self.build(github, tasks_json(), None, NOW)
        github.queries.clear()
        second = self.build(github, self.job_list(self.NEW), first, NOW + timedelta(minutes=15))
        self.assertEqual(github.details_read(), [1])  # the daily read alone: #2 is four days old, #3 claims T1
        self.assertEqual([rows(second)[n]["claims"] for n in (2, 3)],
                         [{"tasks": [], "nodes": []}, {"tasks": [T1], "nodes": []}])

    def test_a_row_that_claims_is_not_read_for_this_and_keeps_its_claim_whatever_its_text_now_says(self):
        import next_task
        github = FakeGitHub([pr(1, body=f"Tasks: {T2}"), pr(5, body=f"Tasks: {T1}"),
                             pr(7, "outsider", body="No claim.")])
        first = self.build(github, tasks_json(), None, NOW)
        github.prs[5]["body"], github.prs[7]["body"] = "No claim.", f"Tasks: {T1}"  # neither updated
        github.queries.clear()
        second = self.build(github, self.job_list(), first, NOW + timedelta(minutes=15))
        self.assertEqual(github.details_read(), [1, 7])  # #1, the daily read; never #5, which claims
        got = rows(second)
        self.assertEqual({n: (got[n]["claims"]["tasks"], got[n]["takeover"], got[n]["taken_over_by"]) for n in (5, 7)},
                         {5: ([T1], False, None), 7: ([T1], False, None)})
        self.assertIn(T1, next_task.claimed(second)[0])  # and the picker does not offer it

    def test_a_stalled_holder_is_taken_over_as_at_the_newcomer_s_daily_read_only_sooner(self):
        github = FakeGitHub([pr(1, body=f"Tasks: {T2}"), Takeovers.asked(5, body=f"Tasks: {T1}"),
                             pr(7, "outsider", body="No claim.")])
        first = self.build(github, tasks_json(), None, NOW)
        self.assertEqual((rows(first)[5]["takeover"], rows(first)[5]["taken_over_by"]), (True, None))
        github.prs[7]["body"] = f"Tasks: {T1}"  # not updated

        def outcome(progress):
            got = rows(progress)
            return got[5]["takeover"], got[5]["taken_over_by"], got[7]["claims"]["tasks"]

        sooner = self.build(github, self.job_list(), first, NOW + timedelta(minutes=15))
        daily, progress = [], first
        for minutes in (15, 30, 45):  # the daily read alone: #1, then #5, then #7
            progress = self.build(github, self.job_list(), progress, NOW + timedelta(minutes=minutes), catch_up=0)
            daily.append(outcome(progress))
        self.assertEqual(daily, [(True, None, []), (True, None, []), (False, 7, [T1])])
        self.assertEqual(outcome(sooner), daily[-1])


class ReadBudget(unittest.TestCase):
    """The details phase reads the pull requests the list holds no row for whatever it costs, then the others while
    the points left stay at RATE_RESERVE or more and for DETAIL_SECONDS at most; the pending and updated ones it leaves
    keep their rows and are carried in `pending`, which the next run reads first. Queries go PACE seconds apart, and
    one that GitHub's rate limits refuse is sent again after the wait its headers ask for, within bounds."""
    LATER = NOW + timedelta(minutes=15)

    class GitHub(FakeGitHub):
        """FakeGitHub with GitHub's points and a clock: each query costs a point of `remaining` and takes *seconds*;
        those of the ranks in *refused* (from 1) raise Limited, as GraphQL does once its retries run out."""

        def __init__(self, prs, remaining=10_000, seconds=0.0, refused=()):
            super().__init__(prs)
            self.remaining, self.seconds, self.refused, self.sent, self.now = remaining, seconds, set(refused), 0, 0.0

        def __call__(self, query, variables):
            self.sent += 1
            self.now += self.seconds
            if self.sent in self.refused:
                raise work_in_progress.Limited("refused")
            self.remaining -= 1
            return super().__call__(query, variables)

        def clock(self):
            return self.now

        def batches(self):
            """The numbers each query that read pull requests in full asked for, in order."""
            return [[int(n) for n in re.findall(r"p(\d+): pullRequest\(", query)] for query, _ in self.queries
                    if "pullRequest(number" in query]

    class Clock:
        """time.time, time.monotonic and time.sleep without the wait: `slept` keeps each sleep."""

        def __init__(self):
            self.now, self.slept = 1_800_000_000.0, []

        def time(self):
            return self.now

        def monotonic(self):
            return self.now - 1_799_000_000.0

        def sleep(self, seconds):
            self.slept.append(seconds)
            self.now += seconds

    @staticmethod
    def answers(*script):
        """A stand-in for request, and the URLs it was called with: each call answers the next (status, headers,
        GraphQL answer[, body]) of *script*, an HTTP error raised as urllib raises it, with that body, when the status
        is not 200."""
        calls = []

        def request(url, token=None, data=None, method=None, received=None):
            status, headers, answer, *body = script[len(calls)]
            calls.append(url)
            if status != 200:
                raise work_in_progress.urllib.error.HTTPError(url, status, "refused", headers,
                                                              io.BytesIO(body[0]) if body else None)
            if received is not None:
                received.update(headers)
            return json.dumps(answer).encode()
        return request, calls

    @staticmethod
    def served(github, refusals):
        """A stand-in for request that answers GraphQL from *github* (a FakeGitHub), but the calls whose rank (from 1)
        *refusals* maps to an HTTP status, refused with it and no header."""
        sent = []

        def request(url, token=None, data=None, method=None, received=None):
            sent.append(url)
            if len(sent) in refusals:
                raise work_in_progress.urllib.error.HTTPError(url, refusals[len(sent)], "refused", {}, None)
            asked = json.loads(data)
            answer = github(asked["query"], asked["variables"])
            return json.dumps({"data": {"rateLimit": {"cost": 1, "remaining": 900}, "repository": answer}}).encode()
        return request

    @staticmethod
    def changed(numbers=range(1, 26)):
        """The pull requests *numbers*, each updated five minutes after NOW to claim T2."""
        return [pr(n, body=f"Tasks: {T2}", updated=work_in_progress.stamp(NOW + timedelta(minutes=5))) for n in numbers]

    def later(self, github, previous, now=LATER):
        """The run at *now* after *previous* against *github*, and what it printed."""
        said = io.StringIO()
        with contextlib.redirect_stderr(said):
            built = work_in_progress.index(github, tasks_json(), copy.deepcopy(previous), None, None, OWNERS, now,
                                           entries=ENTRIES, required=REQUIRED, clock=github.clock)
        return work_in_progress.check(built, tasks_json(), NAMES), said.getvalue()

    def test_what_the_points_or_the_time_left_do_not_cover_is_carried_and_the_window_moves_on(self):
        first = run(FakeGitHub([pr(n) for n in range(1, 26)]))
        for github, why in ((self.GitHub(self.changed(), remaining=work_in_progress.RATE_RESERVE + 2), "points"),
                            (self.GitHub(self.changed(), seconds=work_in_progress.DETAIL_SECONDS * 0.4), "time")):
            with self.subTest(why=why):  # the listing and two queries of details, then the budget is spent
                second, said = self.later(github, first)
                self.assertEqual(github.batches(), [list(range(1, 11)), list(range(11, 21))])  # by verified_at, number
                self.assertEqual((second["pending"], second["indexed_through"]),
                                 ([21, 22, 23, 24, 25], work_in_progress.stamp(self.LATER)))
                # No claim is dropped: a row carried is its previous row, claims included; a row read is new.
                self.assertEqual([rows(second)[n] for n in range(21, 26)], [rows(first)[n] for n in range(21, 26)])
                self.assertEqual(rows(second)[1]["claims"]["tasks"], [T2])
                self.assertIn(f"details: read 20, carried 5 (budget: {why})\n", said)

    def test_the_next_run_reads_the_carried_rows_first_and_they_leave_pending_once_read(self):
        first = run(FakeGitHub([pr(n) for n in range(1, 26)]))
        second, _ = self.later(self.GitHub(self.changed(), remaining=work_in_progress.RATE_RESERVE + 2), first)
        github = self.GitHub(self.changed())
        third, said = self.later(github, second, self.LATER + timedelta(minutes=15))
        self.assertEqual(github.batches(), [[21, 22, 23, 24, 25, 1]])  # then the daily read
        self.assertEqual((third["pending"], [rows(third)[n]["claims"]["tasks"] for n in range(21, 26)]),
                         ([], [[T2]] * 5))
        self.assertIn("details: read 6, carried 0\n", said)

    def test_pull_requests_with_no_row_to_keep_are_read_whatever_the_budget(self):
        first = run(FakeGitHub([pr(n) for n in range(1, 13)]))
        later = work_in_progress.stamp(NOW + timedelta(minutes=5))
        github = self.GitHub([p for p in self.changed(range(1, 13)) if p["number"] != 3]
                             + [pr(3, state="MERGED", merged=later, updated=later, body=f"Tasks: {T3}"),  # merged
                                pr(40, body=f"Tasks: {T4}", created=later)],  # opened
                             remaining=work_in_progress.RATE_RESERVE)  # below the reserve once the listing is read
        second, said = self.later(github, first)
        self.assertEqual(github.batches(), [[40, 3]])  # in queries of their own: no row with a row rides along
        merged = [(m["pr"], m["claims"]["tasks"]) for m in second["merged"]]
        self.assertEqual((rows(second)[40]["claims"]["tasks"], merged), ([T4], [(3, [T3])]))
        known = [1, 2] + list(range(4, 13))
        self.assertEqual(second["pending"], known)
        self.assertEqual([rows(second)[n] for n in known], [rows(first)[n] for n in known])
        self.assertIn("details: read 2, carried 11 (budget: points)\n", said)

    def test_a_refusal_past_its_retries_fails_the_listing_and_cuts_the_details_short(self):
        first = run(FakeGitHub([pr(n) for n in range(1, 26)]))
        with self.assertRaises(work_in_progress.Limited):  # in the listing: the run publishes nothing
            self.later(self.GitHub(self.changed(), refused={1}), first)
        github = self.GitHub(self.changed(), refused={3})  # the second query of details
        second, said = self.later(github, first)
        self.assertEqual(github.batches(), [list(range(1, 11))])
        self.assertEqual((second["pending"], second["indexed_through"]),
                         (list(range(11, 26)), work_in_progress.stamp(self.LATER)))
        self.assertEqual([rows(second)[n] for n in range(11, 26)], [rows(first)[n] for n in range(11, 26)])
        self.assertIn("details: read 10, carried 15 (budget: rate limit)\n", said)

    def test_a_query_the_rate_limits_refuse_is_sent_again_no_sooner_than_asked(self):
        ok = (200, {}, {"data": {"rateLimit": {"cost": 1, "remaining": 900}, "repository": {"x": 1}}})
        wall = self.Clock().time()
        reset = {"x-ratelimit-remaining": "0", "x-ratelimit-reset": str(int(wall) + 20)}
        secondary = b'{"message": "You have exceeded a secondary rate limit."}'
        cases = {"403, Retry-After": ((403, {"Retry-After": "7"}, None), 7.0),
                 "429, Retry-After": ((429, {"Retry-After": "3"}, None), 3.0),
                 "Retry-After with leading zeros": ((403, {"Retry-After": "000045"}, None), 45.0),
                 "Retry-After as a date": ((403, {"Retry-After": work_in_progress.email.utils.formatdate(
                     wall + 30, usegmt=True)}, None), 30.0),
                 "no points left": ((403, reset, None), 20.0),
                 "secondary limit": ((403, {}, None, secondary), 60.0),
                 "RATE_LIMITED": ((200, reset, {"errors": [{"type": "RATE_LIMITED", "message": "x"}]}), 20.0)}
        for case, (refusal, wait) in cases.items():
            with self.subTest(case=case):
                clock = self.Clock()
                request, calls = self.answers(refusal, ok, ok)
                api = work_in_progress.GraphQL("t", sleep=clock.sleep, clock=clock.monotonic, wall=clock.time)
                with mock.patch.object(work_in_progress, "request", request), mock.patch("sys.stderr"):
                    self.assertEqual((api("q", {}), api("q", {})), ({"x": 1}, {"x": 1}))
                # The wait asked for, then PACE between the two queries.
                self.assertEqual((clock.slept, len(calls), api.remaining), ([wait, work_in_progress.PACE], 3, 900))

    def test_a_wait_past_the_bounds_gives_the_query_up_at_once_and_other_refusals_stop_the_run(self):
        for after, slept in (("600", []), ("0000000600", []), ("9" * 20, []), ("200", []), ("50", [50.0, 50.0, 50.0]),
                             ("110", [110.0, 110.0])):
            with self.subTest(after=after):  # over RETRY_WAIT, however written; RETRIES; then past RETRY_TOTAL
                clock, said = self.Clock(), io.StringIO()
                request, calls = self.answers(*[(403, {"Retry-After": after}, None)] * 5)
                api = work_in_progress.GraphQL("t", sleep=clock.sleep, clock=clock.monotonic, wall=clock.time)
                with mock.patch.object(work_in_progress, "request", request), contextlib.redirect_stderr(said), \
                        self.assertRaises(work_in_progress.Limited):
                    api("q", {})
                self.assertEqual((clock.slept, len(calls)), (slept, len(slept) + 1))
                self.assertIn("graphql: rate limited (HTTP 403); x-ratelimit-remaining -, x-ratelimit-reset -, "
                              f"retry-after {after if len(after) <= 12 else '-'}\n", said.getvalue())
        for status in (403, 502):  # a 403 that names no rate limit refuses the token itself: no retry
            with self.subTest(status=status):
                clock = self.Clock()
                request, calls = self.answers((status, {}, None, b'{"message": "Resource not accessible"}'))
                with mock.patch.object(work_in_progress, "request", request), \
                        self.assertRaisesRegex(work_in_progress.Failure, f"HTTP {status}") as caught:
                    work_in_progress.GraphQL("t", sleep=clock.sleep, clock=clock.monotonic, wall=clock.time)("q", {})
                self.assertEqual((type(caught.exception), clock.slept, len(calls)), (work_in_progress.Failure, [], 1))

    def test_a_403_that_names_no_rate_limit_fails_the_run_in_the_listing_and_in_the_details(self):
        first = run(FakeGitHub([pr(n) for n in range(1, 4)]))
        for rank in (1, 2):  # the listing's page; the first query of details
            with self.subTest(rank=rank):
                clock = self.Clock()
                api = work_in_progress.GraphQL("t", sleep=clock.sleep, clock=clock.monotonic, wall=clock.time)
                request = self.served(self.GitHub(self.changed(range(1, 4))), {rank: 403})
                with mock.patch.object(work_in_progress, "request", request), mock.patch("sys.stderr"), \
                        self.assertRaisesRegex(work_in_progress.Failure, "HTTP 403") as caught:
                    work_in_progress.index(api, tasks_json(), copy.deepcopy(first), None, None, OWNERS, self.LATER,
                                           entries=ENTRIES, required=REQUIRED)
                self.assertIs(type(caught.exception), work_in_progress.Failure)  # no carry: the run publishes nothing

    @staticmethod
    def before_the_prefix():
        """The list the indexer wrote before the stage labels took their prefix, for three open pull requests that
        carry the old awaiting-review label: this indexer's, with its labels as they were then, the one difference in
        that format (as a list that indexer made shows)."""
        old = work_in_progress.LABEL_PREFIX + "awaiting-review"
        progress = run(FakeGitHub([pr(n, labels=[old]) for n in (1, 2, 3)]))
        for row in progress["rows"]:
            row["labels"] = [label.removeprefix(work_in_progress.LABEL_PREFIX) for label in row["labels"]]
        return progress

    def test_carried_and_untouched_rows_of_a_list_from_before_the_stage_prefix_drop_its_labels(self):
        old = self.before_the_prefix()
        self.assertEqual([row["labels"] for row in old["rows"]], [["awaiting-review"]] * 3)
        later = work_in_progress.stamp(NOW + timedelta(minutes=5))  # the old labels deleted, which updates the PRs
        github = self.GitHub([pr(1, updated=later), pr(2, updated=later), pr(3)],
                             remaining=work_in_progress.RATE_RESERVE + 1)  # the listing and one query of details
        with mock.patch.object(work_in_progress, "HEAVY", 1):
            second, _ = self.later(github, old)  # check() passed
        self.assertEqual((github.batches(), second["pending"]), ([[1]], [2]))  # #1 read, #2 carried, #3 untouched
        self.assertEqual([rows(second)[n]["labels"] for n in (1, 2, 3)], [[], [], []])
        self.assertEqual([rows(second)[n]["claims"] for n in (2, 3)], [rows(old)[n]["claims"] for n in (2, 3)])

    def test_a_carried_draft_pushed_just_before_its_lapse_keeps_its_claim(self):
        import next_task
        pushed = work_in_progress.stamp(NOW - work_in_progress.DRAFT_LAPSE + timedelta(minutes=10))
        first = run(FakeGitHub([pr(1, body=f"Tasks: {T2}"),
                                pr(9, draft=True, created=ago(days=8), committed=pushed, updated=pushed)]))
        pushed = work_in_progress.stamp(NOW + timedelta(minutes=5))  # pushed again: a full read sees it, a carry not
        changed = [pr(1, body=f"Tasks: {T2}", updated=pushed),
                   pr(9, draft=True, created=ago(days=8), committed=pushed, updated=pushed)]
        with mock.patch.object(work_in_progress, "HEAVY", 1):
            carried, _ = self.later(self.GitHub(changed, remaining=work_in_progress.RATE_RESERVE + 1), first)
            control, _ = self.later(self.GitHub(changed), first)
        self.assertEqual((carried["pending"], control["pending"]), ([9], []))
        for progress in (first, carried, control):
            self.assertEqual((rows(progress)[9]["lapsed"], T1 in next_task.claimed(progress)[0]), (False, True))

    @staticmethod
    def asked(number, acted, **fields):
        """Awaiting its author, after a change request at its head nine days ago; last pushed at *acted*."""
        return pr(number, created=ago(days=10), committed=work_in_progress.stamp(acted),
                  updated=work_in_progress.stamp(acted), **fields,
                  verdicts=[("akiezun", "CHANGES_REQUESTED", ago(days=9), f"{number:040x}")])

    def test_a_carried_row_is_not_newly_offered_or_handed_over_and_one_taken_over_stays_so(self):
        asked = self.asked
        silent = NOW - work_in_progress.AUTHOR_LAPSE + timedelta(minutes=10)  # not quite a week
        first = run(FakeGitHub([asked(5, NOW - timedelta(days=10)), pr(6, "outsider"),
                                asked(9, silent, body=f"Tasks: {T3}"),
                                asked(11, NOW - timedelta(days=10), body=f"Tasks: {T4}")]))  # offered
        self.assertEqual([(rows(first)[n]["takeover"], rows(first)[n]["taken_over_by"]) for n in (5, 9, 11)],
                         [(False, 6), (False, None), (True, None)])
        replied = NOW + timedelta(minutes=5)  # their authors push: rows a run cannot afford to read again
        opened = work_in_progress.stamp(replied)
        github = self.GitHub([asked(5, replied), pr(6, "outsider"), asked(9, replied, body=f"Tasks: {T3}"),
                              asked(11, replied, body=f"Tasks: {T4}"),
                              pr(20, "outsider", body=f"Tasks: {T3}", created=opened),
                              pr(21, "outsider", body=f"Tasks: {T4}", created=opened)],
                             remaining=work_in_progress.RATE_RESERVE + 1)  # the listing and the new pull requests
        second, _ = self.later(github, first)
        self.assertEqual((github.batches(), second["pending"]), ([[21, 20]], [5, 9, 11]))
        self.assertEqual([(rows(second)[n]["takeover"], rows(second)[n]["taken_over_by"]) for n in (5, 9, 11)],
                         [(False, 6), (False, None), (True, None)])

    def test_a_handover_stands_only_while_its_taker_takes_it_over_and_a_carried_claim_starts_none(self):
        import next_task
        later, stalling = NOW + timedelta(minutes=5), NOW - work_in_progress.AUTHOR_LAPSE + timedelta(minutes=10)
        long_silent, changed = NOW - timedelta(days=10), work_in_progress.stamp(NOW + timedelta(minutes=5))
        cases = {  # before, then the run's pull requests, the one carried, and the tasks a control holds
            "its taker closed": ([self.asked(5, long_silent), pr(6, "outsider")],
                                 [self.asked(5, later), pr(6, "outsider", state="CLOSED", updated=changed)], 5, {T1}),
            "its taker, read, no longer claims its task": (
                [pr(6, "outsider"), self.asked(7, long_silent)],
                [pr(6, "outsider", body="No claim.", updated=changed), self.asked(7, later)], 7, {T1}),
            "a carried claim, dropped since": (
                [self.asked(5, stalling, body=f"Tasks: {T1} {T2}"), pr(6, "outsider")],  # #5 stalls in between
                [self.asked(5, stalling, body=f"Tasks: {T1} {T2}"), pr(6, "outsider", body="No claim.",
                                                                       updated=changed)], 6, {T1, T2}),
        }
        for case, (before, after, carried, held) in cases.items():
            with self.subTest(case=case), mock.patch.object(work_in_progress, "HEAVY", 1):
                first = run(FakeGitHub(before))
                budget = work_in_progress.RATE_RESERVE + (carried == 7)  # the listing, and #6 for the second case
                short, _ = self.later(self.GitHub(after, remaining=budget), first)
                control, _ = self.later(self.GitHub(after), first)
                self.assertEqual((carried in short["pending"], carried in control["pending"]), (True, False))
                # The picker holds what a full read holds, and these tasks.
                self.assertEqual(next_task.claimed(short)[0], next_task.claimed(control)[0])
                self.assertLessEqual(held, next_task.claimed(short)[0])

    def test_rows_least_recently_read_go_first_so_a_carried_one_is_read_on_the_next_run(self):
        running = guard(None)  # a required check still running at every read
        first = run(FakeGitHub([pr(n, checks=running) for n in range(1, 11)] + [pr(11)]))
        later = work_in_progress.stamp(NOW + timedelta(minutes=5))

        def github():  # one query of details a run
            return self.GitHub([pr(n, checks=running) for n in range(1, 11)] + [pr(11, body=f"Tasks: {T2}",
                                                                                   updated=later)],
                               remaining=work_in_progress.RATE_RESERVE + 1)
        second, _ = self.later(github(), first)
        self.assertEqual(second["pending"], list(range(1, 12)))  # #11 carried
        third_github = github()
        third, _ = self.later(third_github, second, self.LATER + timedelta(minutes=15))
        self.assertEqual(third_github.batches(), [[11] + list(range(1, 10))])
        self.assertEqual((third["pending"], rows(third)[11]["claims"]["tasks"]), (list(range(1, 11)), [T2]))

    def test_a_run_that_carries_publishes_its_new_indexed_through_even_with_nothing_else_new(self):
        first = run(FakeGitHub([pr(n) for n in range(1, 4)]), required=PINNED)
        github = self.GitHub(self.changed(range(1, 4)), remaining=work_in_progress.RATE_RESERVE)  # no points to read

        def request(url, token=None, *more, **named):
            if url.startswith(work_in_progress.RELEASE):  # no cut or legacy claims published
                raise work_in_progress.urllib.error.HTTPError(url, 404, "Not Found", {}, None)
            return json.dumps(RULES).encode()  # main's rules
        written, mark = [], work_in_progress.stamp(NOW + timedelta(minutes=30))
        token = mock.patch.dict(work_in_progress.os.environ, dict.fromkeys(["GITHUB_TOKEN"], "t"))
        with tempfile.TemporaryDirectory() as temp, token, mock.patch.object(work_in_progress, "request", request), \
                mock.patch.object(work_in_progress, "GraphQL", lambda token: github), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            folder, previous = Path(temp), first
            (folder / "tasks.json.gz").write_bytes(work_tasks.dump(tasks_json()))
            for _ in range(2):  # the second run lists from `mark`, finds nothing new and carries the same rows
                (folder / "previous.json").write_text(json.dumps(previous))
                (folder / "out.json.gz").unlink(missing_ok=True)
                self.assertEqual(work_in_progress.main(["--output", str(folder / "out.json.gz"), "--tasks",
                                                        str(folder / "tasks.json.gz"), "--previous",
                                                        str(folder / "previous.json")]), 0)
                written.append(json.loads(gzip.decompress((folder / "out.json.gz").read_bytes())))
                previous = dict(written[-1], indexed_through=mark)
        self.assertEqual([progress["pending"] for progress in written], [[1, 2, 3], [1, 2, 3]])
        self.assertTrue(work_in_progress.unchanged(written[1], written[0]))  # nothing new but the checkpoint
        self.assertGreater(written[1]["indexed_through"], mark)


if __name__ == "__main__":
    unittest.main()
