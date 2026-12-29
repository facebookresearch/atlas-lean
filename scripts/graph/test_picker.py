"""Tests of autoform/autoform_cli/picker.py, the task picker of `autoform task next`, on fixture files and a fake
GitHub API. No network. They live beside the in-progress list's tests, whose fixtures they build their data with, and
load the picker by its path: it imports nothing but the standard library."""

import argparse
import contextlib
import http.client
import importlib.util
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import work_in_progress  # noqa: E402
import work_tasks  # noqa: E402
from test_work_in_progress import COMMA_NODE, NODE, NOW, REQUIRED, T1, T2, T3, T4, FakeGitHub, pr  # noqa: E402

PICKER = HERE.parents[1] / "autoform" / "autoform_cli" / "picker.py"
_spec = importlib.util.spec_from_file_location("picker", PICKER)
picker = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(picker)


def main(argv, claim=None):
    """`autoform task next` with *argv*: its options, as autoform's parser gives them, then the picker."""
    parser = argparse.ArgumentParser()
    picker.add_arguments(parser)
    return picker.run(parser.parse_args(argv), claim=claim)


DRAW = picker.draw  # the tests below fix the order with an identity draw, except where they test this one

FIXTURES = HERE / "fixtures" / "work"


class Frozen(datetime):
    """The picker's clock, stopped at the fixtures' NOW (test_work_in_progress's), so that no outcome depends on the
    day the tests run."""

    @classmethod
    def now(cls, tz=None):
        return NOW.astimezone(tz) if tz else NOW.replace(tzinfo=None)


def ago(**delta):
    return work_in_progress.stamp(NOW - timedelta(**delta))


def tasks_json():
    return work_tasks.build(json.loads((FIXTURES / "work-list.json").read_text()),
                            json.loads((FIXTURES / "graph-tasks.json").read_text()), "c" * 40, ago(hours=6),
                            NOW - timedelta(minutes=30))


def progress_json(*prs, now=NOW, entries=None):
    return work_in_progress.index(FakeGitHub(list(prs)), tasks_json(), None, None, None, {"viviencabannes", "akiezun"},
                                  now, entries=entries, required=REQUIRED)


class Picker(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.data = Path(self.temp.name)
        self.calls = []
        self.answers = {}
        self.priorities = self.data / "no-priorities.json"
        patches = [mock.patch.object(picker, "request", self.fake_request),
                   mock.patch.object(picker, "draw", lambda pool, key, rng: pool),
                   mock.patch.object(picker, "datetime", Frozen),
                   mock.patch.dict(os.environ, {}, clear=True),
                   mock.patch.object(picker, "gh_token", lambda user=None: None),
                   # Equal priorities unless a test gives some: tasks.json's order decides.
                   mock.patch.object(picker, "priorities_path", lambda: self.priorities)]
        for patch in patches:
            patch.start()
            self.addCleanup(patch.stop)
        self.addCleanup(self.temp.cleanup)

    def write(self, progress, tasks=None):
        (self.data / "tasks.json.gz").write_bytes(work_tasks.dump(tasks or tasks_json()))
        (self.data / "in-progress.json.gz").write_bytes(work_tasks.dump(progress))

    def fake_request(self, url, token=None, data=None, received=None):
        self.calls.append((url, token))
        if url.startswith(picker.API + "/graphql"):
            if "viewer" not in self.answers:
                raise picker.Failure("unexpected viewer query")
            login, permission, scopes = self.answers["viewer"]
            if received is not None:
                received["x-oauth-scopes"] = scopes
            return json.dumps({"data": {"viewer": {"login": login}, "repository": {
                "nameWithOwner": picker.REPOSITORY, "viewerPermission": permission}}}).encode()
        if url.startswith(picker.API + "/search/issues?"):
            answer = self.answers.get("search")
            if isinstance(answer, Exception):
                raise answer
            return json.dumps(answer).encode()
        raise AssertionError(f"unexpected request to {url}")

    def pick(self, *args, env=None, claim=None):
        os.environ.update(env or {})
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            code = main(["--data", str(self.data), "--json", *args], claim=claim)
        return code, (json.loads(out.getvalue()) if out.getvalue() else None), err.getvalue()


class Offline(Picker):
    def test_no_token_reads_only_the_files_and_picks_statements_first(self):
        self.write(progress_json(pr(1, body=f"Tasks: {T1}")))
        code, report, err = self.pick("--kind", "formalization", "-n", "1")
        self.assertEqual(code, 0)
        self.assertEqual(self.calls, [])
        self.assertEqual([row["claim_target"] for row in report["next"]], [T2])
        self.assertEqual(report["next"][0]["lean_targets"], [{"declaration": "Domains.Biology.hardyWeinberg"}])
        self.assertEqual((report["check"]["status"], report["viewer_login"]), ("no token", None))
        self.assertIn("tasks.json is 30 min old", err)

    def test_free_skips_live_and_merged_claims_but_not_lapsed_drafts(self):
        progress = progress_json(pr(1, body=f"Tasks: {T2}"),
                                 pr(2, body=f"Tasks: {T1}", draft=True, created=ago(days=9)),
                           pr(3, state="MERGED", merged=ago(hours=1), updated=ago(hours=1), body=f"Tasks: {T3}"))
        self.write(progress)
        code, report, _ = self.pick("--kind", "formalization", "-n", "9")
        self.assertEqual([row["claim_target"] for row in report["next"]], [T1, T4])

    def test_free_skips_the_tasks_claims_public_lists_and_goes_on_without_it(self):
        self.write(progress_json(pr(1, body=f"Tasks: {T2}")))
        code, report, err = self.pick("--kind", "formalization", "-n", "9")
        self.assertEqual(([row["claim_target"] for row in report["next"]], code), ([T1, T3, T4], 0))
        self.assertIn("no claims-public.json.gz read from", err)
        claims = {"schema": "atlas-public-claims/v1", "generated_at": ago(hours=2), "main_commit": "c" * 40,
                  "claimed_ids": {T3: {"by": "internal", "state": "in_work"}}}
        (self.data / "claims-public.json.gz").write_bytes(work_tasks.dump(claims))
        code, report, err = self.pick("--kind", "formalization", "-n", "9")
        self.assertEqual(([row["claim_target"] for row in report["next"]], code), ([T1, T4], 0))
        self.assertIn("claims-public.json.gz is 120 min old", err)

    def test_an_unreadable_claims_file_skips_nothing_and_says_so(self):
        self.write(progress_json(pr(1, body=f"Tasks: {T2}")))
        good = {"schema": "atlas-public-claims/v1", "generated_at": ago(minutes=5), "main_commit": "c" * 40,
                "claimed_ids": {T3: {"by": "internal", "state": "in_work"}}}
        unreadable = {"a corrupt deflate stream": b"\x1f\x8b\x08\x00\x00\x00\x00\x00\x00\x03\xff\xff\xff\xff",
                      "a cut-short gzip file": work_tasks.dump(good)[:-12],
                      "not JSON": b"claims",
                      "a list": b"[]",
                      "another schema": json.dumps(dict(good, schema="atlas-public-claims/v2")).encode(),
                      "claimed_ids not a mapping": json.dumps(dict(good, claimed_ids=[T3])).encode(),
                      "a bad generated_at": json.dumps(dict(good, generated_at="yesterday")).encode(),
                      "a generated_at that is not text": json.dumps(dict(good, generated_at=5)).encode()}
        for case, data in unreadable.items():
            with self.subTest(case):
                (self.data / "claims-public.json.gz").write_bytes(data)
                code, report, err = self.pick("--kind", "formalization", "-n", "9")
                self.assertEqual(([row["claim_target"] for row in report["next"]], code), ([T1, T3, T4], 0))
                self.assertIn(f"no claims-public.json.gz read from {self.data}:", err)

    def test_a_claims_address_that_fails_skips_nothing_and_says_so(self):
        self.write(progress_json(pr(1, body=f"Tasks: {T2}")))
        address = "https://example.invalid/claims/"
        for error in (http.client.InvalidURL("nonnumeric port"), http.client.IncompleteRead(b"\x1f\x8b"),
                      http.client.BadStatusLine(""), picker.Failure("HTTP 404")):
            with self.subTest(type(error).__name__), \
                    mock.patch.object(picker, "request", side_effect=error) as request:
                code, report, err = self.pick("--kind", "formalization", "-n", "9", "--claims", address)
                self.assertEqual(request.call_args_list, [mock.call(address + "claims-public.json.gz")])
                self.assertEqual(([row["claim_target"] for row in report["next"]], code), ([T1, T3, T4], 0))
                self.assertIn(f"no claims-public.json.gz read from {address}:", err)

    def test_claims_says_where_the_claims_file_is_and_a_fresh_one_draws_no_note(self):
        self.write(progress_json(pr(1, body=f"Tasks: {T2}")))

        def listing(task):
            return work_tasks.dump({"schema": "atlas-public-claims/v1", "generated_at": ago(minutes=30),
                                    "main_commit": "c" * 40,
                                    "claimed_ids": {task: {"by": "pr#7", "state": "in_review"}}})
        elsewhere, empty = self.data / "elsewhere", self.data / "empty"
        elsewhere.mkdir()
        empty.mkdir()
        (self.data / "claims-public.json.gz").write_bytes(listing(T3))
        (elsewhere / "claims-public.json.gz").write_bytes(listing(T1))
        code, report, err = self.pick("--kind", "formalization", "-n", "9")  # the one beside --data's files
        self.assertEqual(([row["claim_target"] for row in report["next"]], code), ([T1, T4], 0))
        self.assertNotIn("claims-public.json.gz", err)  # read, and fresh: no note
        code, report, err = self.pick("--kind", "formalization", "-n", "9", "--claims", str(elsewhere))
        self.assertEqual(([row["claim_target"] for row in report["next"]], code), ([T3, T4], 0))
        self.assertNotIn("claims-public.json.gz", err)
        # An empty --claims names the working directory; it does not fall back to --data's folder.
        with contextlib.chdir(empty):
            code, report, err = self.pick("--kind", "formalization", "-n", "9", "--claims", "")
        self.assertEqual(([row["claim_target"] for row in report["next"]], code), ([T1, T3, T4], 0))
        self.assertIn("no claims-public.json.gz read from :", err)

    def test_priorities_order_each_phase(self):
        self.write(progress_json())
        weights = self.data / "priorities.json"
        weights.write_text(json.dumps({"schema": "atlas-task-priorities/v1", "default": 1,
                                       "weights": {"Algebra": 3, "Combinatorics/ramsey": 4}}))
        with mock.patch.object(picker, "priorities_path", lambda: weights):
            code, report, _ = self.pick("--kind", "formalization", "-n", "4")
        self.assertEqual([row["claim_target"] for row in report["next"]], [T4, T1, T3, T2])
        self.assertEqual([row["priority"] for row in report["next"]], [4, 3, 3, 1])
        code, report, _ = self.pick("--kind", "proof", "--domain", "algebra", "-n", "1")
        self.assertEqual([row["claim_target"] for row in report["next"]], [T3])

    def test_the_draw_covers_the_whole_top_weight_one_area_at_a_time(self):
        top = [f"Biology/b{i}" for i in range(8)] + [f"Chemistry/c{i}" for i in range(4)]
        rest = [f"Algebra/a{i}" for i in range(6)]
        tasks = tasks_json()
        tasks["nodes"] = [{"id": node, "area": work_tasks.area(node)} for node in sorted(top + rest)]
        self.write(progress_json(), tasks)
        self.priorities.write_text(json.dumps({"schema": "atlas-task-priorities/v1", "default": 1,
                                                    "weights": {"Biology": 2, "Chemistry": 2}}))
        firsts = set()
        with mock.patch.object(picker, "draw", DRAW):
            for seed in range(40):
                picked = [row["claim_target"] for row in
                          self.pick("--kind", "graph", "-n", "18", "--seed", str(seed))[1]["next"]]
                self.assertEqual(sorted(picked[:12]), sorted(top))  # all of the top weight, drawn first
                self.assertEqual(picked[12:], rest)  # then the others, in order
                self.assertNotEqual(picked[0].split("/")[0], picked[1].split("/")[0])  # one area at a time
                firsts.add(picked[0])
            self.assertGreater(len(firsts), 5)  # any of the twelve, not only the first five
            seeded = self.pick("--kind", "graph", "-n", "3", "--seed", "7")[1]["next"]
            self.assertEqual(self.pick("--kind", "graph", "-n", "3", "--seed", "7")[1]["next"], seeded)
            # --domain narrows the candidates before the draw.
            picked = self.pick("--kind", "graph", "--domain", "Algebra", "-n", "6", "--seed", "1")[1]["next"]
            self.assertEqual(sorted(row["claim_target"] for row in picked), rest)

    def test_the_draw_keeps_statements_before_proofs(self):
        self.write(progress_json())
        with mock.patch.object(picker, "draw", DRAW):
            for seed in range(10):
                picked = [row["claim_target"] for row in
                          self.pick("--kind", "formalization", "-n", "4", "--seed", str(seed))[1]["next"]]
                self.assertEqual((sorted(picked[:2]), picked[2:]), (sorted([T1, T2]), [T3, T4]))

    def test_a_checkout_without_priorities_says_so(self):
        self.write(progress_json())
        self.assertIn("so area weights are not applied", self.pick("--kind", "proof")[2])
        self.priorities.write_text(json.dumps({"schema": "atlas-task-priorities/v1", "default": 1, "weights": {}}))
        self.assertNotIn("area weights are not applied", self.pick("--kind", "proof")[2])

    def test_one_graph_task_in_four(self):
        self.write(progress_json())
        code, report, _ = self.pick()
        self.assertEqual((report["allocation"]["next_type"], report["next"][0]["claim_target"]), ("graph", NODE))
        self.write(progress_json(pr(1, body=f"Nodes: {COMMA_NODE}", created=ago(hours=2)),
                              pr(2, body=f"Tasks: {T1}", created=ago(hours=1))))
        code, report, _ = self.pick()
        self.assertEqual((report["allocation"]["feedback"]["balance"], report["allocation"]["next_type"]),
                         (-2, "formalization"))

    def test_stale_lists_warn_then_stop_new_work(self):
        self.write(progress_json(now=NOW - timedelta(hours=2)))
        code, _, err = self.pick()
        self.assertEqual(code, 0)
        self.assertIn("more than an hour old", err)
        self.write(progress_json(pr(1, comments=[("me", ago(hours=1), "x")]), now=NOW - timedelta(hours=7)))
        code, report, err = self.pick()
        self.assertEqual((code, report), (1, None))
        self.assertIn("--allow-stale", err)
        self.assertEqual(self.pick("--allow-stale")[0], 0)

    def test_claim_takes_the_first_new_task_and_nothing_else(self):
        taken = []

        def claim(target):
            taken.append(target)
            if target == T2:
                raise picker.Failure("refused")
            return {"pr": 7, "url": f"https://github.com/{picker.REPOSITORY}/pull/7", "branch": "atlas/x"}
        self.write(progress_json())
        code, report, _ = self.pick("--kind", "formalization", "--claim", claim=claim)
        self.assertEqual((code, taken, report["claimed"]["pr"]), (0, [T1], 7))
        self.write(progress_json(pr(1, body=f"Tasks: {T1}")))
        code, report, err = self.pick("--kind", "formalization", "--claim", claim=claim)
        self.assertEqual((code, taken[-1], "claimed" in report), (1, T2, False))
        self.assertIn("nothing claimed: refused", err)
        # What waits on you comes first, and is never claimed.
        self.write(progress_json(pr(1, author="me", verdicts=[("akiezun", "CHANGES_REQUESTED", ago(hours=1),
                                                                f"{1:040x}")])))
        code, report, err = self.pick("--login", "me", "--claim", claim=claim)
        self.assertEqual((code, report["allocation"]["next_type"], len(taken)), (0, "mine", 2))
        self.assertIn("nothing claimed", err)

    def test_a_list_still_being_built_is_said(self):
        self.write(dict(progress_json(), cursor="Y3Vyc29yOjI="))
        code, report, err = self.pick()
        self.assertEqual(code, 0)
        self.assertIn("still being built", err)

    def test_data_from_an_address_is_tried_twice(self):
        self.write(progress_json())
        files = {name: (self.data / name).read_bytes() for name in ("tasks.json.gz", "in-progress.json.gz")}
        tries = []

        def flaky(url, token=None, data=None, received=None):
            tries.append(url)
            if len(tries) == 1 or url.endswith("/claims-public.json.gz"):
                raise picker.Failure("HTTP 404")
            return files[url.rsplit("/", 1)[1]]
        for release in ([], ["--data", picker.RELEASE.rstrip("/")]):  # the default, and it without its last slash
            tries.clear()
            with mock.patch.object(picker, "request", flaky), mock.patch.object(picker.time, "sleep"):
                out, err = io.StringIO(), io.StringIO()
                with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
                    self.assertEqual(main([*release, "--json", "--kind", "proof"]), 0)
            self.assertEqual(tries[0], picker.RELEASE + "tasks.json.gz")
            # claims-public.json.gz is read once, from the branch public-claims, and its failure is only noted.
            self.assertEqual(len(tries), 4)
            self.assertEqual(tries[3], picker.CLAIMS + "claims-public.json.gz")
            self.assertIn("no claims-public.json.gz read from", err.getvalue())

    def test_malformed_data_stops(self):
        self.write({"schema": "atlas-in-progress/v1", "rows": [{"pr": "1"}]})
        code, report, err = self.pick()
        self.assertEqual((code, report), (1, None))
        self.assertIn("does not hold a job list", err)


class Mine(Picker):
    def progress(self):
        head = f"{2:040x}"
        return progress_json(
            pr(1, author="me", verdicts=[("akiezun", "CHANGES_REQUESTED", ago(hours=1), f"{1:040x}")]),
            pr(2, author="other", head=head, verdicts=[("me", "CHANGES_REQUESTED", ago(hours=3), "e" * 40)],
               committed=ago(hours=1), updated=ago(hours=1)),
            pr(3, author="me", draft=True), pr(4, author="other"))

    def test_mine_lists_only_what_waits_on_the_login(self):
        self.write(self.progress())
        code, report, _ = self.pick("--mine", "--login", "me")
        self.assertEqual([(row["number"], row["role"], row["stage"]) for row in report["next"]],
                         [(1, "author", "awaiting-author"), (2, "reviewer", "ongoing-review")])
        self.assertEqual(self.calls, [])
        code, report, _ = self.pick("--mine", "--login", "nobody")
        self.assertEqual((report["next"], report["allocation"]["next_type"]), ([], None))

    def test_order_mine_then_review_then_new_work(self):
        self.write(self.progress())
        self.answers["viewer"] = ("me", "WRITE", "repo")
        self.answers["search"] = {"total_count": 0, "incomplete_results": False, "items": []}
        code, report, _ = self.pick(env={"GH_TOKEN": "t0ken"})
        self.assertEqual((report["allocation"]["next_type"], report["viewer_login"]), ("mine", "me"))
        self.write(progress_json(pr(4, author="other"), pr(5, author="me")))
        code, report, _ = self.pick(env={"GH_TOKEN": "t0ken"})
        self.assertEqual([(row["phase"], row["number"]) for row in report["next"]], [("review", 4)])  # 5 asked, 1 there
        code, report, err = self.pick("--active-review", "4", env={"GH_TOKEN": "t0ken"})
        self.assertEqual(report["allocation"]["next_type"], "graph")
        self.assertEqual(len([u for u, _ in self.calls if "/search/" in u]), 1)

    def test_review_turns_need_verified_write_access_and_say_why_not(self):
        self.write(progress_json(pr(4, author="other")))
        self.answers["search"] = {"total_count": 0, "incomplete_results": False, "items": []}
        for viewer, why in ((("me", "READ", "repo"), "no write access"),
                            (("me", "WRITE", ""), "no repo or public_repo")):
            self.answers["viewer"] = viewer
            code, report, err = self.pick(env={"GH_TOKEN": "t0ken"})
            self.assertEqual(report["allocation"]["next_type"], "graph")
            self.assertIn(why, err)
        del self.answers["viewer"]
        code, report, err = self.pick(env={"GH_TOKEN": "t0ken"})
        self.assertIn("reviews: the account could not be read", err)
        self.assertNotIn("no awaiting-review", err)


class Order(Picker):
    """Takeovers before reviews, and reviews or new work from the list's stats."""

    @staticmethod
    def left(number, **fields):
        """A pull request whose author has been silent for 10 days on a change request: a takeover."""
        fields.setdefault("verdicts", [("akiezun", "CHANGES_REQUESTED", ago(days=9), f"{number:040x}")])
        fields.setdefault("created", ago(days=10))
        return pr(number, author="gone", **fields)

    def setUp(self):
        super().setUp()
        self.answers["viewer"] = ("me", "WRITE", "repo")
        self.answers["search"] = {"total_count": 0, "incomplete_results": False, "items": []}

    def test_takeovers_come_after_what_waits_on_you_and_before_reviews(self):
        self.write(progress_json(self.left(10), self.left(11, created=ago(days=12)), pr(4, author="other", body=""),
                                 pr(5, author="other", body="")))
        code, report, _ = self.pick(env={"GH_TOKEN": "t0ken"})
        self.assertEqual(report["allocation"], {"next_type": "takeover", "reason": "author_silent"})
        self.assertEqual([(row["phase"], row["number"], row["author"]) for row in report["next"]],
                         [("takeover", 11, "gone"), ("takeover", 10, "gone")])  # longest silent first
        self.write(progress_json(self.left(10), pr(1, author="me", verdicts=[
            ("akiezun", "CHANGES_REQUESTED", ago(hours=1), f"{1:040x}")])))
        self.assertEqual(self.pick(env={"GH_TOKEN": "t0ken"})[1]["allocation"]["next_type"], "mine")
        # Assigned work skips them; --type author does not.
        self.write(progress_json(self.left(10)))
        self.assertEqual(self.pick("--kind", "proof", env={"GH_TOKEN": "t0ken"})[1]["allocation"]["next_type"],
                         "formalization")
        self.assertEqual(self.pick("--kind", "author", env={"GH_TOKEN": "t0ken"})[1]["allocation"]["next_type"],
                         "takeover")

    def test_takeovers_skip_what_you_reviewed_need_your_login_and_follow_domain(self):
        reviewed = [("me", "CHANGES_REQUESTED", ago(days=9), f"{12:040x}")]
        self.write(progress_json(self.left(10), self.left(12, verdicts=reviewed),
                                 self.left(13, body=f"Tasks: {T4}")))
        code, report, _ = self.pick(env={"GH_TOKEN": "t0ken"})
        self.assertEqual([row["number"] for row in report["next"]], [10, 13])
        code, report, _ = self.pick("--domain", "Combinatorics", env={"GH_TOKEN": "t0ken"})
        self.assertEqual([row["number"] for row in report["next"]], [13])
        os.environ.pop("GH_TOKEN")
        code, report, err = self.pick()  # no token, no --login: no way to skip what you reviewed
        self.assertEqual(report["allocation"]["next_type"], "graph")
        self.assertIn("nor takeovers", err)
        self.assertEqual(self.pick("--login", "me")[1]["allocation"]["next_type"], "takeover")

    def test_once_a_pull_request_takes_it_over_the_stalled_one_is_offered_no_more(self):
        # Two agents: the first takes the stalled pull request over with its own draft naming its task; the next
        # list shows it taken over, so the second agent is not offered it again.
        self.write(progress_json(self.left(10)))
        code, report, _ = self.pick("--login", "agent-one")
        self.assertEqual([(row["phase"], row["number"]) for row in report["next"]], [("takeover", 10)])
        takeover = pr(20, author="agent-one", draft=True, body=f"Tasks: {T1}", created=ago(minutes=5))
        progress = progress_json(self.left(10), takeover)
        self.assertEqual({row["pr"]: row["taken_over_by"] for row in progress["rows"]}, {10: 20, 20: None})
        self.write(progress)
        code, report, _ = self.pick("--login", "agent-two")
        self.assertNotEqual(report["allocation"]["next_type"], "takeover")

    def test_the_live_search_drops_a_takeover_another_author_just_took(self):
        self.write(progress_json(self.left(10), self.left(11, created=ago(days=9))))
        searches = lambda: [u for u, _ in self.calls if "/search/" in u]  # noqa: E731
        # Another author's draft names #10's task since the list was built: #10 gives way to #11, with one search.
        self.answers["search"] = {"total_count": 1, "incomplete_results": False,
                                  "items": [{"number": 20, "user": {"login": "agent-one"}, "body": f"Tasks: {T1}"}]}
        code, report, _ = self.pick("--login", "me", env={"GH_TOKEN": "t0ken"})
        self.assertEqual([row["number"] for row in report["next"]], [11])
        self.assertEqual(report["check"], {"pr": 10, "task": T1, "status": "claimed"})
        self.assertEqual(report["next"][0]["claims"], {"tasks": [T1], "nodes": []})
        self.assertEqual(len(searches()), 1)
        query = urllib.parse.parse_qs(urllib.parse.urlsplit(searches()[0]).query)["q"][0]
        self.assertTrue(query.endswith(f'"{T1}"'))
        # The stalled pull request itself, or another of its author's, takes nothing from it.
        self.calls.clear()
        self.answers["search"] = {"total_count": 2, "incomplete_results": False, "items": [
            {"number": 10, "user": {"login": "gone"}, "body": f"Tasks: {T1}"},
            {"number": 12, "user": {"login": "Gone"}, "body": f"Tasks: {T1}"}]}
        code, report, _ = self.pick("--login", "me", env={"GH_TOKEN": "t0ken"})
        self.assertEqual(([row["number"] for row in report["next"]], report["check"]["status"]), ([10, 11], "free"))
        # Without a token the takeovers are offered unchecked, as new tasks are.
        self.calls.clear()
        os.environ.pop("GH_TOKEN")
        code, report, _ = self.pick("--login", "me")
        self.assertEqual((report["check"]["status"], searches()), ("no token", []))

    def test_when_the_only_takeover_was_just_taken_the_picker_moves_on(self):
        self.write(progress_json(self.left(10)))
        self.answers["search"] = {"total_count": 1, "incomplete_results": False,
                                  "items": [{"number": 20, "user": {"login": "agent-one"}, "body": f"Tasks: {T1}"}]}
        code, report, _ = self.pick("--login", "me", env={"GH_TOKEN": "t0ken"})
        self.assertNotEqual(report["allocation"]["next_type"], "takeover")
        self.assertNotIn(10, [row.get("number") for row in report["next"]])

    def test_a_takeover_s_tasks_are_offered_only_through_it_and_then_through_the_new_claim(self):
        self.write(progress_json(self.left(10, body=f"Tasks: {T1} {T3}")))
        code, report, _ = self.pick("--kind", "formalization", "-n", "9")
        self.assertEqual([row["claim_target"] for row in report["next"]], [T2, T4])  # held for the takeover
        # Taken over by a pull request naming T1 only: it claims T1, and T3 is free again.
        self.write(progress_json(self.left(10, body=f"Tasks: {T1} {T3}"),
                                 pr(20, author="agent-one", draft=True, body=f"Tasks: {T1}", created=ago(minutes=5))))
        code, report, _ = self.pick("--kind", "formalization", "-n", "9")
        self.assertEqual([row["claim_target"] for row in report["next"]], [T2, T3, T4])
        # A pull request whose author is active keeps its claim against a later one.
        active = pr(11, author="busy", body=f"Tasks: {T3}", created=ago(days=10), committed=ago(days=1),
                    updated=ago(days=1), verdicts=[("akiezun", "CHANGES_REQUESTED", ago(hours=12), f"{11:040x}")])
        self.write(progress_json(active, pr(21, author="agent-one", draft=True, body=f"Tasks: {T3}")))
        code, report, _ = self.pick("--kind", "formalization", "-n", "9")
        self.assertEqual([row["claim_target"] for row in report["next"]], [T1, T2, T4])

    def test_reviews_or_new_work_from_the_stats(self):
        cases = [  # (pull requests, decision, reason)
            ([pr(4, author="other"), pr(1, draft=True), pr(2, draft=True)], "new_work", "backlog_small"),
            ([pr(4, author="other", created=ago(hours=30)), pr(1, draft=True)], "review", "backlog_old"),
            ([pr(4, author="other"), pr(5, author="other"), pr(1, draft=True)], "review", "backlog_large")]
        for prs, decision, reason in cases:
            with self.subTest(reason=reason):
                self.write(progress_json(*prs))
                code, report, _ = self.pick(env={"GH_TOKEN": "t0ken"})
                backlog = report["allocation"]["review_backlog"]
                self.assertEqual((backlog["decision"], backlog["reason"]), (decision, reason))
                self.assertEqual(report["allocation"]["next_type"], "review" if decision == "review" else "graph")
                self.assertEqual((backlog["age_threshold_hours"], backlog["ratio"]),
                                 (picker.REVIEW_AGE, picker.REVIEW_RATIO))
        self.assertEqual((backlog["awaiting_review"], backlog["in_work"]), (2, 1))
        # A list written before the stats keeps reviews first.
        self.write({k: v for k, v in progress_json(pr(4, author="other"), pr(1, draft=True)).items() if k != "stats"})
        self.assertEqual(self.pick(env={"GH_TOKEN": "t0ken"})[1]["allocation"]["reason"], "no_stats")

    def test_a_stale_list_offers_no_takeover_but_still_reviews(self):
        old = NOW - timedelta(hours=7)
        self.write(progress_json(self.left(10), pr(4, author="other", body=""), now=old))
        code, report, _ = self.pick(env={"GH_TOKEN": "t0ken"})
        self.assertEqual((code, report["allocation"]["next_type"]), (0, "review"))
        self.answers["viewer"] = ("me", "READ", "repo")
        code, report, err = self.pick(env={"GH_TOKEN": "t0ken"})
        self.assertEqual((code, report), (1, None))
        self.assertEqual(self.pick("--allow-stale", env={"GH_TOKEN": "t0ken"})[1]["allocation"]["next_type"],
                         "takeover")


class MergeTasks(Picker):
    def merge(self, ready=False, as_json=True):
        """`autoform merge list` (or batch-ready, with *ready*): its exit status, its JSON or its text."""
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            try:
                progress = picker.load_data(str(self.data))[1]
                code = picker.merge_tasks(progress, as_json, picker.ready_to_merge(progress) if ready else None)
            except picker.Failure:
                return 1, None
        return code, json.loads(out.getvalue()) if as_json else out.getvalue()

    def test_merge_lists_each_areas_holder_with_no_token_and_merge_tasks_are_never_offered(self):
        self.write(progress_json(pr(20, author="akiezun", branch="merge/lean/adam", created=ago(hours=2)),
                                 pr(21, author="akiezun", branch="merge/graph/old", created=ago(hours=30)),  # lapsed
                                 pr(4, author="other"),
                                 *[pr(n, verdicts=[("akiezun", "APPROVED", ago(hours=1), f"{n:040x}")],
                                      created=ago(hours=hours)) for n, hours in ((5, 1), (6, 9))],
                                 entries={"library/MathlibExt/": "lean", "graph/": "graph"}))
        with mock.patch.object(picker, "github_token", side_effect=AssertionError("no token is read")):
            code, report = self.merge()
        self.assertEqual((code, report["merge_tasks"]),
                         (0, {"graph": None, "lean": {"pr": 20, "author": "akiezun", "since": ago(hours=2)},
                              "other": None}))
        self.assertEqual(self.calls, [])
        text = self.merge(as_json=False)[1]
        self.assertIn("  lean: #20 by akiezun since 2026-12-15T10:00:00Z", text)
        self.assertIn("  graph: free", text)
        # ready: the ready-to-merge pull requests, the longest waiting first, one number a line.
        self.assertEqual(self.merge(ready=True, as_json=False)[1], "6\n5\n")
        self.assertEqual(self.merge(ready=True)[1]["ready"], [6, 5])
        # Otherwise neither the merge task nor anything else of it is offered, as yours, a review or a takeover.
        self.answers["viewer"] = ("akiezun", "WRITE", "repo")
        self.answers["search"] = {"total_count": 0, "incomplete_results": False, "items": []}
        code, report, _ = self.pick(env={"GH_TOKEN": "t0ken"})
        self.assertFalse({20, 21} & {row.get("number") for row in report["next"]})
        lapsed = progress_json(pr(21, author="akiezun", branch="merge/graph/old", created=ago(hours=30)),
                               entries={"graph/": "graph"})
        self.assertEqual(picker.reviews(lapsed, {"me"}, 5), [])  # a lapsed merge task is never offered for review
        # A holder whose author is no login is refused before anything is printed; a list written before merge tasks
        # lists none, and says so.
        broken = progress_json()
        broken["merge_tasks"] = {"lean": {"pr": 20, "author": "a\x1b[2Jb", "since": ago(hours=1)}}
        self.write(broken)
        self.assertEqual(self.merge()[0], 1)
        older = progress_json()
        del older["merge_tasks"]
        self.write(older)
        code, report = self.merge()
        self.assertEqual((code, report["merge_tasks"]), (0, None))
        self.assertEqual(self.merge(as_json=False)[1],
                         "Merge tasks: unknown (the in-progress list was written before merge tasks)\n")


class Search(Picker):
    def test_one_search_for_the_chosen_task_drops_it_when_claimed(self):
        self.write(progress_json())
        self.answers["viewer"] = ("me", "READ", "repo")
        self.answers["search"] = {"items": [{"number": 9, "body": f"Some text\nTasks: {T1}"}]}
        code, report, _ = self.pick("--kind", "formalization", "-n", "3", env={"GH_TOKEN": "t0ken"})
        searches = [url for url, _ in self.calls if "/search/" in url]
        self.assertEqual(len(searches), 1)
        query = urllib.parse.parse_qs(urllib.parse.urlsplit(searches[0]).query)["q"][0]
        self.assertEqual(query, f'repo:{picker.REPOSITORY} is:pr is:open '
                                f'updated:>={report["data"]["indexed_through"]} "{T1}"')
        self.assertEqual(report["check"], {"task": T1, "status": "claimed"})
        self.assertEqual([row["claim_target"] for row in report["next"]], [T2, T3, T4])
        # A mention outside a claim line, or a claim line in an HTML comment, claims nothing.
        self.answers["search"] = {"total_count": 1, "incomplete_results": False,
                                  "items": [{"number": 9, "body": f"Naming {T1}\n<!--\nTasks: {T1}\n-->"}]}
        code, report, _ = self.pick("--kind", "formalization", "-n", "1", env={"GH_TOKEN": "t0ken"})
        self.assertEqual((report["check"]["status"], report["next"][0]["claim_target"]), ("free", T1))

    def test_search_results_are_read_in_linear_time(self):
        for body in ("Tasks:x" + " " * 65000 + "y", "Nodes:" + "\t" * 70000 + "y", "<!--" * 20000):
            start = picker.time.monotonic()
            picker.claim_ids(body)
            self.assertLess(picker.time.monotonic() - start, 1.0)
        self.assertEqual(picker.claim_ids(" " * 65536 + f"\nTasks: {T1}") & {T1}, set())
        self.assertIn(T1, picker.claim_ids(f"Tasks:  {T1} \n"))

    def test_a_cut_short_search_never_says_free(self):
        self.write(progress_json())
        self.answers["viewer"] = ("me", "READ", "repo")
        for answer in ({"total_count": 150, "incomplete_results": False, "items": [{"number": 9, "body": ""}]},
                       {"total_count": 0, "incomplete_results": True, "items": []}, {"items": []}):
            self.answers["search"] = answer
            code, report, _ = self.pick("--kind", "formalization", "-n", "1", env={"GH_TOKEN": "t0ken"})
            self.assertEqual(report["check"]["status"], "failed: GitHub cut the search short")
        self.assertEqual(picker.search("t0ken", 'A/"b', "2026-12-15T00:00:00Z"),
                         "failed: the id holds a quote, which a search cannot spell")

    def test_a_failed_search_still_picks_and_says_so(self):
        self.write(progress_json())
        self.answers["viewer"] = ("me", "READ", "repo")
        self.answers["search"] = picker.Failure("HTTP 422")
        code, report, _ = self.pick("--kind", "proof", env={"GH_TOKEN": "t0ken"})
        self.assertEqual((code, report["check"]["status"], report["next"][0]["claim_target"]),
                         (0, "failed: HTTP 422", T3))


class Tokens(unittest.TestCase):
    def test_the_token_goes_to_the_api_only_and_redirects_drop_it(self):
        sent = []
        with mock.patch.object(picker.OPENER, "open", lambda req, timeout: sent.append(req) or io.BytesIO(b"x")):
            picker.request("https://api.github.com/graphql", "t0ken", b"{}")
            picker.request("https://github.com/x/releases/download/work-data/in-progress.json.gz", "t0ken")
        self.assertEqual([req.get_header("Authorization") for req in sent], ["Bearer t0ken", None])
        handler = picker.SameOriginRedirects()
        req = urllib.request.Request("https://api.github.com/x", headers={"Authorization": "Bearer t0ken"})
        away = handler.redirect_request(req, None, 302, "Found", {}, "https://objects.githubusercontent.com/y")
        home = handler.redirect_request(req, None, 302, "Found", {}, "https://api.github.com/z")
        self.assertEqual((away.has_header("Authorization"), home.has_header("Authorization")), (False, True))

    def test_a_named_account_is_used_alone(self):
        with mock.patch.dict(os.environ, {"ATLAS_GITHUB_LOGIN": "neelsomani", "GH_TOKEN": "other"}, clear=True), \
                mock.patch.object(picker, "gh_token", lambda user: f"tok_{user}"):
            token, named, notes = picker.github_token()
        self.assertEqual((token, named), ("tok_neelsomani", "neelsomani"))
        self.assertIn("GH_TOKEN is not used", notes[0])
        with mock.patch.dict(os.environ, {"ATLAS_GITHUB_LOGIN": "neelsomani", "GH_TOKEN": "other"}, clear=True), \
                mock.patch.object(picker, "gh_token", lambda user: None), \
                self.assertRaises(picker.Failure):
            picker.github_token()
        with mock.patch.dict(os.environ, {"ATLAS_GITHUB_LOGIN": "--hostname"}, clear=True), \
                self.assertRaises(picker.Failure):
            picker.github_token()
        with mock.patch.dict(os.environ, {"GITHUB_TOKEN": "env"}, clear=True):
            self.assertEqual(picker.github_token(), ("env", None, []))
        # With neither, the account gh is logged in to.
        with mock.patch.dict(os.environ, {}, clear=True), \
                mock.patch.object(picker, "gh_token", lambda user: None if user else "tok_gh"):
            self.assertEqual(picker.github_token(), ("tok_gh", None, []))


class Priorities(unittest.TestCase):
    def test_load_priorities_and_priority(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "p.json"
            path.write_text('{"schema": "atlas-task-priorities/v1", "default": 0.5, '
                            '"weights": {"Algebra": 2, "Algebra/groups": 3}}')
            weights = picker.load_priorities(path)
            self.assertEqual([picker.priority({"node_id": n}, weights) for n in
                              ("Algebra/groups/sylow", "Algebra/rings/x", "Biology/x")], [3, 2, 0.5])
            self.assertEqual(picker.priority({"node_id": "x"}, None), 1)
            for text in ('{"schema": "atlas-task-priorities/v1", "default": 1, "default": 2, "weights": {}}',
                         '{"schema": "atlas-task-priorities/v1", "default": 0, "weights": {}}',
                         '{"schema": "atlas-task-priorities/v1", "default": 1, "weights": {"A/": 1}}'):
                path.write_text(text)
                with self.assertRaises(picker.Failure):
                    picker.load_priorities(path)

    def test_the_priorities_file_is_an_atlas_checkout_s_alone(self):
        with tempfile.TemporaryDirectory() as temp, contextlib.chdir(temp):
            subprocess.run(["git", "init", "-q"], check=True)
            self.assertIsNone(picker.priorities_path())  # another repository: no weights, and graph/ in the paths
            (Path(temp) / "graph" / "roadmap").mkdir(parents=True)
            self.assertEqual(picker.priorities_path().resolve(), (Path(temp) / "graph" / "priorities.json").resolve())

    def test_the_checkout_s_priorities_file_is_valid(self):
        path = HERE.parents[1] / picker.wiki_folder(HERE.parents[1]) / "priorities.json"
        if path.is_file():
            picker.load_priorities(path)


if __name__ == "__main__":
    unittest.main()
