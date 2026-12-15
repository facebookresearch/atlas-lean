#!/usr/bin/env python3
"""Hermetic tests for scripts/metrics/pipeline_health.py and scripts/metrics/pipeline_health_html.py: no network."""

from __future__ import annotations

import contextlib
import http.client
import io
import json
import sys
import tempfile
import unittest
import urllib.error
from datetime import datetime, timedelta, timezone
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import pipeline_health as health  # noqa: E402
import pipeline_health_html  # noqa: E402

UTC = timezone.utc
NOW = datetime(2026, 12, 2, 12, 0, tzinfo=UTC)


def at(hours_before_now: float) -> str:
    return health.iso(NOW - timedelta(hours=hours_before_now))


def make_pr(number, created, *, events=(), reviews=(), commits=(), state="OPEN", merged=None, closed=None,
            draft=False, author="someone", claims=(), mentions=(), batch=False):
    return {"number": number, "created_at": created, "closed_at": closed or merged, "merged_at": merged,
            "state": state, "is_draft": draft, "author": author, "head_ref": f"topic-{number}", "head_owner": "someone",
            "head_oid": commits[-1]["oid"] if commits else None, "claims": list(claims), "mentions": list(mentions),
            "batch": batch, "events": [dict(e) for e in events], "reviews": [dict(r) for r in reviews],
            "commits": [dict(c) for c in commits], "force_pushes": []}


def make_run(run_id, sha, created, finished=None, conclusion="success", event="pull_request", prs=()):
    return {"id": run_id, "event": event, "status": "completed" if finished else "in_progress",
            "conclusion": conclusion if finished else None, "head_sha": sha, "head_branch": "x", "head_owner": "someone",
            "created_at": created, "started_at": created, "updated_at": finished or created, "prs": list(prs)}


def event(kind, hours_before_now, **extra):
    return {"at": at(hours_before_now), "kind": kind, **extra}


def review(state, hours_before_now, commit, author="reviewer", dismissed=None):
    return {"at": at(hours_before_now), "author": author, "state": state, "commit": commit,
            "dismissed_at": at(dismissed) if dismissed is not None else None}


def commit(oid, hours_before_now):
    return {"oid": oid, "at": at(hours_before_now)}


def spells_of(pr, runs, until=NOW):
    life = health.Lifecycle(pr, runs, NOW - timedelta(days=30))
    return [(s, round(health.hours(NOW - a), 2), None if e is None else round(health.hours(NOW - e), 2))
            for s, a, e in life.spells(until)]


class NormalizeTests(unittest.TestCase):
    def test_a_graphql_node_becomes_the_compact_record(self):
        node = {
            "number": 7, "title": "Prove af_000000000000000000000001", "createdAt": at(10), "closedAt": None,
            "mergedAt": None, "state": "OPEN", "isDraft": False, "author": {"login": "alice"},
            "headRefName": "atlas/af_000000000000000000000002", "headRepositoryOwner": {"login": "alice"},
            "headRefOid": "c2", "body": "Tasks: af_000000000000000000000003\nGraph: none\n",
            "timelineItems": {"pageInfo": {"hasNextPage": False}, "nodes": [
                {"__typename": "PullRequestCommit", "commit": {"oid": "c1", "committedDate": at(10)}},
                {"__typename": "ReadyForReviewEvent", "createdAt": at(9)},
                {"__typename": "PullRequestReview", "state": "DISMISSED", "submittedAt": at(8),
                 "author": {"login": "bob"}, "commit": {"oid": "c1"}},
                {"__typename": "PullRequestReview", "state": "COMMENTED", "submittedAt": at(7),
                 "author": {"login": "carol"}, "commit": {"oid": "c1"}},
                {"__typename": "ReviewDismissedEvent", "createdAt": at(6), "previousReviewState": "APPROVED",
                 "review": {"author": {"login": "bob"}, "commit": {"oid": "c1"}}},
                {"__typename": "AddedToMergeQueueEvent", "createdAt": at(5), "actor": {"login": "dana"}},
                {"__typename": "RemovedFromMergeQueueEvent", "createdAt": at(4), "reason": "MERGE_CONFLICT"},
                {"__typename": "HeadRefForcePushedEvent", "createdAt": at(3), "afterCommit": {"oid": "c2"}},
            ]}}
        pr = health.normalize_pr(node)
        self.assertEqual([e["kind"] for e in pr["events"]], ["ready", "enqueue", "dequeue"])
        self.assertEqual(pr["events"][1]["actor"], "dana")
        self.assertEqual(pr["events"][2]["reason"], "merge_conflict")
        self.assertEqual(pr["reviews"], [{"at": at(8), "author": "bob", "state": "APPROVED", "commit": "c1",
                                          "dismissed_at": at(6)}])
        self.assertEqual(pr["claims"], ["af_000000000000000000000003"])
        self.assertEqual(len(pr["mentions"]), 3)
        self.assertEqual(pr["force_pushes"], [{"at": at(3), "oid": "c2"}])
        self.assertFalse(pr["batch"])
        self.assertTrue(health.normalize_pr({**node, "body": "Graph: batch\n"})["batch"])


class LifecycleTests(unittest.TestCase):
    def test_a_pull_request_from_draft_to_merge(self):
        pr = make_pr(1, at(10), draft=True, commits=[commit("c1", 10)], state="MERGED", merged=at(5.8),
                     events=[event("ready", 9), event("enqueue", 6, actor="q"), event("merged", 5.8),
                             event("dequeue", 5.8, reason="merged")],
                     reviews=[review("APPROVED", 8, "c1")])
        runs = [make_run(1, "c1", at(9.9), at(9.5))]
        self.assertEqual(spells_of(pr, runs), [("draft", 10.0, 9.0), ("awaiting-review", 9.0, 8.0),
                                               ("approved", 8.0, 6.0), ("in-merge-queue", 6.0, 5.8)])

    def test_a_new_head_after_a_change_request_goes_back_through_ci_to_review(self):
        pr = make_pr(2, at(10), commits=[commit("c1", 10), commit("c2", 6)],
                     reviews=[review("CHANGES_REQUESTED", 8, "c1")])
        runs = [make_run(1, "c1", at(10), at(9.5)), make_run(2, "c2", at(6), at(5.5))]
        self.assertEqual(spells_of(pr, runs), [("awaiting-CI", 10.0, 9.5), ("awaiting-review", 9.5, 8.0),
                                               ("changes-requested", 8.0, 6.0), ("awaiting-CI", 6.0, 5.5),
                                               ("awaiting-review", 5.5, None)])

    def test_a_dismissed_approval_no_longer_counts(self):
        pr = make_pr(3, at(10), commits=[commit("c1", 10)], reviews=[review("APPROVED", 8, "c1", dismissed=7)])
        runs = [make_run(1, "c1", at(10), at(9))]
        self.assertEqual(spells_of(pr, runs)[-2:], [("approved", 8.0, 7.0), ("awaiting-review", 7.0, None)])

    def test_a_cancelled_run_falls_back_to_the_last_finished_one_and_a_failure_is_the_authors(self):
        pr = make_pr(4, at(10), commits=[commit("c1", 10)])
        runs = [make_run(1, "c1", at(10), at(9), conclusion="failure"),
                make_run(2, "c1", at(8), at(7.9), conclusion="cancelled")]
        self.assertEqual(spells_of(pr, runs), [("awaiting-CI", 10.0, 9.0), ("ci-failed", 9.0, 8.0),
                                               ("awaiting-CI", 8.0, 7.9), ("ci-failed", 7.9, None)])

    def test_the_queue_removal_a_second_before_the_merge_opens_no_approved_spell(self):
        # GitHub's own order: removed from the queue as merged, then merged a second later.
        merged = NOW - timedelta(hours=5.8)
        pr = make_pr(6, at(10), commits=[commit("f1", 10)], state="MERGED", merged=health.iso(merged),
                     events=[event("ready", 9.9), event("enqueue", 6, actor="q"),
                             {"at": health.iso(merged - timedelta(seconds=1)), "kind": "dequeue", "reason": "merged"},
                             {"at": health.iso(merged), "kind": "merged"}],
                     reviews=[review("APPROVED", 8, "f1")])
        stages = [stage for stage, _, _ in spells_of(pr, [make_run(1, "f1", at(10), at(9.5))])]
        self.assertEqual(stages, ["draft", "awaiting-CI", "awaiting-review", "approved", "in-merge-queue"])

    def test_a_change_request_on_an_earlier_head_still_blocks_an_approval(self):
        pr = make_pr(7, at(10), commits=[commit("g1", 10), commit("g2", 6)],
                     reviews=[review("CHANGES_REQUESTED", 8, "g1", author="A"), review("APPROVED", 4, "g2", author="B")])
        runs = [make_run(1, "g1", at(10), at(9.5)), make_run(2, "g2", at(6), at(5.5))]
        self.assertEqual(spells_of(pr, runs)[-1], ("awaiting-review", 5.5, None))
        pr["reviews"].append(review("APPROVED", 3, "g2", author="A"))
        self.assertEqual(spells_of(pr, runs)[-1], ("approved", 3.0, None))

    def test_ci_running_again_on_a_head_that_passed_opens_no_new_wait(self):
        # CI runs again when a draft is marked ready; the head already passed.
        pr = make_pr(8, at(10), draft=True, commits=[commit("h1", 10)], events=[event("ready", 6)])
        runs = [make_run(1, "h1", at(10), at(9.5)), make_run(2, "h1", at(5.9), at(5.5))]
        self.assertEqual(spells_of(pr, runs), [("draft", 10.0, 6.0), ("awaiting-review", 6.0, None)])
        # But a re-run of a head that failed is a wait.
        runs = [make_run(1, "h1", at(10), at(9.5), conclusion="failure"), make_run(2, "h1", at(5.9), at(5.5))]
        self.assertEqual(spells_of(pr, runs)[1:], [("ci-failed", 6.0, 5.9), ("awaiting-CI", 5.9, 5.5),
                                                   ("awaiting-review", 5.5, None)])

    def test_a_closed_pull_request_without_its_close_event_still_closes(self):
        pr = make_pr(9, at(10), commits=[commit("i1", 10)], state="CLOSED", closed=at(4))
        self.assertEqual(spells_of(pr, [make_run(1, "i1", at(10), at(9))]),
                         [("awaiting-CI", 10.0, 9.0), ("awaiting-review", 9.0, 4.0)])

    def test_a_push_back_to_an_earlier_head_makes_it_the_head_again(self):
        pr = make_pr(10, at(10), commits=[commit("j1", 10)])
        pr["force_pushes"] = [{"at": at(8), "oid": "j2"}, {"at": at(6), "oid": "j1"}]
        runs = [make_run(1, "j1", at(10), at(9.5)), make_run(2, "j2", at(8), at(7.5), conclusion="failure")]
        self.assertEqual(spells_of(pr, runs)[-2:], [("ci-failed", 7.5, 6.0), ("awaiting-review", 6.0, None)])

    def test_heads_pushed_before_the_ci_history_count_as_passed(self):
        life = health.Lifecycle(make_pr(11, at(100), commits=[commit("k1", 100)], events=[event("ready", 20)]),
                                [make_run(1, "k1", at(20), at(19.5))], NOW - timedelta(hours=50))
        # Opened as a draft (its first toggle is to ready); no phantom CI wait from the opening to the run on
        # ready, though that run is on the same head.
        self.assertEqual([s for s, _, _ in life.spells(NOW)], ["draft", "awaiting-review"])
        # A history rewritten after opening, with no commit from then, leaves no phantom wait before the CI
        # history either; the push it was rewritten with, inside the history, waits for its run as usual.
        rewritten = make_pr(12, at(100), commits=[commit("m1", 30)])
        life = health.Lifecycle(rewritten, [make_run(1, "m1", at(30), at(29))], NOW - timedelta(hours=50))
        self.assertEqual([(s, round(health.hours(NOW - a))) for s, a, _ in life.spells(NOW)],
                         [("awaiting-review", 100), ("awaiting-CI", 30), ("awaiting-review", 29)])

    def test_two_reviewers_on_one_head(self):
        pr = make_pr(13, at(10), commits=[commit("n1", 10)],
                     reviews=[review("APPROVED", 8, "n1", author="A"), review("CHANGES_REQUESTED", 7, "n1", author="B")])
        runs = [make_run(1, "n1", at(10), at(9))]
        self.assertEqual([s for s, _, _ in spells_of(pr, runs)], ["awaiting-CI", "awaiting-review", "approved",
                                                                   "changes-requested"])

    def test_the_opening_head_is_the_first_runs_when_it_comes_at_once(self):
        # A rebase left two commits in the same second; the first run says which is the head.
        pr = make_pr(14, at(10), commits=[commit("fff1", 10.02), commit("aaa2", 10.02)])
        runs = [make_run(1, "aaa2", health.iso(NOW - timedelta(hours=10) + timedelta(seconds=10)), at(9.5))]
        self.assertEqual(spells_of(pr, runs), [("awaiting-CI", 10.0, 9.5), ("awaiting-review", 9.5, None)])

    def test_a_run_from_before_the_opening_is_no_push_of_the_head(self):
        # A commit shared with another branch brought in that branch's run from the day before.
        pr = make_pr(15, at(10), commits=[commit("p1", 30), commit("p2", 10)])
        runs = [make_run(1, "p1", at(30), at(29.5)), make_run(2, "p2", health.iso(NOW - timedelta(hours=10)
                                                                                   + timedelta(seconds=7)), at(9.5))]
        self.assertEqual(spells_of(pr, runs), [("awaiting-CI", 10.0, 9.5), ("awaiting-review", 9.5, None)])

    def test_a_head_whose_run_codex_cancelled_waits_on_its_author(self):
        # Codex requests changes and cancels the head's run; the author pushes a fix six hours later.
        pr = make_pr(16, at(10), commits=[commit("q1", 10), commit("q2", 4)],
                     reviews=[review("CHANGES_REQUESTED", 9.8, "q1", author="github-actions")])
        runs = [make_run(1, "q1", at(10), at(9.8), conclusion="cancelled"), make_run(2, "q2", at(4), at(3.5))]
        self.assertEqual(spells_of(pr, runs), [("awaiting-CI", 10.0, 9.8), ("changes-requested", 9.8, 4.0),
                                               ("awaiting-CI", 4.0, 3.5), ("awaiting-review", 3.5, None)])

    def test_a_run_created_just_before_the_opening_is_another_branchs(self):
        # A stack base's run on a shared commit, three minutes before this pull request opened.
        opened = NOW - timedelta(hours=10)
        pr = make_pr(17, health.iso(opened), commits=[commit("s1", 11), commit("s2", 10)])
        runs = [make_run(1, "s1", health.iso(opened - timedelta(minutes=3)), health.iso(opened - timedelta(minutes=1))),
                make_run(2, "s2", health.iso(opened + timedelta(seconds=10)), at(9.5))]
        self.assertEqual(spells_of(pr, runs), [("awaiting-CI", 10.0, 9.5), ("awaiting-review", 9.5, None)])

    def test_a_failed_runs_moved_update_time_is_not_its_finish(self):
        # GitHub moved this failed run's updated_at to the close, days later; it really finished within hours.
        pr = make_pr(18, at(100), commits=[commit("u1", 100)], state="CLOSED", closed=at(2))
        runs = [make_run(1, "u1", at(100), at(2), conclusion="failure")]
        self.assertEqual(spells_of(pr, runs), [("awaiting-CI", 100.0, 93.0), ("ci-failed", 93.0, 2.0)])

    def test_a_forks_run_is_matched_by_its_head_commit(self):
        pr = make_pr(5, at(10), commits=[commit("c9", 10)])
        matched = health.runs_by_pull_request([pr], [make_run(1, "c9", at(10), at(9), prs=())])
        self.assertEqual(list(matched), [5])

    def test_live_stage_reads_the_queue_the_required_checks_and_the_review_decision(self):
        required = ["build", "guard"]

        def live(checks, review=None, **extra):
            return health.live_stage({"is_draft": False, "in_queue": False, "review_decision": "APPROVED",
                                      "checks": checks, **extra}, required, review)
        done = [{"name": "build", "status": "COMPLETED", "conclusion": "SUCCESS", "started_at": at(2)},
                {"name": "guard", "status": "COMPLETED", "conclusion": "SKIPPED", "started_at": at(2)}]
        self.assertEqual(live(done[:1]), "awaiting-CI")
        self.assertEqual(live([dict(done[0], status="IN_PROGRESS", conclusion=None), done[1]]), "awaiting-CI")
        self.assertEqual(live([dict(done[0], conclusion="FAILURE"), done[1]]), "ci-failed")
        # GitHub's review decision reads APPROVED here and is not used: no rule dismisses a stale approval.
        self.assertEqual(live(done), "awaiting-review")
        self.assertEqual(live(done, "stale-changes"), "awaiting-review")
        self.assertEqual(live(done, "approved"), "approved")
        self.assertEqual(live(done, "changes"), "changes-requested")
        self.assertEqual(live(done, in_queue=True), "in-merge-queue")
        self.assertEqual(live(done, is_draft=True), "draft")
        # A cancelled build counts for nothing: pending, unless an older run of it passed.
        cancelled = dict(done[0], conclusion="CANCELLED", started_at=at(1))
        self.assertEqual(live([cancelled, done[1]]), "awaiting-CI")
        self.assertEqual(live([cancelled, done[0], done[1]]), "awaiting-review")
        # Every run of a check cancelled: the author's move if a change request stands on the head.
        self.assertEqual(live([cancelled, done[1]], "changes"), "changes-requested")
        # A re-run after a pass (CI runs again when a draft is marked ready) reopens nothing.
        queued = {"name": "build", "status": "QUEUED", "conclusion": None, "started_at": None}
        self.assertEqual(live([queued] + done), "awaiting-review")


class ArithmeticTests(unittest.TestCase):
    def test_median_dwell_counts_unfinished_spells(self):
        self.assertEqual(health.median_dwell([1, 2, 3], [10, 10]), 3)
        self.assertEqual(health.median_dwell([1, 2], []), 1)
        self.assertIsNone(health.median_dwell([1], [5, 5, 5]))

    def test_survival_that_reaches_a_half_with_rounding_error_still_reaches_it(self):
        # 0.9 * 6/9 * 5/6 computes to 0.5000000000000001; the median is reached at 3, not later.
        self.assertEqual(health.median_dwell([1, 2, 2, 2, 3], [10] * 5), 3)

    def test_search_windows_cover_every_result_once(self):
        start = datetime(2026, 11, 1, tzinfo=UTC)
        created = [start + timedelta(seconds=7 * i) for i in range(3000)]

        class FakeGitHub:
            def graphql(self, query, variables):
                low, high = (health.parse_dt(x) for x in variables["q"].split("created:")[1].split(".."))
                return {"search": {"issueCount": sum(1 for c in created if low <= c <= high)}}
        windows = health.search_windows(FakeGitHub(), "repo:x is:pr", start, start + timedelta(days=1))
        self.assertTrue(all(n <= 900 for _, _, n in windows))
        self.assertEqual(sum(n for _, _, n in windows), 3000)

    def test_survival_at_a_horizon(self):
        self.assertEqual(health.survival_at([1, 2, 3, 4], [], 2.5), (0.5, 2))
        self.assertEqual(health.survival_at([1], [2], 3), (None, 0))

    @staticmethod
    def stage(name, **values):
        base = {"stage": name, "owned_by_project": name in health.OWNED_BY_PROJECT, "depth": 10,
                "entered_per_hour": 5.0, "left_per_hour": 5.0, "baseline_entered_per_hour": 5.0,
                "baseline_left_per_hour": 5.0, "baseline_left_count": 100, "baseline_median_dwell_hours": 1.0,
                "median_dwell_hours": 1.0, "baseline_dwell_completions": 100, "dwell_cohort": 100,
                "stall_horizon_hours": 2.0, "stall_horizon_surviving": 0.1}
        return {**base, **values}

    def result(self, *stages, merged=10.0, opened=10.0):
        result = {"window_hours": 24.0, "stages": list(stages), "merged_per_hour": merged,
                  "baseline_merged_per_hour": 10.0, "baseline_merged_count": 1000, "opened_per_hour": opened,
                  "baseline_opened_per_hour": 10.0, "baseline_opened_count": 1000}
        result["anomalies"] = health.anomalies(result)
        result["cause"] = health.find_cause(result)
        return result

    def test_a_filling_or_stalled_stage_is_an_anomaly_and_an_authors_stage_never_is(self):
        filling = self.stage("approved", entered_per_hour=8.0, left_per_hour=5.0)
        stalled = self.stage("awaiting-review", stall_horizon_surviving=0.8)
        authors = self.stage("changes-requested", entered_per_hour=50.0, left_per_hour=1.0)
        found = self.result(filling, stalled, authors)["anomalies"]
        self.assertEqual([a["stage"] for a in found], ["approved", "awaiting-review"])
        self.assertTrue(found[0]["filling"] and not found[0]["stalled"])
        self.assertTrue(found[1]["stalled"] and not found[1]["filling"])

    def test_the_cause_of_a_fall_in_merges(self):
        quiet = self.stage("approved")
        self.assertIsNone(self.result(quiet)["cause"])
        self.assertEqual(self.result(quiet, merged=5.0, opened=5.0)["cause"]["kind"], "intake")
        self.assertEqual(self.result(quiet, merged=5.0)["cause"]["kind"], "unexplained")
        stuck = self.stage("approved", entered_per_hour=8.0, left_per_hour=5.0)
        self.assertEqual(self.result(stuck, merged=5.0)["cause"]["stage"], "approved")
        thin = {"window_hours": 24.0, "stages": [], "anomalies": [], "merged_per_hour": 1.0,
                "baseline_merged_per_hour": 0.0, "baseline_merged_count": 0}
        self.assertEqual(health.find_cause(thin)["kind"], "insufficient_data")


class FetchTests(unittest.TestCase):
    def test_retry_after_is_read_safely_and_bounded(self):
        self.assertEqual(health.retry_after_seconds("5"), 6.0)
        self.assertEqual(health.retry_after_seconds("-5"), 1.0)
        self.assertEqual(health.retry_after_seconds("soon"), 60.0)
        later = (datetime.now(UTC) + timedelta(seconds=120)).strftime("%a, %d %b %Y %H:%M:%S GMT")
        self.assertTrue(100 < health.retry_after_seconds(later) <= 122)
        with self.assertRaises(RuntimeError):
            health.GitHub._backoff({"retry-after": "5000"})

    def test_the_token_is_not_forwarded_on_a_redirect(self):
        gh = health.GitHub("secret")
        seen = []

        class Answer(io.BytesIO):
            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False
        with mock.patch.object(gh.opener, "open", side_effect=lambda req, timeout: seen.append(req) or Answer(b"{}")):
            gh.rest("rate_limit")
        self.assertEqual(seen[0].unredirected_hdrs.get("Authorization"), "bearer secret")
        self.assertNotIn("Authorization", seen[0].headers)

    def test_unknown_mergeability_is_asked_again(self):
        node = {"number": 3, "isDraft": False, "mergeable": "UNKNOWN", "mergeQueueEntry": None,
                "commits": {"nodes": [{"commit": {"oid": "c", "statusCheckRollup": None}}]}}

        class FakeGitHub:
            def graphql(self, query, variables):
                if "pullRequests(states: OPEN" in query:
                    return {"repository": {"mergeQueue": {"entries": {"totalCount": 0}}, "pullRequests": {
                        "pageInfo": {"hasNextPage": False, "endCursor": None}, "nodes": [dict(node)]}}}
                return {"repository": {"p3": {"number": 3, "mergeable": "MERGEABLE"}}}
        with mock.patch.object(health.time, "sleep"):
            prs, queued = health.fetch_open(FakeGitHub(), "x/y", ["build"])
        self.assertEqual((prs[0]["mergeable"], prs[0]["checks_complete"], queued), ("MERGEABLE", True, 0))

    def test_a_runs_jobs_that_cannot_be_read_are_left_out_of_the_sample(self):
        runs = [make_run(i, "x", at(30 + i), at(29 + i)) for i in (1, 2)]

        class FakeGitHub:
            def rest(self, path, params):
                if "/runs/1/" in path:
                    raise RuntimeError("GitHub answered 404")
                return {"jobs": [{"name": "build", "conclusion": "success"}]}
        with contextlib.redirect_stderr(io.StringIO()):
            sampled = health.fetch_ci_jobs(FakeGitHub(), "x/y", runs, per_day=5)
        self.assertEqual([run["run_id"] for run in sampled], [2])

        class OfflineGitHub(FakeGitHub):
            def rest(self, path, params):
                if "/runs/2/" in path:
                    raise urllib.error.URLError("network unreachable")
                return super().rest(path, params)
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(health.fetch_ci_jobs(OfflineGitHub(), "x/y", runs, per_day=5), [])

    def test_unreadable_site_lists_leave_out_only_the_runway(self):
        with mock.patch.object(health, "fetch_site", side_effect=http.client.IncompleteRead(b"{")), \
                contextlib.redirect_stderr(io.StringIO()) as err:
            self.assertIsNone(health.read_site("https://example.org/atlas-lean"))
        self.assertIn("no runway", err.getvalue())

    def test_the_checkout_snapshot_feeds_the_runway(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            write_work(root)
            with contextlib.redirect_stderr(io.StringIO()) as err:
                site = health.read_checkout(root)
        self.assertEqual(err.getvalue(), "")
        self.assertEqual(site, {"tasks_commit_date": "2026-12-02T10:00:00Z", "tasks_commit": "c" * 40,
                                "ready": ["af_" + "1" * 24, "af_" + "2" * 24],
                                "phases": {"formalize": 1, "prove": 2}, "nodes_to_expand": 2})

    def test_a_checkout_without_the_snapshot_says_how_to_read_a_published_copy(self):
        with tempfile.TemporaryDirectory() as temp, contextlib.redirect_stderr(io.StringIO()) as err:
            self.assertIsNone(health.read_checkout(Path(temp)))
        self.assertIn("no runway", err.getvalue())
        self.assertIn("work/tasks.jsonl", err.getvalue())
        self.assertIn("--site URL", err.getvalue())

    def test_a_foreign_or_symlinked_snapshot_leaves_out_only_the_runway(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            write_work(root, tasks_kind="graph-tasks")  # the tasks file opens with the other list's header
            (root / "elsewhere").mkdir()
            write_work(root / "elsewhere")
            linked = root / "linked"
            linked.mkdir()
            (linked / "work").symlink_to(root / "elsewhere" / "work")
            no_graph = root / "no-graph"
            write_work(no_graph)
            (no_graph / health.WORK_GRAPH).unlink()
            other_format = root / "other-format"
            write_work(other_format)
            path = other_format / health.WORK_GRAPH
            lines = path.read_text(encoding="utf-8").splitlines()
            path.write_text("\n".join([json.dumps(dict(json.loads(lines[0]), autoform_schema="autoform-work-nodes/v9"))]
                                      + lines[1:]) + "\n", encoding="utf-8")
            not_objects = root / "not-objects"
            write_work(not_objects)
            with (not_objects / health.WORK_TASKS).open("a", encoding="utf-8") as tasks:
                tasks.write('["af_' + "6" * 24 + '"]\n"prove"\n')
            for case in (root, linked, no_graph, other_format, not_objects):
                with self.subTest(case=case.name), contextlib.redirect_stderr(io.StringIO()) as err:
                    self.assertIsNone(health.read_checkout(case))
                    self.assertIn("no runway, the checkout's task snapshot could not be read", err.getvalue())

    def test_the_task_lists_come_from_the_checkout_unless_site_names_a_copy(self):
        cases = (([], None, health.CHECKOUT), (["--site", "https://example.org/atlas-lean"],
                                               "https://example.org/atlas-lean", health.CHECKOUT),
                 (["--site", ""], None, None))
        for argv, site, checkout in cases:
            with self.subTest(argv=argv), \
                    mock.patch.object(health, "fetch_snapshot", return_value=snapshot()) as fetch, \
                    contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(health.main(argv), 0)
                self.assertEqual(fetch.call_args.args[5:], (site, checkout))

    def test_a_live_read_takes_the_site_over_the_checkout(self):
        class Stop(Exception):
            pass

        class StopGitHub:
            def __init__(self, token):
                pass

            def rest(self, path, params=None):
                raise Stop  # the task lists were read just before

        for site_arg, read in (("https://example.org/atlas-lean", "read_site"), (None, "read_checkout")):
            with self.subTest(site=site_arg), mock.patch.object(health, "read_token", return_value="t"), \
                    mock.patch.object(health, "GitHub", StopGitHub), \
                    mock.patch.object(health, "read_site", return_value={"ready": []}) as from_site, \
                    mock.patch.object(health, "read_checkout", return_value={"ready": []}) as from_checkout, \
                    self.assertRaises(Stop):
                health.fetch_snapshot("x/y", 30, 24, 336, 0, site_arg, health.CHECKOUT)
            if read == "read_site":
                from_site.assert_called_once_with("https://example.org/atlas-lean")
                from_checkout.assert_not_called()
            else:
                from_checkout.assert_called_once_with(health.CHECKOUT)
                from_site.assert_not_called()

    def test_bad_numbers_and_times_are_refused_before_any_request(self):
        with mock.patch.object(health, "read_token", side_effect=AssertionError("network")), \
                contextlib.redirect_stderr(io.StringIO()):
            for argv in (["--window", "nan"], ["--baseline", "inf"], ["--history-days", "-3"], ["--history-days", "inf"],
                         ["--data", "saved.json", "--as-of", ""], ["--data", "saved.json", "--as-of", "soon"]):
                with self.subTest(argv=argv), self.assertRaises(SystemExit):
                    health.main(argv)

    def test_history_too_short_for_the_replays_is_refused_before_any_request(self):
        with mock.patch.object(health, "read_token", side_effect=AssertionError("network")), \
                contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            health.main(["--history-days", "16"])


def write_work(root: Path, tasks_kind: str = "tasks") -> None:
    """A work snapshot under *root*: work/tasks.jsonl (three items, two ready articles) and work/graph-tasks.jsonl
    (two nodes), each opening with its header."""
    (root / "work").mkdir(parents=True)
    header = {"schema": health.WORK_SCHEMA, "commit": "c" * 40, "commit_date": "2026-12-02T10:00:00Z"}
    items = [{"article_id": "af_" + "1" * 24, "phase": "formalize"}, {"article_id": "af_" + "2" * 24, "phase": "prove"},
             {"article_id": "af_" + "1" * 24, "phase": "prove"}]
    nodes = [{"node_id": "n1", "article_id": "af_" + "3" * 24}, {"node_id": "n2", "article_id": "af_" + "4" * 24}]
    for name, kind, schema, records in ((health.WORK_TASKS, tasks_kind, "autoform-work/v2", items),
                                        (health.WORK_GRAPH, "graph-tasks", "autoform-work-nodes/v1", nodes)):
        lines = [dict(header, kind=kind, autoform_schema=schema)] + records
        (root / name).write_text("".join(json.dumps(line) + "\n" for line in lines), encoding="utf-8")


def snapshot() -> dict:
    """Two pull requests merged in the baseline, one merged and one approved in the window, and one draft."""
    prs = [
        make_pr(1, at(100), commits=[commit("a1", 100)], state="MERGED", merged=at(90),
                events=[event("enqueue", 91, actor="q"), event("merged", 90), event("dequeue", 90, reason="merged")],
                reviews=[review("APPROVED", 95, "a1")], claims=["af_" + "1" * 24]),
        make_pr(2, at(60), commits=[commit("b1", 60)], state="MERGED", merged=at(50),
                events=[event("enqueue", 51, actor="q"), event("merged", 50), event("dequeue", 50, reason="merged")],
                reviews=[review("APPROVED", 55, "b1")], claims=["af_" + str(i % 10) * 24 for i in range(30)]),
        make_pr(3, at(20), commits=[commit("c1", 20)], state="MERGED", merged=at(2),
                events=[event("enqueue", 3, actor="q"), event("merged", 2), event("dequeue", 2, reason="merged")],
                reviews=[review("APPROVED", 10, "c1")], claims=["af_" + "3" * 24]),
        make_pr(4, at(30), commits=[commit("d1", 30)], reviews=[review("APPROVED", 25, "d1")]),
        make_pr(5, at(200), commits=[commit("e1", 200)], draft=True, mentions=["af_" + "5" * 24]),
    ]
    runs = [make_run(1, "a1", at(100), at(99)), make_run(2, "b1", at(60), at(59)),
            make_run(3, "c1", at(20), at(19)), make_run(4, "d1", at(30), at(29)), make_run(5, "e1", at(200), at(199))]
    checks = [{"name": name, "status": "COMPLETED", "conclusion": "SUCCESS", "started_at": at(29)}
              for name in health.REQUIRED_CHECKS]
    live = [{"number": 4, "is_draft": False, "mergeable": "MERGEABLE", "review_decision": "APPROVED", "in_queue": False,
             "head_oid": "d1", "checks": checks},
            {"number": 5, "is_draft": True, "mergeable": "MERGEABLE", "review_decision": None, "in_queue": False,
             "head_oid": "e1", "checks": []}]
    return {"schema": health.SNAPSHOT_SCHEMA, "repo": "example/repo", "fetched_at": health.iso(NOW),
            "prs_since": at(30 * 24), "ci_since": at(30 * 24), "required_checks": list(health.REQUIRED_CHECKS),
            "prs": prs, "open": {"fetched_at": health.iso(NOW), "prs": live, "merge_queue_entries": 0},
            "ci_runs": runs, "ci_jobs": [], "site": {"tasks_commit_date": at(5), "ready": ["af_" + "5" * 24],
                                                   "phases": {"proof": 1}, "nodes_to_expand": 2}}


class AnalysisTests(unittest.TestCase):
    def test_rates_depths_and_the_approved_backlog(self):
        result = health.analyse(snapshot())
        self.assertAlmostEqual(result["merged_per_hour"], 1 / 24)
        self.assertAlmostEqual(result["baseline_merged_per_hour"], 2 / 336)
        depth = {s["stage"]: s["depth"] for s in result["stages"]}
        self.assertEqual((depth["approved"], depth["draft"]), (1, 1))
        self.assertEqual(result["live"]["rebuilt_agrees"], 2)
        # Pull request 4's only CI run finished 29 hours ago, beyond preflight's freshness limit.
        self.assertEqual(result["unqueued"]["reasons"], {health.UNQUEUED_REASONS[4]: 1})
        self.assertEqual(result["stale_claims"]["no_push_7d"], 1)
        self.assertEqual(result["stale_claims"]["ready_tasks_named"], 1)
        # A task named by two drafts counts once.
        twice = snapshot()
        twice["prs"].append(make_pr(6, at(190), commits=[commit("f9", 190)], draft=True, mentions=["af_" + "5" * 24]))
        twice["ci_runs"].append(make_run(6, "f9", at(190), at(189)))
        twice["open"]["prs"].append(dict(twice["open"]["prs"][1], number=6, head_oid="f9"))
        self.assertEqual(health.analyse(twice)["stale_claims"]["ready_tasks_named"], 1)
        self.assertEqual(result["people"]["admissions"], [("q", 3)])

    def test_an_approval_of_an_earlier_head_is_not_an_approval_of_the_live_one(self):
        data = snapshot()
        data["prs"][3]["commits"].append(commit("d2", 1))
        data["ci_runs"].append(make_run(9, "d2", at(1), at(0.5)))
        data["open"]["prs"][0]["head_oid"] = "d2"
        result = health.analyse(data)
        depth = {s["stage"]: s["depth"] for s in result["stages"]}
        self.assertEqual((depth["approved"], depth["awaiting-review"]), (0, 1))
        self.assertEqual(result["unqueued"]["total"], 0)

    def test_ci_freshness_counts_from_the_runs_creation(self):
        data = snapshot()
        # Created 6.4 hours ago and finished 5.9 hours ago: preflight counts 6.4 hours, too old.
        data["ci_runs"][3] = make_run(4, "d1", at(6.4), at(5.9))
        self.assertEqual(health.analyse(data)["unqueued"]["reasons"], {health.UNQUEUED_REASONS[4]: 1})
        data["ci_runs"][3] = make_run(4, "d1", at(5.5), at(5.0))
        result = health.analyse(data)["unqueued"]
        self.assertEqual((result["reasons"], result["queueable"]), ({health.QUEUEABLE: 1}, 1))
        # Not yet worked out by GitHub, or stacked on another branch: not queueable either.
        data["open"]["prs"][0]["mergeable"] = "UNKNOWN"
        self.assertEqual(health.analyse(data)["unqueued"]["reasons"], {health.UNQUEUED_REASONS[5]: 1})
        data["prs"][3]["base_ref"] = "someone/base"
        self.assertEqual(health.analyse(data)["unqueued"]["reasons"], {health.UNQUEUED_REASONS[0]: 1})

    def test_what_the_snapshot_does_not_cover_is_refused_or_left_out(self):
        data = snapshot()
        self.assertIsNone(health.check_coverage(data, 24, 336, None))
        self.assertIn("after the snapshot", health.check_coverage(data, 24, 336, NOW + timedelta(days=1)))
        self.assertIn("before the snapshot's history", health.check_coverage(data, 24, 336, NOW - timedelta(days=20)))
        data["ci_since"] = at(18 * 24)  # replays from three days back reach before it
        history = health.analyse(data)["history"]
        self.assertEqual([h["covered"] for h in history], [False] * 5 + [True] * 2)
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "snap.json"
            path.write_text(json.dumps(data), encoding="utf-8")
            with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
                health.main(["--data", str(path), "--as-of", health.iso(NOW + timedelta(hours=1))])

    def test_an_earlier_instant_counts_no_result_that_came_after_it(self):
        data = snapshot()
        # A merge group created 60 hours before the snapshot fails 59 hours before it.
        data["ci_runs"].append(make_run(30, "z", at(60), at(59), conclusion="failure", event="merge_group"))
        self.assertEqual(health.analyse(data, as_of=NOW - timedelta(hours=59.5))["merge_groups"]["failed"], 0)
        self.assertEqual(health.analyse(data, as_of=NOW - timedelta(hours=58.5))["merge_groups"]["failed"], 1)

    def test_approved_and_not_queued_needs_ci_that_passed(self):
        data = snapshot()
        # Pull request 4's head: approved, but its build cancelled with a change request standing on it.
        data["prs"][3]["reviews"].append(review("CHANGES_REQUESTED", 24, "d1", author="github-actions"))
        data["open"]["prs"][0]["checks"][1] = dict(data["open"]["prs"][0]["checks"][1], conclusion="CANCELLED")
        result = health.analyse(data)
        self.assertEqual(result["unqueued"]["total"], 0)
        self.assertEqual({s["stage"]: s["depth"] for s in result["stages"]}["changes-requested"], 1)

    def test_as_of_needs_a_saved_snapshot_and_dump_data_a_live_run(self):
        with mock.patch.object(health, "read_token", side_effect=AssertionError("network")), \
                contextlib.redirect_stderr(io.StringIO()):
            with self.assertRaises(SystemExit):
                health.main(["--as-of", health.iso(NOW)])
            with self.assertRaises(SystemExit):
                health.main(["--data", "saved.json", "--dump-data", "copy.json"])

    def test_the_fixed_spans_start_no_earlier_than_the_snapshot_covers(self):
        data = snapshot()
        data["ci_since"] = at(16 * 24)
        result = health.analyse(data)
        covered_from = health.coverage_start(data)
        self.assertGreaterEqual(health.parse_dt(result["hourly"]["start"]), covered_from)
        self.assertGreaterEqual(health.parse_dt(result["approval_gaps"][0]["from"]), covered_from)

    def test_a_job_unfinished_at_the_instant_is_not_timed(self):
        data = snapshot()
        created = NOW.replace(hour=0, minute=0) - timedelta(days=1, minutes=10)  # 23:50 the day before yesterday
        data["ci_jobs"] = [{"run_id": 9, "event": "pull_request", "created_at": health.iso(created),
                            "conclusion": "success",
                            "jobs": [{"name": "build", "conclusion": "success", "created_at": health.iso(created),
                                      "started_at": health.iso(created),
                                      "completed_at": health.iso(created + timedelta(minutes=30))}]}]

        def timed(minutes_after):
            rows = health.analyse(data, as_of=created + timedelta(minutes=minutes_after))["ci"]["jobs"]
            return sum(row["pull_request.build"]["n"] for row in rows)
        self.assertEqual((timed(20), timed(40)), (0, 1))

    def test_time_to_merge_stops_at_yesterday(self):
        self.assertLess(health.analyse(snapshot())["latency"][-1]["day"], health.day(NOW))

    def test_a_cut_short_rollup_without_passing_ci_is_not_approved_and_unqueued(self):
        data = snapshot()
        data["prs"][3]["reviews"].append(review("CHANGES_REQUESTED", 24, "d1", author="github-actions"))
        data["ci_runs"][3] = make_run(4, "d1", at(30), at(29.9), conclusion="cancelled")
        data["open"]["prs"][0].update(checks=[], checks_complete=False)
        self.assertEqual(health.analyse(data)["unqueued"]["total"], 0)

    def test_a_cut_short_rollup_keeps_the_rebuilt_stage(self):
        data = snapshot()
        data["open"]["prs"][0].update(checks=[], checks_complete=False)  # no required check on the first page
        depth = {s["stage"]: s["depth"] for s in health.analyse(data)["stages"]}
        self.assertEqual((depth["approved"], depth["awaiting-CI"]), (1, 0))

    def test_an_earlier_instant_reads_no_ci_job_from_after_it(self):
        data = snapshot()

        def job(hours_before):
            created = at(hours_before)
            return {"run_id": hours_before, "event": "pull_request", "created_at": created, "conclusion": "success",
                    "jobs": [{"name": "build", "conclusion": "success", "created_at": created, "started_at": created,
                              "completed_at": at(hours_before - 0.2)}]}
        data["ci_jobs"] = [job(100), job(2)]
        result = health.analyse(data, as_of=NOW - timedelta(hours=57))
        self.assertEqual(result["ci"]["sampled_runs"], 1)
        self.assertIsNone(result["runway"])  # the ready list is as of the snapshot

    def test_a_live_run_is_checked_for_coverage_and_dumped_first(self):
        thin = dict(snapshot(), ci_since=at(10 * 24))  # too little CI history for the baseline
        with tempfile.TemporaryDirectory() as temp, \
                mock.patch.object(health, "fetch_snapshot", return_value=thin), \
                contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            dump = Path(temp) / "snap.json"
            try:
                health.main(["--dump-data", str(dump)])
            finally:
                self.assertTrue(dump.exists())

    def test_daily_charts_hold_whole_days_only(self):
        series = health.analyse(snapshot())["series_daily"]
        self.assertLess(series[-1]["day"], health.day(NOW))
        self.assertGreater(series[0]["day"], at(30 * 24)[:10])

    def test_the_live_state_describes_only_the_snapshots_own_instant(self):
        result = health.analyse(snapshot(), as_of=NOW - timedelta(minutes=5))
        self.assertEqual((result["unqueued"], result["stale_claims"], result["runway"]), (None, None, None))
        self.assertIsNotNone(health.analyse(snapshot())["unqueued"])

    def test_review_rounds_count_change_requests_up_to_the_merge(self):
        data = snapshot()
        before = health.analyse(data)["review_rounds"]["rounds"]
        data["prs"][0]["reviews"].append(review("CHANGES_REQUESTED", 1, "a1", author="late"))  # after it merged
        self.assertEqual(health.analyse(data)["review_rounds"]["rounds"], before)

    def test_the_gap_still_running_is_reported(self):
        gaps = health.analyse(snapshot())["approval_gaps"]
        # Approvals 95, 55, 25 and 10 hours before the snapshot: the first gap runs from the start of the 14 days,
        # the last is still running.
        self.assertEqual([(round(g["hours"]), g["ongoing"], g["from_period_start"]) for g in gaps],
                         [(241, False, True), (40, False, False), (30, False, False), (15, False, False),
                          (10, True, False)])
        page = pipeline_health_html.render(health.analyse(snapshot()))
        self.assertIn("has lasted at least 241.0 h, from before", page)
        self.assertIn("≥ 241.0 h", page)

    def test_merge_groups_are_counted_over_the_baseline_and_window_only(self):
        data = snapshot()
        data["ci_runs"] += [make_run(20, "x", at(400), at(399), conclusion="failure", event="merge_group"),
                            make_run(21, "y", at(30), at(29), conclusion="failure", event="merge_group"),
                            make_run(22, "w", at(20), at(14), conclusion="timed_out", event="merge_group")]
        groups = health.analyse(data)["merge_groups"]
        self.assertEqual((groups["runs"], groups["failed"]), (2, 2))  # a time-out fails as the CI charts count it
        self.assertEqual(sum(groups["fate"].values()), 2)

    def test_as_of_without_an_offset_is_utc(self):
        self.assertEqual(health.parse_instant("2026-12-01T12:00:00"), datetime(2026, 12, 1, 12, tzinfo=UTC))

    def test_the_stylesheet_is_balanced(self):
        self.assertEqual(pipeline_health_html.CSS.count("{"), pipeline_health_html.CSS.count("}"))

    def test_the_runway_counts_task_lines_but_not_batches_or_mass_changes(self):
        run = health.analyse(snapshot())["runway"]
        # Pull request 1 took one task 90 hours ago, 3 one today; 2 named thirty, so it is not counted.
        taken = {d: n for d, n in run["taken_by_day"].items() if n}
        self.assertEqual(taken, {health.day(NOW - timedelta(hours=90)): 1, health.day(NOW - timedelta(hours=2)): 1})
        self.assertEqual(len(run["taken_by_day"]), 15)
        # The pace counts the seven complete days before today: pull request 1 alone.
        self.assertAlmostEqual(run["taken_per_day_7d"], 1 / 7)
        self.assertAlmostEqual(run["runway_days"], 7.0)

    def test_a_replay_of_an_earlier_instant_ignores_the_live_state(self):
        result = health.analyse(snapshot(), as_of=NOW - timedelta(hours=57))
        self.assertIsNone(result["live"])
        depth = {s["stage"]: s["depth"] for s in result["stages"]}
        # Pull request 2: green since 59 hours before now, approved only at 55; and the draft.
        self.assertEqual((depth["awaiting-review"], depth["draft"], depth["approved"]), (1, 1, 0))

    def test_the_command_replays_a_snapshot_without_the_network(self):
        with tempfile.TemporaryDirectory() as temp:
            data, page = Path(temp) / "snap.json", Path(temp) / "health.html"
            data.write_text(json.dumps(snapshot()), encoding="utf-8")
            output = io.StringIO()
            with mock.patch("urllib.request.urlopen", side_effect=AssertionError("network")), \
                    mock.patch.object(health.GitHub, "_get_json", side_effect=AssertionError("network")), \
                    contextlib.redirect_stdout(output):
                self.assertEqual(health.main(["--data", str(data), "--json", "--html", str(page)]), 0)
            result = json.loads(output.getvalue())
            self.assertEqual(result["schema"], health.RESULT_SCHEMA)
            text = page.read_text(encoding="utf-8")
            self.assertIn("How is the pipeline doing?", text)
            self.assertNotIn("<script", text)
            # Two merges in the baseline are too few to judge: said plainly, not as a fall.
            self.assertIn("Not enough baseline to judge throughput", text)
            self.assertNotIn("Throughput is down", text)
            text_report = health.report(health.analyse(snapshot()))
            self.assertIn("not enough baseline data to judge throughput", text_report)
            self.assertNotIn("cause:", text_report)

    def test_the_page_renders_without_live_state_or_site(self):
        bare = dict(snapshot(), site=None)
        bare["open"] = {"fetched_at": at(100), "prs": [], "merge_queue_entries": 0}
        html_text = pipeline_health_html.render(health.analyse(bare))
        self.assertIn("Where pull requests wait", html_text)
        self.assertNotIn("runway of ready tasks", html_text)

    def test_the_page_names_the_task_lists_it_read(self):
        from_checkout = snapshot()
        from_checkout["site"] = dict(from_checkout["site"], tasks_commit="c" * 40)
        page = pipeline_health_html.render(health.analyse(from_checkout))
        self.assertIn("The task snapshot <code>work/tasks.jsonl</code> (from <code>main</code> at <code>" + "c" * 12,
                      page)
        self.assertIn("The published <code>tasks.json</code>", pipeline_health_html.render(health.analyse(snapshot())))

    def test_a_malformed_snapshot_commit_is_treated_as_absent(self):
        for bad in ("C" * 40, "c" * 39, "c" * 40 + "\n", 12345, None, ["c" * 40]):
            with self.subTest(commit=bad):
                data = snapshot()
                data["site"] = dict(data["site"], tasks_commit=bad, tasks_commit_date=bad)
                result = health.analyse(data)
                self.assertIsNone(result["runway"]["tasks_commit"])
                self.assertEqual(result["runway"]["tasks_commit_date"], bad if isinstance(bad, str) else None)
                self.assertIn("The published <code>tasks.json</code>", pipeline_health_html.render(result))
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            write_work(root)
            path = root / health.WORK_TASKS
            lines = path.read_text(encoding="utf-8").splitlines()
            header = dict(json.loads(lines[0]), commit={"not": "a commit"}, commit_date=["not", "a", "date"])
            path.write_text("\n".join([json.dumps(header)] + lines[1:]
                                      + [json.dumps({"article_id": ["af_" + "7" * 24], "phase": "prove"})]) + "\n",
                            encoding="utf-8")
            site = health.read_checkout(root)
            self.assertEqual((site["tasks_commit"], site["tasks_commit_date"]), (None, None))
            self.assertEqual(site["ready"], ["af_" + "1" * 24, "af_" + "2" * 24])  # a list is no article id


if __name__ == "__main__":
    unittest.main()
