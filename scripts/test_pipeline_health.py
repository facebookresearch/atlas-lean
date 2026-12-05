#!/usr/bin/env python3
"""Hermetic tests for scripts/pipeline_health.py and scripts/pipeline_health_html.py: no network."""

from __future__ import annotations

import contextlib
import http.client
import io
import json
import re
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


def make_run(run_id, sha, created, finished=None, conclusion="success", event="pull_request", prs=(), branch="x"):
    return {"id": run_id, "event": event, "status": "completed" if finished else "in_progress",
            "conclusion": conclusion if finished else None, "head_sha": sha, "head_branch": branch, "head_owner": "someone",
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

    def test_dismissals_are_matched_to_their_review_by_id(self):
        # One reviewer approves, then requests changes, on one commit; the second review is dismissed first.
        def node_review(review_id, state, hours_before):
            return {"__typename": "PullRequestReview", "id": review_id, "state": state, "submittedAt": at(hours_before),
                    "author": {"login": "r"}, "commit": {"oid": "x1"}}

        def dismissal(review_id, previous, hours_before):
            return {"__typename": "ReviewDismissedEvent", "createdAt": at(hours_before), "previousReviewState": previous,
                    "review": {"id": review_id, "author": {"login": "r"}, "commit": {"oid": "x1"}}}
        node = {"number": 9, "createdAt": at(10), "state": "OPEN", "timelineItems": {"nodes": [
            node_review("R1", "DISMISSED", 9), node_review("R2", "DISMISSED", 8),
            dismissal("R2", "CHANGES_REQUESTED", 7), dismissal("R1", "APPROVED", 6)]}}
        reviews = [(r["state"], r["at"], r["dismissed_at"]) for r in health.normalize_pr(node)["reviews"]]
        self.assertEqual(reviews, [("APPROVED", at(9), at(6)), ("CHANGES_REQUESTED", at(8), at(7))])

    def test_another_branchs_run_on_a_shared_commit_does_not_move_the_head_back(self):
        pr = make_pr(19, at(10), commits=[commit("x1", 10), commit("y1", 5)])
        mine = [make_run(1, "x1", at(10), at(9.5), prs=[19]), make_run(2, "y1", at(5), at(4.5), prs=[19])]
        theirs = dict(make_run(3, "x1", at(3), at(2.5)), head_branch="elsewhere", head_owner="other")
        runs = health.runs_by_pull_request([pr], mine + [theirs])[19]
        self.assertEqual([run["own"] for run in runs], [True, True, False])
        life = health.Lifecycle(pr, runs, NOW - timedelta(days=30))
        self.assertEqual(life.head_at(NOW)[0], "y1")
        self.assertEqual(spells_of(pr, runs)[-1], ("awaiting-review", 4.5, None))

    def test_a_reopen_does_not_rewrite_the_close_before_it(self):
        data = snapshot()
        data["prs"].append(make_pr(8, at(80), commits=[commit("h1", 80)],
                                   events=[event("closed", 70), event("reopened", 20)]))
        data["ci_runs"].append(make_run(8, "h1", at(80), at(79)))
        between = health.analyse(data, window_hours=24, baseline_hours=24 * 14, as_of=NOW - timedelta(hours=40))
        after = health.analyse(data)
        self.assertEqual(between["open_prs"], health.analyse(snapshot(), as_of=NOW - timedelta(hours=40))["open_prs"])
        self.assertEqual(after["open_prs"] - health.analyse(snapshot())["open_prs"], 1)
        closed_day = health.day(NOW - timedelta(hours=70))

        def closes_on_that_day(result):
            return sum(r["closed_unmerged"] for r in result["series_daily"] if r["day"] == closed_day)
        # As of an instant between the close and the reopen, the close counts; once the reopen has undone it,
        # it does not.
        self.assertEqual((closes_on_that_day(between), closes_on_that_day(after)), (1, 0))
        self.assertGreater(health.analyse(data, as_of=NOW - timedelta(hours=60))["closed_unmerged_per_hour"], 0)
        self.assertEqual(health.analyse(data)["closed_unmerged_per_hour"], 0)
        # Closed and reopened within the window (to re-run CI, say): no departure by the end of it.
        quick = snapshot()
        quick["prs"].append(make_pr(10, at(30), commits=[commit("q9", 30)],
                                    events=[event("closed", 10), event("reopened", 9.99)]))
        quick["ci_runs"].append(make_run(10, "q9", at(30), at(29)))
        self.assertEqual(health.analyse(quick)["closed_unmerged_per_hour"], 0)
        self.assertGreater(health.analyse(quick, as_of=NOW - timedelta(hours=9.995))["closed_unmerged_per_hour"], 0)

    def test_closes_in_the_same_second_one_reopened_later(self):
        data = snapshot()
        data["prs"] += [make_pr(11, at(80), commits=[commit("p1", 80)], state="CLOSED", closed=at(50),
                                events=[event("closed", 50)]),
                        make_pr(12, at(80), commits=[commit("p2", 80)], events=[event("closed", 50), event("reopened", 40)])]
        data["ci_runs"] += [make_run(11, "p1", at(80), at(79)), make_run(12, "p2", at(80), at(79))]
        result = health.analyse(data, as_of=NOW - timedelta(hours=45))
        self.assertAlmostEqual(result["closed_unmerged_per_hour"], 2 / 24)
        self.assertAlmostEqual(health.analyse(data, as_of=NOW - timedelta(hours=35))["closed_unmerged_per_hour"], 1 / 24)

    def test_a_merge_is_final_whatever_closed_event_comes_with_it(self):
        result = health.analyse(snapshot())
        everyone = {row["author"]: row for row in result["people"]["submissions"]}["someone"]
        self.assertEqual((everyone["merged"], everyone["closed"]), (3, 0))  # all opened in the week
        self.assertEqual((result["closed_unmerged_per_hour"], result["baseline_closed_unmerged_per_hour"]), (0, 0))
        self.assertEqual(sum(r["closed_unmerged"] for r in result["series_daily"]), 0)
        life = health.Lifecycle(snapshot()["prs"][0], [], NOW - timedelta(days=30))
        self.assertEqual((life.state_at(NOW), life.closes()), ("merged", []))

    def test_codex_change_requests_follow_contributing(self):
        codex = "github-actions"
        # A Codex change request on h1; the author pushes h2; a person approves h2 after it.
        pr = make_pr(20, at(10), commits=[commit("h1", 10), commit("h2", 5)],
                     reviews=[review("CHANGES_REQUESTED", 9, "h1", author=codex), review("APPROVED", 3, "h2")])
        runs = [make_run(1, "h1", at(10), at(9.5)), make_run(2, "h2", at(5), at(4.5))]
        life = health.Lifecycle(pr, runs, NOW - timedelta(days=30))
        self.assertTrue(life.codex_addressed("h2", NOW))
        self.assertEqual(life.stage_at(NOW)[0], "approved")
        self.assertEqual(life.stage_at(NOW - timedelta(hours=4))[0], "awaiting-review")  # before the approval
        # Another reviewer's change request on an earlier head still holds the head.
        other = make_pr(21, at(10), commits=[commit("h1", 10), commit("h2", 5)],
                        reviews=[review("CHANGES_REQUESTED", 9, "h1", author="r2"), review("APPROVED", 3, "h2")])
        self.assertEqual(health.Lifecycle(other, runs, NOW - timedelta(days=30)).stage_at(NOW)[0], "awaiting-review")
        # Dismissed at the exact head, a Codex change request still blocks that head.
        dismissed = make_pr(22, at(10), commits=[commit("h1", 10)],
                            reviews=[review("CHANGES_REQUESTED", 9, "h1", author=codex, dismissed=8)])
        self.assertEqual(health.Lifecycle(dismissed, runs[:1], NOW - timedelta(days=30)).stage_at(NOW)[0],
                         "changes-requested")
        # Dismissed once h2 is the head, a Codex change request on h1 no longer blocks.
        later = make_pr(23, at(10), commits=[commit("h1", 10), commit("h2", 5)],
                        reviews=[review("CHANGES_REQUESTED", 9, "h1", author=codex, dismissed=4)])
        life = health.Lifecycle(later, runs, NOW - timedelta(days=30))
        self.assertEqual((life.stage_at(NOW - timedelta(hours=4.2))[0], life.stage_at(NOW)[0]),
                         ("awaiting-review", "awaiting-review"))
        self.assertEqual(life.review_state("h2", NOW), None)
        self.assertFalse(life.codex_addressed("h2", NOW))
        # One dismissed at its exact head stands whatever Codex reviews afterwards.
        stacked = make_pr(24, at(10), commits=[commit("h1", 10), commit("h2", 6), commit("h3", 3)],
                          reviews=[review("CHANGES_REQUESTED", 9, "h1", author=codex, dismissed=8),
                                   review("CHANGES_REQUESTED", 5, "h2", author=codex, dismissed=2)])
        runs3 = runs + [make_run(3, "h3", at(3), at(2.5))]
        life = health.Lifecycle(stacked, [dict(r, head_sha=s) for r, s in zip(runs3, ("h1", "h2", "h3"))],
                                NOW - timedelta(days=30))
        self.assertEqual(life.review_state("h3", NOW), "stale-changes")

    def test_finish_times_keep_observed_successes_and_take_failures_from_their_jobs(self):
        long_success = make_run(1, "s1", at(20), at(11))  # nine hours, runner waits included
        self.assertEqual(health.finished_at(long_success), health.parse_dt(at(11)))
        moved = make_run(2, "f1", at(20), at(2), conclusion="failure")
        self.assertTrue(health.finish_estimated(moved))
        self.assertEqual(health.finished_at(moved), health.parse_dt(at(13)))
        evidenced = dict(moved, completed_at=at(19.5))
        self.assertFalse(health.finish_estimated(evidenced))
        self.assertEqual(health.finished_at(evidenced), health.parse_dt(at(19.5)))
        # Which failed runs have their jobs read: one updated at its pull request's close, or too late.
        pr = make_pr(30, at(30), commits=[commit("f2", 30)], state="CLOSED", closed=at(3))
        at_close = dict(make_run(3, "f2", at(6), at(3), conclusion="failure"), head_branch="topic-30")
        quick = dict(make_run(4, "f3", at(4), at(3.9), conclusion="failure"), head_branch="topic-30")
        self.assertEqual([run["id"] for run in health.needs_completion([at_close, quick, moved, long_success], [pr])],
                         [3, 2])

        class FakeGitHub:
            def rest(self, path, params):
                return {"total_count": 2, "jobs": [{"completed_at": at(5.8)}, {"completed_at": at(5.6)}]}
        self.assertEqual(health.fetch_completions(FakeGitHub(), "x/y", [at_close]), 1)
        self.assertEqual(at_close["completed_at"], at(5.6))

        class Truncated:
            def rest(self, path, params):  # three jobs, two returned: the last completion is not observed
                return {"total_count": 3, "jobs": [{"completed_at": at(5.8)}, {"completed_at": at(5.6)}]}
        fresh = dict(make_run(5, "f4", at(6), at(3), conclusion="failure"), head_branch="topic-30")
        self.assertEqual((health.fetch_completions(Truncated(), "x/y", [fresh]), "completed_at" in fresh), (0, False))

    def test_a_deleted_forks_close_flags_its_own_run_and_says_nothing_of_another_ones(self):
        gone = dict(make_pr(56, at(30), commits=[commit("z1", 30)], state="CLOSED", closed=at(12),
                            events=[event("closed", 12)]), head_owner=None, head_ref="main")
        theirs = dict(make_run(1, "z2", at(14), at(12), conclusion="failure", branch="main"), head_owner=None)
        own = dict(make_run(2, "z1", at(13), at(12), conclusion="failure", branch="main"), head_owner=None)
        self.assertEqual([run["id"] for run in health.needs_completion([theirs, own], [gone])], [2])

    def test_a_failed_run_updated_at_an_earlier_close_has_its_jobs_read(self):
        # Closed at 12 h, reopened at 11 h, merged at 2 h: the run's update was moved to the first close.
        pr = make_pr(35, at(30), commits=[commit("r1", 30)], state="MERGED", merged=at(2),
                     events=[event("closed", 12), event("reopened", 11), event("merged", 2), event("closed", 2)])
        moved = dict(make_run(1, "r1", at(14), at(12), conclusion="failure"), head_branch="topic-35")
        edge = dict(make_run(2, "r1", health.iso(NOW - timedelta(hours=12, minutes=20)), at(12), conclusion="failure"),
                    head_branch="topic-35")  # exactly twenty minutes: at least twenty
        quick = dict(make_run(3, "r1", health.iso(NOW - timedelta(hours=12, minutes=19)), at(12), conclusion="failure"),
                     head_branch="topic-35")
        self.assertEqual([run["id"] for run in health.needs_completion([moved, edge, quick], [pr])], [1, 2])

    def test_a_closed_pull_requests_unlisted_runs_on_its_branch_are_its_pushes(self):
        pr = make_pr(31, at(10), commits=[commit("h1", 10), commit("h2", 5)], state="MERGED", merged=at(2),
                     events=[event("merged", 2), event("closed", 2)])
        runs = [make_run(1, "h1", at(10), at(9.5), branch="topic-31"), make_run(2, "h2", at(5), at(4.5), branch="topic-31"),
                make_run(3, "h2", at(1), at(0.5), branch="topic-31")]  # after the merge: no push of this one
        matched = health.runs_by_pull_request([pr], runs)[31]
        self.assertEqual([run["own"] for run in matched], [True, True, False])
        life = health.Lifecycle(pr, matched, NOW - timedelta(days=30))
        self.assertEqual(life.head_at(NOW - timedelta(hours=3))[0], "h2")
        self.assertEqual([(s, round(health.hours(NOW - a))) for s, a, _ in life.spells(NOW) if s == "awaiting-CI"],
                         [("awaiting-CI", 10), ("awaiting-CI", 5)])

    def test_a_run_on_the_branch_while_the_pull_request_was_closed_is_no_push(self):
        pr = make_pr(32, at(20), commits=[commit("g1", 20), commit("g2", 10), commit("g3", 4)],
                     events=[event("closed", 15), event("reopened", 5)])
        runs = [make_run(1, "g1", at(20), at(19.5), branch="topic-32"),
                make_run(2, "g2", at(10), at(9.5), branch="topic-32")]  # created while it was closed
        matched = health.runs_by_pull_request([pr], runs)[32]
        self.assertEqual([run["own"] for run in matched], [True, False])
        self.assertEqual(health.Lifecycle(pr, matched, NOW - timedelta(days=30)).head_at(NOW)[0], "g1")
        # Once reopened, a run on its branch is its push again.
        runs.append(make_run(3, "g3", at(4), at(3.5), branch="topic-32"))
        matched = health.runs_by_pull_request([pr], runs)[32]
        self.assertEqual([run["own"] for run in matched], [True, False, True])
        self.assertEqual(health.Lifecycle(pr, matched, NOW - timedelta(days=30)).head_at(NOW)[0], "g3")

    def test_a_run_on_this_branch_is_its_push_whoever_else_holds_the_commit(self):
        mine = make_pr(33, at(10), commits=[commit("m1", 10)])
        other = make_pr(34, at(20), commits=[commit("x5", 20)])  # the commit, rewritten away from mine since
        run = make_run(1, "x5", at(3), at(2.5), branch="topic-33")
        matched = health.runs_by_pull_request([mine, other], [run])
        self.assertEqual(([r["own"] for r in matched[33]], [r["own"] for r in matched[34]]), ([True], [False]))
        self.assertEqual(health.Lifecycle(mine, matched[33], NOW - timedelta(days=30)).head_at(NOW)[0], "x5")

    def test_a_run_two_deleted_forks_could_claim_moves_neither_head(self):
        first = dict(make_pr(58, at(20), commits=[commit("S", 20), commit("T", 10)]), head_owner=None, head_ref="main")
        second = dict(make_pr(59, at(15), commits=[commit("S", 20)]), head_owner=None, head_ref="main")
        runs = [dict(make_run(1, "S", at(20), at(19.5), branch="main"), head_owner=None),
                dict(make_run(2, "T", at(10), at(9.5), branch="main"), head_owner=None),
                dict(make_run(3, "S", at(5), at(4.5), branch="main"), head_owner=None)]  # the second fork's CI
        matched = health.runs_by_pull_request([first, second], runs)
        self.assertEqual([r["own"] for r in matched[58]], [True, True, False])
        self.assertEqual(health.Lifecycle(first, matched[58], NOW - timedelta(days=30)).head_at(NOW)[0], "T")

    def test_a_run_on_the_branch_before_the_pull_request_opened_is_no_push(self):
        pr = make_pr(55, at(10), commits=[commit("v1", 10)])
        early = make_run(1, "w0", health.iso(NOW - timedelta(hours=10, minutes=4)), at(9.9), branch="topic-55")
        self.assertEqual(health.runs_by_pull_request([pr], [early]), {})

    def test_a_deleted_forks_branch_name_alone_makes_no_push(self):
        first = dict(make_pr(51, at(20), commits=[commit("p1", 20)]), head_owner=None, head_ref="main")
        second = dict(make_pr(52, at(10), commits=[commit("q1", 10)]), head_owner=None, head_ref="main")
        run = dict(make_run(3, "p2", at(5), at(4.5), branch="main"), head_owner=None)
        self.assertEqual(health.runs_by_pull_request([first, second], [run]), {})
        # Its own pushes, with its own commits, are still its pushes.
        gone = dict(make_pr(57, at(20), commits=[commit("p1", 20), commit("p2", 8)]), head_owner=None, head_ref="main")
        runs = [dict(make_run(1, "p1", at(20), at(19.5), branch="main"), head_owner=None),
                dict(make_run(2, "p2", at(8), at(7.5), branch="main"), head_owner=None)]
        matched = health.runs_by_pull_request([gone], runs)[57]
        self.assertEqual([r["own"] for r in matched], [True, True])
        self.assertEqual(health.Lifecycle(gone, matched, NOW - timedelta(days=30)).head_at(NOW)[0], "p2")

    def test_a_commit_shared_by_stacked_pull_requests_goes_to_the_branch_that_ran_it(self):
        base = make_pr(53, at(20), commits=[commit("s1", 20)])
        top = make_pr(54, at(15), commits=[commit("s1", 20), commit("s2", 15)])
        matched = health.runs_by_pull_request([base, top], [make_run(1, "s1", at(14), at(13.5), branch="topic-54")])
        self.assertEqual({n: [r["own"] for r in runs] for n, runs in matched.items()}, {54: [True]})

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
        # Departures exactly at the horizon have left by then: 19 of 20 leave at two hours.
        surviving, at_risk = health.survival_at([2.0] * 19, [3.0], 2.0)
        self.assertAlmostEqual(surviving, 0.05)
        self.assertEqual(at_risk, 20)
        # Follow-up ends before the horizon, a completion and a censoring tied last: no survival is extrapolated.
        self.assertEqual(health.survival_at([1, 1.5], [1.5], 3), (None, 0))
        # Everyone left before the horizon: none survive, whatever the follow-up.
        self.assertEqual(health.survival_at([1, 1.5], [], 3), (0.0, 0))

    def test_one_whole_net_arrival_is_one(self):
        # Four in and three out over 24 hours, at a baseline departure an hour: an hour of added work.
        stage = self.stage("awaiting-review", entered_per_hour=4 / 24, left_per_hour=3 / 24, entered_count=4,
                           left_count=3, baseline_left_per_hour=1.0, stall_horizon_surviving=0.0)
        found = self.result(stage)["anomalies"]
        self.assertEqual([(a["stage"], a["filling"], a["stalled"]) for a in found], [("awaiting-review", True, False)])
        self.assertAlmostEqual(found[0]["added_drain_hours"], 1.0)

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

    def test_bad_numbers_and_times_are_refused_before_any_request(self):
        with mock.patch.object(health, "read_token", side_effect=AssertionError("network")), \
                contextlib.redirect_stderr(io.StringIO()):
            for argv in (["--window", "nan"], ["--baseline", "inf"], ["--history-days", "-3"], ["--history-days", "inf"],
                         ["--data", "saved.json", "--as-of", ""], ["--data", "saved.json", "--as-of", "soon"]):
                with self.subTest(argv=argv), self.assertRaises(SystemExit):
                    health.main(argv)

    def test_an_over_cap_minute_is_passed_on_whole_and_a_short_listing_is_a_gap(self):
        start = datetime(2026, 11, 1, tzinfo=UTC)

        class Crowded:
            def graphql(self, query, variables):
                return {"search": {"issueCount": 1500}}  # every piece, however small
        gaps = []
        with contextlib.redirect_stderr(io.StringIO()):
            windows = health.search_windows(Crowded(), "repo:x is:pr", start, start + timedelta(minutes=4))
        # Split down to minutes, each with its whole count: fetch_window records what a read cannot reach.
        self.assertTrue(windows and all(hi - lo <= timedelta(minutes=1) and n == 1500 for lo, hi, n in windows))

        class ShortListing:
            rest_calls = 0

            def rest(self, path, params):
                runs = [{"id": params["page"] * 100 + i, "created_at": health.iso(start)} for i in range(100)]
                return {"total_count": 250, "workflow_runs": runs if params["page"] == 1 else []}
        gaps = []
        with contextlib.redirect_stderr(io.StringIO()):
            runs = health.fetch_ci_runs(ShortListing(), "x/y", start, start + timedelta(minutes=30), gaps)
        self.assertEqual(len(runs), 100)
        self.assertEqual([(g["what"], g["expected"], g["read"]) for g in gaps], [("CI runs", 250, 100)])
        self.assertEqual((gaps[0]["to"], "query" in gaps[0]), (health.iso(start + timedelta(minutes=30, hours=7)), False))

    def test_a_pull_request_gap_covers_the_activity_it_may_hide(self):
        start, now, since = datetime(2026, 11, 1, tzinfo=UTC), datetime(2026, 12, 1, tzinfo=UTC), datetime(2026, 11, 5,
                                                                                                         tzinfo=UTC)

        class Short:
            graphql_cost = 0

            def graphql(self, query, variables):
                low, high = (health.parse_dt(x) for x in variables["q"].split("created:")[1].split(".."))
                if "issueCount" in query:  # wide windows split; the first week holds 3 pull requests
                    wide = high - low > timedelta(days=8)
                    first_week = low < start + timedelta(days=7)
                    return {"search": {"issueCount": 950 if wide else 3 if first_week and "is:open" not in
                                       variables["q"] else 0}}
                node = {"number": 1, "id": "P1", "createdAt": health.iso(start), "state": "MERGED",
                        "timelineItems": {"pageInfo": {"hasNextPage": False}, "nodes": []}}
                return {"search": {"pageInfo": {"hasNextPage": False}, "nodes": [node]}}
        gaps = []
        with contextlib.redirect_stderr(io.StringIO()):
            found = health.fetch_prs(Short(), "x/y", since, now, start, gaps)
        self.assertEqual(list(found), [1])
        # Each short window's gap reaches from the start of the history to the end of the read, and keeps the
        # window it was searched in.
        self.assertTrue(gaps)
        self.assertEqual({(g["from"], g["to"], g["search"]) for g in gaps},
                         {(health.iso(since), health.iso(now), "recent")})
        self.assertTrue(all(health.parse_dt(g["created_from"]) < health.parse_dt(g["created_to"]) for g in gaps))

    @staticmethod
    def read_live(open_count, recent_count, open_nodes, recent_nodes, by_number, recent_recount=None,
                  end_recount=None, unread_created=60):
        """fetch_snapshot against a fake GitHub: the two searches' counts and results, and what a read by number
        returns for each number (None for a null node, created `unread_created` days ago in the live list).
        `recent_recount` answers the recent search's counts after the first; `end_recount`, if given, the counts
        taken once the read is over."""
        nodes = {node["number"]: node for node in [*open_nodes, *recent_nodes, *filter(None, by_number.values())]}
        created = health.iso(datetime.now(UTC) - timedelta(days=unread_created))
        live = [{"number": n, "createdAt": nodes[n]["createdAt"] if n in nodes else created, "isDraft": False,
                 "mergeable": "MERGEABLE", "mergeQueueEntry": None,
                 "commits": {"nodes": [{"commit": {"oid": f"c{n}", "statusCheckRollup": None}}]}}
                for n in sorted({node["number"] for node in open_nodes + recent_nodes if node["state"] == "OPEN"}
                                | set(by_number))]

        counted = []

        class FakeGitHub:
            graphql_cost = rest_calls = 0

            def __init__(self, token):
                pass

            def rest(self, path, params=None):
                if path == "repos/x/y":
                    return {"created_at": "2025-01-01T00:00:00Z"}
                if path.endswith("/runs"):
                    return {"total_count": 0, "workflow_runs": []}
                raise RuntimeError("no rules")

            def graphql(self, query, variables):
                if "pullRequests(states: OPEN" in query:
                    return {"repository": {"mergeQueue": {"entries": {"totalCount": 0}}, "pullRequests": {
                        "pageInfo": {"hasNextPage": False, "endCursor": None}, "nodes": live}}}
                is_open = "is:open" in variables.get("q", "")
                if "issueCount" in query:
                    if not is_open and recent_recount is not None:
                        counted.append(1)
                        return {"search": {"issueCount": recent_count if len(counted) == 1 else recent_recount}}
                    return {"search": {"issueCount": open_count if is_open else recent_count}}
                if "search(" in query:
                    return {"search": {"pageInfo": {"hasNextPage": False, "endCursor": None},
                                       "nodes": open_nodes if is_open else recent_nodes}}
                asked = [int(n) for n in re.findall(r"pullRequest\(number: (\d+)\)", query)]
                return {"repository": {f"p{n}": by_number.get(n) for n in asked}}
        end = (mock.patch.object(health, "recount", return_value=end_recount) if end_recount is not None
               else contextlib.nullcontext())
        with mock.patch.object(health, "read_token", return_value="t"), end, \
                mock.patch.object(health, "GitHub", FakeGitHub), contextlib.redirect_stderr(io.StringIO()):
            return health.fetch_snapshot("x/y", 30, 24, 336, 0, None)

    @staticmethod
    def node(number, created_days_ago, updated_days_ago, state="OPEN"):
        real_now = datetime.now(UTC)
        return {"id": f"P{number}", "number": number, "title": "t", "state": state, "isDraft": False,
                "createdAt": health.iso(real_now - timedelta(days=created_days_ago)),
                "updatedAt": health.iso(real_now - timedelta(days=updated_days_ago)),
                "closedAt": None, "mergedAt": None, "author": {"login": "a"}, "baseRefName": "main",
                "headRefName": f"b{number}", "headRepositoryOwner": {"login": "a"}, "headRefOid": f"c{number}",
                "body": "", "timelineItems": {"pageInfo": {"hasNextPage": False, "endCursor": None}, "nodes": []}}

    def test_an_old_open_pull_request_the_search_missed_heals_its_gap_once_read_by_number(self):
        old = self.node(7, 60, 40)
        data = self.read_live(1, 0, [], [], {7: old})
        self.assertEqual(([pr["number"] for pr in data["prs"]], data["gaps"]), ([7], []))

    def test_an_old_open_pull_request_that_cannot_be_read_keeps_its_gap(self):
        data = self.read_live(1, 0, [], [], {7: None})
        self.assertEqual([pr["number"] for pr in data["prs"]], [])
        # The open search's window stays short, and #7 is unread: the two may be the same pull request.
        self.assertEqual([(g["what"], g.get("search"), g["expected"], g["read"], g.get("unread")) for g in data["gaps"]],
                         [("pull requests", "open", 1, 0, None), ("open pull requests", None, 1, 0, [7])])

    def test_an_open_pull_request_no_search_counted_and_none_could_read_is_a_gap(self):
        # Newly opened two days ago, in no search index yet, and its read by number comes back empty.
        real_now = datetime.now(UTC)
        data = self.read_live(0, 0, [], [], {7: None}, unread_created=2)
        self.assertEqual([(g["what"], g["unread"]) for g in data["gaps"]], [("open pull requests", [7])])
        self.assertAlmostEqual((real_now - health.parse_dt(data["gaps"][0]["from"])).total_seconds(), 2 * 86400,
                               delta=600)  # from its creation, not from the start of the history

    def test_an_unread_pull_request_withholds_only_the_periods_it_could_touch(self):
        unread = {"what": "open pull requests", "from": health.iso(NOW - timedelta(days=2)), "to": health.iso(NOW),
                  "expected": 1, "read": 0, "unread": [7]}
        result = health.analyse(dict(snapshot(), gaps=[unread]))
        self.assertIn("  no diagnosis: the snapshot is incomplete: 1 open pull request could not be read\n",
                      health.report(result) + "\n")
        self.assertEqual((result["cause"]["kind"], result["gaps_summary"]),
                         ("incomplete_data", "the snapshot is incomplete: 1 open pull request could not be read"))
        replays = {entry["as_of"]: entry["cause"]["kind"] for entry in result["history"] if entry["covered"]}
        self.assertTrue(replays)
        for as_of, kind in replays.items():
            before = health.parse_dt(as_of) <= NOW - timedelta(days=2)
            self.assertEqual(kind == "incomplete_data", not before, as_of)

    def test_unread_open_pull_requests_and_short_windows_are_reported_apart(self):
        # The open search counts #7, unreadable; the recent search counts #9 and #10 in the same creation range and
        # returns neither; both are read by number. The open window stays short, #7 is unread, and nothing is
        # negative.
        young9, young10 = self.node(9, 2, 1), self.node(10, 1, 1)
        data = self.read_live(1, 2, [], [], {7: None, 9: young9, 10: young10})
        self.assertEqual([(g["what"], g.get("search"), g["expected"] - g["read"]) for g in data["gaps"]],
                         [("pull requests", "open", 1), ("open pull requests", None, 1)])
        self.assertEqual(health.gap_text(data["gaps"]),
                         "the snapshot is incomplete: 1 open pull request could not be read and pull-request searches "
                         "came up 1 short (some may be those same pull requests)")
        # A short CI listing cannot hold that pull request: it is given on its own.
        runs = {"what": "CI runs", "from": "x", "to": "y", "expected": 1000, "read": 998}
        self.assertEqual(health.gap_text(data["gaps"] + [runs]),
                         "the snapshot is incomplete: 1 open pull request could not be read, pull-request searches "
                         "came up 1 short (some may be those same pull requests) and CI run listings came up 2 short")
        self.assertEqual(health.gap_text([data["gaps"][1], runs]),
                         "the snapshot is incomplete: 1 open pull request could not be read and CI run listings came up "
                         "2 short")

    def test_an_unread_pull_request_fills_neither_search(self):
        # #7, open and idle for forty days, is counted by the open search and unreadable; #8, merged yesterday, is
        # counted by the recent search; neither search returns its row. Two are missing: both windows stay short.
        data = self.read_live(1, 1, [], [], {7: None}, unread_created=60)
        self.assertEqual(sorted((g["what"], g.get("search") or "") for g in data["gaps"]),
                         [("open pull requests", ""), ("pull requests", "open"), ("pull requests", "recent")])

    def test_a_recent_open_pull_request_cannot_fill_the_open_searchs_window(self):
        # The open search still counts #6, merged minutes before the read; the open list holds only #9, opened two
        # days ago, which that search can never count.
        data = self.read_live(1, 0, [], [], {9: self.node(9, 2, 1)})
        self.assertEqual([(g["search"], g["expected"], g["read"]) for g in data["gaps"]], [("open", 1, 0)])

    def test_what_the_open_search_returned_fills_its_window(self):
        # The open search counts #5 and #6. #5, touched a minute before the read, is still counted and returned by
        # the lagging index; #6, touched after the counts, is read by number. Nothing is missing.
        real_now = datetime.now(UTC)
        lagged = dict(self.node(5, 60, 40), updatedAt=health.iso(real_now - timedelta(minutes=1)))
        moved = dict(self.node(6, 60, 40), updatedAt=health.iso(real_now + timedelta(seconds=30)))
        self.assertEqual(self.read_live(2, 0, [lagged], [], {6: moved})["gaps"], [])

    def test_a_pull_request_the_open_search_returned_counts_though_it_left_the_open_list(self):
        # The open search counts #5 and #6 and returns #5, closed since the open list was read; #6 is read by number.
        closed = self.node(5, 60, 40, state="CLOSED")
        self.assertEqual(self.read_live(2, 0, [closed], [], {6: self.node(6, 60, 40)})["gaps"], [])

    def test_an_unread_recent_pull_request_fills_no_window_of_the_open_search(self):
        # The open search still counts #6, merged minutes before the read; #7, opened two days ago and unreadable, is
        # missing on its own and cannot stand in for #6.
        data = self.read_live(1, 0, [], [], {7: None}, unread_created=2)
        self.assertEqual([(g["what"], g.get("search")) for g in data["gaps"]],
                         [("pull requests", "open"), ("open pull requests", None)])

    def test_a_touch_just_before_the_read_fills_no_window_of_the_open_search(self):
        # #9, old, was touched a minute before the read and counted by the recent search; the open search's count is
        # a pull request closed just before the open list was read, which no read returns. #9 cannot stand in for
        # it: the window keeps its gap.
        real_now = datetime.now(UTC)
        touched = dict(self.node(9, 60, 5), updatedAt=health.iso(real_now - timedelta(minutes=1)))
        gaps = self.read_live(1, 1, [], [touched], {})["gaps"]
        self.assertEqual([(g["search"], g["expected"], g["read"]) for g in gaps], [("open", 1, 0)])
        # The cost: a stale one touched a minute before the read, which a lagging index still counts as untouched,
        # and read by number, leaves the same gap though nothing is missing; that only withholds a diagnosis.
        lagged = dict(self.node(5, 60, 40), updatedAt=health.iso(real_now - timedelta(minutes=1)))
        gaps = self.read_live(1, 0, [], [], {5: lagged})["gaps"]
        self.assertEqual([(g["search"], g["expected"], g["read"]) for g in gaps], [("open", 1, 0)])

    def test_an_unread_pull_request_a_search_counted_is_reported_as_a_possible_overlap(self):
        # #7, opened two days ago, is counted by the recent search, returned by neither, and unreadable by number:
        # which search counted it cannot be told, so the report says the two may be the same.
        data = self.read_live(0, 1, [], [], {7: None}, unread_created=2)
        self.assertEqual([(g["what"], g["expected"] - g["read"]) for g in data["gaps"]],
                         [("pull requests", 1), ("open pull requests", 1)])
        self.assertTrue(health.gap_text(data["gaps"]).endswith("(some may be those same pull requests)"))

    def test_an_open_search_count_the_open_list_cannot_fill_keeps_its_gap(self):
        # The index lags behind a merge minutes before the read: the open search still counts #6, now merged and
        # out of the open list, beside #7, and returns only #7.
        old = self.node(7, 60, 40)
        data = self.read_live(2, 0, [old], [], {})
        self.assertEqual([(g["search"], g["expected"], g["read"]) for g in data["gaps"]], [("open", 2, 1)])

    def test_a_pull_request_recovered_by_number_heals_only_the_search_it_belongs_to(self):
        # The search for recent pull requests counts two and returns one; the open pull request read by number
        # was last touched forty days ago, so it is not the recent one the search missed.
        first, old = self.node(8, 5, 1, state="MERGED"), self.node(9, 60, 40)
        data = self.read_live(0, 2, [], [first], {9: old})
        self.assertEqual([(g["search"], g["expected"], g["read"]) for g in data["gaps"]], [("recent", 2, 1)])

    def test_a_lagging_count_is_counted_again_before_a_gap_closes(self):
        # The recent search counted two before #11 opened and returned #8; #10, closed, was missed. #11, read by
        # number, makes two, but the search now counts three: the gap stays.
        first, newest = self.node(8, 5, 1, state="MERGED"), self.node(11, 0.01, 0.01)
        data = self.read_live(0, 2, [], [first], {11: newest}, recent_recount=3)
        self.assertEqual([(g["search"], g["expected"], g["read"]) for g in data["gaps"]], [("recent", 3, 2)])
        self.assertTrue(all("numbers" not in g and "query" not in g for g in data["gaps"]))

    def test_a_pull_request_touched_during_the_read_still_answers_the_open_search(self):
        # Old and open when the open search counted it, touched since: read by number, it closes that gap.
        real_now = datetime.now(UTC)
        touched = dict(self.node(7, 60, 40), updatedAt=health.iso(real_now + timedelta(seconds=30)))
        data = self.read_live(1, 0, [], [], {7: touched})
        self.assertEqual(data["gaps"], [])

    def test_a_new_pull_request_touched_during_the_read_answers_the_recent_search(self):
        # Opened two days ago and touched during the read: it can only have been in the recent search.
        real_now = datetime.now(UTC)
        first = self.node(8, 5, 1, state="MERGED")
        touched = dict(self.node(9, 2, 2), updatedAt=health.iso(real_now + timedelta(seconds=30)))
        self.assertEqual(self.read_live(0, 2, [], [first], {9: touched})["gaps"], [])
        # It fills no window of the open search.
        gaps = self.read_live(1, 0, [], [], {9: touched, 7: None})["gaps"]
        self.assertEqual([(g["what"], g.get("search"), g.get("unread")) for g in gaps],
                         [("pull requests", "open", None), ("open pull requests", None, [7])])

    def test_an_old_pull_request_the_recent_search_returned_after_a_touch_answers_the_open_search(self):
        # Untouched for forty days when the open search counted it, commented on during the read: the recent
        # search returned it, the open search did not.
        real_now = datetime.now(UTC)
        touched = dict(self.node(7, 60, 40), updatedAt=health.iso(real_now + timedelta(seconds=30)))
        self.assertEqual(self.read_live(1, 1, [], [touched], {})["gaps"], [])

    def test_an_old_pull_request_closed_during_the_read_still_answers_the_open_search(self):
        real_now = datetime.now(UTC)
        closed = dict(self.node(7, 60, 40, state="CLOSED"), updatedAt=health.iso(real_now + timedelta(seconds=30)))
        self.assertEqual(self.read_live(1, 0, [], [], {7: closed})["gaps"], [])
        # Read by number after its touch, it meets the recent search's terms as read; the recount, which now
        # includes it, keeps the recent search's gap while the pull request that search missed is unread.
        first = self.node(8, 5, 1, state="MERGED")
        gaps = self.read_live(0, 2, [], [first], {7: closed}, recent_recount=3)["gaps"]
        self.assertEqual([(g["search"], g["expected"], g["read"]) for g in gaps], [("recent", 3, 2)])

    def test_an_unread_open_pull_request_keeps_the_open_search_gap_whatever_else_was_touched(self):
        # The open search counted #7, which cannot be read; #9, old but active in the history, was returned by the
        # recent search after a touch during the read. #7 is still unread.
        real_now = datetime.now(UTC)
        active = dict(self.node(9, 60, 5), updatedAt=health.iso(real_now + timedelta(seconds=30)))
        gaps = self.read_live(1, 1, [], [active], {7: None})["gaps"]
        # #9, touched since the read began, may have been idle when the open search counted: it fills that window.
        # #7 is still recorded, on its own.
        self.assertEqual([(g["what"], g.get("search"), g.get("unread")) for g in gaps],
                         [("open pull requests", None, [7])])

    def test_an_old_active_pull_request_read_by_number_answers_the_recent_search(self):
        # The recent search counted #8 and #9 and returned #8; #9, old but updated five days ago, then touched,
        # is read by number: the recent window is complete.
        real_now = datetime.now(UTC)
        first = self.node(8, 5, 1, state="MERGED")
        active = dict(self.node(9, 60, 5), updatedAt=health.iso(real_now + timedelta(seconds=30)))
        self.assertEqual(self.read_live(0, 2, [], [first], {9: active})["gaps"], [])

    def test_an_active_old_pull_request_touched_during_the_read_leaves_no_gap(self):
        # #9, old but updated five days ago, was in the recent search's count; touched after the read began, it is
        # counted again at once, and the window is complete.
        real_now = datetime.now(UTC)
        first = self.node(8, 5, 1, state="MERGED")
        active = dict(self.node(9, 60, 5), updatedAt=health.iso(real_now + timedelta(seconds=30)))
        # Counted again right after the read: still two. Another old pull request touched later, which the count at
        # the end of the read would see, does not make this complete window a gap.
        self.assertEqual(self.read_live(0, 2, [], [first, active], {}, recent_recount=2, end_recount=3)["gaps"], [])

    def test_a_touch_just_before_the_read_that_the_count_missed_is_counted_again(self):
        # #9, idle for forty days, was touched a minute before the read: the lagging count of #8 and #10 missed it,
        # the read returns #8 and #9. The count right after the read sees all three, so #10 is missing.
        real_now = datetime.now(UTC)
        first = self.node(8, 5, 1, state="MERGED")
        touched = dict(self.node(9, 60, 40), updatedAt=health.iso(real_now - timedelta(minutes=1)))
        gaps = self.read_live(0, 2, [], [first, touched], {}, recent_recount=3)["gaps"]
        self.assertEqual([(g["search"], g["expected"], g["read"]) for g in gaps], [("recent", 3, 2)])

    def test_a_window_reached_only_by_a_pull_request_touched_during_the_read_is_counted_again(self):
        # The recent search counted #8 and #10 (both merged), then returned #8 and #9, old and untouched for forty
        # days until the read touched it: #10 is missing, and the recount, which includes #9, says so.
        real_now = datetime.now(UTC)
        first = self.node(8, 5, 1, state="MERGED")
        touched = dict(self.node(9, 60, 40), updatedAt=health.iso(real_now + timedelta(seconds=30)))
        gaps = self.read_live(0, 2, [], [first, touched], {}, recent_recount=3)["gaps"]
        self.assertEqual([(g["search"], g["expected"], g["read"]) for g in gaps], [("recent", 3, 2)])

    def test_a_recent_pull_request_recovered_by_number_heals_its_gap(self):
        # The search for recent pull requests counts two and returns one; the other, open, is read by number.
        first, second = self.node(8, 5, 1, state="MERGED"), self.node(9, 4, 1)
        data = self.read_live(0, 2, [], [first], {9: second})
        self.assertEqual(([pr["number"] for pr in data["prs"]], data["gaps"]), ([8, 9], []))

    def test_a_second_read_of_a_short_window_adds_to_the_first(self):
        start = datetime(2026, 11, 1, tzinfo=UTC)
        reads = []

        class Flaky:
            def graphql(self, query, variables):
                if "issueCount" in query:  # counted again after the read: still two
                    return {"search": {"issueCount": 2}}
                reads.append(1)
                node = {"number": len(reads), "id": f"P{len(reads)}", "createdAt": health.iso(start),
                        "timelineItems": {"pageInfo": {"hasNextPage": False}, "nodes": []}}
                return {"search": {"pageInfo": {"hasNextPage": False}, "nodes": [node]}}
        gaps = []
        nodes = health.fetch_window(Flaky(), "repo:x is:pr", start, start + timedelta(hours=1), 2, gaps)
        self.assertEqual((sorted(n["number"] for n in nodes), gaps), ([1, 2], []))

    def test_a_minute_over_the_search_cap_is_one_gap(self):
        # A search returns at most the cap: reading the cap's worth once is all it can do, and the window's gap
        # carries the whole count, as counted again right after the read.
        start = datetime(2026, 11, 1, tzinfo=UTC)

        class Capped:
            def __init__(self, recount):
                self.recount, self.reads = recount, 0

            def graphql(self, query, variables):
                if "issueCount" in query:
                    return {"search": {"issueCount": self.recount}}
                self.reads += 1
                nodes = [{"number": n, "id": f"P{n}", "createdAt": health.iso(start),
                          "timelineItems": {"pageInfo": {"hasNextPage": False}, "nodes": []}} for n in (1, 2)]
                return {"search": {"pageInfo": {"hasNextPage": False}, "nodes": nodes}}
        # Counted over the cap at first (and more by the recount), or reaching it and crossing it by the recount.
        for counted, recount in ((3, 4), (2, 3)):
            gaps, gh = [], Capped(recount)
            with mock.patch.object(health, "SEARCH_CAP", 2), contextlib.redirect_stderr(io.StringIO()):
                nodes = health.fetch_window(gh, "repo:x is:pr", start, start + timedelta(minutes=1), counted, gaps)
            self.assertEqual((len(nodes), gh.reads, [(g["expected"], g["read"]) for g in gaps]),
                             (2, 1, [(recount, 2)]))

    def test_a_window_over_the_cap_and_read_short_is_one_gap(self):
        # The recent search counts 3 in one minute, over a cap of 2, and returns only #8: one gap, 2 missing.
        with mock.patch.object(health, "SEARCH_CAP", 2):
            data = self.read_live(0, 3, [], [self.node(8, 5, 1, state="MERGED")], {})
        self.assertEqual([(g["search"], g["expected"], g["read"]) for g in data["gaps"]], [("recent", 3, 1)])

    def test_a_repeated_run_on_a_later_page_neither_ends_the_listing_nor_counts_twice(self):
        pages = {1: [1, 2], 2: [2], 3: [3]}

        class Listing:
            rest_calls = 0

            def rest(self, path, params):
                runs = [dict(make_run(0, f"s{n}", at(5), at(4)), id=n, run_started_at=at(5), pull_requests=[],
                             head_repository={"owner": {"login": "a"}}) for n in pages.get(params["page"], [])]
                return {"total_count": 3, "workflow_runs": runs}
        gaps = []
        with contextlib.redirect_stderr(io.StringIO()):
            runs = health.fetch_ci_runs(Listing(), "x/y", NOW - timedelta(minutes=30), NOW, gaps)
        self.assertEqual(([run["id"] for run in runs], gaps), ([1, 2, 3], []))

    def test_the_open_search_is_not_counted_again(self):
        # Nothing can enter `is:open updated:<since` after its count, so a full read of it needs no recount.
        start = datetime(2026, 11, 1, tzinfo=UTC)

        class OneRead:
            def graphql(self, query, variables):
                if "issueCount" in query:
                    raise AssertionError("counted again")
                node = {"number": 1, "id": "P1", "createdAt": health.iso(start),
                        "timelineItems": {"pageInfo": {"hasNextPage": False}, "nodes": []}}
                return {"search": {"pageInfo": {"hasNextPage": False}, "nodes": [node]}}
        nodes = health.fetch_window(OneRead(), "repo:x is:pr is:open", start, start + timedelta(hours=1), 1, [])
        self.assertEqual([n["number"] for n in nodes], [1])

    def test_the_diagnosis_is_withheld_over_a_data_gap(self):
        data = snapshot()
        data["gaps"] = [{"what": "CI runs", "from": at(30), "to": at(29), "expected": 1200, "read": 1000}]
        result = health.analyse(data)
        self.assertEqual((result["cause"]["kind"], result["anomalies"]), ("incomplete_data", []))
        self.assertEqual(len(result["data_gaps"]), 1)
        # The replay a day back overlaps the gap; one whose period ends before it still gets its diagnosis.
        kinds = [(h["cause"] or {}).get("kind") for h in result["history"] if h["covered"]]
        self.assertEqual((kinds[-1], kinds[0]), ("incomplete_data", "insufficient_data"))
        self.assertIn("No diagnosis", pipeline_health_html.render(result))
        clear = dict(data, gaps=[{"what": "CI runs", "from": at(29 * 24), "to": at(29 * 24 - 1), "expected": 2,
                                  "read": 1}])
        self.assertNotEqual(health.analyse(clear)["cause"]["kind"], "incomplete_data")

    def test_history_too_short_for_the_replays_is_refused_before_any_request(self):
        with mock.patch.object(health, "read_token", side_effect=AssertionError("network")), \
                contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            health.main(["--history-days", "16"])


STALE_CI = next(r for r in health.UNQUEUED_REASONS if r.startswith("CI on the head"))
UNWORKED = next(r for r in health.UNQUEUED_REASONS if r.startswith("GitHub has not worked out"))
CODEX_ADDRESSED = next(r for r in health.UNQUEUED_REASONS if r.startswith("an earlier-head Codex"))


def snapshot() -> dict:
    """Two pull requests merged in the baseline, one merged and one approved in the window, and one draft."""
    prs = [
        make_pr(1, at(100), commits=[commit("a1", 100)], state="MERGED", merged=at(90),
                events=[event("enqueue", 91, actor="q"), event("merged", 90), event("closed", 90),
                        event("dequeue", 90, reason="merged")],
                reviews=[review("APPROVED", 95, "a1")], claims=["af_" + "1" * 24]),
        make_pr(2, at(60), commits=[commit("b1", 60)], state="MERGED", merged=at(50),
                events=[event("enqueue", 51, actor="q"), event("merged", 50), event("closed", 50),
                        event("dequeue", 50, reason="merged")],
                reviews=[review("APPROVED", 55, "b1")], claims=[f"af_{i:024x}" for i in range(26)]),
        make_pr(3, at(20), commits=[commit("c1", 20)], state="MERGED", merged=at(2),
                events=[event("enqueue", 3, actor="q"), event("merged", 2), event("closed", 2),
                        event("dequeue", 2, reason="merged")],
                reviews=[review("APPROVED", 10, "c1")], claims=["af_" + "3" * 24]),
        make_pr(4, at(30), commits=[commit("d1", 30)], reviews=[review("APPROVED", 25, "d1")]),
        make_pr(5, at(200), commits=[commit("e1", 200)], draft=True, mentions=["af_" + "5" * 24]),
    ]
    # Each run lists no pull request, as GitHub's listing does once a pull request has closed, and ran on its
    # pull request's branch: the branch makes it that pull request's push.
    runs = [make_run(1, "a1", at(100), at(99), branch="topic-1"), make_run(2, "b1", at(60), at(59), branch="topic-2"),
            make_run(3, "c1", at(20), at(19), branch="topic-3"), make_run(4, "d1", at(30), at(29), branch="topic-4"),
            make_run(5, "e1", at(200), at(199), branch="topic-5")]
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
        self.assertEqual(result["unqueued"]["reasons"], {STALE_CI: 1})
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
        data["ci_runs"][3] = make_run(4, "d1", at(6.4), at(5.9), branch="topic-4")
        self.assertEqual(health.analyse(data)["unqueued"]["reasons"], {STALE_CI: 1})
        data["ci_runs"][3] = make_run(4, "d1", at(5.5), at(5.0), branch="topic-4")
        result = health.analyse(data)["unqueued"]
        self.assertEqual((result["reasons"], result["no_visible_blocker"]), ({health.NO_VISIBLE_BLOCKER: 1}, 1))
        # Not yet worked out by GitHub, or stacked on another branch: a blocker either way.
        data["open"]["prs"][0]["mergeable"] = "UNKNOWN"
        self.assertEqual(health.analyse(data)["unqueued"]["reasons"], {UNWORKED: 1})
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

    def test_a_cut_short_rollup_with_a_queue_entry_is_in_the_queue(self):
        data = snapshot()
        data["open"]["prs"][0].update(checks=[], checks_complete=False, in_queue=True)
        result = health.analyse(data)
        depth = {s["stage"]: s["depth"] for s in result["stages"]}
        self.assertEqual((depth["in-merge-queue"], depth["approved"]), (1, 0))
        self.assertEqual((result["unqueued"]["total"], result["live"]["inferred"]), (0, 0))
        # Without the queue entry the stage is inferred: left out of the agreement and of the table.
        data["open"]["prs"][0]["in_queue"] = False
        result = health.analyse(data)
        self.assertEqual((result["live"]["inferred"], result["live"]["observed"], result["live"]["rebuilt_agrees"]),
                         (1, 1, 1))
        self.assertEqual((result["unqueued"]["total"], result["unqueued"]["checks_unread"]), (0, 1))

    def test_a_required_check_passes_on_success_or_a_skipped_build(self):
        done = {"status": "COMPLETED", "id": 1}
        self.assertTrue(health.latest_passed([dict(done, conclusion="SUCCESS")], "guard"))
        self.assertTrue(health.latest_passed([dict(done, conclusion="SKIPPED")], "build"))
        self.assertFalse(health.latest_passed([dict(done, conclusion="SKIPPED")], "guard"))
        self.assertFalse(health.latest_passed([dict(done, conclusion="NEUTRAL")], "build"))

    def test_no_waiting_age_is_read_for_an_inferred_stage(self):
        data = snapshot()
        data["open"]["prs"][0].update(checks=[], checks_complete=False)
        approved = next(s for s in health.analyse(data)["stages"] if s["stage"] == "approved")
        self.assertEqual((approved["depth"], approved["waiting_count"]), (1, 0))
        self.assertIn("1 of 1 open pull requests whose live stage was observed (1 more inferred)",
                      health.report(health.analyse(data)))

    def test_a_failed_run_updated_at_its_close_is_an_estimate(self):
        data = snapshot()
        data["prs"].append(make_pr(9, at(80), commits=[commit("k1", 80)], state="CLOSED", closed=at(60),
                                   events=[event("closed", 60)]))
        data["ci_runs"].append(dict(make_run(9, "k1", at(62), at(60), conclusion="failure"), head_branch="topic-9"))
        self.assertEqual(health.analyse(data)["ci"]["estimated_finishes"], 1)
        data["ci_runs"][-1]["completed_at"] = at(61.8)  # its jobs say when it finished
        self.assertEqual(health.analyse(data)["ci"]["estimated_finishes"], 0)

    def test_the_runway_shows_only_days_the_history_covers(self):
        data = dict(snapshot(), prs_since=at(10 * 24), ci_since=at(10 * 24))
        run = health.analyse(data, window_hours=12, baseline_hours=36)["runway"]
        first = min(run["taken_by_day"])
        self.assertGreaterEqual(health.parse_dt(first + "T00:00:00Z"), health.coverage_start(data))

    def test_approved_and_not_queued_takes_its_candidates_from_the_live_flags(self):
        data = snapshot()
        data["ci_runs"][3] = make_run(4, "d1", at(5.5), at(5.0), branch="topic-4")
        checks = data["open"]["prs"][0]["checks"]
        for number, check in enumerate(checks):
            check["id"] = 10 + number
        # An older run of `build` (by id) failed, though it started after the newer one passed: the stage and the
        # table both read the newest run by id, as preflight does.
        checks.append({"name": "build", "status": "COMPLETED", "conclusion": "FAILURE", "started_at": at(1), "id": 2})
        result = health.analyse(data)
        self.assertEqual({s["stage"]: s["depth"] for s in result["stages"]}["approved"], 1)
        self.assertEqual(result["unqueued"]["reasons"], {health.NO_VISIBLE_BLOCKER: 1})
        # Queued or a draft by the live flags: no candidate, judged or not.
        for flag in ("in_queue", "is_draft"):
            data["open"]["prs"][0][flag] = True
            result = health.analyse(data)["unqueued"]
            self.assertEqual((result["total"], result["checks_unread"]), (0, 0), flag)
            data["open"]["prs"][0][flag] = False

    def test_a_cut_short_rollup_does_not_let_a_rebuilt_queue_entry_override_the_live_one(self):
        data = snapshot()
        data["prs"][3]["events"] = [event("enqueue", 3, actor="q")]  # rebuilt: still queued
        data["open"]["prs"][0].update(checks=[], checks_complete=False, in_queue=False)
        result = health.analyse(data)
        depth = {s["stage"]: s["depth"] for s in result["stages"]}
        self.assertEqual((depth["in-merge-queue"], depth["awaiting-CI"], result["live"]["inferred"]), (0, 1, 1))

    def test_an_approval_from_an_unnamed_account_is_no_person(self):
        data = snapshot()
        data["ci_runs"][3] = make_run(4, "d1", at(5.5), at(5.0), branch="topic-4")
        data["prs"][3]["reviews"] = [review("APPROVED", 25, "d1", author=None)]
        unnamed = next(r for r in health.UNQUEUED_REASONS if "does not name" in r)
        self.assertEqual(health.analyse(data)["unqueued"]["reasons"], {unnamed: 1})
        # An earlier-head Codex change request is not answered by it either.
        pr = make_pr(40, at(10), commits=[commit("h1", 10), commit("h2", 5)],
                     reviews=[review("CHANGES_REQUESTED", 9, "h1", author="github-actions"),
                              review("APPROVED", 3, "h2", author=None)])
        life = health.Lifecycle(pr, [make_run(1, "h1", at(10), at(9.5)), make_run(2, "h2", at(5), at(4.5))],
                                NOW - timedelta(days=30))
        self.assertEqual((life.codex_addressed("h2", NOW), life.review_state("h2", NOW)), (False, "stale-changes"))

    def test_a_snapshot_written_by_the_previous_schema_replays(self):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "v2.json"
            path.write_text(json.dumps(dict(snapshot(), schema="atlas-pipeline-health-snapshot/v2")), encoding="utf-8")
            with contextlib.redirect_stdout(io.StringIO()) as out:
                self.assertEqual(health.main(["--data", str(path), "--json"]), 0)
        self.assertEqual(json.loads(out.getvalue())["schema"], health.RESULT_SCHEMA)

    def test_approved_and_not_queued_reads_each_checks_newest_run(self):
        data = snapshot()
        data["ci_runs"][3] = make_run(4, "d1", at(5.5), at(5.0), branch="topic-4")
        checks = data["open"]["prs"][0]["checks"]
        for number, check in enumerate(checks):
            check["id"] = 10 + number
        # A newer run of `build` still queued, after an older pass: preflight waits for it.
        checks.append({"name": "build", "status": "QUEUED", "conclusion": None, "started_at": None, "id": 99})
        result = health.analyse(data)
        self.assertEqual({s["stage"]: s["depth"] for s in result["stages"]}["approved"], 1)
        self.assertEqual(result["unqueued"]["total"], 0)
        # A required check reported by another app than the rules name does not count.
        checks.pop()
        data["required_check_apps"] = {"build": 15368}
        checks[1]["app_id"] = 42
        self.assertEqual(health.analyse(data)["unqueued"]["total"], 0)
        checks[1].pop("app_id")  # a run that does not say which app reported it: no pass either
        self.assertEqual(health.analyse(data)["unqueued"]["total"], 0)
        checks[1]["app_id"] = 15368
        self.assertEqual(health.analyse(data)["unqueued"]["reasons"], {health.NO_VISIBLE_BLOCKER: 1})

    def test_an_earlier_head_codex_request_answered_by_an_approval_has_its_own_reason(self):
        data = snapshot()
        data["ci_runs"][3] = make_run(4, "d1", at(5.5), at(5.0), branch="topic-4")
        data["prs"][3]["commits"].insert(0, commit("d0", 31))
        data["prs"][3]["reviews"].insert(0, review("CHANGES_REQUESTED", 30.5, "d0", author="github-actions"))
        data["ci_runs"].append(make_run(8, "d0", at(31), at(30.8)))
        self.assertEqual(health.analyse(data)["unqueued"]["reasons"], {CODEX_ADDRESSED: 1})

    def test_seven_day_figures_need_seven_days_of_history(self):
        data = dict(snapshot(), prs_since=at(3 * 24), ci_since=at(3 * 24))
        result = health.analyse(data, window_hours=12, baseline_hours=36)
        self.assertEqual((result["stage_time_7d"], result["people"], result["latency_7d"], result["runway"]),
                         (None, None, None, None))
        self.assertIn("How is the pipeline doing?", pipeline_health_html.render(result))

    def test_charts_cover_the_whole_days_of_the_history_days_without_runs_included(self):
        data = snapshot()
        data["ci_since"] = health.iso(NOW.replace(hour=12) - timedelta(days=16))  # a midday start
        days = [row["day"] for row in health.analyse(data)["ci"]["daily"]]
        horizon = NOW - timedelta(hours=24 + 336)
        self.assertEqual(days[0], health.day(horizon + timedelta(days=1)))  # the partial first day is left out
        self.assertEqual(days[-1], health.day(NOW - timedelta(days=1)))
        self.assertEqual(len(days), len(set(days)))
        quiet = next(row for row in health.analyse(data)["ci"]["daily"] if row["day"] == health.day(NOW - timedelta(days=3)))
        self.assertEqual((quiet["pull_request"]["runs"], quiet["pull_request"]["failure_rate"]), (0, None))
        latency_days = [row["day"] for row in health.analyse(data)["latency"]]
        self.assertGreaterEqual(health.parse_dt(latency_days[0] + "T00:00:00Z"), health.coverage_start(data))

    def test_failed_merge_groups_count_the_eventual_merge(self):
        data = snapshot()
        # Pull request 3: removed for failed checks, queued again and merged.
        data["prs"][2]["events"] = [event("enqueue", 6, actor="q"), event("dequeue", 5, reason="failed_checks"),
                                    event("enqueue", 3, actor="q"), event("merged", 2), event("dequeue", 2, reason="merged")]
        data["ci_runs"].append(dict(make_run(40, "m1", at(5.5), at(5.2), conclusion="failure", event="merge_group"),
                                    head_branch="gh-readonly-queue/main/pr-3-abc"))
        groups = health.analyse(data)["merge_groups"]
        self.assertEqual((groups["fate"], groups["merged_later"]), ({"failed_checks": 1}, 1))
        # Pull request 41: removed for failed checks at 6.8 h while its group's run goes on to 6.5 h; queued again,
        # it merges. Pull request 42: removed by hand at 6.9 h, before its group's run finished.
        data["prs"].append(make_pr(41, at(9), commits=[commit("n1", 9)], state="MERGED", merged=at(5),
                                   events=[event("enqueue", 7.2, actor="q"), event("dequeue", 6.8, reason="failed_checks"),
                                           event("enqueue", 6, actor="q"), event("merged", 5), event("closed", 5),
                                           event("dequeue", 5, reason="merged")]))
        data["prs"].append(make_pr(42, at(9), commits=[commit("n2", 9)],
                                   events=[event("enqueue", 7.2, actor="q"), event("dequeue", 6.9, reason="manual")]))
        data["ci_runs"] += [dict(make_run(41, "m2", at(7), at(6.5), conclusion="failure", event="merge_group"),
                                 head_branch="gh-readonly-queue/main/pr-41-def"),
                            dict(make_run(42, "m3", at(7), at(6.5), conclusion="failure", event="merge_group"),
                                 head_branch="gh-readonly-queue/main/pr-42-ghi")]
        groups = health.analyse(data)["merge_groups"]
        self.assertEqual((groups["fate"], groups["merged_later"]),
                         ({"failed_checks": 2, health.EXIT_BEFORE_FINISH: 1}, 2))
        # Pull request 43 merged through another group while this one still ran: merged after it was built.
        data["prs"].append(make_pr(43, at(9), commits=[commit("n3", 9)], state="MERGED", merged=at(6.8),
                                   events=[event("enqueue", 7.2, actor="q"), event("merged", 6.8), event("closed", 6.8),
                                           event("dequeue", 6.8, reason="merged")]))
        data["ci_runs"].append(dict(make_run(43, "m4", at(7), at(6.5), conclusion="failure", event="merge_group"),
                                    head_branch="gh-readonly-queue/main/pr-43-jkl"))
        groups = health.analyse(data)["merge_groups"]
        self.assertEqual((groups["fate"]["merged"], groups["merged_later"]), (1, 3))
        # Pull request 44, removed by hand at 6 h; its group's run started at 10 h and is known only to have been
        # updated at 2 h, so its finish is an estimate (3 h): whether the removal came first is unknown.
        data["prs"].append(make_pr(44, at(12), commits=[commit("n4", 12)],
                                   events=[event("enqueue", 10.5, actor="q"), event("dequeue", 6, reason="manual")]))
        data["ci_runs"].append(dict(make_run(44, "m5", at(10), at(2), conclusion="failure", event="merge_group"),
                                    head_branch="gh-readonly-queue/main/pr-44-mno"))
        self.assertEqual(health.analyse(data)["merge_groups"]["fate"][health.EXIT_ORDER_UNKNOWN], 1)
        # Removed at 2.75 h, after the capped estimate (3 h) but before the run's last update (2 h): still unknown.
        # Removed at 1.5 h, after that update: after the run.
        for when, fate in ((2.75, health.EXIT_ORDER_UNKNOWN), (1.5, "manual")):
            later = dict(data, prs=data["prs"][:-1] + [make_pr(44, at(12), commits=[commit("n4", 12)], events=[
                event("enqueue", 10.5, actor="q"), event("dequeue", when, reason="manual")])])
            self.assertEqual(health.analyse(later)["merge_groups"]["fate"][fate], 1)

    def test_the_renderer_loads_by_its_file_name(self):
        before = list(sys.path)
        self.assertTrue(hasattr(health.load_renderer(), "render"))
        self.assertEqual(sys.path, before)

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
        data["ci_runs"][3] = make_run(4, "d1", at(30), at(29.9), conclusion="cancelled", branch="topic-4")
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
        self.assertEqual(health.analyse(data)["review_rounds"]["never_awaited_review"], 0)  # all three waited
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
        # A graph-sync batch naming one task is no task taken either.
        data = snapshot()
        data["prs"].append(make_pr(7, at(40), commits=[commit("g1", 40)], state="MERGED", merged=at(30),
                                   claims=["af_" + "7" * 24], batch=True))
        self.assertEqual(health.analyse(data)["runway"]["taken_by_day"], run["taken_by_day"])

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


if __name__ == "__main__":
    unittest.main()
