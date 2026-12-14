#!/usr/bin/env python3
"""next_task.py picks ready tasks that no pull request names, offline: GitHub and the site are stubbed."""

from __future__ import annotations

import gzip
import hashlib
import io
import json
import os
import re
import sys
import tempfile
import tomllib
import unittest
import urllib.error
import urllib.parse
import urllib.request
from contextlib import redirect_stderr, redirect_stdout
from datetime import datetime, timedelta, timezone
from email.message import Message
from itertools import groupby
from html import escape
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import next_task  # noqa: E402

REPO = "facebookresearch/atlas-lean"
# The committed priorities, which only the test of their names reads: the others run with a missing file instead.
COMMITTED = next_task.PRIORITIES
LOCAL_GH_TOKEN = next_task.gh_token
# The task lists read without --tasks, which the Snapshot tests run; the others read the site's copies, stubbed.
DEFAULT_SOURCES = next_task.default_sources


def setUpModule() -> None:
    folder = tempfile.TemporaryDirectory()
    unittest.addModuleCleanup(folder.cleanup)
    for patch in (mock.patch.object(next_task, "PRIORITIES", Path(folder.name) / "priorities.json"),
                  mock.patch.object(next_task, "gh_token", return_value=None),
                  mock.patch.object(next_task, "default_sources",
                                    return_value=(next_task.TASKS, next_task.GRAPH_TASKS, None))):
        patch.start()
        unittest.addModuleCleanup(patch.stop)


OPEN = f"{next_task.API}/repos/{REPO}/pulls?state=open&per_page=100&page="
# GitHub's search of the pull requests merged into main.
SEARCH = f"{next_task.API}/search/issues?"
TOKEN = {"GH_TOKEN": "secret"}


def item(number: int, phase: str, declaration: str) -> dict:
    """A task as `autoform work list --json` writes one."""
    return {
        "article_id": f"af_{number:024x}", "article_path": f"graph/roadmap/Algebra/t{number}.md",
        "article_revision": "0" * 64, "assumes": [], "blockers": [], "claim_target": f"af_{number:024x}",
        "dependencies": [], "lean_targets": [{"declaration": declaration, "source_file": None}],
        "node_id": f"Algebra/t{number}", "open_statements": False, "phase": phase, "ready": True,
        "revision": False, "source_targets": [], "state": "can_prove" if phase == "proof" else "can_state",
        "title": f"Task {number}",
    }


ITEMS = [
    item(1, "proof", "Ext.p1"),
    item(2, "statement", "Ext.s1"),
    item(3, "proof", "Ext.p2"),        # its article id is in an open pull request's body
    item(4, "proof", "Ext.p3.sub"),    # a longer name than the one a pull request gives
    item(5, "statement", "Ext.s2"),    # an open pull request's branch names it
    item(6, "proof", "Ext.p4"),        # a pull request merged after the list's commit names it
    item(7, "proof", "Ext.p5"),        # only a pull request merged before that commit, and one closed unmerged, do
    item(8, "proof", "Ext.p3"),        # an open pull request's title names it, with a stop after it
]
TASKS = {"schema": "autoform-work/v2", "open_statements": False, "source_revision": "f" * 64, "items": ITEMS,
         "commit": "c" * 40, "commit_date": "2026-11-20T12:00:00+00:00"}


def pull(number: int, title: str = "", body: str | None = "", branch: str = "topic", merged_at: str | None = None,
         updated_at: str = "2026-11-21T00:00:00Z", base: str = "main", html: str | None = None,
         created_at: str = "2026-11-21T00:00:00Z") -> dict:
    """A pull request as the API lists it with next_task.RENDERED: *html* is its body as GitHub renders it, by default
    a paragraph of text, which holds no code."""
    if html is None and body:
        html = f"<p>{escape(body)}</p>"
    return {"number": number, "title": title, "body": body, "body_html": html, "head": {"ref": branch},
            "base": {"ref": base}, "merged_at": merged_at, "updated_at": updated_at, "created_at": created_at}


def branch_of(target: str) -> str:
    """The claim branch of a claim_target, as docs/contributing/picking-work.md gives it."""
    if target.startswith("af_"):
        return f"claim/{target}"
    return "claim/node-" + hashlib.sha256(target.encode()).hexdigest()[:24]


def claiming(row: dict) -> dict:
    """A suggestion as --json gives it: the row with its claim branch."""
    return dict(row, claim_branch=branch_of(row["claim_target"]))


def inline(body: str) -> str:
    """A paragraph with code spans in single backticks, as GitHub renders it."""
    return "<p>" + re.sub(r"`([^`]+)`", r"<code>\1</code>", escape(body)) + "</p>"


OPEN_PULLS = [
    pull(1, body=f"Proves it.\n\nTask: {ITEMS[2]['article_id']}"),
    pull(2, branch="someone/Ext.s2"),
    pull(3, title="Prove Ext.p3.", body=None),
    # An id with one more digit is another id.
    pull(9, body=f"See {ITEMS[0]['article_id']}0."),
]
# Pull requests merged into main, which GitHub's search finds by their merge times, and GraphQL lists by their last
# update: #4 merged after the list's commit, and #5 before it.
MERGED_PULLS = {
    4: pull(4, body=f"Done: `{ITEMS[5]['lean_targets'][0]['declaration']}`", merged_at="2026-11-20T18:00:00Z"),
    5: pull(5, body="Ext.p5", merged_at="2026-11-20T11:00:00Z"),
}


def stamp(text: str) -> datetime:
    return datetime.fromisoformat(text.replace("Z", "+00:00"))


class Site:
    """The site and GitHub's API, as next_task.request reads them: the open pull requests, the search of those merged
    into main (all of *merged* but the *unindexed* ones, which the search does not show yet), and GraphQL. GraphQL
    gives each pull request of *merged* and nothing for any other number, and lists those of *merged* merged into
    main by their last update, newest first, a page after a cursor at a time; *moves* maps the number of a listing
    request to a change of *merged* made right after it is answered, as when a pull request is updated meanwhile.
    *headers* maps a URL to the headers of its answer, by their names in lower case."""

    def __init__(self, tasks: dict | None = None, open_pages=(OPEN_PULLS,), merged: dict | None = None, unindexed=(),
                 moves: dict | None = None, *, permission: str = "READ", scopes: str = "repo",
                 review_nodes: tuple | list = (), review_pages: tuple | None = None) -> None:
        served = tasks or TASKS
        self.pages = {next_task.TASKS: json.dumps(served).encode(), next_task.GRAPH_TASKS: json.dumps({
            "schema": next_task.GRAPH_SCHEMA, "commit": served.get("commit"),
            "commit_date": served.get("commit_date"), "nodes": [],
        }).encode()}
        self.open_pages = open_pages
        for number, rows in enumerate(open_pages, 1):
            self.pages[f"{OPEN}{number}"] = json.dumps(rows).encode()
        self.merged = dict(MERGED_PULLS if merged is None else merged)
        self.unindexed = set(unindexed)
        self.moves = moves or {}
        self.read: list[tuple[str, str | None]] = []
        self.media: list[str] = []
        self.searched: list[tuple[str, int, int]] = []
        self.asked: list[list[int]] = []
        self.listings: list[str | None] = []
        self.open_listings: list[str | None] = []
        self.headers: dict[str, dict[str, str]] = {}
        self.branch_lookups: list[list[str]] = []
        self.recent_reads = 0
        self.access = permission
        self.scopes = scopes
        self.review_pages = review_pages if review_pages is not None else (review_nodes,)
        self.review_reads: list[dict] = []

    def permission(self, sent: dict, received: dict | None) -> bytes:
        assert sent["variables"] == {"owner": "facebookresearch", "name": "atlas-lean"}
        self.review_reads.append(sent)
        if received is not None and self.scopes is not None:
            received["x-oauth-scopes"] = self.scopes
        return json.dumps({"data": {"viewer": {"login": "test-reviewer"}, "repository": {
            "nameWithOwner": REPO, "viewerPermission": self.access}}}).encode()

    def review_search(self, sent: dict) -> bytes:
        self.review_reads.append(sent)
        cursor = sent["variables"]["after"]
        at = int(cursor) if cursor is not None else 0
        return json.dumps({"data": {"search": {"nodes": self.review_pages[at], "pageInfo": {
            "hasNextPage": at + 1 < len(self.review_pages), "endCursor": str(at + 1),
        }}}}).encode()

    @classmethod
    def pull_page(cls, rows: list[dict], more: bool, cursor: str | None) -> bytes:
        return json.dumps({"data": {"repository": {"pullRequests": {
            "pageInfo": {"endCursor": cursor, "hasNextPage": more}, "nodes": [cls.graphql(row) for row in rows],
        }}}}).encode()

    def open_listing(self, sent: dict) -> bytes:
        variables, query = sent["variables"], sent["query"]
        assert (variables["owner"], variables["name"]) == ("facebookresearch", "atlas-lean")
        assert "orderBy: {field: CREATED_AT, direction: ASC}" in query and "baseRefName:" not in query
        after = variables["after"]
        self.open_listings.append(after)
        at = int(after) if after is not None else 0
        return self.pull_page(self.open_pages[at], at + 1 < len(self.open_pages), str(at + 1))

    def __call__(self, url: str, token: str | None = None, media: str | None = None,
                 data: bytes | None = None, received: dict | None = None) -> bytes:
        self.read.append((url, token))
        if received is not None:
            received.update(self.headers.get(url, {}))
        if url == next_task.GRAPHQL:
            sent = json.loads(data)
            if "pullRequests(headRefName:" in sent["query"]:
                return self.branch_answer(sent)
            if "pullRequests(states: [OPEN, MERGED]" in sent["query"]:
                return self.recent_answer(sent)
            if "viewerPermission" in sent["query"]:
                return self.permission(sent, received)
            if "search(query:" in sent["query"]:
                return self.review_search(sent)
            if "pullRequests(states: [OPEN]" in sent["query"]:
                return self.open_listing(sent)
            return self.listing(sent) if "pullRequests(states: [MERGED]" in sent["query"] else self.graphql_answer(sent)
        if url.startswith(next_task.API):
            self.media.append(media)
        if url.startswith(SEARCH):
            return json.dumps(self.search(url)).encode()
        return self.pages.get(url, b"[]")

    def search(self, url: str) -> dict:
        fields = urllib.parse.parse_qs(urllib.parse.urlsplit(url).query)
        query, page = fields["q"][0], int(fields["page"][0])
        assert (fields["sort"], fields["order"], fields["per_page"]) == (["created"], ["asc"], ["100"]), fields
        terms = query.split()
        assert terms[:4] == [f"repo:{REPO}", "is:pr", "is:merged", "base:main"], query
        start, end = (stamp(part) for part in terms[4].removeprefix("merged:").split(".."))
        found = sorted(number for number, row in self.merged.items()
                       if row["base"]["ref"] == "main" and number not in self.unindexed
                       and start <= stamp(row["merged_at"]) <= end)
        self.searched.append((terms[4], len(found), page))
        return {"total_count": len(found), "incomplete_results": False,
                "items": [{"number": number} for number in found[(page - 1) * 100:page * 100]]}

    def listing(self, sent: dict) -> bytes:
        variables, query = sent["variables"], sent["query"]
        assert (variables["owner"], variables["name"]) == ("facebookresearch", "atlas-lean")
        assert 'baseRefName: "main"' in query and "orderBy: {field: UPDATED_AT, direction: DESC}" in query, query
        rows = sorted((row for row in self.merged.values() if row["base"]["ref"] == "main"),
                      key=lambda row: (row["updated_at"], row["number"]), reverse=True)
        if variables["after"] is not None:
            last = tuple(json.loads(variables["after"]))
            rows = [row for row in rows if (row["updated_at"], row["number"]) < last]
        page = rows[:100]
        self.listings.append(variables["after"])
        answer = {"data": {"repository": {"pullRequests": {
            "pageInfo": {"endCursor": json.dumps([page[-1]["updated_at"], page[-1]["number"]]) if page else None,
                         "hasNextPage": len(rows) > 100},
            "nodes": [{"number": row["number"], "updatedAt": row["updated_at"], "mergedAt": row["merged_at"]}
                      for row in page]}}}}
        if move := self.moves.get(len(self.listings)):
            move(self.merged)
        return json.dumps(answer).encode()

    def graphql_answer(self, sent: dict) -> bytes:
        # The pull requests the query names, under their aliases; a number that is no pull request gives null.
        assert sent["variables"] == {"owner": "facebookresearch", "name": "atlas-lean"}
        numbers = [int(number) for number in re.findall(r"p(\d+): pullRequest\(number: \1\)", sent["query"])]
        self.asked.append(numbers)
        found = {f"p{number}": self.graphql(self.merged[number]) if number in self.merged else None
                 for number in numbers}
        return json.dumps({"data": {"repository": found}}).encode()

    def rows(self) -> list[dict]:
        """Every pull request the site holds, with its state: the open ones, then those merged or closed."""
        return ([dict(row, state="OPEN") for page in self.open_pages for row in page]
                + [dict(row, state="MERGED" if row["merged_at"] else "CLOSED") for row in self.merged.values()])

    def branch_answer(self, sent: dict) -> bytes:
        # The open and the merged pull requests from each branch the query names, under its alias.
        variables, query = sent["variables"], sent["query"]
        assert (variables["owner"], variables["name"]) == ("facebookresearch", "atlas-lean")
        aliases = re.findall(r"(b\d+): pullRequests\(headRefName: \$\1, states: \[OPEN, MERGED\], first: 100\)", query)
        assert 0 < len(aliases) <= 100 and len(variables) == len(aliases) + 2, query
        self.branch_lookups.append([variables[alias] for alias in aliases])
        found = {}
        for alias in aliases:
            nodes = [{"number": row["number"], "state": row["state"], "baseRefName": row["base"]["ref"],
                      "mergedAt": row["merged_at"]}
                     for row in self.rows() if row["state"] != "CLOSED" and row["head"]["ref"] == variables[alias]]
            found[alias] = {"totalCount": len(nodes), "nodes": nodes}
        return json.dumps({"data": {"repository": found}}).encode()

    def recent_answer(self, sent: dict) -> bytes:
        # The hundred pull requests created last, open or merged, newest first.
        variables, query = sent["variables"], sent["query"]
        assert (variables["owner"], variables["name"]) == ("facebookresearch", "atlas-lean")
        assert "orderBy: {field: CREATED_AT, direction: DESC}, first: 100" in query, query
        self.recent_reads += 1
        rows = sorted((row for row in self.rows() if row["state"] != "CLOSED"),
                      key=lambda row: (row["created_at"], row["number"]), reverse=True)[:100]
        nodes = [{"number": row["number"], "state": row["state"], "headRefName": row["head"]["ref"],
                  "baseRefName": row["base"]["ref"], "createdAt": row["created_at"]} for row in rows]
        return json.dumps({"data": {"repository": {"pullRequests": {"nodes": nodes}}}}).encode()

    @staticmethod
    def graphql(row: dict) -> dict:
        return {"number": row["number"], "title": row["title"], "body": row["body"], "bodyHTML": row["body_html"],
                "headRefName": row["head"]["ref"], "baseRefName": row["base"]["ref"],
                "createdAt": row["created_at"], "mergedAt": row["merged_at"]}


def updated(row: dict, when: str) -> dict:
    return {**row, "updated_at": when}


def before(seconds: int, at: str = "2026-11-21T09:00:00Z") -> str:
    """The time *seconds* before *at*, as GitHub writes it."""
    return (stamp(at) - timedelta(seconds=seconds)).strftime("%Y-%m-%dT%H:%M:%SZ")


def run(site: Site, *args: str, env: dict | None = None, priorities: Path | None = None) -> tuple[int, str, str]:
    """next_task.py's exit code, output and errors, with *priorities* as the checkout's priorities file if given, and
    otherwise the missing one setUpModule sets."""
    out, err = io.StringIO(), io.StringIO()
    with mock.patch.object(next_task, "request", site), mock.patch.dict(os.environ, env or {}, clear=True), \
            mock.patch.object(next_task, "PRIORITIES", priorities or next_task.PRIORITIES), \
            redirect_stdout(out), redirect_stderr(err):
        code = next_task.main(list(args))
    return code, out.getvalue(), err.getvalue()


class Picking(unittest.TestCase):
    def test_tasks_a_pull_request_names_are_skipped_and_statements_come_first(self) -> None:
        site = Site()
        code, out, err = run(site, "--json", "-n", "10", env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        result = json.loads(out)
        self.assertEqual([task["node_id"] for task in result["next"]], ["Algebra/t2", "Algebra/t1", "Algebra/t4",
                                                                        "Algebra/t7"])
        # The tasks come as tasks.json has them, for agents.
        self.assertEqual(result["next"][0], claiming(ITEMS[1]))
        self.assertEqual(result["taken_by"], [{"node_id": "Algebra/t3", "pull_requests": [1]},
                                              {"node_id": "Algebra/t5", "pull_requests": [2]},
                                              {"node_id": "Algebra/t6", "pull_requests": [4]},
                                              {"node_id": "Algebra/t8", "pull_requests": [3]}])
        self.assertEqual((result["ready"], result["taken"], result["free"]), (8, 4, 4))
        self.assertEqual(result["commit"], "c" * 40)
        self.assertNotIn("autoform_ref", result)  # the task list names no AutoformBot commit: autoform/ is in the tree
        # Verify the authenticated reviewer, then read authoring inventories and PRs when not eligible.
        read = [(SEARCH if url.startswith(SEARCH) else url, token) for url, token in site.read]
        self.assertEqual(read, [(next_task.GRAPHQL, "secret"), (next_task.TASKS, None), (next_task.GRAPH_TASKS, None),
                                (next_task.GRAPHQL, "secret"), (next_task.GRAPHQL, "secret"),
                                (SEARCH, "secret"), (next_task.GRAPHQL, "secret")])
        self.assertEqual(site.media, [None])
        self.assertEqual(site.open_listings, [None])
        self.assertEqual(site.listings, [None])
        self.assertEqual(site.asked, [[4]])

    def test_the_text_lists_the_next_n_with_what_takes_them(self) -> None:
        code, out, _ = run(Site(), "-n", "2", env=TOKEN)
        self.assertEqual(code, 0)
        self.assertIn(f"8 ready tasks at {'c' * 12}; pull requests take 4 of them, so 4 are free.", out)
        self.assertIn("statement: Task 2\n  article id   af_000000000000000000000002\n  node         Algebra/t2\n"
                      "  Lean         Ext.s1\n  article      graph/roadmap/Algebra/t2.md", out)
        self.assertIn("proof: Task 1", out)
        self.assertNotIn("Task 4", out)
        self.assertIn("  claim branch claim/af_000000000000000000000002\n", out)
        self.assertIn("open a draft pull request from its claim branch that names its article id", out)

    def test_no_field_of_the_list_reaches_the_terminal_unescaped(self) -> None:
        # A list is a download or a file: control characters in it must not steer the terminal or forge lines.
        evil = "\x1b]0;owned\x07\nforged: line\x9b2J"
        task = {**item(1, "statement", "Ext.e" + evil), "title": "T" + evil, "node_id": "Algebra/n" + evil,
                "article_path": "graph/roadmap/a" + evil + ".md"}
        tasks = {**TASKS, "items": [task], "commit": "c" + evil}
        code, out, _ = run(Site(tasks=tasks, open_pages=([],), merged={}), "-n", "1", env=TOKEN)
        self.assertEqual(code, 0)
        for character in ("\x1b", "\x07", "\x9b", "\nforged"):
            self.assertNotIn(character, out)
        self.assertIn("T\\x1b]0;owned\\x07\\nforged: line\\x9b2J", out)
        code, out, _ = run(Site(tasks=tasks, open_pages=([],), merged={}), "--json", env=TOKEN)
        self.assertTrue(out.isascii())
        self.assertEqual(json.loads(out)["next"], [claiming(task)])

    def test_every_page_of_open_pull_requests_is_read(self) -> None:
        filler = [pull(100 + number) for number in range(100)]
        site = Site(open_pages=(filler, [pull(7, body=ITEMS[0]["article_id"].upper())]))
        _, out, _ = run(site, "--json", env=TOKEN)
        self.assertIn({"node_id": "Algebra/t1", "pull_requests": [7]}, json.loads(out)["taken_by"])
        self.assertEqual(site.open_listings, [None, "1"])

    def test_more_than_thirty_pages_of_open_pull_requests_are_read(self) -> None:
        # 3,501 open pull requests on 36 pages, more than the 30 once read: with a token GraphQL's cursor reads them
        # all, and without one REST reads page after page until a short one.
        pages = [[pull(100 * page + number) for number in range(100)] for page in range(1, 36)]
        pages.append([pull(9000, body=ITEMS[0]["article_id"])])
        every = sorted(row["number"] for rows in pages for row in rows)
        site = Site(open_pages=pages)
        with mock.patch.object(next_task, "request", site):
            self.assertEqual(sorted(row["number"] for row in next_task.open_pulls(REPO, "secret")), every)
        self.assertEqual(site.open_listings, [None] + [str(page) for page in range(1, 36)])
        site = Site(open_pages=pages)
        with mock.patch.object(next_task, "request", site):
            self.assertEqual(sorted(row["number"] for row in next_task.open_pulls(REPO, None)), every)
        self.assertEqual([url for url, _ in site.read], [f"{OPEN}{page}" for page in range(1, 37)])
        # The claim on the last page holds its task.
        code, out, err = run(Site(open_pages=pages), "--json", env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        self.assertIn({"node_id": "Algebra/t1", "pull_requests": [9000]}, json.loads(out)["taken_by"])

    def test_a_partial_listing_of_open_pull_requests_stops_it(self) -> None:
        # Past the 30 pages once read, a page that is malformed, empty while more follow, an API error, or a cursor
        # that is missing or comes back stops the script rather than return the pull requests read so far.
        pages = [[pull(100 * page + number) for number in range(100)] for page in range(1, 41)]
        nodes = [Site.graphql(row) for row in pages[34]]
        for answer in ({"pageInfo": {"endCursor": "35", "hasNextPage": True}, "nodes": None},
                       {"pageInfo": {"endCursor": "35", "hasNextPage": True}},
                       {"nodes": nodes},
                       {"pageInfo": {"endCursor": "35", "hasNextPage": "yes"}, "nodes": nodes},
                       {"pageInfo": {"endCursor": "35", "hasNextPage": True}, "nodes": []},
                       {"pageInfo": {"endCursor": None, "hasNextPage": True}, "nodes": nodes},
                       {"pageInfo": {"endCursor": "", "hasNextPage": True}, "nodes": nodes},
                       {"pageInfo": {"endCursor": "5", "hasNextPage": True}, "nodes": nodes},
                       None, "errors"):
            site = Site(open_pages=pages)
            listing = site.open_listing

            def open_listing(sent, answer=answer, listing=listing):
                if sent["variables"]["after"] != "34":
                    return listing(sent)
                if answer == "errors":
                    return json.dumps({"errors": [{"type": "RATE_LIMITED"}]}).encode()
                return json.dumps({"data": {"repository": {"pullRequests": answer}}}).encode()

            with self.subTest(answer=answer), mock.patch.object(site, "open_listing", open_listing), \
                    mock.patch.object(next_task, "request", site), self.assertRaises(next_task.Failure):
                next_task.open_pulls(REPO, "secret")
            self.assertEqual(site.open_listings, [None] + [str(page) for page in range(1, 34)])
        # So does a malformed REST page past the 30th.
        site = Site(open_pages=pages)
        site.pages[f"{OPEN}35"] = b"{}"
        with mock.patch.object(next_task, "request", site), \
                self.assertRaisesRegex(next_task.Failure, "did not list what it should"):
            next_task.open_pulls(REPO, None)

        # A listing that never ends stops at the bound, on either path, rather than loop.
        class Endless(Site):
            def open_listing(self, sent):
                at = int(sent["variables"]["after"] or 0)
                self.open_listings.append(sent["variables"]["after"])
                return self.pull_page([pull(at + 1)], True, str(at + 1))

            def __call__(self, url, token=None, media=None, data=None, received=None):
                if url.startswith(OPEN):
                    self.read.append((url, token))
                    return self.full
                return super().__call__(url, token, media, data, received)

            full = json.dumps(pages[0]).encode()

        bound = f"on more than {next_task.OPEN_PAGES} pages of 100, more than this script reads"
        for token in ("secret", None):
            site = Endless()
            with self.subTest(token=token), mock.patch.object(next_task, "request", site), \
                    self.assertRaisesRegex(next_task.Failure, bound):
                next_task.open_pulls(REPO, token)
            self.assertEqual(len(site.read), next_task.OPEN_PAGES)

    def test_without_a_token_the_other_pages_are_read_only_with_enough_of_the_limit_left(self) -> None:
        # The answer to the first page names the last one (rel="last") and the requests left of the unauthenticated
        # limit. 3,600 open pull requests fill 36 pages, and reading stops on a short page, so it takes
        # floor(3600/100) + 1 = 37 requests, 36 after the first: with 36 left all are read; with 35 the script stops
        # before reading any of them and says how to read with a token.
        pages = [[pull(100 * page + number) for number in range(100)] for page in range(1, 37)]
        link = f'<{OPEN}2>; rel="next", <{OPEN}36>; rel="last"'
        site = Site(open_pages=pages)
        site.headers[f"{OPEN}1"] = {"link": link, "x-ratelimit-remaining": "36"}
        with mock.patch.object(next_task, "request", site):
            self.assertEqual(len(next_task.open_pulls(REPO, None)), 3600)
        self.assertEqual([url for url, _ in site.read], [f"{OPEN}{page}" for page in range(1, 38)])
        site = Site(open_pages=pages)
        site.headers[f"{OPEN}1"] = {"link": link, "x-ratelimit-remaining": "35"}
        with mock.patch.object(next_task, "request", site), self.assertRaises(next_task.Failure) as stopped:
            next_task.open_pulls(REPO, None)
        self.assertEqual(str(stopped.exception),
                         f"reading {REPO}'s 36 pages of open pull requests without a token takes up to 36 more "
                         "requests, and GitHub's unauthenticated limit has 35 left: set GH_TOKEN or GITHUB_TOKEN to a "
                         "GitHub token (or run `gh auth login` and pass GH_TOKEN=$(gh auth token))")
        self.assertEqual([url for url, _ in site.read], [f"{OPEN}1"])

    def test_without_the_limit_or_the_last_page_every_page_is_read(self) -> None:
        # Without the requests left or the last page in the first answer, or with either not a number, the headroom
        # is unknown, so the pages are read as before. GitHub sends no Link when one page holds every pull request, so
        # a full first page without one may be all there is. A limit used up on the way still stops the script with
        # GitHub's reset time (test_a_used_up_limit_says_how_to_go_on), never with a partial list.
        pages = [[pull(100 * page + number) for number in range(100)] for page in range(1, 3)] + [[pull(9000)]]
        link = f'<{OPEN}2>; rel="next", <{OPEN}3>; rel="last"'
        for headers in ({}, {"link": link}, {"x-ratelimit-remaining": "0"},
                        {"link": f'<{OPEN}2>; rel="next"', "x-ratelimit-remaining": "0"},
                        {"link": link.replace("page=3", "page=three"), "x-ratelimit-remaining": "0"},
                        {"link": link, "x-ratelimit-remaining": "none"}):
            site = Site(open_pages=pages)
            site.headers[f"{OPEN}1"] = headers
            with self.subTest(headers=headers), mock.patch.object(next_task, "request", site):
                self.assertEqual(len(next_task.open_pulls(REPO, None)), 201)
            self.assertEqual([url for url, _ in site.read], [f"{OPEN}{page}" for page in range(1, 4)])

    def test_closing_an_earlier_pull_request_does_not_hide_a_later_claim(self) -> None:
        first = [pull(number) for number in range(1, 101)]
        claim = pull(101, body=ITEMS[0]["article_id"])

        class ClosingSite(Site):
            opened = first + [claim]

            def __call__(self, url, token=None, media=None, data=None, received=None):
                if url.startswith(OPEN):
                    # REST uses offsets into the remaining open PRs.
                    page = int(url.removeprefix(OPEN))
                    rows = self.opened[(page - 1) * 100:page * 100]
                    self.close_earlier_pull()
                    return json.dumps(rows).encode()
                return super().__call__(url, token, media, data, received)

            def close_earlier_pull(self):
                self.opened = [row for row in self.opened if row["number"] != 100]

            def open_listing(self, sent):
                variables = sent["variables"]
                after = variables["after"]
                current = [row for row in self.opened if after is None or row["number"] > int(after)]
                page = current[:100]
                self.close_earlier_pull()
                return self.pull_page(page, len(current) > 100, str(page[-1]["number"]))

        code, out, err = run(ClosingSite(merged={}), "--json", env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        self.assertIn({"node_id": "Algebra/t1", "pull_requests": [101]}, json.loads(out)["taken_by"])

    def test_merged_pull_requests_are_searched_by_merge_time_up_to_now(self) -> None:
        # However they were merged, by the queue, a squash, a rebase or as part of another pull request, and however
        # many other pull requests were closed or touched since the list's commit, the search finds those merged.
        before = datetime.now(timezone.utc).replace(microsecond=0)
        site = Site(open_pages=([],))
        _, out, _ = run(site, "--json", env=TOKEN)
        self.assertEqual(json.loads(out)["taken_by"], [{"node_id": "Algebra/t6", "pull_requests": [4]}])
        (merged, count, page), = site.searched
        start, end = (stamp(part) for part in merged.removeprefix("merged:").split(".."))
        self.assertEqual(start, stamp("2026-11-20T12:00:00Z"))
        self.assertTrue(before <= end <= datetime.now(timezone.utc), end)
        self.assertEqual((count, page), (1, 1))

    def test_a_span_with_more_than_the_search_lists_is_searched_in_halves(self) -> None:
        # 450 merges over six hours, of which the search lists at most 200 at a time.
        merged = {1000 + n: pull(1000 + n, merged_at=f"2026-11-20T{12 + n // 75:02d}:{n % 75 * 47 // 60:02d}:"
                                                     f"{n % 60:02d}Z") for n in range(450)}
        merged[10] = pull(10, body="Ext.p1", merged_at="2026-11-20T13:00:00Z")
        site = Site(open_pages=([],), merged=merged)
        with mock.patch.object(next_task, "SEARCH_PAGES", 2):
            _, out, _ = run(site, "--json", env=TOKEN)
        self.assertEqual(json.loads(out)["taken_by"], [{"node_id": "Algebra/t1", "pull_requests": [10]}])
        # Every merge is read once, in batches of 100, and no search span read past its first page counted more
        # than the search lists.
        self.assertEqual(sorted(number for numbers in site.asked for number in numbers), sorted(merged))
        self.assertEqual([len(numbers) for numbers in site.asked], [100, 100, 100, 100, 51])
        self.assertTrue(all(count <= 200 for _, count, page in site.searched if page > 1))
        self.assertGreater(len({merged for merged, _, _ in site.searched}), 2)

    def test_a_pull_request_merged_in_the_commits_second_counts(self) -> None:
        # GitHub's times are to the second, as the commit's: one merged in its second may be missing from the list.
        merged = {13: pull(13, body="Ext.p1", merged_at="2026-11-20T12:00:00Z"),
                  14: pull(14, body="Ext.s1", merged_at="2026-11-20T11:59:59Z")}
        _, out, _ = run(Site(open_pages=([],), merged=merged), "--json", env=TOKEN)
        taken = {row["node_id"]: row["pull_requests"] for row in json.loads(out)["taken_by"]}
        self.assertEqual(taken, {"Algebra/t1": [13]})

    def test_one_the_search_does_not_show_yet_is_read_from_those_merged_and_updated_in_the_last_lag(self) -> None:
        # Merged pull requests by their last update: 100 merged before the list's commit and updated later, then one
        # merged since that the search does not show yet, on the second page. The script reads pages until one ends
        # before the last LAG (here long enough to reach back to the list's commit), then the first page again.
        merged = {300 + n: pull(300 + n, merged_at="2026-11-19T00:00:00Z", updated_at=before(n)) for n in range(100)}
        merged[15] = pull(15, body="Ext.p1", merged_at="2026-11-20T19:00:00Z", updated_at="2026-11-20T19:00:00Z")
        merged[16] = pull(16, merged_at="2026-11-19T00:00:00Z", updated_at="2026-11-20T11:00:00Z")
        site = Site(open_pages=([],), merged=merged, unindexed={15})
        with mock.patch.object(next_task, "LAG", timedelta(days=36500)):
            _, out, _ = run(site, "--json", env=TOKEN)
        self.assertEqual(json.loads(out)["taken_by"], [{"node_id": "Algebra/t1", "pull_requests": [15]}])
        self.assertEqual([after is None for after in site.listings], [True, False, True])
        self.assertEqual(site.asked, [[15]])
        # With the last LAG ten minutes, those updated on 21 November are older, so the first page is enough, and
        # the search is trusted to show those merged before then.
        site = Site(open_pages=([],), merged=merged, unindexed={15})
        _, out, _ = run(site, "--json", env=TOKEN)
        self.assertEqual(site.listings, [None])

    def test_one_updated_while_the_pages_are_read_makes_none_skip_and_is_read_too(self) -> None:
        older = {300 + n: pull(300 + n, merged_at="2026-11-19T00:00:00Z", updated_at=before(n)) for n in range(100)}
        middle = {400 + n: pull(400 + n, merged_at="2026-11-19T00:00:00Z", updated_at=before(3600 + n))
                  for n in range(100)}
        late = pull(15, body="Ext.p1", merged_at="2026-11-21T07:00:00Z", updated_at="2026-11-21T07:00:00Z")
        old = pull(16, merged_at="2026-11-19T00:00:00Z", updated_at="2026-11-20T11:00:00Z")
        base = {**older, **middle, 15: late, 16: old}
        # One on page 2 is updated right after GitHub answers it: it moves ahead of the cursor, and as a merged pull
        # request never leaves the list, #15 does not move past the start of page 3.
        moves = {2: lambda merged: merged.update({499: updated(merged[499], "2026-11-21T10:00:00Z")})}
        # #15 itself is updated right after GitHub answers page 1: it moves ahead of the cursor, and the first page,
        # read again at the end, holds it.
        moved = {1: lambda merged: merged.update({15: updated(merged[15], "2026-11-21T10:00:00Z")})}
        for scene in (moves, moved):
            site = Site(open_pages=([],), merged=base, unindexed={15}, moves=scene)
            with mock.patch.object(next_task, "LAG", timedelta(days=36500)):
                code, out, err = run(site, "--json", env=TOKEN)
            self.assertEqual((code, err), (0, ""), scene)
            self.assertEqual(json.loads(out)["taken_by"], [{"node_id": "Algebra/t1", "pull_requests": [15]}])
        # A first page that, read again, does not reach past the newest update of the first read may hide one, and
        # more pages in the last LAG than it reads stop it.
        flood = {600 + n: pull(600 + n, merged_at="2026-11-19T00:00:00Z", updated_at="2026-11-19T12:00:00Z")
                 for n in range(100)}
        flooded = {2: lambda merged: merged.update({number: updated(merged[number], "2026-11-21T10:00:00Z")
                                                    for number in flood})}
        recent = {700 + n: pull(700 + n, merged_at="2026-11-19T00:00:00Z", updated_at="2026-11-21T09:00:00Z")
                  for n in range(300)}
        cases = ((Site(merged={**older, 16: old, **flood}, moves=flooded), "updated while this script read them"),
                 (Site(merged=recent), "more than 200 pull requests merged into main were updated since"))
        for site, message in cases:
            with mock.patch.object(next_task, "LAG", timedelta(days=36500)), \
                    mock.patch.object(next_task, "TAIL_PAGES", 2):
                code, _, err = run(site, "--json", env=TOKEN)
            self.assertEqual(code, 1, message)
            self.assertIn(message, err)

    def test_one_updated_in_the_second_of_the_newest_update_is_not_missed(self) -> None:
        # The first page's newest two were updated at 09:00:00. Right after it is read, #15, merged two hours ago on a
        # later page, is updated in that same second: it sorts behind those two, ahead of the cursor.
        tied = {900 + n: pull(900 + n, merged_at="2026-11-19T00:00:00Z", updated_at=before(0)) for n in range(2)}
        rest = {300 + n: pull(300 + n, merged_at="2026-11-19T00:00:00Z", updated_at=before(60 + n)) for n in range(98)}
        middle = {400 + n: pull(400 + n, merged_at="2026-11-19T00:00:00Z", updated_at=before(3600 + n))
                  for n in range(98)}
        late = pull(15, body="Ext.p1", merged_at="2026-11-21T07:00:00Z", updated_at="2026-11-21T07:00:00Z")
        old = pull(16, merged_at="2026-11-19T00:00:00Z", updated_at="2026-11-20T11:00:00Z")
        base = {**tied, **rest, **middle, 15: late, 16: old}

        def owner(merged: dict) -> None:
            merged[15] = updated(merged[15], before(0))

        def owner_then_others(merged: dict) -> None:
            owner(merged)
            merged.update({number: updated(merged[number], "2026-11-21T09:30:00Z") for number in middle})

        # The first page, read again, ends past 09:00:00 and holds #15.
        site = Site(open_pages=([],), merged=base, unindexed={15}, moves={1: owner})
        with mock.patch.object(next_task, "LAG", timedelta(days=36500)):
            code, out, err = run(site, "--json", env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        self.assertEqual(json.loads(out)["taken_by"], [{"node_id": "Algebra/t1", "pull_requests": [15]}])
        # With 98 more updated later, the page read again ends with the two at 09:00:00, and #15 comes after it: the
        # script cannot tell, and stops.
        site = Site(open_pages=([],), merged=base, unindexed={15}, moves={1: owner_then_others})
        with mock.patch.object(next_task, "LAG", timedelta(days=36500)):
            code, out, err = run(site, "--json", env=TOKEN)
        self.assertEqual((code, out), (1, ""))
        self.assertIn("updated while this script read them", err)

    def test_merged_pull_requests_need_a_token_and_a_search_it_cannot_trust_stops_it(self) -> None:
        # A token is needed whenever the list records its commit date, to read what was merged since: without one the
        # script stops before it reads anything from GitHub's API, the open pull requests included.
        for site in (Site(), Site(merged={})):
            code, out, err = run(site, "--json")
            self.assertEqual((code, out), (1, ""))
            self.assertEqual(err, "error: reading the pull requests merged into main since tasks.json was computed "
                                  "needs a token, as they come from GitHub's GraphQL API: set GH_TOKEN or GITHUB_TOKEN "
                                  "to a GitHub token (or run `gh auth login` and pass GH_TOKEN=$(gh auth token))\n")
            self.assertEqual([url for url, _ in site.read], [next_task.TASKS, next_task.GRAPH_TASKS])
        for answer, message in (({"total_count": 1, "incomplete_results": True, "items": [{"number": 4}]},
                                 "GitHub's search timed out"),
                                ({"total_count": 2, "incomplete_results": False, "items": [{"number": 4}]},
                                 "listed fewer pull requests merged into main than it counted"),
                                ({"message": "Validation Failed"}, "GitHub's search did not list")):
            site = Site()
            with mock.patch.object(site, "search", lambda url, answer=answer: answer):
                code, _, err = run(site, "--json", env=TOKEN)
            self.assertEqual(code, 1, answer)
            self.assertIn(message, err)
        # The highest count of any page holds: a later page that counts fewer does not hide those missing.
        pages = {1: {"total_count": 150, "incomplete_results": False,
                     "items": [{"number": 600 + n} for n in range(100)]},
                 2: {"total_count": 120, "incomplete_results": False,
                     "items": [{"number": 700 + n} for n in range(20)]}}
        site = Site()
        with mock.patch.object(site, "search", lambda url: pages[int(urllib.parse.parse_qs(url)["page"][0])]):
            code, _, err = run(site, "--json", env=TOKEN)
        self.assertEqual(code, 1)
        self.assertIn("listed fewer pull requests merged into main than it counted", err)
        # Halves that together list fewer than the whole span counted stop it too.
        merged = {**{700 + n: pull(700 + n, merged_at="2026-11-20T13:00:00Z") for n in range(50)},
                  **{800 + n: pull(800 + n, merged_at="2026-11-22T13:00:00Z") for n in range(50)}}
        site = Site(merged=merged)
        real, calls = site.search, []

        def overcounted(url: str) -> dict:
            calls.append(url)
            answer = real(url)
            return {**answer, "total_count": answer["total_count"] + 1} if len(calls) == 1 else answer

        with mock.patch.object(site, "search", overcounted), mock.patch.object(next_task, "SEARCH_PAGES", 1):
            code, _, err = run(site, "--json", env=TOKEN)
        self.assertEqual(code, 1)
        self.assertGreater(len(calls), 1)
        self.assertIn("listed fewer pull requests merged into main than it counted", err)
        # More merges in one second than the search lists.
        crowd = {2000 + n: pull(2000 + n, merged_at="2026-11-20T13:00:00Z") for n in range(101)}
        with mock.patch.object(next_task, "SEARCH_PAGES", 1):
            code, _, err = run(Site(merged=crowd), "--json", env=TOKEN)
        self.assertEqual(code, 1)
        self.assertIn("more than 100 pull requests were merged into main at 2026-11-20T13:00:00Z", err)

    def test_any_graphql_error_or_missing_pull_request_stops_it(self) -> None:
        good = Site.graphql(MERGED_PULLS[4])
        for answer, message in (({"data": {"repository": {"p4": None}},
                                  "errors": [{"type": "INTERNAL", "path": ["repository", "p4"]}]}, "INTERNAL"),
                                ({"data": {"repository": {}}}, "gave no pull request #4"),
                                ({"data": {"repository": {"p4": {**good, "number": 5}}}}, "gave no pull request #4"),
                                ({"data": {"repository": {"p4": good}}, "errors": [{"message": "Something"}]},
                                 "Something"),
                                ({"errors": [{"message": "Bad credentials"}]}, "Bad credentials")):
            site = Site()
            with mock.patch.object(site, "graphql_answer", lambda sent, answer=answer: json.dumps(answer).encode()):
                code, _, err = run(site, "--json", env=TOKEN)
            self.assertEqual(code, 1, answer)
            self.assertIn("GitHub's GraphQL API", err)
            self.assertIn(message, err)
        # So does a listing of those merged into main that holds an error or lacks what it should.
        for answer, message in (({"errors": [{"type": "RATE_LIMITED"}]}, "RATE_LIMITED"),
                                ({"data": {"repository": {"pullRequests": {"nodes": []}}}}, "did not list")):
            site = Site()
            with mock.patch.object(site, "listing", lambda sent, answer=answer: json.dumps(answer).encode()):
                code, _, err = run(site, "--json", env=TOKEN)
            self.assertEqual(code, 1, answer)
            self.assertIn(message, err)

    def test_a_list_without_a_commit_date_is_checked_against_open_pull_requests_only(self) -> None:
        plain = {key: value for key, value in TASKS.items() if key not in ("commit", "commit_date")}
        site = Site(tasks=plain)
        code, out, _ = run(site, "--type", "formalization")
        self.assertEqual(code, 0)
        self.assertEqual([url for url, _ in site.read], [next_task.TASKS, OPEN + "1"])
        self.assertIn("records no commit date, so pull requests merged since it was computed are not read", out)

    def test_a_local_file_is_read(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "tasks.json"
            path.write_text(json.dumps(TASKS))
            site = Site()
            code, out, _ = run(site, "--tasks", str(path), "--json", "-n", "1", env=TOKEN)
        self.assertEqual(code, 0)
        self.assertEqual(json.loads(out)["next"], [claiming(ITEMS[1])])
        self.assertNotIn(next_task.TASKS, [url for url, _ in site.read])

    def test_a_list_it_cannot_read_stops_it(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            other = Path(folder) / "other.json"
            other.write_text(json.dumps({**TASKS, "schema": "autoform-work/v3"}))
            broken = Path(folder) / "broken.json"
            broken.write_text("{")
            cases = [(other, "is not a task list as `autoform work list --json` writes it"), (broken, "is not JSON"),
                     (Path(folder) / "missing.json", "missing.json:")]
            # Tasks Autoform does not write, and dates GitHub's cannot be compared with.
            # ITEMS[0] is a proof, which needs a Lean declaration.
            unusable = [{"article_id": None}, {"article_id": ITEMS[0]["article_id"] + "\n"}, {"node_id": " "},
                        {"ready": False, "state": "proved"}, {"phase": "statement"},
                        {"lean_targets": [{"declaration": ""}]}, {"lean_targets": None}, {"lean_targets": []}]
            for number, change in enumerate(unusable):
                path = Path(folder) / f"unusable{number}.json"
                path.write_text(json.dumps({**TASKS, "items": [*ITEMS[1:], {**ITEMS[0], **change}]}))
                cases.append((path, "holds a task without its node, article id, ready phase or Lean declarations"))
            for number, (change, key) in enumerate((({"node_id": ITEMS[1]["node_id"]}, "node_id"),
                                                    ({"article_id": ITEMS[1]["article_id"]}, "article_id"))):
                path = Path(folder) / f"twice{number}.json"
                path.write_text(json.dumps({**TASKS, "items": [*ITEMS[1:], {**ITEMS[0], **change}]}))
                cases.append((path, f"gives two tasks one {key}"))
            for number, commit in enumerate((1, ["c" * 40])):
                path = Path(folder) / f"commit{number}.json"
                path.write_text(json.dumps({**TASKS, "commit": commit}))
                cases.append((path, "is not a commit name"))
            for number, date in enumerate(("bad date", "2026-11-21", 5)):
                path = Path(folder) / f"date{number}.json"
                path.write_text(json.dumps({**TASKS, "commit_date": date}))
                cases.append((path, "is not a time with its offset"))
            for source, message in cases:
                code, out, err = run(Site(), "--tasks", str(source))
                self.assertEqual((code, out), (1, ""), source)
                self.assertIn(message, err)

    def test_a_short_name_takes_a_task_only_when_it_says_which(self) -> None:
        sofa = [item(20 + n, "proof", f"Cslib.SquareBoundsWanted.bound{n}Upper") for n in range(6)]
        items = [
            item(11, "proof", "MathlibExt.Analysis.FourierConvergenceWanted.Analysis.fejer"),
            item(12, "proof", "MetaMathlibExt.breuillard_green_tao_approximate_subgroup"),
            item(13, "statement", "MathlibExt.AlgebraicGeometry.JacobianChallengeWanted.c"),
            item(14, "proof", "MetaMathlibExt.IsLexMinimalExtension.add"),
            item(15, "proof", "Ext.A.succ"),
            item(16, "proof", "Ext.B.succ"),
            item(17, "proof", "Cslib.SquareBoundsWanted.naiveUpperThree"),
            item(18, "proof", "MetaMathlibExt.green_tao_density"),
            *sofa,
        ]
        tasks = {**TASKS, "items": items}
        pulls = [
            # As an older pull request claims a statement: its short name in code, with the module it is in.
            pull(31, title="Prove Fejér's theorem",
                 body=(body := "Proves the `fejer` statement in `WantedExt/Analysis/FourierConvergenceWanted.lean`."),
                 html=inline(body)),
            # A distinctive short name in a title.
            pull(32, title="WantedExt: require a finite set in breuillard_green_tao_approximate_subgroup"),
            # A common word, an ambiguous name, a short name without its module, and one in prose.
            pull(33, body=(body := "A Möbius map `S z = (a z + b) / (c z + d)` with `add` and `succ` from `A`."),
                 html=inline(body)),
            pull(34, body=(body := "The naive bound `naiveUpperThree` of `SquareBoundsWanted`, as green_tao_density "
                                   "says."), html=inline(body)),
            # Another declaration that ends with the same name.
            pull(35, body=(body := "Uses `Other.breuillard_green_tao_approximate_subgroup`."), html=inline(body)),
        ]
        self.assertEqual(next_task.taken(items, pulls), {"Algebra/t11": [31], "Algebra/t12": [32]})
        site = Site(tasks=tasks, open_pages=(pulls,), merged={})
        _, out, _ = run(site, "--json", "-n", "1", env=TOKEN)
        self.assertEqual(json.loads(out)["taken"], 2)

    def test_the_last_components_of_a_declaration_take_it_when_no_other_ends_so(self) -> None:
        items = [item(71, "statement", "MathlibExt.Geometry.JacobianChallengeWanted.JacobianChallenge.genus"),
                 item(72, "statement", "MathlibExt.AlgebraicGeometry.JacobianChallengeWanted.JacobianChallenge.genus"),
                 item(73, "statement", "MathlibExt.AlgebraicGeometry.FaltingsWanted.Faltings.genus")]
        self.assertEqual(next_task.taken(items, [pull(81, title="Define Faltings.genus")]), {"Algebra/t73": [81]})
        body = "`Geometry.JacobianChallengeWanted.JacobianChallenge.genus`"
        longer = pull(85, body=body, html=inline(body))
        self.assertEqual(next_task.taken(items, [longer]), {"Algebra/t71": [85]})
        # Two declarations end with `JacobianChallenge.genus` and three with `genus`, and a name in prose is no code.
        self.assertEqual(next_task.taken(items, [pull(82, title="Define JacobianChallenge.genus"),
                                                 pull(83, body="`genus`", html=inline("`genus`")),
                                                 pull(84, body="As in Faltings.genus.")]), {})

    def test_code_is_what_github_renders_as_code(self) -> None:
        name = "breuillard_green_tao_approximate_subgroup"
        items = [item(91, "proof", f"MetaMathlibExt.{name}"), item(92, "proof", "MetaMathlibExt.green_tao_density")]
        # Bodies with what GitHub renders them as (POST /markdown, gfm, in the repository).
        lean = '<div class="highlight highlight-source-lean" dir="auto"><pre class="notranslate">'
        code = '<code class="notranslate">'
        # A code block, highlighted or not and in a quote in a list too, and a code span are code.
        claims = [(f"```lean\n#check {name}\n```", f'{lean}<span class="pl-k">#check</span> {name}</pre></div>'),
                  (f"~~~\n{name}\n~~~", f'<pre class="notranslate">{code}{name}\n</code></pre>'),
                  (f"Proves ``{name}``.", f'<p dir="auto">Proves {code}{name}</code>.</p>'),
                  (f"- > ~~~lean\n  > #check {name}\n  > ~~~\n  > Unlike other_name.",
                   f'<ul dir="auto">\n<li>\n<blockquote>\n{lean}<span class="pl-k">#check</span> {name}</pre></div>\n'
                   '<p dir="auto">Unlike other_name.</p>\n</blockquote>\n</li>\n</ul>')]
        for body, html in claims:
            self.assertEqual(next_task.taken(items, [pull(101, body=body, html=html)]), {"Algebra/t91": [101]}, body)
        # The rest is prose, where the end of a declaration takes nothing: after a block in a list item, whose lines a
        # tab may indent, after a code span whose backslash escapes nothing, and in a link's title or a block that
        # GitHub renders as text. An HTML comment it does not render at all.
        prose = [(f"-   ```lean\n    #check Nat\n    ```\n\nUnlike {name}, this changes `foo`.",
                  f'<ul dir="auto">\n<li>\n{lean}<span class="pl-k">#check</span> Nat</pre></div>\n</li>\n</ul>\n'
                  f'<p dir="auto">Unlike {name}, this changes {code}foo</code>.</p>'),
                 (f"- ~~~lean\n\t#check Nat\n  ~~~\nUnlike {name}, this checks `foo`.",
                  f'<ul dir="auto">\n<li>\n{lean}  <span class="pl-k">#check</span> Nat</pre></div>\n</li>\n</ul>\n'
                  f'<p dir="auto">Unlike {name}, this checks {code}foo</code>.</p>'),
                 (f"Use `C:\\` then {name}, not `foo`.",
                  f'<p dir="auto">Use {code}C:\\</code> then {name}, not {code}foo</code>.</p>'),
                 (f'[note](guide.md "see `{name}`")',
                  f'<p dir="auto"><a href="guide.md" title="see `{name}`">note</a></p>'),
                 (f"<details>\n```\n{name}\n```\n</details>",
                  f"<details><summary>Details</summary>\n```\n{name}\n```\n</details>"),
                 (f"<!-- Remove this example: `{name}`. -->", "")]
        for body, html in prose:
            self.assertEqual(next_task.taken(items, [pull(102, body=body, html=html)]), {}, body)
        # The copy of a block that GitHub keeps in an attribute is no text either.
        copied = f'<div data-snippet-clipboard-copy-content="{name}"><pre>{code}#check Nat</code></pre></div>'
        self.assertEqual(next_task.taken(items, [pull(103, body="```\n#check Nat\n```", html=copied)]), {})
        # A full declaration takes its task wherever the Markdown holds it, in a comment too; text either side of an
        # element that does not run inline is two words; and entities are the characters they stand for.
        for body, html in ((f"<!-- MetaMathlibExt.{name} -->", ""),
                           ("Proves", f"<p>MetaMathlibExt.{name}</p><p>green_tao_density</p>"),
                           ("Proves", f"<p>{code}MetaMathlibExt.{name.replace('_s', '&#95;s')}</code></p>")):
            self.assertEqual(next_task.taken(items, [pull(104, body=body, html=html)]), {"Algebra/t91": [104]}, html)

    def test_code_or_an_image_in_a_word_does_not_join_its_two_sides(self) -> None:
        items = [item(93, "proof", "Demo.map_id"), item(94, "proof", "Demo.map_left_id")]
        # As GitHub renders them (POST /markdown, gfm, in the repository).
        code = '<p dir="auto">Note the added qualifier in Demo.map<code class="notranslate">_left</code>_id.</p>'
        image = ('<p dir="auto">Demo.map<a target="_blank" rel="noopener noreferrer" href="x.png">'
                 '<img src="x.png" alt="x" style="max-width: 100%;"></a>_id</p>')
        for body, html in (("Note the added qualifier in Demo.map`_left`_id.", code),
                           ("Demo.map![x](x.png)_id", image)):
            self.assertEqual(next_task.taken(items, [pull(105, body=body, html=html)]), {}, body)

    def test_a_titles_code_spans_are_read_as_commonmark_reads_them(self) -> None:
        items = [item(45, "proof", "Ext.sum"), item(46, "proof", "Ext.sum?")]
        # In a code span a backslash escapes nothing, so `C:\` is one; out of one, an escaped backslash leaves the
        # backtick after it to open one, and an escaped backtick opens none.
        for title in ("Use `C:\\` and `Ext.sum?`", "A \\\\`Ext.sum?` here", "``Ext.sum?``"):
            self.assertEqual(next_task.taken(items, [pull(57, title=title)]), {"Algebra/t46": [57]}, title)
        self.assertEqual(next_task.taken(items, [pull(58, title="Is it \\`Ext.sum?\\`")]),
                         {"Algebra/t45": [58], "Algebra/t46": [58]})

    def test_a_prime_is_part_of_the_name(self) -> None:
        items = [item(41, "proof", "Ext.sum"), item(42, "proof", "Ext.sum'"), item(43, "proof", "Ext.prod"),
                 item(44, "proof", "Ext.prod'")]
        self.assertEqual(next_task.taken(items, [pull(51, title="Prove Ext.sum'.")]), {"Algebra/t42": [51]})
        self.assertEqual(next_task.taken(items, [pull(52, body="`Ext.sum`, at last.")]), {"Algebra/t41": [52]})
        self.assertEqual(next_task.taken(items, [pull(53, body="Proves 'Ext.prod' and 'Ext.prod''.")]),
                         {"Algebra/t43": [53], "Algebra/t44": [53]})

    def test_names_keep_their_punctuation_in_code_and_lose_prose_marks(self) -> None:
        fejer = "MathlibExt.Analysis.FourierConvergenceWanted.Analysis.fejer"
        items = [item(45, "proof", "Ext.sum"), item(46, "proof", "Ext.sum?"), item(47, "proof", fejer)]
        # In code, "?" ends the name; in prose, it may end the sentence.
        self.assertEqual(next_task.taken(items, [pull(54, body=(body := "Proves `Ext.sum?`."), html=inline(body))]),
                         {"Algebra/t46": [54]})
        self.assertEqual(next_task.taken(items, [pull(55, body="Is it Ext.sum?")]),
                         {"Algebra/t45": [55], "Algebra/t46": [55]})
        # Emphasis around a name, Lean's `_root_.` prefix, and universes after it.
        for body, html in ((f"Proves _{fejer}_.", f"<p>Proves <em>{fejer}</em>.</p>"),
                           (f"Proves `_root_.{fejer}`.", inline(f"Proves `_root_.{fejer}`.")),
                           (f"Proves `{fejer}.{{u}}`.", inline(f"Proves `{fejer}.{{u}}`."))):
            self.assertEqual(next_task.taken(items, [pull(56, body=body, html=html)]), {"Algebra/t47": [56]}, body)

    def test_a_pull_request_merged_into_another_branch_takes_nothing(self) -> None:
        merged = {61: pull(61, body="Ext.p1", merged_at="2026-11-20T13:00:00Z", base="feature")}
        _, out, _ = run(Site(open_pages=([],), merged=merged), "--json", env=TOKEN)
        self.assertEqual(json.loads(out)["taken_by"], [])

    def test_the_count_is_positive(self) -> None:
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            next_task.main(["-n", "0"])


PRIORITIES = {"schema": next_task.PRIORITIES_SCHEMA, "about": "Test weights.", "default": 1,
              "weights": {"Algebra/t7": 2, "Algebra/t1": 0.5, "Algebra/t2": 0.5}}


class Priorities(unittest.TestCase):
    def write(self, folder: str, data: object, name: str = "priorities.json") -> Path:
        path = Path(folder) / name
        path.write_text(data if isinstance(data, str) else json.dumps(data))
        return path

    def test_the_longest_name_that_starts_a_node_id_gives_its_weight(self) -> None:
        table = {"default": 1, "weights": {"Algebra": 2, "Algebra/rings": 0.5, "Algebra/rings/p": 3, "Number": 5}}
        cases = {"Algebra/t1": 2, "Algebra/rings/x": 0.5, "Algebra/rings/p": 3, "Algebra/rings/p/q": 3,
                 # A name counts only up to a slash: `Algebra` is not the start of `AlgebraicGeometry`.
                 "AlgebraicGeometry/x": 1, "Algebra/ringsx/y": 2, "Number/x": 5, "NumberTheory/x": 1}
        for node_id, expected in cases.items():
            self.assertEqual(next_task.priority({"node_id": node_id}, table), expected, node_id)
        self.assertEqual(next_task.priority({"node_id": "Algebra/t1"}, None), 1)

    def test_statements_still_come_first_then_higher_priorities(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            path = self.write(folder, PRIORITIES)
            code, out, err = run(Site(), "--json", "-n", "10", "--priorities", str(path), env=TOKEN)
            self.assertEqual((code, err), (0, ""))
            result = json.loads(out)
            # The free tasks are t2 (a statement), then the proofs t1, t4 and t7 in tasks.json's order.
            self.assertEqual([task["node_id"] for task in result["next"]], ["Algebra/t2", "Algebra/t7", "Algebra/t4",
                                                                            "Algebra/t1"])
            self.assertEqual(result["next"][1], claiming(ITEMS[6]))
            self.assertEqual(result["priority"], {"Algebra/t2": 0.5, "Algebra/t7": 2, "Algebra/t4": 1,
                                                  "Algebra/t1": 0.5})
            self.assertEqual(result["priorities"], str(path))
            code, out, _ = run(Site(), "-n", "2", "--priorities", str(path), env=TOKEN)
        self.assertEqual(code, 0)
        self.assertIn(f"Priorities from {path}.", out)
        self.assertIn("proof: Task 7\n  article id   af_000000000000000000000007\n  node         Algebra/t7\n"
                      "  Lean         Ext.p5\n  article      graph/roadmap/Algebra/t7.md\n  priority     2", out)
        self.assertNotIn("Task 4", out)

    def test_the_checkouts_file_is_the_default_and_without_it_all_weigh_the_same(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            path = self.write(folder, PRIORITIES)
            _, out, _ = run(Site(), "--json", "-n", "10", priorities=path, env=TOKEN)
            self.assertEqual([task["node_id"] for task in json.loads(out)["next"]][:2], ["Algebra/t2", "Algebra/t7"])
            self.assertEqual(json.loads(out)["priorities"], str(path))
            missing = Path(folder) / "missing.json"
            _, out, _ = run(Site(), "--json", "-n", "10", priorities=missing, env=TOKEN)
            result = json.loads(out)
            self.assertEqual([task["node_id"] for task in result["next"]], ["Algebra/t2", "Algebra/t1", "Algebra/t4",
                                                                            "Algebra/t7"])
            self.assertEqual((result["priorities"], set(result["priority"].values())), (None, {1}))
            _, out, _ = run(Site(), "-n", "1", priorities=missing, env=TOKEN)
        self.assertIn("No priorities, so all tasks have the same priority.", out)
        self.assertIn("  priority     1", out)

    def test_priorities_are_read_from_a_url_without_the_token(self) -> None:
        url = "https://example.org/priorities.json"
        site = Site()
        site.pages[url] = json.dumps(PRIORITIES).encode()
        code, out, _ = run(site, "--json", "-n", "2", "--priorities", url, env={"GH_TOKEN": "secret"})
        self.assertEqual(code, 0)
        self.assertEqual([task["node_id"] for task in json.loads(out)["next"]], ["Algebra/t2", "Algebra/t7"])
        self.assertIn((url, None), site.read)

    def test_load_priorities_takes_a_path(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            path = self.write(folder, PRIORITIES)
            self.assertEqual(next_task.load_priorities(path), PRIORITIES)
            self.assertEqual(next_task.load_priorities(str(path)), PRIORITIES)

    def test_priorities_it_cannot_read_stop_it(self) -> None:
        base = {key: value for key, value in PRIORITIES.items() if key != "about"}
        cases = [({**base, "schema": "atlas-task-priorities/v2"}, "is not a list of priorities"),
                 ([base], "is not a list of priorities"),
                 ({**base, "weight": {}}, "has a key it should not: 'weight'"),
                 ({**base, "about": ["text"]}, "its about is not a text"),
                 ({**base, "weights": [["Algebra", 2]]}, "its weights are not an object")]
        for value in (0, -1, "1", True, None):
            cases.append(({**base, "default": value}, "is not a positive number"))
            cases.append(({**base, "weights": {"Algebra": value}}, "is not a positive number"))
        for key in ("", "/Algebra", "Algebra/", "Algebra//rings", " Algebra", "Algebra/rings "):
            cases.append(({**base, "weights": {key: 2}}, "is not a node id or the start of one"))
        texts = [("{", "is not JSON"), ('{"default": NaN}', "is not JSON"),
                 (json.dumps(base).replace('"default": 1', '"default": Infinity'), "is not JSON"),
                 (json.dumps(base)[:-1] + ', "default": 2}', "gives 'default' twice"),
                 (json.dumps(base).replace('"Algebra/t7": 2', '"Algebra/t7": 2, "Algebra/t7": 0.5'),
                  "gives 'Algebra/t7' twice")]
        with tempfile.TemporaryDirectory() as folder:
            sources = [(self.write(folder, data, f"case{number}.json"), message)
                       for number, (data, message) in enumerate(cases + texts)]
            sources.append((Path(folder) / "missing.json", "missing.json:"))
            for source, message in sources:
                code, out, err = run(Site(), "--priorities", str(source))
                self.assertEqual((code, out), (1, ""), source)
                self.assertIn(message, err, source)
                if source.exists():
                    # The checkout's own file is read the same way.
                    code, out, err = run(Site(), priorities=source)
                    self.assertEqual((code, out), (1, ""), source)
                    self.assertIn(message, err, source)

    @staticmethod
    def taxonomy_places(taxonomy: dict) -> set[str]:
        """Every folder the taxonomy registers, as a weight names it: each subject, and below it each field and each
        subfield at any depth (subfields may hold subfields of their own, as generate_wiki.taxonomy_folders walks them)."""
        places = set(taxonomy["subjects"])

        def walk(specs: list, prefix: str) -> None:
            for spec in specs:
                path = f"{prefix}/{spec['slug']}"
                places.add(path)
                walk(spec.get("subfields", []), path)

        for subject, entry in taxonomy["subjects"].items():
            walk(entry.get("fields", []), subject)
        return places

    def unregistered(self, weights: dict, taxonomy: dict) -> list[str]:
        return sorted(set(weights) - self.taxonomy_places(taxonomy))

    def test_the_committed_weights_name_folders_of_the_taxonomy(self) -> None:
        # A name the taxonomy does not have, such as one a rename left behind, would weigh nothing.
        taxonomy = json.loads((COMMITTED.parent.parent / "scripts" / "taxonomy.json").read_text())
        self.assertEqual(self.unregistered(next_task.load_priorities(COMMITTED)["weights"], taxonomy), [])

    def test_a_weight_may_name_a_subfield_at_any_depth_but_no_unknown_folder(self) -> None:
        taxonomy = {"subjects": {"Geometry": {"fields": [
            {"slug": "differential-geometry", "subfields": [
                {"slug": "differentiable-manifolds", "subfields": [{"slug": "riemannian-geometry"}]}]}]}}}
        registered = {"Geometry": 1, "Geometry/differential-geometry/differentiable-manifolds": 0.5,
                      "Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry": 2}
        self.assertEqual(self.unregistered(registered, taxonomy), [])
        stale = {"Geometry/differential-topology": 0.5,
                 "Geometry/differential-geometry/differentiable-manifolds/differential-topology": 0.5}
        self.assertEqual(self.unregistered(stale, taxonomy), sorted(stale))



class Requests(unittest.TestCase):
    def requests(self, env: dict, code: int = 0) -> list:
        sent = []

        def urlopen(request, timeout):
            sent.append(request)
            if request.full_url == next_task.TASKS:
                body = TASKS
            elif request.full_url == next_task.GRAPH_TASKS:
                body = {"schema": next_task.GRAPH_SCHEMA, "commit": TASKS["commit"],
                        "commit_date": TASKS["commit_date"], "nodes": []}
            elif request.full_url.startswith(SEARCH):
                body = {"total_count": 0, "incomplete_results": False, "items": []}
            elif request.full_url == next_task.GRAPHQL:
                body = {"data": {"repository": {"pullRequests": {
                    "pageInfo": {"endCursor": None, "hasNextPage": False}, "nodes": []}}}}
            else:
                body = []
            return mock.MagicMock(**{"__enter__.return_value.read.return_value": json.dumps(body).encode()})

        with mock.patch.object(next_task.OPENER, "open", urlopen), mock.patch.dict(os.environ, env, clear=True), \
                redirect_stdout(io.StringIO()), redirect_stderr(io.StringIO()):
            self.assertEqual(next_task.main([]), code)
        return sent

    def test_the_token_goes_to_the_github_api_only(self) -> None:
        sent = self.requests({"GH_TOKEN": "secret"})
        self.assertEqual([request.full_url.partition("?")[0] + "?" for request in sent],
                         [next_task.GRAPHQL + "?", next_task.TASKS + "?", next_task.GRAPH_TASKS + "?",
                          next_task.GRAPHQL + "?", next_task.GRAPHQL + "?", SEARCH])
        for request in sent[1:3]:
            self.assertIsNone(request.get_header("Authorization"))
        for request in [sent[0], *sent[3:]]:
            self.assertEqual(request.get_header("Authorization"), "Bearer secret")
            self.assertEqual(request.get_header("Accept"), "application/vnd.github+json")
        self.assertEqual(self.requests({"GITHUB_TOKEN": "other"})[0].get_header("Authorization"), "Bearer other")

    def test_merged_pull_requests_are_asked_of_graphql_with_the_token(self) -> None:
        sent = []

        def urlopen(request, timeout):
            sent.append(request)
            if request.full_url == next_task.TASKS:
                body = TASKS
            elif request.full_url == next_task.GRAPH_TASKS:
                body = {"schema": next_task.GRAPH_SCHEMA, "commit": TASKS["commit"],
                        "commit_date": TASKS["commit_date"], "nodes": []}
            elif request.full_url == next_task.GRAPHQL and b"pullRequests(states" in request.data:
                body = {"data": {"repository": {"pullRequests": {
                    "pageInfo": {"endCursor": None, "hasNextPage": False}, "nodes": []}}}}
            elif request.full_url == next_task.GRAPHQL:
                body = {"data": {"repository": {"p4": Site.graphql(MERGED_PULLS[4])}}}
            elif request.full_url.startswith(SEARCH):
                body = {"total_count": 1, "incomplete_results": False, "items": [{"number": 4}]}
            else:
                body = []
            return mock.MagicMock(**{"__enter__.return_value.read.return_value": json.dumps(body).encode()})

        out = io.StringIO()
        with mock.patch.object(next_task.OPENER, "open", urlopen), \
                mock.patch.dict(os.environ, TOKEN, clear=True), redirect_stdout(out):
            self.assertEqual(next_task.main(["--json"]), 0)
        self.assertIn({"node_id": "Algebra/t6", "pull_requests": [4]}, json.loads(out.getvalue())["taken_by"])
        query = sent[-1]
        self.assertEqual((query.full_url, query.get_method()), (next_task.GRAPHQL, "POST"))
        self.assertEqual(query.get_header("Authorization"), "Bearer secret")
        self.assertEqual(query.get_header("Content-type"), "application/json")
        self.assertIn("p4: pullRequest(number: 4)", json.loads(query.data)["query"])

    def test_without_a_token_nothing_is_sent(self) -> None:
        # Nor is anything read from the API, not even the open pull requests, as those merged since the list's commit
        # need one: the run stops before it spends any of the unauthenticated limit.
        sent = self.requests({}, code=1)
        self.assertTrue(all(request.get_header("Authorization") is None for request in sent))
        self.assertEqual([request.full_url for request in sent], [next_task.TASKS, next_task.GRAPH_TASKS])

    def test_a_used_up_limit_says_how_to_go_on(self) -> None:
        headers = Message()
        headers["X-RateLimit-Remaining"] = "0"
        headers["X-RateLimit-Reset"] = "1795300000"

        def urlopen(request, timeout):
            if request.full_url == next_task.TASKS:
                return mock.MagicMock(**{"__enter__.return_value.read.return_value": json.dumps(TASKS).encode()})
            raise urllib.error.HTTPError(request.full_url, 403, "rate limit exceeded", headers, None)

        err = io.StringIO()
        with mock.patch.object(next_task.OPENER, "open", urlopen), \
                mock.patch.dict(os.environ, {}, clear=True), redirect_stdout(io.StringIO()), redirect_stderr(err):
            self.assertEqual(next_task.main([]), 1)
        self.assertIn("GitHub's API limit is used up until 22:26 UTC; set GH_TOKEN", err.getvalue())

    def test_without_a_token_too_little_of_the_limit_left_stops_before_the_other_pages(self) -> None:
        # A list without a commit date needs no token; GitHub's own spelling of the headers is read whatever its case.
        plain = {key: value for key, value in TASKS.items() if key not in ("commit", "commit_date")}
        headers = Message()
        headers["Link"] = f'<{OPEN}2>; rel="next", <{OPEN}55>; rel="last"'
        headers["X-RateLimit-Remaining"] = "54"
        sent = []

        def urlopen(request, timeout):
            sent.append(request.full_url)
            response = mock.MagicMock()
            body = plain if request.full_url == next_task.TASKS else [pull(number) for number in range(100)]
            response.__enter__.return_value.read.return_value = json.dumps(body).encode()
            response.__enter__.return_value.headers = headers if request.full_url.startswith(OPEN) else Message()
            return response

        err = io.StringIO()
        with mock.patch.object(next_task.OPENER, "open", urlopen), \
                mock.patch.dict(os.environ, {}, clear=True), redirect_stdout(io.StringIO()), redirect_stderr(err):
            self.assertEqual(next_task.main(["--type", "formalization"]), 1)
        self.assertEqual(sent, [next_task.TASKS, OPEN + "1"])
        self.assertIn("takes up to 55 more requests, and GitHub's unauthenticated limit has 54 left: set GH_TOKEN or "
                      "GITHUB_TOKEN to a GitHub token (or run `gh auth login` and pass GH_TOKEN=$(gh auth token))",
                      err.getvalue())

    def test_only_transient_server_responses_allow_review_discovery_to_fall_back(self) -> None:
        for status, headers, expected in (
            (500, {}, next_task.TemporaryFailure),
            (502, {}, next_task.TemporaryFailure),
            (503, {}, next_task.TemporaryFailure),
            (504, {}, next_task.TemporaryFailure),
            (401, {}, next_task.Failure),
            (403, {}, next_task.Failure),
            (403, {"X-RateLimit-Remaining": "0"}, next_task.Failure),
            (429, {}, next_task.Failure),
            (503, {"Retry-After": "10"}, next_task.Failure),
        ):
            with self.subTest(status=status, headers=headers):
                error = urllib.error.HTTPError(next_task.GRAPHQL, status, "fixture", headers, None)
                with mock.patch.object(next_task.OPENER, "open", side_effect=error), \
                        self.assertRaises(expected) as raised:
                    next_task.request(next_task.GRAPHQL, "secret")
                self.assertIs(type(raised.exception), expected)

    def test_connection_errors_are_not_classed_as_transient_server_responses(self) -> None:
        for error in (urllib.error.URLError("proxy refused the connection"), TimeoutError(), ConnectionResetError()):
            with self.subTest(error=error), mock.patch.object(next_task.OPENER, "open", side_effect=error), \
                    self.assertRaises(next_task.Failure) as raised:
                next_task.request(next_task.GRAPHQL, "secret")
            self.assertIs(type(raised.exception), next_task.Failure)

    def test_a_redirect_away_from_the_api_drops_the_token(self) -> None:
        handler = next_task.SameOriginRedirects()
        sent = urllib.request.Request(OPEN + "1", headers={"Authorization": "Bearer secret"})
        away = handler.redirect_request(sent, None, 302, "Found", Message(), "https://elsewhere.example/pulls")
        self.assertIsNone(away.get_header("Authorization"))
        same = handler.redirect_request(sent, None, 301, "Moved", Message(), f"{next_task.API}/repositories/1/pulls")
        self.assertEqual(same.get_header("Authorization"), "Bearer secret")

    def test_a_compressed_answer_is_read(self) -> None:
        headers = Message()
        headers["Content-Encoding"] = "gzip"
        sent = []

        def urlopen(request, timeout):
            sent.append(request)
            response = mock.MagicMock()
            response.__enter__.return_value.read.return_value = gzip.compress(json.dumps(TASKS).encode())
            response.__enter__.return_value.headers = headers
            return response

        with mock.patch.object(next_task.OPENER, "open", urlopen):
            self.assertEqual(json.loads(next_task.request(next_task.TASKS)), TASKS)
        self.assertEqual(sent[0].get_header("Accept-encoding"), "gzip")

    def test_an_unreachable_site_says_so(self) -> None:
        def urlopen(request, timeout):
            raise urllib.error.URLError("no route to host")

        err = io.StringIO()
        with mock.patch.object(next_task.OPENER, "open", urlopen), redirect_stdout(io.StringIO()), \
                redirect_stderr(err):
            self.assertEqual(next_task.main([]), 1)
        self.assertEqual(err.getvalue(), f"error: {next_task.TASKS}: no route to host\n")


def node(node_id: str, page: object = "") -> dict:
    """A node to expand, as graph-tasks.json lists it."""
    return {"node_id": node_id, "title": f"Node {node_id}",
            "page": page if page != "" else f"roadmap/{node_id.rpartition('/')[0]}/index.html"}


GRAPH = {"schema": "atlas-graph-tasks/v1", "commit": TASKS["commit"], "commit_date": TASKS["commit_date"], "nodes": [
    node("Algebra/groups/sylow"),                  # its page's path is in an open pull request's body
    node("Algebra/groups/sylow-applications"),     # a longer id than the one a pull request gives
    node("Algebra/expansion-t1"),                  # its id is an open pull request's branch
    node("Algebra/t10"),
    node("Combinatorics/ramsey", page=7),          # a page that is not a text gives no link
    node("Combinatorics/turan", page="http://[x"),  # nor does one that is no address
]}
GRAPH_PULLS = [
    pull(20, "Expand the Sylow theorems", "Expands `graph/roadmap/Algebra/groups/sylow.md` into its parts."),
    pull(21, "Graph work", "", branch="expand/Algebra/expansion-t1"),
]


def graph_site(graph: dict | None = None, **kwargs) -> Site:
    site = Site(**kwargs)
    site.pages[next_task.GRAPH_TASKS] = json.dumps(GRAPH if graph is None else graph).encode()
    return site


class Graph(unittest.TestCase):
    def test_load_graph_accepts_the_metadata_only_publication_descriptor(self) -> None:
        descriptor = {"commit": TASKS["commit"], "commit_date": TASKS["commit_date"]}
        with mock.patch.object(next_task, "request", lambda url: json.dumps(GRAPH).encode()):
            result = next_task.load_graph(descriptor)
        self.assertEqual([row["node_id"] for row in result], [row["node_id"] for row in GRAPH["nodes"]])

    def test_a_pull_request_takes_the_node_it_names_and_no_other(self) -> None:
        code, out, err = run(graph_site(open_pages=(OPEN_PULLS + GRAPH_PULLS,)), "--json", "--type", "graph", "-n", "10",
                             env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        result = json.loads(out)
        graph = result["graph"]
        self.assertEqual(graph["taken_by"], [{"node_id": "Algebra/groups/sylow", "pull_requests": [20]},
                                             {"node_id": "Algebra/expansion-t1", "pull_requests": [21]}])
        self.assertEqual([item["node_id"] for item in graph["next"]],
                         ["Algebra/groups/sylow-applications", "Algebra/t10", "Combinatorics/ramsey",
                          "Combinatorics/turan"])
        self.assertEqual((graph["to_expand"], graph["taken"], graph["free"]), (6, 2, 4))
        self.assertEqual(graph["next"][0], {
            "node_id": "Algebra/groups/sylow-applications", "title": "Node Algebra/groups/sylow-applications",
            # In the checkout's wiki folder: graph/ once the wiki has moved there, blueprint/ before.
            "article_path": f"{next_task.VAULT}/roadmap/Algebra/groups/sylow-applications.md",
            "page": "https://facebookresearch.github.io/atlas-lean/roadmap/Algebra/groups/index.html",
            "priority": 1, "claim_branch": branch_of("Algebra/groups/sylow-applications")})
        self.assertEqual([graph["next"][2]["page"], graph["next"][3]["page"]], [None, None])
        # Graph work is dispatched through the same top-level field as formalization.
        self.assertEqual([row["node_id"] for row in result["next"]], [row["node_id"] for row in graph["next"]])
        self.assertTrue(all(row["phase"] == "graph" and row["claim_target"] == row["node_id"]
                            for row in result["next"]))
        # Reading a non-empty graph must not change any formalization metadata.
        ignored = {"graph", "next", "priority", "selection", "allocation"}
        formal = json.loads(run(graph_site(open_pages=(OPEN_PULLS + GRAPH_PULLS,)), "--json",
                                "--type", "formalization", "-n", "10", env=TOKEN)[1])
        default = json.loads(run(graph_site(open_pages=(OPEN_PULLS + GRAPH_PULLS,)), "--json",
                                 "-n", "10", env=TOKEN)[1])
        for report in (result, default):
            self.assertEqual({key: value for key, value in report.items() if key not in ignored},
                             {key: value for key, value in formal.items() if key not in ignored})

    def test_an_expansion_merged_since_the_lists_commit_takes_its_node(self) -> None:
        merged = {**MERGED_PULLS, 22: pull(22, body="Expands Combinatorics/ramsey.", merged_at="2026-11-20T13:00:00Z"),
                  23: pull(23, body="Expands Algebra/t10.", merged_at="2026-11-20T11:00:00Z")}
        code, out, err = run(graph_site(merged=merged), "--json", "--graph", "-n", "10", env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        graph = json.loads(out)["graph"]
        # #23 merged before the commit both lists come from, so the graph already shows its work.
        self.assertEqual(graph["taken_by"], [{"node_id": "Combinatorics/ramsey", "pull_requests": [22]}])

    def test_lists_from_two_builds_stop_the_script(self) -> None:
        for graph in (dict(GRAPH, commit="d" * 40), {key: value for key, value in GRAPH.items() if key != "commit"}):
            code, out, err = run(graph_site(graph), "--graph", env=TOKEN)
            self.assertEqual((code, out), (1, ""))
            self.assertIn("run this script again in a few minutes", err)
        # Nor does one commit with two dates: the cutoff has to be the graph's too.
        for graph in (dict(GRAPH, commit_date="2026-11-20T15:00:00+00:00"),
                      {key: value for key, value in GRAPH.items() if key != "commit_date"},
                      dict(GRAPH, commit_date="not a time")):
            self.assertEqual(run(graph_site(graph), "--graph", env=TOKEN)[:2], (1, ""), graph)
        # One instant written another way is the same date.
        self.assertEqual(run(graph_site(dict(GRAPH, commit_date="2026-11-20T12:00:00Z")), "--graph", env=TOKEN)[0], 0)
        # Nor does a task list without its commit date give a cutoff.
        tasks = {key: value for key, value in TASKS.items() if key != "commit_date"}
        site = graph_site(tasks=tasks)
        self.assertEqual(run(site, "--graph", env=TOKEN)[:2], (1, ""))
        self.assertEqual([url for url, _ in site.read], [next_task.GRAPHQL, next_task.TASKS, next_task.GRAPH_TASKS])
        self.assertEqual(site.open_listings, [])

    def test_a_malformed_graph_list_stops_the_script(self) -> None:
        cases = [({}, "is not a list of nodes to expand"), (dict(GRAPH, schema="other"), "is not a list of nodes"),
                 (dict(GRAPH, nodes=[{"title": "no id"}]), "each with its node id"),
                 (dict(GRAPH, nodes=[node(" ")]), "each with its node id"),
                 (dict(GRAPH, nodes=[node("Algebra/a"), node("Algebra/a")]), "lists one node twice")]
        for graph, message in cases:
            code, out, err = run(graph_site(graph), "--graph", env=TOKEN)
            self.assertEqual((code, out), (1, ""), graph)
            self.assertIn(message, err, graph)

    def test_graph_reads_this_repositorys_pull_requests_only(self) -> None:
        site = graph_site()
        with self.assertRaises(SystemExit):
            run(site, "--graph", "--repo", "someone/fork", env=TOKEN)
        self.assertEqual(site.read, [])
        self.assertEqual(run(Site(), "--repo", REPO, env=TOKEN)[0], 0)

    def test_the_graph_comes_by_priority(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "priorities.json"
            path.write_text(json.dumps({"schema": next_task.PRIORITIES_SCHEMA, "default": 1,
                                        "weights": {"Combinatorics": 2, "Algebra/groups": 0.5}}))
            code, out, err = run(graph_site(), "--json", "--graph", "-n", "10", "--priorities", str(path), env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        self.assertEqual([item["node_id"] for item in json.loads(out)["graph"]["next"]],
                         ["Combinatorics/ramsey", "Combinatorics/turan", "Algebra/expansion-t1", "Algebra/t10",
                          "Algebra/groups/sylow", "Algebra/groups/sylow-applications"])

    def test_default_reads_and_matches_the_graph(self) -> None:
        site = graph_site()
        with mock.patch.object(next_task, "graph_taken", wraps=next_task.graph_taken) as matcher:
            code, out, _ = run(site, "--json", env=TOKEN)
        self.assertEqual(code, 0)
        self.assertIn("graph", json.loads(out))
        self.assertIn(next_task.GRAPH_TASKS, [url for url, _ in site.read])
        self.assertTrue(all(row["phase"] == "graph" for row in json.loads(out)["next"]))
        matcher.assert_called_once()

    def test_the_text_lists_the_nodes_to_expand(self) -> None:
        code, out, err = run(graph_site(open_pages=(OPEN_PULLS + GRAPH_PULLS,)), "--type", "graph", "-n", "1", env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("6 nodes to expand; pull requests take 2 of them, so 4 are free.", out)
        self.assertIn("expand: Node Algebra/groups/sylow-applications", out)
        self.assertIn("Read its page's `## Expansion` section first", out)


def placed(number: int, phase: str, declaration: str, node_id: str) -> dict:
    """A task at *node_id*, elsewhere in the graph than Algebra."""
    return dict(item(number, phase, declaration), node_id=node_id, article_path=f"graph/roadmap/{node_id}.md")


# Tasks in three areas. #31 and #32 end with one name, in two areas and two phases; #33 is held by its article id;
# the Algebra tasks are statements, which come before every proof, so they are the first N of all the tasks.
AREAS = [
    item(41, "statement", "Ext.alg1"),
    item(42, "statement", "Ext.alg2"),
    item(43, "statement", "Ext.alg3"),
    placed(31, "statement", "BioExt.Pop.fixation_time", "Biology/population-genetics/fixation"),
    placed(32, "proof", "ChemExt.Kinetics.fixation_time", "Chemistry/kinetics/fixation"),
    placed(33, "proof", "BioExt.Pop.drift", "Biology/population-genetics/drift"),
    placed(34, "proof", "BioExt.Epi.r0_bound", "Biology/epidemiology/r0"),
    placed(35, "proof", "BioExt.PopX.other", "Biology/population-genetics-extra/other"),
    placed(36, "proof", "BioXExt.thing", "BiologyX/thing"),
    placed(37, "statement", "BioExt.Pop.wright", "Biology/population-genetics/wright"),
]
AREA_TASKS = dict(TASKS, items=AREAS)
AREA_PULLS = [
    # The last component that #31 and #32 share, in code: it would take either alone, so it takes neither.
    pull(51, title="Prove `fixation_time`", body=None),
    pull(52, body=f"Tasks: {AREAS[5]['article_id']}"),
]
AREA_GRAPH = dict(GRAPH, nodes=[
    node("Biology/population-genetics/selection"),
    node("Biology/epidemiology/sir"),         # an open pull request's branch names it
    node("Chemistry/kinetics/rates"),
    node("BiologyX/other"),
])
AREA_GRAPH_PULLS = [pull(53, "Graph work", "", branch="expand/Biology/epidemiology/sir")]


def areas(*args: str) -> tuple[int, dict | str, str]:
    """next_task.py run with *args* on AREA_TASKS, AREA_PULLS and AREA_GRAPH_PULLS, with its JSON read back when it
    printed JSON. The default/all and graph modes also read AREA_GRAPH."""
    site = Site(tasks=AREA_TASKS, open_pages=(AREA_PULLS + AREA_GRAPH_PULLS,), merged={})
    site.pages[next_task.GRAPH_TASKS] = json.dumps(AREA_GRAPH).encode()
    code, out, err = run(site, *args, env=TOKEN)
    return code, (json.loads(out) if code == 0 and "--json" in args else out), err


def ids(rows: list[dict]) -> list[str]:
    return [row["node_id"] for row in rows]


def refused(site: Site, *args: str) -> tuple[object, str]:
    """The exit code with which next_task.py's arguments stop it, and what it printed to say why."""
    err = io.StringIO()
    with mock.patch.object(next_task, "request", site), mock.patch.dict(os.environ, TOKEN, clear=True), \
            redirect_stdout(io.StringIO()), redirect_stderr(err):
        try:
            next_task.main(list(args))
        except SystemExit as stop:
            return stop.code, err.getvalue()
    return None, err.getvalue()


class Selecting(unittest.TestCase):
    def test_an_end_two_areas_share_stays_ambiguous_when_only_one_is_selected(self) -> None:
        for args in (("--domain", "Biology", "--type", "formalization"),
                     ("--domain", "Chemistry", "--type", "formalization"), ("--type", "statement"),
                     ("--type", "proof"), ("--domain", "Biology", "--type", "statement")):
            code, result, err = areas("--json", "-n", "20", *args)
            self.assertEqual((code, err), (0, ""), args)
            shown = ids(result["next"])
            self.assertNotIn("Biology/population-genetics/fixation", ids(result["taken_by"]), args)
            self.assertNotIn("Chemistry/kinetics/fixation", ids(result["taken_by"]), args)
            self.assertTrue({"Biology/population-genetics/fixation", "Chemistry/kinetics/fixation"} & set(shown), args)
        # Matched against the selected tasks alone, the name would have taken each of them: the selection must not
        # be what the pull requests are matched against.
        self.assertEqual(next_task.taken([AREAS[3]], AREA_PULLS), {"Biology/population-genetics/fixation": [51]})
        self.assertEqual(next_task.taken([AREAS[4]], AREA_PULLS), {"Chemistry/kinetics/fixation": [51]})

    def test_a_task_held_by_its_article_id_stays_out_of_its_domain(self) -> None:
        code, result, _ = areas("--json", "-n", "20", "--domain", "Biology/population-genetics")
        self.assertEqual(code, 0)
        self.assertNotIn("Biology/population-genetics/drift", ids(result["next"]))
        self.assertIn({"node_id": "Biology/population-genetics/drift", "pull_requests": [52]}, result["taken_by"])
        self.assertEqual(result["selection"], {"domains": ["Biology/population-genetics"], "type": "all",
                                               "ready": 3, "taken": 1, "free": 2})

    def test_the_selection_is_made_before_the_first_n_are_taken(self) -> None:
        # The three Algebra statements are the first three of all the tasks.
        code, result, _ = areas("--json", "-n", "3")
        self.assertEqual(ids(result["next"]), ["Algebra/t41", "Algebra/t42", "Algebra/t43"])
        code, result, _ = areas("--json", "-n", "3", "--domain", "Biology")
        self.assertEqual(code, 0)
        # Statements first, then proofs, in tasks.json's order, as without the selection.
        self.assertEqual(ids(result["next"]), ["Biology/population-genetics/fixation",
                                               "Biology/population-genetics/wright", "Biology/epidemiology/r0"])
        self.assertEqual(sorted(result["priority"]), sorted(ids(result["next"])))
        code, result, _ = areas("--json", "-n", "1", "--domain", "Chemistry", "--type", "proof")
        self.assertEqual(ids(result["next"]), ["Chemistry/kinetics/fixation"])
        # The nodes too: the first free node of all is in Biology.
        code, result, _ = areas("--json", "-n", "1", "--type", "graph")
        self.assertEqual(ids(result["graph"]["next"]), ["Biology/population-genetics/selection"])
        code, result, _ = areas("--json", "-n", "1", "--type", "graph", "--domain", "Chemistry")
        self.assertEqual(ids(result["graph"]["next"]), ["Chemistry/kinetics/rates"])

    def test_a_domain_is_a_start_of_node_ids_that_ends_at_a_slash_compared_without_case(self) -> None:
        cases = {
            ("Biology",): ["Biology/population-genetics/fixation", "Biology/population-genetics/wright",
                           "Biology/epidemiology/r0", "Biology/population-genetics-extra/other"],
            ("biology",): ["Biology/population-genetics/fixation", "Biology/population-genetics/wright",
                           "Biology/epidemiology/r0", "Biology/population-genetics-extra/other"],
            ("Biology/population-genetics",): ["Biology/population-genetics/fixation",
                                               "Biology/population-genetics/wright"],
            ("Biology/epidemiology/r0",): ["Biology/epidemiology/r0"],
            ("Bio",): [], ("Biology/population",): [], ("BiologyX",): ["BiologyX/thing"],
            # Of several domains, in tasks.json's order, whatever the order of the domains.
            ("Biology/epidemiology", "Chemistry"): ["Chemistry/kinetics/fixation", "Biology/epidemiology/r0"],
        }
        for domains, expected in cases.items():
            args = [part for name in domains for part in ("--domain", name)]
            code, result, err = areas("--json", "-n", "20", "--type", "formalization", *args)
            self.assertEqual((code, err), (0, ""), domains)
            self.assertEqual(ids(result["next"]), expected, domains)
            self.assertEqual(result["selection"]["domains"], list(domains))
            self.assertEqual(result["selection"]["free"], len(expected), domains)
        # A domain given twice, in any case, is one domain, as first written.
        code, result, _ = areas("--json", "--type", "formalization", "--domain", "Chemistry", "--domain", "chemistry", "--domain", "CHEMISTRY")
        self.assertEqual(result["selection"]["domains"], ["Chemistry"])
        self.assertEqual(ids(result["next"]), ["Chemistry/kinetics/fixation"])

    def test_a_domain_that_is_no_start_of_a_node_id_is_refused_before_anything_is_read(self) -> None:
        for name in ("", "/", "/Biology", "Biology/", "Biology//genetics", " Biology", "Biology /genetics"):
            site = Site(tasks=AREA_TASKS)
            code, err = refused(site, "--domain", "Chemistry", "--domain", name)
            self.assertEqual(code, 2, name)
            self.assertIn("expected a node id or the start of one", err, name)
            self.assertEqual(site.read, [], name)
        self.assertEqual(refused(Site(), "--domain")[0], 2)

    def test_a_domain_and_a_priority_area_take_the_same_names_each_with_its_own_error(self) -> None:
        names = {"Biology": True, "Biology/population-genetics": True, "biology/x y": True, "": False, "/": False,
                 "/Biology": False, "Biology/": False, "Biology//x": False, " Biology": False, "Biology /x": False}
        for name, good in names.items():
            self.assertEqual(next_task.area_name(name), good, name)
            code, err = refused(Site(tasks=AREA_TASKS), "--domain", name)
            if good:
                self.assertIsNone(code, name)
            else:
                self.assertEqual(code, 2, name)
                self.assertIn("expected a node id or the start of one", err, name)
            with tempfile.TemporaryDirectory() as folder:
                path = Path(folder) / "priorities.json"
                path.write_text(json.dumps({"schema": next_task.PRIORITIES_SCHEMA, "default": 1, "weights": {name: 2}}))
                if good:
                    self.assertEqual(next_task.load_priorities(path)["weights"], {name: 2})
                else:
                    with self.assertRaisesRegex(next_task.Failure, "is not a node id or the start of one"):
                        next_task.load_priorities(path)

    def test_within(self) -> None:
        self.assertTrue(next_task.within("Biology/a", []))
        self.assertTrue(next_task.within("Biology/a", ["BIOLOGY"]))
        self.assertTrue(next_task.within("Biology", ["Biology"]))
        self.assertFalse(next_task.within("Biology", ["Biology/a"]))
        self.assertFalse(next_task.within("BiologyX/a", ["Biology"]))
        self.assertTrue(next_task.within("Chemistry/a", ["Biology", "Chemistry"]))

    def test_a_type_keeps_one_kind_of_task(self) -> None:
        code, result, _ = areas("--json", "-n", "20", "--type", "statement")
        self.assertEqual(code, 0)
        self.assertEqual(ids(result["next"]), ["Algebra/t41", "Algebra/t42", "Algebra/t43",
                                               "Biology/population-genetics/fixation",
                                               "Biology/population-genetics/wright"])
        self.assertEqual(result["selection"], {"domains": [], "type": "statement", "ready": 5, "taken": 0, "free": 5})
        self.assertNotIn("graph", result)
        code, result, _ = areas("--json", "-n", "20", "--type", "proof", "--domain", "Biology")
        self.assertEqual(ids(result["next"]), ["Biology/epidemiology/r0", "Biology/population-genetics-extra/other"])
        self.assertEqual(result["selection"], {"domains": ["Biology"], "type": "proof", "ready": 3, "taken": 1,
                                               "free": 2})

    def test_type_graph_uses_dispatch_and_all_allocates_one_category(self) -> None:
        code, result, err = areas("--json", "-n", "20", "--type", "graph", "--domain", "Biology")
        self.assertEqual((code, err), (0, ""))
        self.assertEqual(ids(result["next"]), ["Biology/population-genetics/selection"])
        self.assertTrue(all(row["phase"] == "graph" for row in result["next"]))
        self.assertEqual(result["priority"], {"Biology/population-genetics/selection": 1})
        self.assertEqual(result["selection"], {"domains": ["Biology"], "type": "graph", "ready": 0, "taken": 0,
                                               "free": 0})
        graph = result["graph"]
        self.assertEqual(ids(graph["next"]), ["Biology/population-genetics/selection"])
        self.assertEqual(graph["selection"], {"to_expand": 2, "taken": 1, "free": 1})
        self.assertEqual((graph["to_expand"], graph["taken"], graph["free"]), (4, 1, 3))
        self.assertEqual(graph["taken_by"], [{"node_id": "Biology/epidemiology/sir", "pull_requests": [53]}])
        # all and the compatibility spelling --graph select one category, not N from each pool.
        code, every, _ = areas("--json", "-n", "2", "--type", "all")
        code, legacy, _ = areas("--json", "-n", "2", "--graph")
        self.assertEqual(every.pop("selection"), {"domains": [], "type": "all", "ready": 10, "taken": 1, "free": 9})
        self.assertEqual(every["graph"].pop("selection"), {"to_expand": 4, "taken": 1, "free": 3})
        self.assertEqual(every, legacy)
        self.assertEqual((len(legacy["next"]), len(legacy["graph"]["next"])), (2, 0))
        self.assertEqual(legacy["allocation"]["next_type"], "formalization")
        self.assertEqual(areas("--json", "-n", "2", "--graph", "--type", "all")[1], areas("--json", "-n", "2",
                                                                                         "--type", "all")[1])
        # Domain-local counts can choose graph work even when the global allocation chooses formalization.
        code, result, _ = areas("--json", "--graph", "--domain", "Chemistry")
        self.assertEqual(result["selection"]["type"], "all")
        self.assertEqual((ids(result["next"]), ids(result["graph"]["next"])),
                         (["Chemistry/kinetics/rates"], ["Chemistry/kinetics/rates"]))

    def test_graph_with_another_type_is_refused_before_anything_is_read(self) -> None:
        for kind in ("statement", "proof", "formalization", "graph"):
            site = graph_site()
            code, err = refused(site, "--graph", "--type", kind)
            self.assertEqual(code, 2)
            self.assertIn(f"does not go with --type {kind}", err)
            self.assertEqual(site.read, [])
        self.assertEqual(refused(Site(), "--type", "statements")[0], 2)

    def test_the_counts_of_all_the_tasks_stay_and_the_selection_has_its_own(self) -> None:
        code, plain, _ = areas("--json", "-n", "20", "--graph")
        self.assertNotIn("selection", plain)
        self.assertNotIn("selection", plain["graph"])
        for args in (("--graph", "--domain", "Biology"), ("--type", "proof"), ("--type", "graph"),
                     ("--type", "all", "--domain", "Nowhere"), ("--domain", "Chemistry", "--type", "statement")):
            code, result, _ = areas("--json", "-n", "20", *args)
            self.assertEqual(code, 0, args)
            self.assertIn("selection", result)
            self.assertEqual("graph" in result, "proof" not in args and "statement" not in args, args)
            for key in ("ready", "taken", "free", "taken_by", "commit", "commit_date"):
                self.assertEqual(result[key], plain[key], (args, key))
            if "graph" in result:
                for key in ("to_expand", "taken", "free", "taken_by"):
                    self.assertEqual(result["graph"][key], plain["graph"][key], (args, key))
        code, result, _ = areas("--json", "--domain", "Nowhere")
        self.assertEqual((result["next"], result["selection"]["ready"], result["selection"]["free"]), ([], 0, 0))

    def test_lists_from_two_builds_still_stop_a_selection(self) -> None:
        for args in (("--type", "graph"), ("--type", "all"), ("--graph", "--domain", "Algebra")):
            code, out, err = run(graph_site(dict(GRAPH, commit="d" * 40)), *args, env=TOKEN)
            self.assertEqual((code, out), (1, ""), args)
            self.assertIn("run this script again in a few minutes", err)
        # Without the graph, it is not read.
        site = graph_site(dict(GRAPH, commit="d" * 40))
        self.assertEqual(run(site, "--type", "proof", env=TOKEN)[0], 0)
        self.assertNotIn(next_task.GRAPH_TASKS, [url for url, _ in site.read])

    def test_the_graph_types_read_this_repositorys_pull_requests_only(self) -> None:
        for kind in ("graph", "all"):
            site = graph_site()
            code, err = refused(site, "--type", kind, "--repo", "someone/fork")
            self.assertEqual(code, 2)
            self.assertIn(f"--type {kind} lists this repository's graph", err)
            self.assertEqual(site.read, [])
        self.assertEqual(run(Site(), "--type", "proof", "--repo", REPO, env=TOKEN)[0], 0)

    def test_the_text_says_what_it_selected(self) -> None:
        code, out, _ = areas("-n", "1", "--domain", "Biology", "--domain", "Chemistry", "--type", "proof")
        self.assertEqual(code, 0)
        self.assertIn("10 ready tasks at cccccccccccc; pull requests take 1 of them, so 9 are free.\n"
                      "Selected the proofs under Biology, Chemistry: 4 ready; pull requests take 1 of them, so 3 are "
                      "free.\n", out)
        self.assertIn("proof: Task 32", out)
        self.assertEqual(out.count("\n  article id"), 1)
        code, out, _ = areas("-n", "5", "--type", "graph", "--domain", "Biology")
        self.assertNotIn("Selected the tasks", out)
        self.assertNotIn("\n  article id", out)
        self.assertIn("4 nodes to expand; pull requests take 1 of them, so 3 are free.\nSelected the nodes under "
                      "Biology: 2 to expand; pull requests take 1 of them, so 1 are free.", out)
        self.assertIn("expand: Node Biology/population-genetics/selection", out)
        code, out, _ = areas("-n", "1")
        self.assertNotIn("Selected", out)


class Lookups(unittest.TestCase):
    """--lookup asks GitHub for the pull requests from each candidate's claim branch instead of reading them all."""

    def test_a_claim_branch_takes_its_task_and_no_list_is_read(self) -> None:
        # #31 is open from task 2's claim branch, onto another base; #32 merged into main after the list's commit from
        # task 1's, #33 before it from task 4's, and #34 closed unmerged from task 7's. Without --saved-claims, the
        # article id in #1's body, task 5 in #2's branch and the others take nothing: no list of pull requests is read.
        open_pulls = OPEN_PULLS + [pull(31, branch=branch_of(ITEMS[1]["article_id"]), base="other")]
        merged = {**MERGED_PULLS,
                  32: pull(32, branch=branch_of(ITEMS[0]["article_id"]), merged_at="2026-11-20T18:00:00Z"),
                  33: pull(33, branch=branch_of(ITEMS[3]["article_id"]), merged_at="2026-11-20T11:00:00Z"),
                  34: pull(34, branch=branch_of(ITEMS[6]["article_id"]))}
        site = Site(open_pages=(open_pulls,), merged=merged)
        code, out, err = run(site, "--json", "--lookup", "--type", "formalization", "-n", "10", env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        result = json.loads(out)
        self.assertEqual([row["node_id"] for row in result["next"]],
                         ["Algebra/t5", "Algebra/t3", "Algebra/t4", "Algebra/t6", "Algebra/t7", "Algebra/t8"])
        self.assertEqual(result["next"][0], claiming(ITEMS[4]))
        self.assertEqual(result["taken_by"], [{"node_id": "Algebra/t2", "pull_requests": [31]},
                                              {"node_id": "Algebra/t1", "pull_requests": [32]}])
        self.assertEqual(site.branch_lookups, [[branch_of(ITEMS[n]["article_id"]) for n in (1, 4, 0, 2, 3, 5, 6, 7)]])
        self.assertEqual(result["lookup"], {"tasks": 8, "nodes": 0, "requests": 1, "saved_claims": None})
        self.assertEqual((site.open_listings, site.listings, site.asked, site.recent_reads), ([], [], [], 0))
        self.assertNotIn(SEARCH, [url[:len(SEARCH)] for url, _ in site.read])
        code, out, _ = run(Site(open_pages=(open_pulls,), merged=merged), "--lookup", "--type", "formalization",
                           env=TOKEN)
        self.assertIn("8 ready tasks at cccccccccccc; looked up the claim branches of 8 of them and of 0 nodes to "
                      "expand, in 1 requests: 2 tasks taken, 6 free.", out)

    def test_branches_are_asked_a_hundred_at_a_time_and_only_as_far_as_needed(self) -> None:
        items = [item(1000 + n, "statement", f"Many.s{n}") for n in range(250)]
        claims = [pull(2000 + n, branch=branch_of(items[n]["article_id"])) for n in range(120)]
        site = Site(tasks=dict(TASKS, items=items), open_pages=(claims,), merged={})
        code, out, err = run(site, "--json", "--lookup", "--type", "formalization", "-n", "5", env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        result = json.loads(out)
        self.assertEqual([row["node_id"] for row in result["next"]], [items[n]["node_id"] for n in range(120, 125)])
        self.assertEqual([len(asked) for asked in site.branch_lookups], [100, 100])
        self.assertEqual(result["lookup"], {"tasks": 200, "nodes": 0, "requests": 2, "saved_claims": None})
        self.assertEqual((result["taken"], result["free"]), (120, 80))

    def test_saved_claims_count_as_taken_and_are_not_looked_up(self) -> None:
        with tempfile.TemporaryDirectory() as folder:
            saved = Path(folder) / "report.json"
            code, out, _ = run(Site(), "--json", "-n", "1", env=TOKEN)
            self.assertEqual(code, 0)
            saved.write_text(out)
            site = Site()
            code, out, err = run(site, "--json", "--lookup", "--saved-claims", str(saved), "--type", "formalization",
                                 "-n", "10", env=TOKEN)
            self.assertEqual((code, err), (0, ""))
            result = json.loads(out)
            # The full read found t3, t5, t6 and t8 taken; the others are looked up.
            self.assertEqual([row["node_id"] for row in result["next"]],
                             ["Algebra/t2", "Algebra/t1", "Algebra/t4", "Algebra/t7"])
            self.assertEqual(site.branch_lookups, [[branch_of(ITEMS[n]["article_id"]) for n in (1, 0, 3, 6)]])
            self.assertEqual((result["taken"], result["lookup"]["saved_claims"]), (4, str(saved)))
            # A report that --lookup wrote lists only what it looked up.
            saved.write_text(out)
            code, _, err = run(Site(), "--lookup", "--saved-claims", str(saved), env=TOKEN)
        self.assertEqual(code, 1)
        self.assertIn("without --lookup", err)

    def test_lookup_needs_a_token_and_saved_claims_need_lookup(self) -> None:
        code, _, err = run(Site(), "--lookup")
        self.assertEqual(code, 1)
        self.assertIn("needs a token", err)
        with self.assertRaises(SystemExit):
            run(Site(), "--saved-claims", "report.json", env=TOKEN)

    def test_allocation_replays_the_claim_branches_of_the_newest_pull_requests(self) -> None:
        # Since the list's commit two statements were claimed, then a node: 1, 2, then 2 - 3 = -1, so formalization.
        # #63, claimed before the commit, takes its task but does not enter the balance.
        items = [item(101 + n, "statement", f"Allocation.f{n}") for n in range(6)]
        nodes = [node(f"GraphWork/g{n}") for n in range(3)]
        pulls = [pull(60, branch=branch_of(items[0]["article_id"]), created_at="2026-11-21T01:00:00Z"),
                 pull(61, branch=branch_of(items[1]["article_id"]), created_at="2026-11-21T02:00:00Z"),
                 pull(62, branch=branch_of("GraphWork/g0"), created_at="2026-11-21T03:00:00Z"),
                 pull(63, branch=branch_of(items[2]["article_id"]), created_at="2026-11-19T00:00:00Z")]
        site = graph_site(dict(GRAPH, nodes=nodes), tasks=dict(TASKS, items=items), open_pages=(pulls,), merged={})
        code, out, err = run(site, "--json", "--lookup", "-n", "2", env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        result = json.loads(out)
        allocation = result["allocation"]
        self.assertEqual((allocation["recent_work"], allocation["feedback"]["balance"], allocation["next_type"]),
                         ({"formalization": 2, "graph": 1}, -1, "formalization"))
        self.assertEqual([row["node_id"] for row in result["next"]], [items[3]["node_id"], items[4]["node_id"]])
        self.assertEqual(result["graph"]["taken_by"], [{"node_id": "GraphWork/g0", "pull_requests": [62]}])
        self.assertEqual(result["lookup"], {"tasks": 6, "nodes": 3, "requests": 3, "saved_claims": None})
        # With no claim since the commit the balance is 0, so graph, with the nodes' claim branches.
        site = graph_site(dict(GRAPH, nodes=nodes), tasks=dict(TASKS, items=items), open_pages=([],), merged={})
        result = json.loads(run(site, "--json", "--lookup", "-n", "2", env=TOKEN)[1])
        self.assertEqual(result["allocation"]["next_type"], "graph")
        self.assertEqual([(row["phase"], row["claim_branch"]) for row in result["next"]],
                         [("graph", branch_of("GraphWork/g0")), ("graph", branch_of("GraphWork/g1"))])

    def test_a_full_read_takes_a_node_by_its_claim_branch_too(self) -> None:
        pulls = [pull(70, "Graph work", "", branch=branch_of("Combinatorics/ramsey"))]
        code, out, err = run(graph_site(open_pages=(pulls,), merged={}), "--json", "--type", "graph", "-n", "10",
                             env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        self.assertIn({"node_id": "Combinatorics/ramsey", "pull_requests": [70]}, json.loads(out)["graph"]["taken_by"])

    def test_claim_branches(self) -> None:
        self.assertEqual(next_task.claim_branch("af_" + "A" * 24), "claim/af_" + "a" * 24)
        node_id = "Algebra/groups/sylow, part 2 [draft]?"
        self.assertEqual(next_task.claim_branch(node_id),
                         "claim/node-" + hashlib.sha256(node_id.encode()).hexdigest()[:24])


class BranchCheck(unittest.TestCase):
    """--branch-check says whether a pull request comes from the claim branch that its description names."""

    def check(self, pull_request: object, actions: bool = False) -> tuple[int, str, str]:
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "event.json"
            path.write_text(json.dumps(pull_request))
            return run(Site(), "--branch-check", str(path), env={"GITHUB_ACTIONS": "true"} if actions else {})

    def test_a_single_claim_comes_from_its_claim_branch(self) -> None:
        task = ITEMS[0]["article_id"]
        event = {"pull_request": {"body": f"Proves it.\r\n\r\nTasks: {task}", "head": {"ref": f"claim/{task}"}}}
        self.assertEqual(self.check(event), (0, f"claim/{task}: nothing to say\n", ""))
        code, out, _ = self.check({"body": f"Tasks: `{task}`", "branch": "topic"}, actions=True)
        self.assertEqual(code, 0)
        self.assertTrue(out.startswith("::warning title=Claim branch::"), out)
        self.assertIn(f"should come from the branch claim/{task}, not topic", out)
        # A node on a Nodes: line is the claim, even beside its annotation's article id.
        node_id = "Algebra/groups/sylow"
        self.assertEqual(self.check({"body": f"Nodes: `{node_id}`\nTasks: {task}", "branch": branch_of(node_id)}),
                         (0, f"{branch_of(node_id)}: nothing to say\n", ""))

    def test_several_claims_or_none(self) -> None:
        ids = [row["article_id"] for row in ITEMS[:3]]
        code, out, _ = self.check({"body": "Tasks: " + ", ".join(ids), "branch": "batch"})
        self.assertEqual(code, 0)
        self.assertTrue(out.startswith("notice: this pull request claims 3 tasks"), out)
        code, out, _ = self.check({"body": "No claim here.", "branch": f"claim/{ids[0]}"})
        self.assertTrue(out.startswith("warning: ") and "names no task" in out, out)
        self.assertEqual(self.check({"body": None, "branch": "typo"}), (0, "typo: nothing to say\n", ""))

    def test_nothing_in_the_pull_request_forges_a_workflow_command(self) -> None:
        code, out, _ = self.check({"body": "Nodes: Algebra/x%0A::error::forged", "branch": "topic\n::error::forged"},
                                  actions=True)
        self.assertEqual((code, out.count("\n")), (0, 1))
        self.assertNotIn("%0A", out.replace("%250A", ""))

    def test_a_file_without_a_pull_request_fails(self) -> None:
        for content in ("[]", "{}", "not json"):
            with self.subTest(content=content), tempfile.TemporaryDirectory() as folder:
                path = Path(folder) / "event.json"
                path.write_text(content)
                code, _, err = run(Site(), "--branch-check", str(path))
                self.assertEqual(code, 1)
                self.assertIn("holds no pull request", err)

    def test_the_workflow_checks_each_pull_request_with_its_event(self) -> None:
        workflow = (Path(__file__).resolve().parents[2] / ".github" / "workflows" / "claim-branch.yml").read_text()
        self.assertIn("pull_request:\n    types: [opened, reopened, edited]", workflow)
        self.assertNotIn("pull_request_target", workflow)
        self.assertIn("permissions:\n  contents: read", workflow)
        self.assertIn('python3 -I scripts/graph/next_task.py --branch-check "$GITHUB_EVENT_PATH"', workflow)


class Abbreviations(unittest.TestCase):
    def test_every_abbreviation_of_an_older_option_still_names_it(self) -> None:
        # Python's argparse takes any unambiguous start of a long option. --domain and --type must not take one
        # away: --t named --tasks, the only option then starting so.
        with tempfile.TemporaryDirectory() as folder:
            tasks, priorities = Path(folder) / "tasks.json", Path(folder) / "priorities.json"
            tasks.write_text(json.dumps(TASKS))
            priorities.write_text(json.dumps({"schema": next_task.PRIORITIES_SCHEMA, "default": 1, "weights": {}}))
            older = {"--count": ["2"], "--json": [], "--tasks": [str(tasks)], "--priorities": [str(priorities)],
                     "--repo": [REPO], "--graph": []}
            for option, value in older.items():
                expected = run(graph_site(), "--json", option, *value, env=TOKEN)
                self.assertEqual(expected[0], 0, option)
                for end in range(3, len(option)):
                    spellings = [[option[:end], *value]] + ([[f"{option[:end]}={value[0]}"]] if value else [])
                    for spelling in spellings:
                        self.assertEqual(run(graph_site(), "--json", *spelling, env=TOKEN), expected, spelling)


class Allocation(unittest.TestCase):
    def site(self, pulls=(), items=None, nodes=None) -> Site:
        tasks = dict(TASKS, items=[item(101 + n, "statement", f"Allocation.f{n}") for n in range(12)]
                     if items is None else items)
        graph = dict(GRAPH, nodes=[node(f"GraphWork/g{n}") for n in range(5)] if nodes is None else nodes)
        return graph_site(graph, tasks=tasks, open_pages=(list(pulls),), merged={})

    def test_default_returns_graph_work_in_the_same_dispatch_field_without_a_flag(self) -> None:
        for count in (1, 5, 20):
            code, out, err = run(self.site(), "--json", "-n", str(count), env=TOKEN)
            self.assertEqual((code, err), (0, ""))
            result = json.loads(out)
            self.assertEqual(result["allocation"]["graph_share"], {"numerator": 1, "denominator": 4})
            self.assertEqual(result["allocation"]["next_type"], "graph")
            self.assertTrue(result["next"])
            self.assertTrue(all(row["phase"] == "graph" for row in result["next"]))
            self.assertEqual([row["claim_target"] for row in result["next"]], ids(result["next"]))
            self.assertEqual(ids(result["next"]), ids(result["graph"]["next"]))
            self.assertLessEqual(len(result["next"]), count)

    def test_sequential_claims_give_one_graph_task_per_four_for_any_count_and_alternative(self) -> None:
        for count in (1, 5, 20):
            pulls, kinds = [], []
            for step in range(16):
                code, out, err = run(self.site(pulls), "--json", "-n", str(count), env=TOKEN)
                self.assertEqual((code, err), (0, ""))
                result = json.loads(out)
                selected = result["next"][-1]  # Choosing another suggestion must not dodge the category.
                kind = "graph" if selected["phase"] == "graph" else "formalization"
                self.assertEqual(kind, result["allocation"]["next_type"])
                self.assertTrue(all((row["phase"] == "graph") == (kind == "graph") for row in result["next"]))
                if kind == "formalization":
                    self.assertEqual(result["graph"]["next"], [])
                kinds.append(kind)
                pulls.append(pull(300 + step, body=f"Claim: {selected['claim_target']}"))
                if (step + 1) % 4 == 0:
                    self.assertEqual(4 * kinds.count("graph"), step + 1)
            self.assertEqual(kinds, ["graph", "formalization", "formalization", "formalization"] * 4)

    def test_repeated_reads_do_not_reset_or_advance_the_allocation(self) -> None:
        site = self.site([pull(400, body="GraphWork/g0")])
        reports = [json.loads(run(site, "--json", env=TOKEN)[1]) for _ in range(3)]
        self.assertEqual(reports[0], reports[1])
        self.assertEqual(reports[1], reports[2])
        self.assertEqual(reports[0]["allocation"]["next_type"], "formalization")

    def test_one_unit_per_recent_claiming_pr_caps_bulk_mentions_and_repeated_rows(self) -> None:
        tasks = [item(501 + n, "statement", f"Allocation.a{n}") for n in range(5)]
        body = " ".join(row["article_id"] for row in tasks[:3])
        one = pull(500, body=body)
        result = json.loads(run(self.site([one, one], items=tasks), "--json", env=TOKEN)[1])
        self.assertEqual(result["allocation"]["recent_work_prs"], 1)
        self.assertEqual(result["allocation"]["recent_work"], {"formalization": 1, "graph": 0})
        self.assertEqual(result["allocation"]["next_type"], "graph")
        pulls = [one, pull(501, body=tasks[0]["article_id"]),
                 pull(502, body="GraphWork/g0 GraphWork/g1"), pull(503, body="GraphWork/g1")]
        result = json.loads(run(self.site(pulls, items=tasks), "--json", env=TOKEN)[1])
        self.assertEqual(result["allocation"]["recent_work_prs"], 4)
        self.assertEqual(result["allocation"]["recent_work"], {"formalization": 2, "graph": 2})
        self.assertEqual(result["allocation"]["next_type"], "formalization")

    def test_mixed_expansion_claim_counts_once_as_graph_work(self) -> None:
        task = item(901, "statement", "Allocation.related")
        p = pull(902, body=f"Nodes: GraphWork/g0\nTasks: {task['article_id']}")
        result = json.loads(run(self.site([p], items=[task, item(903, "statement", "Allocation.free")]),
                                "--json", env=TOKEN)[1])
        self.assertEqual(result["allocation"]["recent_work"], {"formalization": 0, "graph": 1})
        self.assertEqual(result["allocation"]["recent_work_prs"], 1)

    def test_cursor_is_scoped_to_domains_after_matching_every_task(self) -> None:
        _, local, _ = areas("--json", "--domain", "Biology/population-genetics")
        self.assertEqual(local["allocation"]["recent_work_prs"], 1)
        self.assertEqual(local["allocation"]["recent_work"], {"formalization": 1, "graph": 0})
        self.assertEqual(local["allocation"]["next_type"], "graph")
        _, wider, _ = areas("--json", "--domain", "Biology")
        self.assertEqual(wider["allocation"]["recent_work_prs"], 2)
        self.assertEqual(wider["allocation"]["next_type"], "formalization")
        _, fresh, _ = areas("--json", "--domain", "Chemistry")
        self.assertEqual(fresh["allocation"]["recent_work_prs"], 0)
        self.assertEqual(fresh["allocation"]["next_type"], "graph")

    def test_domains_choose_the_cohort_but_a_prs_category_comes_from_the_whole_graph(self) -> None:
        claimed, free = item(1401, "statement", "Cross.a0"), item(1402, "statement", "Cross.a1")
        nodes = [node("Algebra/cross/free"), node("Biology/cross/claimed"), node("Biology/other/free"),
                 node("Chemistry/cross/other")]
        mixed = pull(1500, body=f"Formal: {claimed['article_id']}\nGraph: Biology/cross/claimed")
        unrelated = pull(1501, body="Chemistry/cross/other")
        for pulls, unfiltered_graph in (([mixed, mixed], 1), ([mixed, unrelated, mixed], 2)):
            site = lambda: self.site(pulls, items=[claimed, free], nodes=nodes)  # noqa: E731
            # The mixed PR claims an expansion node, so it is graph work under every selection, counted once.
            result = json.loads(run(site(), "--json", env=TOKEN)[1])
            self.assertEqual(result["allocation"]["recent_work"], {"formalization": 0, "graph": unfiltered_graph})
            self.assertEqual(result["allocation"]["feedback"]["balance"], -3 * unfiltered_graph)
            self.assertEqual(result["allocation"]["next_type"], "formalization")
            local = json.loads(run(site(), "--json", "--domain", "Algebra", env=TOKEN)[1])
            # A pure out-of-domain graph claim does not enter Algebra's cohort.
            self.assertEqual(local["allocation"]["recent_work"], {"formalization": 0, "graph": 1})
            self.assertEqual(local["allocation"]["recent_work_prs"], 1)
            self.assertEqual(local["allocation"]["feedback"]["balance"], -3)
            self.assertEqual((local["allocation"]["preferred_type"], local["allocation"]["next_type"],
                              local["allocation"]["reason"]), ("formalization", "formalization", "share"))
            self.assertEqual([row["claim_target"] for row in local["next"]], [free["article_id"]])
            biology = json.loads(run(site(), "--json", "--domain", "Biology", env=TOKEN)[1])
            self.assertEqual(biology["allocation"]["recent_work"], {"formalization": 0, "graph": 1})
            self.assertEqual(biology["allocation"]["feedback"]["balance"], -3)
            # Biology has no formalization task, so its free graph node is the reported fallback.
            self.assertEqual((biology["allocation"]["next_type"], biology["allocation"]["reason"]),
                             ("graph", "formalization_pool_empty"))
            self.assertEqual(ids(biology["next"]), ["Biology/other/free"])
        chemistry = json.loads(run(self.site([mixed, unrelated], items=[claimed, free], nodes=nodes), "--json",
                                   "--domain", "Chemistry", env=TOKEN)[1])
        self.assertEqual(chemistry["allocation"]["recent_work"], {"formalization": 0, "graph": 1})
        self.assertEqual(chemistry["allocation"]["next_type"], None)
        self.assertEqual(chemistry["allocation"]["reason"], "no_free_tasks")

    def test_recent_cycle_does_not_rebalance_historical_or_bulk_claims(self) -> None:
        tasks = [item(1001 + n, "statement", f"Allocation.bulk{n}") for n in range(1000)]
        body = " ".join(row["article_id"] for row in tasks[:900])
        old = pull(700, body=body, created_at="2026-11-19T00:00:00Z")
        result = json.loads(run(self.site([old], items=tasks), "--json", env=TOKEN)[1])
        self.assertEqual(result["allocation"]["recent_work_prs"], 0)
        recent = pull(701, body=body)
        result = json.loads(run(self.site([recent], items=tasks), "--json", env=TOKEN)[1])
        self.assertEqual(result["allocation"]["recent_work_prs"], 1)
        self.assertEqual(result["allocation"]["recent_work"], {"formalization": 1, "graph": 0})
        self.assertEqual(result["allocation"]["next_type"], "graph")
        result = json.loads(run(self.site([recent, pull(702, body="GraphWork/g0")], items=tasks),
                                "--json", env=TOKEN)[1])
        self.assertEqual(result["allocation"]["next_type"], "formalization")
        self.assertEqual(result["allocation"]["feedback"]["balance"], -2)
        self.assertEqual(next_task.allocate(0, True, True)["next_type"], "graph")
        self.assertEqual(next_task.allocate(45, True, True)["next_type"], "graph")
        self.assertEqual(next_task.allocate(-1, True, True)["next_type"], "formalization")
        for bad in (-46, 46, True, 1.0, "0", None):
            with self.assertRaises(ValueError):
                next_task.allocate(bad, True, True)

    @staticmethod
    def choose(pulls: list[dict], formal: set[int], graph: set[int]) -> str:
        balance = next_task.recent_work(pulls, formal, graph, TASKS["commit_date"])["balance"]
        return next_task.allocate(balance, True, True)["next_type"]

    @staticmethod
    def claim(pulls: list[dict], formal: set[int], graph: set[int], kind: str, number: int,
              created_at: str = "2026-11-21T00:00:00Z") -> None:
        pulls.append(pull(number, created_at=created_at))
        (graph if kind == "graph" else formal).add(number)

    @staticmethod
    def runs(kinds: list[str]) -> dict[str, int]:
        """The longest run of each category in *kinds*."""
        longest = {"graph": 0, "formalization": 0}
        for kind, group in groupby(kinds):
            longest[kind] = max(longest[kind], len(list(group)))
        return longest

    def test_the_report_gives_the_bounded_balance_and_no_window(self) -> None:
        task = item(101, "statement", "Allocation.f0")
        result = json.loads(run(self.site([pull(450, body=task["article_id"])]), "--json", env=TOKEN)[1])
        allocation = result["allocation"]
        self.assertNotIn("work_window", allocation)
        self.assertEqual(allocation["recent_work"], {"formalization": 1, "graph": 0})
        self.assertEqual(allocation["recent_work_prs"], 1)
        self.assertEqual(allocation["feedback"],
                         {"balance": 1, "bound": 45, "formalization_unit": 1, "graph_unit": -3})
        self.assertEqual(allocation["next_type"], "graph")
        result = json.loads(run(self.site([pull(451, body="GraphWork/g0")]), "--json", env=TOKEN)[1])
        self.assertEqual(result["allocation"]["feedback"]["balance"], -3)
        self.assertEqual(result["allocation"]["recent_work"], {"formalization": 0, "graph": 1})
        self.assertEqual(result["allocation"]["next_type"], "formalization")

    def test_the_balance_is_clamped_at_each_claim_in_creation_order(self) -> None:
        early, late = "2026-11-20T13:00:00Z", "2026-11-20T14:00:00Z"
        formal_first, formal, graph = [], set(), set()
        for n in range(50):
            self.claim(formal_first, formal, graph, "formalization", 100 + n, early)
        for n in range(16):
            self.claim(formal_first, formal, graph, "graph", 1 + n, late)
        # Clamping only the totals would give min(45, 50 - 48) = 2 and graph; clamping each claim gives -3.
        self.assertEqual(next_task.recent_work(formal_first, formal, graph, TASKS["commit_date"]),
                         {"balance": -3, "formalization": 50, "graph": 16})
        self.assertEqual(self.choose(formal_first, formal, graph), "formalization")
        # The order the API lists them in does not matter; their creation instants do.
        self.assertEqual(self.choose(list(reversed(formal_first)), formal, graph), "formalization")
        graph_first = [dict(row, created_at=late if row["number"] in formal else early) for row in formal_first]
        # -48 clamps to -45 before the formalization claims add 50.
        self.assertEqual(next_task.recent_work(graph_first, formal, graph, TASKS["commit_date"])["balance"], 5)
        self.assertEqual(self.choose(graph_first, formal, graph), "graph")
        # In one instant the PR number orders them.
        same = [dict(row, created_at=early) for row in formal_first]
        self.assertEqual(next_task.recent_work(same, formal, graph, TASKS["commit_date"])["balance"], 5)
        renumbered, formal2, graph2 = [], set(), set()
        for n in range(50):
            self.claim(renumbered, formal2, graph2, "formalization", 1 + n, early)
        for n in range(16):
            self.claim(renumbered, formal2, graph2, "graph", 100 + n, early)
        self.assertEqual(next_task.recent_work(renumbered, formal2, graph2, TASKS["commit_date"])["balance"], -3)

    def test_duplicate_rows_and_historical_claims_do_not_move_the_balance(self) -> None:
        g = pull(10, created_at="2026-11-21T00:00:00Z")
        self.assertEqual(next_task.recent_work([g, g, dict(g, created_at="2026-11-22T00:00:00Z")], set(), {10},
                                               TASKS["commit_date"]),
                         {"balance": -3, "formalization": 0, "graph": 1})
        # The earliest creation instant of a PR listed twice decides whether it is historical.
        self.assertEqual(next_task.recent_work([dict(g, created_at="2026-11-19T00:00:00Z"), g], set(), {10},
                                               TASKS["commit_date"])["balance"], 0)
        old = [pull(n, created_at="2026-11-19T00:00:00Z") for n in range(1, 101)]
        self.assertEqual(next_task.recent_work(old, set(), {row["number"] for row in old}, TASKS["commit_date"]),
                         {"balance": 0, "formalization": 0, "graph": 0})
        self.assertEqual(self.choose(old, set(), {row["number"] for row in old}), "graph")
        # A claim in the inventory's own second counts.
        edge = pull(200, created_at="2026-11-20T12:00:00Z")
        self.assertEqual(next_task.recent_work([edge], {200}, set(), TASKS["commit_date"])["balance"], 1)

    def test_a_large_formalization_cohort_gives_at_most_16_graph_claims_then_spaced_turns(self) -> None:
        pulls, formal, graph = [], set(), set()
        for n in range(238):
            self.claim(pulls, formal, graph, "formalization", 1 + n)
        self.assertEqual(next_task.recent_work(pulls, formal, graph, TASKS["commit_date"]),
                         {"balance": 45, "formalization": 238, "graph": 0})
        kinds = []
        for step in range(400):
            kind = self.choose(pulls, formal, graph)
            kinds.append(kind)
            self.claim(pulls, formal, graph, kind, 1000 + step)
        self.assertEqual(kinds[:17], ["graph"] * 16 + ["formalization"])
        settled = kinds[16:]
        self.assertEqual(settled[:8], ["formalization"] * 3 + ["graph"] + ["formalization"] * 3 + ["graph"])
        self.assertEqual(self.runs(settled), {"graph": 1, "formalization": 3})
        # No recurring bursts: never two graph turns in any four, and a quarter overall.
        self.assertTrue(all(settled[i:i + 4].count("graph") <= 1 for i in range(len(settled) - 3)))
        self.assertLess(abs(settled.count("graph") / len(settled) - 0.25), 0.01)
        self.assertEqual(next_task.recent_work(pulls, formal, graph, TASKS["commit_date"])["balance"]
                         in range(-3, 1), True)

    def test_synchronized_batches_settle_near_the_target_with_or_without_a_backlog(self) -> None:
        for backlog in (0, 238):
            for batch in (1, 2, 4, 6, 8):
                pulls, formal, graph, kinds = [], set(), set(), []
                for n in range(backlog):
                    self.claim(pulls, formal, graph, "formalization", 1 + n)
                number = backlog + 1
                for _ in range(200):
                    choice = self.choose(pulls, formal, graph)
                    kinds.append(choice)
                    for _ in range(batch):
                        self.claim(pulls, formal, graph, choice, number)
                        number += 1
                tail = kinds[40:]
                self.assertLess(abs(tail.count("graph") / len(tail) - 0.25), 0.02, (backlog, batch))
                self.assertEqual(self.runs(tail), {"graph": 1, "formalization": 3}, (backlog, batch))
                if backlog:
                    self.assertLessEqual(self.runs(kinds[:40])["graph"], 16, batch)
                else:
                    self.assertEqual(kinds[:8], ["graph", "formalization", "formalization", "formalization"] * 2)

    def test_out_of_turn_formalization_claims_cannot_consume_a_graph_turn(self) -> None:
        pulls, formal, graph, kinds, number = [], set(), set(), [], 1
        for _ in range(60):
            if self.choose(pulls, formal, graph) == "graph":
                # Another author's formalization claim lands while graph is due: graph stays due.
                self.claim(pulls, formal, graph, "formalization", number)
                number += 1
                self.assertEqual(self.choose(pulls, formal, graph), "graph")
            kind = self.choose(pulls, formal, graph)
            kinds.append(kind)
            self.claim(pulls, formal, graph, kind, number)
            number += 1
        self.assertEqual(self.runs(kinds)["graph"], 1)
        self.assertGreaterEqual(kinds.count("graph"), 15)
        # Across every claim, compliant or not, graph still takes a quarter.
        self.assertEqual(4 * len(graph), len(formal) + len(graph))
        # Formalization-only arrivals alone move the balance back to a graph turn.
        pulls, formal, graph = [], set(), {1}
        pulls.append(pull(1))
        self.assertEqual(self.choose(pulls, formal, graph), "formalization")
        for n in range(2, 5):
            self.claim(pulls, formal, graph, "formalization", n)
        self.assertEqual(self.choose(pulls, formal, graph), "graph")

    def test_text_reports_allocation_and_selected_pool_fallback(self) -> None:
        code, out, err = run(self.site(), env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("Allocation targets 1/4 graph work: 0 formalization and 0 graph claiming PRs", out)
        self.assertIn("Next: graph.", out)
        code, out, err = run(self.site(nodes=[]), env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("Next: formalization.", out)
        self.assertIn("No free graph work; using formalization instead.", out)

    def test_valid_empty_selected_pools_are_explicit_fallbacks_or_no_work(self) -> None:
        result = json.loads(run(self.site(nodes=[]), "--json", env=TOKEN)[1])
        self.assertEqual(result["allocation"]["next_type"], "formalization")
        self.assertEqual(result["allocation"]["reason"], "graph_pool_empty")
        result = json.loads(run(self.site([pull(600, body="GraphWork/g0")]), "--json",
                                "--domain", "GraphWork", env=TOKEN)[1])
        self.assertEqual(result["allocation"]["next_type"], "graph")
        self.assertEqual(result["allocation"]["reason"], "formalization_pool_empty")
        result = json.loads(run(self.site(), "--json", "--domain", "Nowhere", env=TOKEN)[1])
        self.assertEqual(result["next"], [])
        self.assertEqual(result["allocation"]["next_type"], None)
        self.assertEqual(result["allocation"]["reason"], "no_free_tasks")

    def test_empty_input_task_list_is_still_refused(self) -> None:
        for args in ((), ("--type", "formalization"), ("--type", "statement")):
            code, out, err = run(self.site(items=[]), "--json", *args, env=TOKEN)
            self.assertEqual((code, out), (1, ""))
            self.assertIn("lists no task", err)
        with tempfile.TemporaryDirectory() as folder:
            local = Path(folder) / "tasks.json"
            local.write_text(json.dumps(dict(TASKS, items=[])))
            for args in ((), ("--type", "formalization"), ("--type", "statement")):
                code, out, err = run(self.site(), "--tasks", str(local), "--json", *args, env=TOKEN)
                self.assertEqual((code, out), (1, ""))
                self.assertIn("lists no task", err)

    def test_bad_or_missing_graph_data_is_not_a_silent_formalization_fallback(self) -> None:
        for graph in ({}, dict(GRAPH, commit="d" * 40), dict(GRAPH, commit_date="bad")):
            site = self.site(); site.pages[next_task.GRAPH_TASKS] = json.dumps(graph).encode()
            code, out, err = run(site, "--json", env=TOKEN)
            self.assertEqual((code, out), (1, ""))
            self.assertTrue(err)
            self.assertEqual(site.open_listings, [])
        site = self.site(); del site.pages[next_task.GRAPH_TASKS]
        self.assertEqual(run(site, "--json", env=TOKEN)[:2], (1, ""))

    def test_a_node_cannot_be_in_both_work_pools(self) -> None:
        site = self.site(nodes=[node("Algebra/t101")])
        code, out, err = run(site, "--json", env=TOKEN)
        self.assertEqual((code, out), (1, ""))
        self.assertIn("both work pools", err)

    def test_deploy_mismatch_is_reported_before_cross_pool_overlap(self) -> None:
        site = self.site(nodes=[node("Algebra/t101")])
        graph = json.loads(site.pages[next_task.GRAPH_TASKS])
        graph["commit"] = "d" * 40
        site.pages[next_task.GRAPH_TASKS] = json.dumps(graph).encode()
        code, out, err = run(site, "--json", env=TOKEN)
        self.assertEqual((code, out), (1, ""))
        self.assertIn("site may be deploying", err)
        self.assertNotIn("both work pools", err)

    def test_missing_claim_creation_date_cannot_silently_reset_the_cursor(self) -> None:
        site = self.site([pull(800, body="GraphWork/g0", created_at=None)])
        code, out, err = run(site, "--json", env=TOKEN)
        self.assertEqual((code, out), (1, ""))
        self.assertIn("valid created_at", err)

    def test_explicit_formalization_mode_keeps_the_old_pool_and_skips_graph(self) -> None:
        site = self.site(); site.pages[next_task.GRAPH_TASKS] = b"broken"
        code, out, err = run(site, "--json", "--type", "formalization", env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        result = json.loads(out)
        self.assertNotIn("allocation", result)
        self.assertNotIn("graph", result)
        self.assertTrue(all(row["phase"] != "graph" for row in result["next"]))
        self.assertNotIn(next_task.GRAPH_TASKS, [url for url, _ in site.read])

    def test_formalization_dispatch_uses_the_validated_article_id_as_claim_target(self) -> None:
        task = dict(item(701, "statement", "Allocation.canonical"), claim_target="not-the-article-id")
        result = json.loads(run(self.site(items=[task], nodes=[]), "--json", env=TOKEN)[1])
        self.assertEqual(result["next"][0]["claim_target"], task["article_id"])
        missing = {key: value for key, value in task.items() if key != "claim_target"}
        result = json.loads(run(self.site(items=[missing], nodes=[]), "--json", env=TOKEN)[1])
        self.assertEqual(result["next"][0]["claim_target"], task["article_id"])

    def test_other_repositories_keep_formalization_only_default(self) -> None:
        site = self.site()
        with mock.patch.object(next_task, "pull_requests", return_value=[]):
            code, out, err = run(site, "--json", "--repo", "someone/fork", env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        result = json.loads(out)
        self.assertNotIn("graph", result)
        self.assertNotIn("allocation", result)
        self.assertNotIn(next_task.GRAPH_TASKS, [url for url, _ in site.read])

    def test_a_returned_claim_target_round_trips_through_its_nodes_line(self) -> None:
        items = [item(1601, "statement", "RoundTrip.f0"), item(1602, "statement", "RoundTrip.f1")]
        nodes = [node("Algebra/part.v2"), node("Algebra/part"), node("Geometry/other")]
        pulls: list[dict] = []
        picked = json.loads(run(self.site(pulls, items=items, nodes=nodes), "--json", env=TOKEN)[1])
        self.assertEqual(picked["allocation"]["next_type"], "graph")
        row = picked["next"][0]
        self.assertEqual((row["phase"], row["claim_target"]), ("graph", "Algebra/part.v2"))
        # Prepare the claim as docs/contributing/picking-work.md says: the claim_target on a `Nodes:` line of the
        # draft's description.
        pulls.append(pull(1700, title="Expand a node", branch="graph/part-v2",
                          body=f"Nodes: {row['claim_target']}\nRelated reading: the Algebra overview."))
        again = json.loads(run(self.site(pulls, items=items, nodes=nodes), "--json", env=TOKEN)[1])
        self.assertEqual(again["graph"]["taken_by"], [{"node_id": "Algebra/part.v2", "pull_requests": [1700]}])
        self.assertEqual((again["graph"]["taken"], again["graph"]["free"]), (1, 2))
        self.assertEqual(again["allocation"]["recent_work"], {"formalization": 0, "graph": 1})
        self.assertEqual(again["allocation"]["feedback"]["balance"], -3)
        # The default now gives a formalization turn, with no graph alternatives.
        self.assertEqual(again["allocation"]["next_type"], "formalization")
        self.assertEqual(again["graph"]["next"], [])
        self.assertEqual([row["claim_target"] for row in again["next"]], [task["article_id"] for task in items])
        # Explicit graph work no longer offers the claimed node, and its neighbors stay free.
        graph = json.loads(run(self.site(pulls, items=items, nodes=nodes), "--json", "--type", "graph", env=TOKEN)[1])
        self.assertEqual(ids(graph["next"]), ["Algebra/part", "Geometry/other"])
        self.assertEqual(graph["graph"]["taken_by"], [{"node_id": "Algebra/part.v2", "pull_requests": [1700]}])

    def test_nodes_lines_match_whole_inventory_ids_and_legacy_names_still_count(self) -> None:
        items = [{"node_id": name} for name in ("Algebra/part", "Algebra/part.v2", "Algebra/part.v20", "Algebra/a, b",
                                                "Algebra/x", "Topology/y", "Topology/z")]
        pulls = [pull(1, body="Nodes: Algebra/part.v2"),
                 pull(2, body="Intro\r\n  Nodes:   `Algebra/part.v20`  \r\nmore"),
                 pull(3, body="Nodes: Algebra/a, b"),
                 pull(4, body="Nodes: Algebra/x, `Topology/y`\nNodes: Algebra/part"),
                 pull(5, title="Expand Topology/z"),
                 pull(6, body="See graph/roadmap/Algebra/x.md")]
        self.assertEqual(next_task.graph_taken(items, pulls), {
            "Algebra/part": [4], "Algebra/part.v2": [1], "Algebra/part.v20": [2], "Algebra/a, b": [3],
            "Algebra/x": [4, 6], "Topology/y": [4], "Topology/z": [5]})
        # Only a whole `Nodes:` line value or item is exact: not one inside prose, a branch name, or a longer id.
        others = [pull(7, body="See Nodes: Algebra/part.v2"), pull(8, branch="Algebra/part.v2"),
                  pull(9, body="Nodes: Algebra/part.v2x"), pull(10, body="Nodes: Algebra/part.v2/extra")]
        held = next_task.graph_taken(items, others)
        self.assertNotIn("Algebra/part.v2", held)
        self.assertNotIn("Algebra/part.v20", held)
        self.assertNotIn("Algebra/a, b", next_task.graph_taken(items, [pull(11, body="Nodes: Algebra/a")]))
        # The loader takes any nonblank id: other punctuation round-trips too, the whole value first.
        odd = [{"node_id": name} for name in ("Algebra/p(1)", "Algebra/q: r; s", "`Algebra/tick`", "Algebra/tick",
                                              "Algebra/x", "Algebra/x.md")]
        self.assertEqual(next_task.graph_taken(odd, [pull(12, body="Nodes: Algebra/p(1)"),
                                                     pull(13, body="Nodes: Algebra/q: r; s"),
                                                     pull(14, body="Nodes: `Algebra/tick`"),
                                                     pull(15, body="Nodes: Algebra/x.md")]),
                         {"Algebra/p(1)": [12], "Algebra/q: r; s": [13], "`Algebra/tick`": [14], "Algebra/x.md": [15]})
        synthetic = ["Synthetic/deep/leaf", "deep/leaf", "leaf", "Synthetic/it's +a#b.", " Synthetic/padded ",
                     "Synthetic/padded", "Synthetic/x y", "Synthetic/x"]
        inventory = [{"node_id": name} for name in synthetic]
        for name in synthetic:
            # The documented spelling, `Nodes: <claim_target>`, takes exactly that node and no neighbor.
            self.assertEqual(next_task.graph_taken(inventory, [pull(20, body=f"Intro\nNodes: {name}\nOutro")]),
                             {name: [20]}, name)
        self.assertEqual(next_task.graph_taken(inventory, [pull(21, body="Nodes: deep/leaf, Synthetic/x y")]),
                         {"deep/leaf": [21], "Synthetic/x y": [21]})
        # The suffixes of a run still count in other text, as before.
        self.assertEqual(next_task.graph_taken(inventory, [pull(22, title="Expand Synthetic/deep/leaf")]),
                         {"Synthetic/deep/leaf": [22], "deep/leaf": [22], "leaf": [22]})

    def test_a_node_id_with_a_line_break_is_refused_as_its_claim_line_cannot_spell_it(self) -> None:
        for name in ("Algebra/a\nb", "Algebra/a\rb", "Algebra/a\r\n"):
            site = self.site(nodes=[node("Algebra/ok"), node(name)])
            code, out, err = run(site, "--json", env=TOKEN)
            self.assertEqual((code, out), (1, ""), repr(name))
            self.assertIn("each with its node id on one line", err)
            self.assertEqual(site.open_listings, [])
        self.assertEqual(run(self.site(nodes=[node("Algebra/ok"), node("Algebra/a\tb")]), "--json", env=TOKEN)[0], 0)

    def test_any_case_of_this_repository_is_this_repository(self) -> None:
        for spelling in ("FacebookResearch/Atlas-Lean", "FACEBOOKRESEARCH/ATLAS-LEAN", REPO):
            for args in ((), ("--graph",), ("--type", "all")):
                unnamed = json.loads(run(self.site(), "--json", *args, env=TOKEN)[1])
                self.assertIn("allocation", unnamed)
                site = self.site()
                code, out, err = run(site, "--json", "--repo", spelling, *args, env=TOKEN)
                self.assertEqual((code, err), (0, ""), (spelling, args))
                # The site asserts GitHub's canonical owner and name in what it is asked.
                self.assertEqual(json.loads(out), unnamed, (spelling, args))
            code, out, err = run(self.site(), "--json", "--repo", spelling, "--type", "graph", env=TOKEN)
            self.assertEqual((code, err), (0, ""), spelling)
            self.assertTrue(all(row["phase"] == "graph" for row in json.loads(out)["next"]))
            result = json.loads(run(self.site(), "--json", "--repo", spelling, "--type", "formalization",
                                    env=TOKEN)[1])
            self.assertNotIn("allocation", result)
            self.assertNotIn("graph", result)
        for other in ("facebookresearch/atlas-lean-fork", "Someone/Atlas-Lean"):
            for kind in ("graph", "all"):
                site = self.site()
                code, err = refused(site, "--type", kind, "--repo", other)
                self.assertEqual(code, 2, (other, kind))
                self.assertEqual(site.read, [])
            site = self.site()
            with mock.patch.object(next_task, "pull_requests", return_value=[]) as listed:
                code, out, err = run(site, "--json", "--repo", other, env=TOKEN)
            self.assertEqual((code, err), (0, ""))
            self.assertEqual(listed.call_args.args[0], other)
            self.assertNotIn("allocation", json.loads(out))
            self.assertNotIn(next_task.GRAPH_TASKS, [url for url, _ in site.read])


def review_pr(number: int, **changes) -> dict:
    """A ready, apparently unclaimed PR in the review search, not a claimed assignment."""
    return {"number": number, "title": f"PR {number}", "state": "OPEN", "isDraft": False,
            "viewerDidAuthor": False, "headRefOid": "a" * 40, "baseRefName": "main", "author": {"login": "someone-else"},
            "repository": {"nameWithOwner": REPO}, "mergeQueueEntry": None, "reviewDecision": "REVIEW_REQUIRED",
            "reviews": {"totalCount": 0}, "comments": {"pageInfo": {"hasNextPage": False}, "nodes": []},
            **changes}


class ReviewFirst(unittest.TestCase):
    def test_default_dispatches_review_before_reading_authoring_inventories(self) -> None:
        for args in ((), ("--type", "all"), ("--graph",)):
            site = Site(permission="WRITE", review_nodes=[review_pr(12), review_pr(11)])
            site.pages[next_task.TASKS] = b"not an inventory"
            code, out, err = run(site, "--json", "-n", "1", *args, env=TOKEN)
            self.assertEqual((code, err), (0, ""))
            self.assertEqual(json.loads(out), {
                "allocation": {"next_type": "review", "reason": "review_first"},
                "viewer_login": "test-reviewer",
                "next": [{"phase": "review", "number": 12, "head": "a" * 40, "title": "PR 12",
                          "url": f"https://github.com/{REPO}/pull/12"}],
            })
            self.assertEqual(site.read, [(next_task.GRAPHQL, "secret")] * 2)
            search = site.review_reads[1]["variables"]
            self.assertIn(f"repo:{REPO} is:pr is:open base:main draft:false review:none -author:test-reviewer",
                          search["query"])
            self.assertIn("baseRefName", site.review_reads[1]["query"])
            self.assertLessEqual(search["first"], 50)
            for request in site.review_reads:
                self.assertTrue(request["query"].startswith("query("))

    def test_agent_holding_a_review_authors_until_it_releases_its_slot(self) -> None:
        # Agents using the same credential are independent: holding a review is local to the caller.
        site = Site(permission="MAINTAIN", review_nodes=[review_pr(12)])
        def pick(*args):
            code, out, err = run(site, "--json", *args, env=TOKEN)
            self.assertEqual((code, err), (0, ""))
            return json.loads(out)
        self.assertEqual(pick()["allocation"]["next_type"], "review")
        reads = len(site.review_reads)
        active = pick("--active-review", "12")
        self.assertEqual(active["allocation"]["next_type"], "formalization")
        self.assertTrue(all(row["phase"] in ("statement", "proof") for row in active["next"]))
        self.assertEqual(pick("--type", "author")["allocation"], active["allocation"])
        self.assertEqual(len(site.review_reads), reads)
        self.assertEqual(pick()["allocation"]["next_type"], "review")

    def test_review_requires_upstream_write_and_an_observed_write_scope(self) -> None:
        candidates = [review_pr(12)]
        for permission, scopes in (("READ", "repo"), ("TRIAGE", "repo"), (None, "repo"),
                                   ("WRITE", None), ("MAINTAIN", "read:org, repo:status"), ("ADMIN", "")):
            with self.subTest(permission=permission, scopes=scopes):
                site = Site(permission=permission, scopes=scopes, review_nodes=candidates)
                code, out, err = run(site, "--json", env=TOKEN)
                self.assertEqual((code, err), (0, ""))
                self.assertEqual(json.loads(out)["allocation"]["next_type"], "formalization")
                self.assertEqual(len(site.review_reads), 1)
        site = Site(permission="ADMIN", scopes="read:org, public_repo", review_nodes=candidates)
        self.assertEqual(json.loads(run(site, "--json", env=TOKEN)[1])["next"][0]["phase"], "review")

    def test_drops_own_draft_closed_queued_reviewed_and_incomplete_prs(self) -> None:
        comments = {"pageInfo": {"hasNextPage": False}, "nodes": [{"author": {"login": "other-reviewer"}}]}
        partial = {"pageInfo": {"hasNextPage": True}, "nodes": []}
        site = Site(permission="WRITE", review_nodes=[
            {}, None, review_pr(1, author={"login": "TEST-REVIEWER"}), review_pr(2, viewerDidAuthor=True),
            review_pr(3, isDraft=True), review_pr(4, state="CLOSED"), review_pr(5, mergeQueueEntry={"id": "q"}),
            review_pr(6, reviews={"totalCount": 1}), review_pr(7, comments=comments),
            review_pr(8, comments=partial), review_pr(9, repository={"nameWithOwner": "someone/fork"}),
            review_pr(10, headRefOid="invalid"), review_pr(12), review_pr(12), review_pr(13),
        ])
        code, out, err = run(site, "--json", env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        self.assertEqual([row["number"] for row in json.loads(out)["next"]], [12, 13])

    def test_stacked_or_missing_bases_cannot_be_offered_by_search(self) -> None:
        missing_base = review_pr(2)
        del missing_base["baseRefName"]
        site = Site(permission="WRITE", review_nodes=[review_pr(1, baseRefName="topic/parent"), missing_base,
                                                     review_pr(3)])
        code, out, err = run(site, "--json", env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        self.assertEqual([row["number"] for row in json.loads(out)["next"]], [3])

    def test_no_review_candidates_preserves_the_authoring_result(self) -> None:
        site = Site(permission="WRITE", review_nodes=[review_pr(12, isDraft=True)])
        self.assertEqual(run(site, "--json", env=TOKEN), run(Site(), "--json", env=TOKEN))
        self.assertEqual(len(site.review_reads), 2)

    def test_review_search_reaches_the_next_page_and_is_bounded(self) -> None:
        claimed = [review_pr(2, reviews={"totalCount": 1})]
        site = Site(permission="WRITE", review_pages=(claimed, [review_pr(5)], [review_pr(7)], [review_pr(8)]))
        code, out, err = run(site, "--json", env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        self.assertEqual([row["number"] for row in json.loads(out)["next"]], [5, 7])
        searches = [read["variables"] for read in site.review_reads[1:]]
        self.assertEqual([read["after"] for read in searches], [None, "1", "2"])
        self.assertTrue(all("sort:created-asc" in read["query"] for read in searches))

    def test_transient_review_errors_fall_back_but_access_and_quota_errors_stop(self) -> None:
        def review_error(exc, at_search):
            class FailingSite(Site):
                def permission(self, sent, received):
                    if not at_search:
                        raise exc
                    return super().permission(sent, received)

                def review_search(self, sent):
                    raise exc

            site = FailingSite(permission="WRITE")
            return site, run(site, "--json", env=TOKEN)

        for at_search in (False, True):
            _, result = review_error(next_task.TemporaryFailure("HTTP 502"), at_search)
            self.assertEqual(result, run(Site(), "--json", env=TOKEN))
            for message in ("HTTP 403", "HTTP 429"):
                site, (code, out, err) = review_error(next_task.Failure(message), at_search)
                self.assertEqual((code, out), (1, ""))
                self.assertIn(message, err)
                self.assertNotIn((next_task.TASKS, None), site.read)

    def test_reported_graphql_quota_error_does_not_start_authoring_queries(self) -> None:
        class LimitedSite(Site):
            def review_search(self, sent):
                return b'{"data":null,"errors":[{"type":"RATE_LIMITED"}]}'

        site = LimitedSite(permission="WRITE")
        code, out, err = run(site, "--json", env=TOKEN)
        self.assertEqual((code, out), (1, ""))
        self.assertIn("API limit", err)
        self.assertEqual(site.read, [(next_task.GRAPHQL, "secret")] * 2)

    def test_review_text_escapes_titles_and_explains_the_next_pick(self) -> None:
        site = Site(permission="WRITE", review_nodes=[review_pr(12, title="a\x1b[31m\nb")])
        code, out, err = run(site, env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        self.assertIn(r"PR #12: a\x1b[31m\nb", out)
        self.assertIn("atlas-review-pr", out)
        self.assertIn("--active-review PR", out)
        self.assertNotIn("open a draft pull request", out)

    def test_explicit_work_and_other_repositories_do_not_look_for_reviews(self) -> None:
        for kind in ("statement", "proof", "formalization", "graph", "author"):
            site = Site(permission="WRITE", review_nodes=[review_pr(12)])
            self.assertEqual(run(site, "--type", kind, env=TOKEN)[0], 0)
            self.assertEqual(site.review_reads, [])
        site = Site(permission="WRITE", review_nodes=[review_pr(12)])
        with mock.patch.object(next_task, "pull_requests", return_value=[]):
            self.assertEqual(run(site, "--repo", "someone/fork", env=TOKEN)[0], 0)
        self.assertEqual(site.review_reads, [])

    def test_partial_permission_answer_cannot_authorize_a_review(self) -> None:
        class PartialSite(Site):
            def permission(self, sent, received):
                data = json.loads(super().permission(sent, received))
                return json.dumps({**data, "errors": [{"message": "incomplete permission check"}]}).encode()

        site = PartialSite(permission="ADMIN", review_nodes=[review_pr(12)])
        code, out, err = run(site, "--json", env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        self.assertEqual(json.loads(out)["allocation"]["next_type"], "formalization")
        self.assertEqual(len(site.review_reads), 1)

    def test_existing_login_is_looked_up_locally_for_github_com_only(self) -> None:
        with mock.patch.object(next_task.subprocess, "run", return_value=mock.Mock(stdout="local_token\n")) as run_gh:
            self.assertEqual(LOCAL_GH_TOKEN(), "local_token")
            self.assertEqual(run_gh.call_args.args[0], ["gh", "auth", "token", "--hostname", "github.com"])
            self.assertTrue(run_gh.call_args.kwargs["check"])
        with mock.patch.object(next_task.subprocess, "run", side_effect=FileNotFoundError):
            self.assertIsNone(LOCAL_GH_TOKEN())

    def test_token_precedence_does_not_consult_gh_when_an_environment_token_is_set(self) -> None:
        with mock.patch.object(next_task, "gh_token") as gh:
            for env, token in (({"GH_TOKEN": "first", "GITHUB_TOKEN": "second"}, "first"),
                               ({"GITHUB_TOKEN": "second"}, "second")):
                with mock.patch.dict(os.environ, env, clear=True):
                    self.assertEqual(next_task.github_token(True), token)
            gh.assert_not_called()

    def test_main_uses_the_existing_gh_login_only_with_explicit_opt_in(self) -> None:
        for more, expects_review in (([], True), (["--type", "proof"], False), (["--active-review", "12"], False)):
            with self.subTest(args=more):
                for flag in ([], ["--use-gh-login"]):
                    site = Site(permission="WRITE", review_nodes=[review_pr(12)])
                    out, err = io.StringIO(), io.StringIO()
                    # Override the module-wide stub to exercise main and the real token helper.
                    child = mock.Mock(stdout="local_token\n")
                    with mock.patch.dict(os.environ, {}, clear=True), mock.patch.object(next_task, "request", site), \
                            mock.patch.object(next_task, "gh_token", LOCAL_GH_TOKEN), \
                            mock.patch.object(next_task.subprocess, "run", return_value=child) as gh, \
                            redirect_stdout(out), redirect_stderr(err):
                        self.assertEqual(next_task.main(["--json", *flag, *more]), 0 if flag else 1, err.getvalue())
                    if not flag:
                        gh.assert_not_called()
                        self.assertEqual(out.getvalue(), "")
                        self.assertIn("GitHub token", err.getvalue())
                        self.assertFalse(any(url.startswith(next_task.API) for url, _ in site.read))
                        continue
                    gh.assert_called_once()
                    self.assertEqual(gh.call_args.args[0], ["gh", "auth", "token", "--hostname", "github.com"])
                    self.assertEqual(err.getvalue(), "")
                    self.assertTrue(all(token == "local_token" for url, token in site.read if url.startswith(next_task.API)))
                    result = json.loads(out.getvalue())
                    self.assertEqual(result["next"][0]["phase"] == "review", expects_review)
                    if expects_review:
                        self.assertEqual(result["viewer_login"], "test-reviewer")
                    self.assertNotIn("local_token", out.getvalue())


class WorkerProfile(unittest.TestCase):
    """AutoformBot's worker loop (.agents/worker/work.toml) is assigned proofs only, so it must not take the default
    allocation, whose next can hold graph rows the worker cannot map."""

    def test_the_worker_profile_asks_the_picker_for_proofs_only(self) -> None:
        profile = tomllib.loads((Path(__file__).resolve().parents[2] / ".agents" / "worker" / "work.toml").read_text())
        tasks = profile["tasks"]
        self.assertEqual(tasks["phases"], ["proof"])
        self.assertEqual(tasks["tasks_option"], "--tasks")
        command = tasks["command"]
        self.assertEqual(command[:2], ["python3", "scripts/graph/next_task.py"])
        self.assertEqual(command[command.index("--type") + 1], "proof")
        self.assertIn("--json", command)
        items = [item(1201, "statement", "Worker.s0"), item(1202, "proof", "Worker.p0"),
                 item(1203, "proof", "Worker.p1")]
        site = graph_site(dict(GRAPH, nodes=[node("GraphWork/w0")]), tasks=dict(TASKS, items=items),
                          open_pages=([pull(1300, body=items[1]["article_id"])],), merged={})
        with tempfile.TemporaryDirectory() as folder:
            local = Path(folder) / "tasks.json"
            local.write_text(json.dumps(dict(TASKS, items=items)))
            code, out, err = run(site, *command[2:], tasks["tasks_option"], str(local), env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        result = json.loads(out)
        self.assertNotIn("allocation", result)
        self.assertNotIn("graph", result)
        self.assertEqual([row["phase"] for row in result["next"]], ["proof"])
        self.assertEqual(result["next"][0]["claim_target"], items[2]["article_id"])
        self.assertEqual(result["taken_by"], [{"node_id": items[1]["node_id"], "pull_requests": [1300]}])
        self.assertEqual(result["selection"]["type"], "proof")
        self.assertNotIn(next_task.GRAPH_TASKS, [url for url, _ in site.read])
        # The worker claims from the claim branch the picker names.
        self.assertEqual(profile["pull_request"]["claim_branch_prefix"], next_task.CLAIM)
        self.assertTrue(result["next"][0]["claim_branch"].startswith(next_task.CLAIM))


# A work snapshot's header, and the trees it records, which a stubbed git gives HEAD unless a test changes one.
TREES = {"graph": "1" * 40, "autoform": "2" * 40, **{part: f"{index:040x}" for index, part in
                                                     enumerate(next_task.LEAN_PARTS, 3)}}
HEADER = {"schema": next_task.SNAPSHOT_SCHEMA, "commit": TASKS["commit"], "commit_date": TASKS["commit_date"],
          "built_at": "2026-11-20T12:30:00Z", "graph_tree": TREES["graph"], "autoform_tree": TREES["autoform"],
          "lean_tree": {part: TREES[part] for part in next_task.LEAN_PARTS}, "source_revision": "f" * 64,
          "open_statements": False}
HEAD = "d" * 40


def write_snapshot(folder: Path, items: list[dict] = ITEMS, nodes: list[dict] | None = None, **header) -> Path:
    """work/tasks.jsonl and work/graph-tasks.jsonl in *folder*, as a cut commits them; the task snapshot's path."""
    tasks = folder / "tasks.jsonl"
    common = {**HEADER, **header}
    tasks.write_text("\n".join(json.dumps(record) for record in
                               [{**common, "kind": "tasks", "autoform_schema": next_task.SCHEMA}, *items]) + "\n")
    graph = [{"node_id": "Algebra/groups/sylow", "title": "Sylow", "article_id": "af_" + "a" * 24,
              "article_path": "graph/roadmap/Algebra/groups/sylow.md"},
             {"node_id": "Algebra/t10", "title": "Ten", "article_id": "af_" + "b" * 24,
              "article_path": "graph/roadmap/Algebra/t10.md"}] if nodes is None else nodes
    (folder / "graph-tasks.jsonl").write_text("\n".join(json.dumps(record) for record in [
        {**common, "kind": "graph-tasks", "autoform_schema": next_task.NODES_SCHEMA}, *graph]) + "\n")
    return tasks


def fake_git(trees: dict | None = None, ancestor: bool = True, behind: int = 3):
    """git as next_task runs it, on a checkout whose HEAD is HEAD and holds *trees*."""
    held = {**TREES, **(trees or {})}
    paths = {next_task.VAULT: held["graph"], "autoform": held["autoform"],
             **{part: held[part] for part in next_task.LEAN_PARTS}}

    def run(*args: str):
        if args[:1] == ("merge-base",):
            return mock.Mock(returncode=0 if ancestor else 1, stdout="")
        if args[:1] == ("rev-list",):
            return mock.Mock(returncode=0, stdout=f"{behind}\n")
        if args[:3] == ("rev-parse", "--verify", "-q"):
            return mock.Mock(returncode=0, stdout=HEAD + "\n")
        if args[:3] == ("rev-parse", "-q", "--verify") and args[3].startswith("HEAD:"):
            value = paths.get(args[3].removeprefix("HEAD:"))
            return mock.Mock(returncode=0 if value else 128, stdout=(value or "") + "\n")
        raise AssertionError(args)
    return run


class Snapshot(unittest.TestCase):
    """The work snapshot committed in the checkout is read by default, with no network for the task lists."""

    def run_snapshot(self, site: Site, folder: Path, *args: str, git=None, now: str = "2026-11-21T00:00:00+00:00"):
        with mock.patch.object(next_task, "default_sources", DEFAULT_SOURCES), \
                mock.patch.object(next_task, "SNAPSHOT_TASKS", folder / "tasks.jsonl"), \
                mock.patch.object(next_task, "SNAPSHOT_GRAPH", folder / "graph-tasks.jsonl"), \
                mock.patch.object(next_task, "git", git or fake_git()), \
                mock.patch.object(next_task, "utc_now", return_value=datetime.fromisoformat(now)):
            return run(site, *args, env=TOKEN)

    def test_the_committed_snapshot_is_read_without_the_site(self) -> None:
        with tempfile.TemporaryDirectory() as name:
            folder = Path(name)
            path = write_snapshot(folder)
            site = Site()
            code, out, err = self.run_snapshot(site, folder, "--json", "-n", "10", "--type", "all")
        self.assertEqual((code, err), (0, ""))
        self.assertFalse({next_task.TASKS, next_task.GRAPH_TASKS} & {url for url, _ in site.read})
        result = json.loads(out)
        self.assertEqual(result["tasks"], str(path))
        self.assertEqual((result["commit"], result["commit_date"]), (TASKS["commit"], TASKS["commit_date"]))
        self.assertEqual(result["snapshot"], {
            "graph_tasks": str(folder / "graph-tasks.jsonl"), "built_at": HEADER["built_at"], "commit": TASKS["commit"],
            "head": HEAD, "ancestor": True, "behind": 3, "changed": []})
        # The same tasks are taken as from tasks.json, and a node carries its article id.
        self.assertEqual(sorted(row["node_id"] for row in result["taken_by"]),
                         ["Algebra/t3", "Algebra/t5", "Algebra/t6", "Algebra/t8"])
        self.assertEqual(result["graph"]["to_expand"], 2)

    def test_a_changed_tree_gives_one_note_with_the_commits_between(self) -> None:
        with tempfile.TemporaryDirectory() as name:
            folder = Path(name)
            write_snapshot(folder)
            code, out, err = self.run_snapshot(Site(), folder, "--json", "--type", "proof",
                                               git=fake_git({"graph": "9" * 40, "Domains": "8" * 40}, behind=12))
        self.assertEqual(code, 0)
        self.assertEqual(err.splitlines(), [
            "note: the work snapshot comes from cccccccccccc, 12 commits before HEAD; since then graph, Domains "
            "changed. Pull requests merged since its commit are skipped as usual."])
        self.assertEqual(json.loads(out)["snapshot"]["changed"], ["graph", "Domains"])

    def test_strict_refuses_a_list_off_heads_history_or_a_day_old(self) -> None:
        with tempfile.TemporaryDirectory() as name:
            folder = Path(name)
            write_snapshot(folder)
            code, out, err = self.run_snapshot(Site(), folder, "--json", "--strict", "--type", "proof")
            self.assertEqual((code, err), (0, ""))
            code, out, err = self.run_snapshot(Site(), folder, "--json", "--strict", "--type", "proof",
                                               git=fake_git(ancestor=False))
            self.assertEqual((code, out), (1, ""))
            self.assertIn("--strict: the task list's commit cccccccccccc is not an ancestor of this checkout's HEAD",
                          err)
            code, out, err = self.run_snapshot(Site(), folder, "--json", "--strict", "--type", "proof",
                                               now="2026-11-22T00:00:00+00:00")
            self.assertEqual((code, out), (1, ""))
            self.assertIn("more than 24 hours ago", err)
            # Without --strict, the same lists are read, with a note for the commit off HEAD's history.
            code, out, err = self.run_snapshot(Site(), folder, "--json", "--type", "proof", git=fake_git(
                {"graph": "9" * 40}, ancestor=False))
            self.assertEqual(code, 0)
            self.assertIn("not an ancestor of HEAD", err)

    def test_a_checkout_without_a_snapshot_reads_the_sites_copies_with_a_note(self) -> None:
        with tempfile.TemporaryDirectory() as name:
            site = Site()
            code, out, err = self.run_snapshot(site, Path(name), "--json", "--type", "proof")
        self.assertEqual(code, 0)
        self.assertIn("note: this checkout has no work snapshot", err)
        self.assertIn(next_task.TASKS, [url for url, _ in site.read])
        self.assertNotIn("snapshot", json.loads(out))

    def test_a_linked_snapshot_is_not_followed(self) -> None:
        with tempfile.TemporaryDirectory() as name:
            outside, folder = Path(name) / "outside", Path(name) / "work"
            outside.mkdir()
            folder.mkdir()
            write_snapshot(outside)
            for linked in ("tasks.jsonl", "graph-tasks.jsonl"):
                for each in ("tasks.jsonl", "graph-tasks.jsonl"):
                    (folder / each).unlink(missing_ok=True)
                    if each == linked:
                        (folder / each).symlink_to(outside / each)
                    else:
                        (folder / each).write_bytes((outside / each).read_bytes())
                site = Site()
                code, out, err = self.run_snapshot(site, folder, "--json", "--type", "proof")
                self.assertEqual(code, 0, linked)
                self.assertIn(f"note: the work snapshot's {linked} is a symbolic link or in one", err)
                self.assertIn(next_task.TASKS, [url for url, _ in site.read])
                self.assertNotIn("snapshot", json.loads(out))
            # A linked folder is not followed either.
            linked_folder = Path(name) / "linked"
            linked_folder.symlink_to(outside, target_is_directory=True)
            site = Site()
            code, out, err = self.run_snapshot(site, linked_folder, "--json", "--type", "proof")
            self.assertEqual(code, 0)
            self.assertIn("is a symbolic link or in one", err)
            self.assertIn(next_task.TASKS, [url for url, _ in site.read])

    def test_given_lists_override_the_snapshot_and_a_task_snapshot_brings_its_graph(self) -> None:
        with tempfile.TemporaryDirectory() as name:
            folder = Path(name)
            other = folder / "other"
            other.mkdir()
            given = write_snapshot(other, nodes=[{"node_id": "Algebra/t10", "title": "Ten"}])
            site = Site()
            code, out, err = self.run_snapshot(site, folder, "--json", "--type", "graph", "--tasks", str(given))
            self.assertEqual((code, err), (0, ""))
            self.assertEqual(json.loads(out)["snapshot"]["graph_tasks"], str(other / "graph-tasks.jsonl"))
            self.assertEqual(json.loads(out)["graph"]["to_expand"], 1)
            # --graph-tasks names the graph list, here the site's JSON copy, which the stub serves.
            local = folder / "tasks.json"
            local.write_text(json.dumps(TASKS))
            site = graph_site()
            code, out, err = self.run_snapshot(site, folder, "--json", "--type", "graph", "--tasks", str(local),
                                               "--graph-tasks", next_task.GRAPH_TASKS)
            self.assertEqual((code, err), (0, ""))
            self.assertEqual(json.loads(out)["graph"]["to_expand"], len(GRAPH["nodes"]))

    def test_a_malformed_snapshot_stops_the_picker(self) -> None:
        with tempfile.TemporaryDirectory() as name:
            folder = Path(name)
            path = write_snapshot(folder)
            path.write_text(path.read_text() + "{not json\n")
            code, out, err = self.run_snapshot(Site(), folder, "--json", "--type", "proof")
            self.assertEqual((code, out), (1, ""))
            self.assertIn(f"{path}: line {len(ITEMS) + 2} is not one JSON record", err)
            write_snapshot(folder)
            (folder / "graph-tasks.jsonl").write_text(json.dumps({**HEADER, "kind": "tasks",
                                                                  "autoform_schema": next_task.SCHEMA}) + "\n")
            code, out, err = self.run_snapshot(Site(), folder, "--json", "--type", "graph")
            self.assertEqual((code, out), (1, ""))
            self.assertIn("is a work snapshot, but not of the graph-tasks list", err)


class HeldNodes(unittest.TestCase):
    """A hold list names its pages by article id: a node to expand that one names is taken, as a task would be."""

    def test_a_pull_request_naming_a_nodes_article_id_takes_it(self) -> None:
        nodes = [dict(node("Algebra/held"), article_id="af_" + "e" * 24), dict(node("Algebra/free"),
                                                                              article_id="af_" + "f" * 24)]
        hold = pull(10721, "Hold", "Held pages:\n- Algebra (#123): af_" + "E" * 24 + "\n")
        site = graph_site(dict(GRAPH, nodes=nodes), open_pages=([hold],))
        code, out, err = run(site, "--json", "--type", "graph", env=TOKEN)
        self.assertEqual((code, err), (0, ""))
        graph = json.loads(out)["graph"]
        self.assertEqual(graph["taken_by"], [{"node_id": "Algebra/held", "pull_requests": [10721]}])
        self.assertEqual([item["node_id"] for item in graph["next"]], ["Algebra/free"])
        self.assertEqual(graph["next"][0]["article_id"], "af_" + "f" * 24)
        # An id that is no article id (one digit more) takes nothing.
        self.assertEqual(next_task.graph_taken(nodes, [pull(1, body="af_" + "f" * 24 + "0")]), {})


class Git(unittest.TestCase):
    """git runs from a fixed path with a fixed environment, whatever the caller's environment holds."""

    def test_git_runs_from_a_fixed_path_with_a_clean_environment(self) -> None:
        done = mock.Mock(returncode=0, stdout="abc\n")
        caller = {"PATH": "/tmp/elsewhere", "HOME": "/tmp/home", "GIT_DIR": "/tmp/other", "GIT_CONFIG_PARAMETERS":
                  "'core.pager=x'", "GH_TOKEN": "secret"}
        with mock.patch.dict(os.environ, caller, clear=True), \
                mock.patch.object(next_task.subprocess, "run", return_value=done) as run_git:
            self.assertEqual(next_task.git_value("rev-parse", "HEAD"), "abc")
        argv, kwargs = run_git.call_args.args[0], run_git.call_args.kwargs
        self.assertEqual(argv, ["/usr/bin/git", "-c", "core.useReplaceRefs=false", "-C", str(next_task.CHECKOUT),
                                "rev-parse", "HEAD"])
        self.assertEqual(kwargs["env"], {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "GIT_CONFIG_NOSYSTEM": "1",
                                         "GIT_CONFIG_GLOBAL": "/dev/null", "GIT_NO_REPLACE_OBJECTS": "1",
                                         "GIT_GRAFT_FILE": "/dev/null"})
        self.assertFalse(kwargs.get("shell", False))
        self.assertEqual(kwargs["timeout"], 120)
        self.assertIs(kwargs["stdin"], next_task.subprocess.DEVNULL)

    def test_git_that_cannot_run_or_times_out_gives_none(self) -> None:
        for error in (FileNotFoundError(), next_task.subprocess.TimeoutExpired(["/usr/bin/git"], 120)):
            with self.subTest(error=type(error).__name__), mock.patch.object(next_task.subprocess, "run",
                                                                              side_effect=error):
                self.assertIsNone(next_task.git("status"))
                self.assertIsNone(next_task.git_value("rev-parse", "HEAD"))


if __name__ == "__main__":
    unittest.main()
