#!/usr/bin/env python3
"""Build in-progress.json.gz, the in-progress list: every open pull request's claims, stage and next mover.

    python3 scripts/graph/work_in_progress.py --output in-progress.json.gz [--tasks FILE_OR_URL]
                                              [--previous FILE_OR_URL] [--full] [--labels-out FILE] [--plan]
    python3 scripts/graph/work_in_progress.py --check in-progress.json.gz [--tasks FILE_OR_URL]
    python3 scripts/graph/work_in_progress.py --sync-labels labels.json

docs/infra/work-in-progress.md is the specification; this docstring says how the script reads it. The job list is
tasks.json.gz (docs/contributing/picking-work.md#the-job-list); both files default to the release `work-data`.

A run reads the previous list and GitHub's GraphQL API with GITHUB_TOKEN, within about 150 points. It lists the pull
requests by last update, newest first, down to the previous `indexed_through` less OVERLAP, with a few cheap fields,
and reads in full: those updated since their row was read, unless the only change is a stage label this workflow
wrote (LABEL_ACTOR); those whose required checks were pending (`pending`), as a finished check does not change a
pull request's update time; the rows least recently read (`verified_at`), so that every row is read again about
daily; and, out of what MAX_REFRESH leaves, at most CATCH_UP more in that order: rows that claim nothing, were opened
(`created`) less than CATCH_UP_AGE ago and were read at or before the job list was built (its `built_at`, if it has
its offset, is no earlier than its commit and no later than this run's clock; else no row is read so), as a claim
line may name an id that only a later job list lists. The selected row has no claim to lose; a stalled holder can be
taken over sooner under existing policy. A row that claims something, an older one, and one that a run still on the
previous job list read after this one was built (before it was published) get a newly listed id at their daily read.
Closed pull requests leave the list; those merged into main since the job list's commit stay in `merged`.
Without a previous list, or with --full, a pass reads every open pull request by creation, FULL_PAGES pages a run,
resuming from the header's `cursor` (null once the pass is done). Every run recomputes every stage, as lapses and
cut.json (the release asset) move without GitHub noticing. When nothing changed, it writes nothing, unless it carried
pull requests (below), as its `indexed_through` must then be kept. Rows keep only the LABELS among their labels.
Queries go PACE seconds apart; one that GitHub's rate limits refuse (HTTP 429, a 403 that says so, or a RATE_LIMITED
error) is sent again no sooner than GitHub asks (GraphQL), and once its retries run out the run stops, but in the
details phase; any other refusal stops the run. That phase reads first, whatever it costs, the pull requests the list
holds no row for (opened, merged into main, or closed since), then the pending and updated ones, least recently read
first, and the daily and catch-up reads, while the points the token has left stay at RATE_RESERVE or more and for
DETAIL_SECONDS at most: the pending and updated pull requests it leaves unread are carried in `pending` to the next
run. A carried row keeps its row, and no lapse, takeover or handover is drawn from its old facts: it keeps the
`lapsed` and `takeover` it had, or loses them, and a handover it was in stands only while its taker still takes it
over (hand_over). The daily and catch-up reads are picked again by `verified_at`. The listing is read whole or not at
all, so `indexed_through` moves on only once every pull request updated in its window is read or carried.

Only GitHub metadata is kept: no title, body, comment or review text is stored, printed or logged. From a body the
script keeps only its `Tasks:` and `Nodes:` lines outside HTML comments, and only the ids on them that tasks.json
lists (an article id for a task, a node id compared as a whole string). A pull request opened from a branch
`merge/<area>[+<area>...]/<suffix>` keeps those areas when main's .github/merge-areas.json names them
(`merge_task`): by an onboarded author it is a merge task (docs/infra/merging.md#merge-tasks), live for MERGE_LAPSE
from its creation, and each area's holder, in the header's `merge_tasks`, is the earliest live merge task naming it,
then the lowest number. A merge task closed once holds nothing, even reopened, and its row claims no task. A live
merge task's row is `merging`, a lapsed one's `in-work` (its author closes it), and a pull request GitHub says is in
the merge queue (`queued`) is `merging`; a cached row whose
areas main's map no longer names drops them. From a comment it keeps only whether its first line is `Review claim`.
An author not onboarded (not named in .github/CODEOWNERS) claims at most OUTSIDER_CAP
ids per pull request, the first in the body. A verdict review is an approval or a change request. An approval counts
when it is at the head and comes from a login CODEOWNERS names, other than the author's. The required checks are the
ones main's rules require, read each run (required_checks; the header's `required_checks`), each judged by its latest
result at the head from the app the rules name, as GitHub's merge rules judge it (checks). An approved pull request
with one that has no result at the head that passed, was skipped or is still running (`checks_missing`) needs a
maintainer, who starts or approves the run; while main's rules cannot be read, no row is ready-to-merge.
`pushed` is the head commit's committer date, no earlier than the pull request's creation and no later than its
last update: GitHub's API gives no push time. An awaiting-author pull
request whose author has neither pushed nor commented nor reviewed for AUTHOR_LAPSE can be taken over
(`takeover`) when it claims work. Its claims stop counting for precedence: once another author's pull request, open
or merged since the job list's commit, claims one of its tasks or nodes, it is taken over (`taken_over_by`), no
longer offered, and holds none of its claims; until then they are not free tasks either, and are offered only
through it. The header's `stats` count the
open pull requests per stage, give their median age in that stage as of `indexed_through`, and count the
takeovers.

Pull requests created before LEGACY_CUTOVER also keep the claims today's picker gave them, from --legacy (by
default the release asset legacy-claims.json): that picker's `--type author --json` report, which work-data.yml
makes once, with the picker as main had it before this script. LEGACY: delete
LEGACY_CUTOVER, load_legacy and the `legacy` field once `legacy_open` in the list's header is 0.

--labels-out writes the label plan (the seven LABELS; drafts carry none): every pull request whose stage labels, as
last read, are not its stage's, with the label it should carry, in LABEL_ORDER, as many as LABEL_WRITES writes put
right; --plan prints it. --sync-labels applies it with GITHUB_TOKEN, touching no other label: it reads each pull
request's labels first and sends only what is still to change, one write a second; a refusal fails it, and it stops,
passing, once the repository's REST budget falls below half. work-data.yml runs it on the first attempt of a scheduled
run alone, one writer at a time. Standard library only.
"""

from __future__ import annotations

import argparse
import email.utils
import functools
import gzip
import http.client
import importlib.util
import json
import os
import re
import statistics
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path

REPOSITORY = "facebookresearch/atlas-lean"
API = "https://api.github.com"
RELEASE = f"https://github.com/{REPOSITORY}/releases/download/work-data/"
SCHEMA = "atlas-in-progress/v1"
TASKS_SCHEMA = "atlas-work-tasks/v1"
CUT_SCHEMA = "atlas-cut/v1"
CHECKOUT = Path(__file__).resolve().parents[2]
STAGES = ("in-work", "merging", "awaiting-dependency", "awaiting-author", "needs-maintainer", "ready-to-merge",
          "ongoing-review", "awaiting-review")
# The stage labels on GitHub: each stage's name behind LABEL_PREFIX, but in-work's, as drafts carry none. No other
# label is kept or written, not even stage:ongoing-work, which is set by hand.
LABEL_PREFIX = "stage:"
LABELS = tuple(LABEL_PREFIX + stage for stage in STAGES[1:])
# The order the label writes go in when a run cannot make them all: the stages someone acts on first, then the
# drafts that lose theirs.
LABEL_ORDER = ("merging", "ready-to-merge", "awaiting-author", "ongoing-review", "needs-maintainer",
               "awaiting-dependency", "awaiting-review", "in-work")
# Label writes per scheduled run at most, each a request that adds or removes a label. GitHub allows one token about
# 500 content-creating requests an hour; only the four scheduled runs an hour write labels, one writer at a time, so
# about 360 an hour.
LABEL_WRITES = 90
FAILED = {"FAILURE", "TIMED_OUT", "STARTUP_FAILURE", "ERROR"}  # the author's move
PASSED = {"SUCCESS", "NEUTRAL", "SKIPPED"}  # GitHub's merge rules count a skipped required check as passed
RUNNING = {"PENDING"}  # a check run with no conclusion yet, or a pending status
# Any other result neither passed nor failed: it counts as none. So does a stale run, a status GitHub still expects,
# a cancelled run, which is almost never the author's doing (a rebuilt merge queue, a maintainer's cancel), and one
# that needs an action, most often a fork's run waiting for a maintainer's approval: a maintainer starts or approves
# it, and it starts no takeover clock.
CHECK = re.compile(r"[ -~]{1,100}")  # a required check's name, as main's rules give it: printable ASCII
DRAFT_LAPSE = timedelta(days=7)
AUTHOR_LAPSE = timedelta(days=7)  # an awaiting-author pull request whose author is silent this long can be taken over
WINDOW = 20  # the comments and reviews FIELDS reads, the last ones
REVIEW_LAPSE = timedelta(hours=24)
OVERLAP = timedelta(minutes=10)
MERGE_LAPSE = timedelta(hours=24)  # a merge task holds its areas this long after it was opened, at most
OUTSIDER_CAP = 5
REVIEW_CLAIMS_MAX = 3  # open review claims a login not named in CODEOWNERS holds at once; later ones do not count
LEGACY_CUTOVER = datetime(2026, 12, 16, tzinfo=timezone.utc)  # LEGACY: see the module docstring
PAGE = 50  # pull requests per listing (LIGHT)
# Pull requests per query that reads FIELDS: their bodies, last comments, checks and reviews. GitHub stops a query
# after 10 seconds, and 50 of them at once, the oldest open ones first, could take longer.
HEAVY = 10
FULL_PAGES = 100  # pages of a full pass per run: 1,000 pull requests, about 100 points
MAX_REFRESH = 2000  # rows read again per run at most, about 200 points
CATCH_UP = 100  # of those, recent rows that claim nothing read again per run at most, about 10 points
CATCH_UP_AGE = timedelta(days=3)  # how recent: opened (`created`) less than this long ago
# GraphQL queries go PACE seconds apart at least: sent back to back, the 200 listing pages of a window in which
# thousands of pull requests changed at once tripped GitHub's secondary rate limits within about a minute.
PACE = 1.0
TIMEOUT = 120  # seconds a request may wait on GitHub, as urllib counts them
# A query that GitHub's rate limits refuse is sent again at most RETRIES times, never before the wait the answer asks
# for (Retry-After, in seconds or as a date; else, once x-ratelimit-remaining is 0, until x-ratelimit-reset; else
# RETRY_DEFAULT, as GitHub advises). A wait over RETRY_WAIT, or one that would end more than RETRY_TOTAL after the
# query was first sent, gives the query up, so that a query takes RETRY_TOTAL + TIMEOUT at most.
RETRIES = 3
RETRY_DEFAULT = 60
RETRY_WAIT = 120
RETRY_TOTAL = 300
# The details phase stops once the token's points left fall below RATE_RESERVE: the workflow token has 1,000 an hour
# for the repository's workflows, and a listing page or a query of HEAVY pull requests costs one; the reserve keeps the
# hour's later runs (a 15-minute window lists in a few pages and its new pull requests read in a few queries, ten
# points a run or so, with dispatched runs too) and the other workflows going. It sends no query that could end more
# than DETAIL_SECONDS after it began, so that a run ends before the next one is due, 15 minutes after it, and that one
# builds on the list this one published: a query and its retries take TIMEOUT + RETRY_TOTAL (7 minutes) at most, so
# none goes after 5, and with the listing (about a minute for a 15-minute window) and the rest of the run (about one),
# a run takes about 8 minutes, 14 at most.
RATE_RESERVE = 200
DETAIL_SECONDS = 12 * 60
LOGIN = re.compile(r"[A-Za-z0-9][A-Za-z0-9-]{0,38}(?:\[bot\])?")
OID = re.compile(r"[0-9a-f]{40}")
CURSOR = re.compile(r"[A-Za-z0-9+/=:_-]{1,200}")
ARTICLE_ID = re.compile(r"af_[0-9a-f]{24}")
# A claim line, matched in linear time (its value is stripped in Python), in the first BODY_MAX characters of a
# body or comment: nothing reads past them, so no text can make a pattern run long.
CLAIM_LINE = re.compile(r"^[ \t]*(Tasks|Nodes):([^\n]*)$", re.MULTILINE)
BODY_MAX = 65536
HTML_COMMENT = re.compile(r"<!--.*?(?:-->|\Z)", re.DOTALL)
# What a row is computed from, and the cheap listing that says which pull requests to read again: one whose only
# change since the last run is the label this workflow wrote is not read again.
FIELDS = """number state isDraft createdAt updatedAt mergedAt baseRefName headRefName headRefOid isInMergeQueue
mergeable author { login } body
reopened: timelineItems(itemTypes: [REOPENED_EVENT], first: 1) { totalCount }
labels(first: 100) { pageInfo { hasNextPage } nodes { name } }
commits(last: 1) { nodes { commit { committedDate statusCheckRollup { contexts(first: 100) {
  pageInfo { hasNextPage } nodes {
  __typename ... on CheckRun { name conclusion databaseId checkSuite { app { databaseId } } }
  ... on StatusContext { context state } } } } } } }
latestOpinionatedReviews(first: 100) { pageInfo { hasNextPage } nodes { author { login } state submittedAt
  commit { oid } } }
comments(last: 20) { nodes { author { login } createdAt body } }
reviews(last: 20) { nodes { author { login } submittedAt } }"""
LIGHT = """number state updatedAt mergedAt baseRefName lastEditedAt labels(first: 100) { nodes { name } }
timelineItems(since: $since, first: 20) { totalCount nodes { __typename
  ... on LabeledEvent { actor { login } } ... on UnlabeledEvent { actor { login } } } }"""
LABEL_ACTOR = "github-actions"  # the login GraphQL shows for the workflow's GITHUB_TOKEN


def list_query(fields: str) -> str:
    since = ", $since: DateTime" if "$since" in fields else ""
    return ("query($owner: String!, $name: String!, $states: [PullRequestState!], $field: IssueOrderField!, "
            f"$direction: OrderDirection!, $first: Int!, $after: String{since}) {{ rateLimit {{ cost remaining }} "
            "repository(owner: $owner, name: $name) { pullRequests(states: $states, orderBy: {field: $field, "
            "direction: $direction}, first: $first, after: $after) { pageInfo { endCursor hasNextPage } "
            f"nodes {{ {fields} }} }} }} }}")


def detail_query(numbers: list[int]) -> str:
    return ("query($owner: String!, $name: String!) { rateLimit { cost remaining } repository(owner: $owner, "
            "name: $name) { " + " ".join(f"p{n}: pullRequest(number: {n}) {{ {FIELDS} }}" for n in numbers) + " } }")


class Failure(Exception):
    """Why the run stops; it then publishes nothing and the previous progress stays."""


class Paused(Exception):
    """Why the label writer stops early on purpose: the next scheduled run takes what is left."""


class Limited(Failure):
    """GitHub's rate limits refused a query, its retries included."""


def need(condition: object) -> None:
    """Refuse malformed input (a ValueError, which the callers turn into their own refusal)."""
    if not condition:
        raise ValueError("malformed")


def moment(text: str) -> datetime:
    return datetime.fromisoformat(text.replace("Z", "+00:00"))


def stamp(when: datetime) -> str:
    return when.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def login(actor: object) -> str | None:
    """A GitHub login, or None for a deleted account or anything that is not a login."""
    name = actor.get("login") if isinstance(actor, dict) else None
    return name if isinstance(name, str) and LOGIN.fullmatch(name) else None


class SameOriginRedirects(urllib.request.HTTPRedirectHandler):
    """Follow a redirect, without the token when it leads away from the GitHub API (as autoform's picker does)."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        new = super().redirect_request(req, fp, code, msg, headers, newurl)
        if new is not None and urllib.parse.urlsplit(newurl)[:2] != urllib.parse.urlsplit(API)[:2]:
            new.remove_header("Authorization")
        return new


OPENER = urllib.request.build_opener(SameOriginRedirects)


def request(url: str, token: str | None = None, data: bytes | None = None, method: str | None = None,
            received: dict | None = None) -> bytes:
    """The body *url* answers with; only the GitHub API gets *token* (downloads go without one). *received*, when
    given, gets the answer's headers by their names in lower case."""
    headers = {"User-Agent": "atlas-in-progress", "Accept": "application/vnd.github+json"}
    if token and url.startswith(API + "/"):
        headers["Authorization"] = f"Bearer {token}"
    if data is not None:
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=data, headers=headers, method=method)
    with OPENER.open(req, timeout=TIMEOUT) as answer:
        if received is not None:
            received.update((name.lower(), value) for name, value in answer.headers.items())
        return answer.read()


def download(source: str | None) -> object | None:
    """The JSON at a URL or in a file (gzipped or not); None when it does not exist."""
    if not source:
        return None
    try:
        if re.match(r"https?://", source):
            try:
                data = request(source)
            except urllib.error.HTTPError as error:
                if error.code == 404:
                    return None
                raise
        elif os.path.exists(source):
            data = Path(source).read_bytes()
        else:
            return None
        return json.loads(gzip.decompress(data) if data[:2] == b"\x1f\x8b" else data)
    except (OSError, ValueError, EOFError) as error:
        raise Failure(f"{source}: {error}") from None


def owners(path: Path) -> set[str]:
    """The logins CODEOWNERS names, in lower case: the onboarded authors and the approvals that count."""
    found = set()
    for line in path.read_text(encoding="utf-8").splitlines():
        for word in line.split("#", 1)[0].split()[1:]:
            if word.startswith("@") and LOGIN.fullmatch(word[1:]):
                found.add(word[1:].lower())
    return found


@functools.lru_cache(maxsize=None)
def merge_areas():
    """scripts/landing/merge_areas.py of this checkout, loaded by its path."""
    spec = importlib.util.spec_from_file_location("merge_areas", CHECKOUT / "scripts" / "landing" / "merge_areas.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def main_areas() -> tuple[dict[str, str], set[str]]:
    """Main's merge areas, from this checkout (main's): each entry with its area, and the area names."""
    try:
        entries = merge_areas().load((CHECKOUT / ".github" / "merge-areas.json").read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        raise Failure(f".github/merge-areas.json: {type(error).__name__}: {error}") from None
    return entries, set(entries.values()) | {"other"}


def load_tasks(tasks: object) -> tuple[dict, set[str], set[str]]:
    """The job list, with its task and node ids; refused, before anything reads GitHub, unless it has its schema,
    lists, commit and commit time."""
    try:
        need(isinstance(tasks, dict) and tasks.get("schema") == TASKS_SCHEMA and isinstance(tasks.get("tasks"), list)
             and isinstance(tasks.get("nodes"), list) and isinstance(tasks.get("commit"), str)
             and OID.fullmatch(tasks["commit"]) and isinstance(tasks.get("commit_date"), str)
             and moment(tasks["commit_date"]).tzinfo is not None)
    except ValueError:
        raise Failure(f"the task list is not {TASKS_SCHEMA}") from None
    return tasks, {task["id"] for task in tasks["tasks"]}, {node["id"] for node in tasks["nodes"]}


def built_at(tasks: dict, now: datetime) -> datetime | None:
    """When the job list was built, if it says so with its offset, no earlier than its commit and no later than *now*;
    else None."""
    try:
        built = moment(tasks["built_at"])
        return built if built.tzinfo is not None and moment(tasks["commit_date"]) <= built <= now else None
    except (KeyError, TypeError, ValueError, AttributeError):
        return None


def claims_of(body: object, task_ids: set[str], node_ids: set[str], cap: int | None) -> dict:
    """The ids that the `Tasks:` and `Nodes:` lines of *body* name and tasks.json lists, in order, at most *cap*."""
    found: list[tuple[str, str]] = []
    text = body[:BODY_MAX].replace("\r\n", "\n").replace("\r", "\n") if isinstance(body, str) else ""
    for match in CLAIM_LINE.finditer(HTML_COMMENT.sub("", text)):
        kind, value = match.group(1), match.group(2).strip()
        if kind == "Tasks":
            items = [item.strip("`") for item in re.split(r"[\s,]+", value)]
            found += [("tasks", item) for item in items if ARTICLE_ID.fullmatch(item) and item in task_ids]
        else:
            whole = value.strip("`").strip()
            items = [whole] if whole in node_ids else [item.strip().removeprefix("`").removesuffix("`").strip()
                                                       for item in value.split(",")]
            found += [("nodes", item) for item in items if item in node_ids]
    kept: list[tuple[str, str]] = []
    for pair in found:
        if pair not in kept and (cap is None or len(kept) < cap):
            kept.append(pair)
    return {"tasks": [i for k, i in kept if k == "tasks"], "nodes": [i for k, i in kept if k == "nodes"]}


def checks(commit: dict, required: list[dict] | None) -> tuple[list[str], bool, list[str] | None]:
    """The results at the head of the checks main's rules require (*required*, as required_checks gives them; None
    when they could not be read, and then none is known), judged as GitHub's merge rules judge them: by the latest
    run of each from the app the rules name, if they name one (check run ids grow with time; of equal ones, the last
    listed), and by a commit status of the same name, which must pass too, or, as no app can be told from it, may only
    hold back a check pinned to an app, never stand in for its run. The checks that failed; whether one is still running
    (a run that finishes does not change the pull request's update time); and those, not failed, with no result that
    passed or is running (none at all, a cancelled or stale run, one that needs an action, a status GitHub still
    expects), which GitHub's merge rules would not let through (None when none is known)."""
    if required is None:
        return [], False, None
    contexts = [c for c in (((commit or {}).get("statusCheckRollup") or {}).get("contexts") or {}).get("nodes") or []
                if isinstance(c, dict)]
    failed, pending, missing = [], False, []
    for item in required:
        name, app = item["context"], item["app"]
        runs = [c for c in contexts if c.get("__typename") == "CheckRun" and c.get("name") == name
                and (app is None or ((c.get("checkSuite") or {}).get("app") or {}).get("databaseId") == app)]
        found = {c.get("state") or "PENDING" for c in contexts
                 if c.get("__typename") == "StatusContext" and c.get("context") == name}
        if app is not None:  # a status says no app made it: it may hold a pinned check back, never pass it
            found -= PASSED
        if runs:
            found.add(max(reversed(runs), key=lambda c: c.get("databaseId") or 0).get("conclusion") or "PENDING")
        pending = pending or bool(found & RUNNING)
        if found & FAILED:
            failed.append(name)
        elif not found or found - PASSED - RUNNING or (app is not None and not runs):  # a status alone runs no pin
            missing.append(name)
    return failed, pending, missing


def reviewers_of(node: dict, author: str | None, previous: list[dict]) -> list[dict]:
    """The review claimants, earliest first: those whose comment's first line is `Review claim`, and those whose
    latest verdict is an approval or a change request, with when they first claimed (as far as the previous list
    and the last comments show), when they last acted (a comment or a verdict), and their verdict and its commit."""
    found = {entry["login"]: dict(entry) for entry in previous}
    acted: dict[str, datetime] = {}

    def note(name: str | None, when: str, claim: bool) -> None:
        if name is None or name == author:
            return
        acted[name] = max(acted.get(name, moment(when)), moment(when))
        if claim:
            entry = found.setdefault(name, {"login": name, "claimed": when, "acted": when, "verdict": None,
                                            "at": None})
            entry["claimed"] = stamp(min(moment(entry["claimed"]), moment(when)))
    for comment in node["comments"]["nodes"]:
        first = (comment.get("body") or "")[:BODY_MAX].strip().split("\n", 1)[0].strip()
        note(login(comment.get("author")), comment["createdAt"], first == "Review claim")
    verdicts = {}
    for review in node["latestOpinionatedReviews"]["nodes"]:
        name = login(review.get("author"))
        if review.get("state") in ("APPROVED", "CHANGES_REQUESTED") and review.get("submittedAt") and name:
            note(name, review["submittedAt"], True)
            verdicts[name] = ("approved" if review["state"] == "APPROVED" else "changes_requested",
                              (review.get("commit") or {}).get("oid"))
    for name, entry in found.items():
        entry["verdict"], entry["at"] = verdicts.get(name, (None, None))
        if name in acted:
            entry["acted"] = stamp(max(moment(entry["acted"]), acted[name]))
    return sorted(found.values(), key=lambda entry: (entry["claimed"], entry["login"]))


def author_acted(node: dict, author: str | None, pushed: datetime) -> datetime:
    """When the author last acted, never earlier than the answer proves: their push, or their last comment or review
    among the last WINDOW; when those are all others', the author's may be just before the oldest of them."""
    acted = pushed
    for part, key in ((node["comments"], "createdAt"), (node["reviews"], "submittedAt")):
        seen = [(moment(item[key]), login(item.get("author"))) for item in part["nodes"] if item.get(key)]
        acted = max([acted] + [when for when, name in seen if name == author])
        if len(part["nodes"]) >= WINDOW and seen:
            acted = max(acted, min(when for when, _ in seen))
    return acted


def row_of(node: dict, tasks: tuple, onboarded: set[str], previous: dict | None, now: datetime,
           entries: dict[str, str] | None = None, required: list[dict] | None = None) -> dict:
    """The facts a row keeps about an open pull request, before its stage; with main's merge areas (`entries`), the
    areas its head branch names, if it names some; with main's required checks (`required`), their results."""
    _, task_ids, node_ids = tasks
    author = login(node.get("author"))
    commit = (node["commits"]["nodes"] or [{}])[-1].get("commit") or {}
    created, updated = moment(node["createdAt"]), moment(node["updatedAt"])
    committed = moment(commit["committedDate"]) if commit.get("committedDate") else created
    head = node.get("headRefOid")
    if not isinstance(head, str) or not OID.fullmatch(head) or not isinstance(node.get("number"), int):
        raise Failure("GitHub's GraphQL API gave a pull request without its number or head")
    cap = None if author and author.lower() in onboarded else OUTSIDER_CAP
    pushed = min(max(created, committed), updated)
    failed, pending, missing = checks(commit, required)
    contexts = ((commit.get("statusCheckRollup") or {}).get("contexts") or {})
    cut_short = any((part.get("pageInfo") or {}).get("hasNextPage") is not False
                    for part in (contexts, node["latestOpinionatedReviews"], node["labels"]) if part)
    row = {"pr": node["number"], "author": author, "draft": node["isDraft"] is True,
           "base": node["baseRefName"] if node.get("baseRefName") == "main" else "other",
           "head": head, "created": stamp(created), "updated": stamp(updated),
           "pushed": stamp(pushed), "author_acted": stamp(author_acted(node, author, pushed)),
           "claims": claims_of(node.get("body"), task_ids, node_ids, cap),
           "reviewers": reviewers_of(node, author, (previous or {}).get("reviewers", [])),
           "checks_failed": failed, "checks_pending": pending, "checks_missing": missing,
           "conflict": node.get("mergeable") == "CONFLICTING", "queued": node.get("isInMergeQueue") is True,
           "labels": sorted({label.get("name") for label in node["labels"]["nodes"]} & set(LABELS)),
           "truncated": cut_short, "verified_at": stamp(now)}
    # A merge task closed once holds nothing, even reopened; an onboarded author's merge task claims no task.
    areas = merge_areas().task_areas(node.get("headRefName"), entries) \
        if entries and not (node.get("reopened") or {}).get("totalCount") else None
    if not areas:
        return row
    return dict(row, merge_task={"areas": areas}, **({"claims": {"tasks": [], "nodes": []}} if cap is None else {}))


def load_cut(cut: object) -> dict:
    """cut.json (docs/infra/work-in-progress.md gives its format), or nothing when it is absent or malformed."""
    empty = {"holds": set(), "after": {}}
    if cut is None:
        return empty
    try:
        need(isinstance(cut, dict) and cut["schema"] == CUT_SCHEMA)
        moment(cut["updated"])
        holds = set(cut.get("holds", []))
        after = {entry["pr"]: set(entry["after"]) for entry in cut.get("merge_after", [])}
        numbers = list(holds) + list(after) + [n for ns in after.values() for n in ns]
        need(all(type(n) is int and n > 0 for n in numbers))
    except (KeyError, TypeError, ValueError, AttributeError):
        print("::warning::cut.json is malformed, so the in-progress list reads no cut", file=sys.stderr)
        return empty
    return {"holds": holds, "after": after}


def load_legacy(report: object, tasks: tuple) -> dict[int, dict]:
    """LEGACY: the claims of today's picker report (its `taken_by` and `graph.taken_by`), by pull request, mapped to
    tasks.json's ids; empty when there is none, refused when it is malformed."""
    if report is None:
        return {}
    data, task_ids, node_ids = tasks
    by_node = {task["node"]: task["id"] for task in data["tasks"]}
    found: dict[int, dict] = {}
    try:
        rows = list(report["taken_by"]) + list((report.get("graph") or {}).get("taken_by", []))
        for row in rows:
            node, numbers = row["node_id"], row["pull_requests"]
            need(isinstance(node, str) and isinstance(numbers, list)
                 and all(type(n) is int and n > 0 for n in numbers))
            kind, value = ("tasks", by_node[node]) if node in by_node else ("nodes", node)
            if value in task_ids or value in node_ids:
                for number in numbers:
                    claims = found.setdefault(number, {"tasks": [], "nodes": []})
                    if value not in claims[kind]:
                        claims[kind].append(value)
    except (KeyError, TypeError, ValueError, AttributeError):
        raise Failure("the legacy claims are not a report of today's picker") from None
    return found


def live_claims(row: dict, now: datetime) -> list[dict]:
    """The review claims of *row* that have not lapsed: a verdict at the head, or an action within REVIEW_LAPSE of
    the later of the push and the claimant's last action."""
    pushed = moment(row["pushed"])
    return [r for r in row["reviewers"]
            if r["at"] == row["head"] or now - max(moment(r["acted"]), pushed) < REVIEW_LAPSE]


def over_cap(rows: list[dict], onboarded: set[str], now: datetime) -> dict[int, set[str]]:
    """By pull request, the logins whose claim there does not count: a login not named in CODEOWNERS holds at most
    REVIEW_CLAIMS_MAX open claims (live, with no verdict at the head, on a pull request that is not a draft), its
    earliest ones."""
    claims: dict[str, list[tuple[str, int]]] = {}
    for row in rows:
        if not row["draft"]:
            for r in live_claims(row, now):
                if r["at"] != row["head"] and r["login"].lower() not in onboarded:
                    claims.setdefault(r["login"], []).append((r["claimed"], row["pr"]))
    found: dict[int, set[str]] = {}
    for name, held in claims.items():
        for _, number in sorted(held)[REVIEW_CLAIMS_MAX:]:
            found.setdefault(number, set()).add(name)
    return found


def classify(row: dict, cut: dict, onboarded: set[str], open_numbers: set[int], now: datetime,
             excluded: set[str] = frozenset()) -> dict:
    """The row with its stage, the logins whose move it is, its review holder, whether its claims lapsed and whether
    it can be taken over: the first stage of docs/infra/work-in-progress.md that applies. The claims of *excluded* do
    not count; a row read from a cut-short answer is never ready-to-merge, nor one whose required checks' results are
    unknown (`checks_missing` None: main's rules could not be read, or were others when it was read), which is read
    again on the next run (`checks_pending`)."""
    head, author = row["head"], row["author"]
    pushed = moment(row["pushed"])
    live = [r for r in live_claims(row, now) if r["login"] not in excluded]
    holder = live[0] if live else None
    at_head = [r for r in row["reviewers"] if r["at"] == head]
    approved = not row["truncated"] and any(r["verdict"] == "approved" and r["login"].lower() in onboarded
                                            for r in at_head)
    task = "merge_task" in row and (author or "").lower() in onboarded
    if row["queued"] or (task and now - moment(row["created"]) < MERGE_LAPSE):
        stage, waiting = "merging", []
    elif row["draft"] or task:  # a lapsed merge task is its author's to close: never offered for review
        stage, waiting = "in-work", [author]
    elif row["base"] != "main" or cut["after"].get(row["pr"], set()) & open_numbers:
        stage, waiting = "awaiting-dependency", []
    elif any(r["verdict"] == "changes_requested" for r in at_head) or row["checks_failed"] or row["conflict"]:
        stage, waiting = "awaiting-author", [author]
    elif row["pr"] in cut["holds"] or (approved and row["checks_missing"] != []):  # a maintainer starts a run
        stage, waiting = "needs-maintainer", []
    elif approved:
        stage, waiting = "ready-to-merge", []
    elif holder is not None and holder["at"] != head:
        stage, waiting = "ongoing-review", [holder["login"]]
    else:
        stage, waiting = "awaiting-review", []
    review = ({"claimed_by": holder["login"], "verdict": holder["verdict"], "at": holder["at"]}
              if holder else None)
    return dict(row, stage=stage, waiting_on=[name for name in waiting if name], review=review,
                checks_pending=row["checks_pending"] or (approved and row["checks_missing"] is None),
                lapsed=row["draft"] and now - pushed >= DRAFT_LAPSE,
                takeover=stage == "awaiting-author" and bool(claimed_ids(row))
                and now - moment(row["author_acted"]) >= AUTHOR_LAPSE)


def claimed_ids(row: dict) -> set[str]:
    """The task and node ids a row claims, legacy claims included."""
    return {i for part in (row["claims"], row.get("legacy", {})) for ids in part.values() for i in ids}


def merge_holders(rows, names: set[str], onboarded: set[str], now: datetime) -> dict[str, dict | None]:
    """Each merge area's holder: the earliest live merge task naming it, then the lowest number (a row with
    `merge_task`, by an onboarded author, opened less than MERGE_LAPSE ago), or None."""
    holders: dict[str, dict | None] = dict.fromkeys(sorted(names))
    for row in sorted(rows, key=lambda row: (row["created"], row["pr"])):
        if "merge_task" in row and (row["author"] or "").lower() in onboarded \
                and now - moment(row["created"]) < MERGE_LAPSE:
            for area in row["merge_task"]["areas"]:
                if holders.get(area, "unknown") is None:
                    holders[area] = row
    return holders


def hand_over(rows: list[dict], merged: list[dict], carried: frozenset[int] = frozenset(),
              edges: dict[int, int] | None = None) -> None:
    """Mark the stalled pull requests (`takeover`) that another author's pull request has taken over by claiming one
    of their tasks or nodes: `taken_over_by` the earliest such pull request, and `takeover` false, so that the picker
    offers them no more. One merged since the job list's commit counts too, until the next job list drops the tasks
    it did. A lapsed draft claims nothing, and one stalled pull request does not take over another. Every other row
    has `taken_over_by` null. A pull request of *carried* (known to have changed and not read again) is neither taken
    over nor takes over on its old facts: such a handover is only the one of *edges* (the previous list's, taken over
    by taker), and only while the taker still takes it over so; one it was taken over in counts it as stalled."""
    edges = edges or {}
    stalled = {row["pr"] for row in rows if row["takeover"] or (row["pr"] in carried and row["pr"] in edges)}
    for row in rows:
        row["taken_over_by"] = None
    for row in rows:
        if row["pr"] not in stalled:
            continue
        ids, author = claimed_ids(row), (row["author"] or "").casefold()
        by = [(other["created"], other["pr"]) for other in rows + merged
              if other["pr"] not in stalled and not other.get("lapsed")
              and (other["author"] or "").casefold() != author and claimed_ids(other) & ids
              and (row["pr"] not in carried and other["pr"] not in carried or edges.get(row["pr"]) == other["pr"])]
        if by:
            row["takeover"], row["taken_over_by"] = False, min(by)[1]


def stats(rows: list[dict], now: datetime) -> dict:
    """Per stage, how many open pull requests and their median age in hours from `since`, as of *now*; and how many
    an author left (`takeover`)."""
    ages = {stage: [(now - moment(row["since"])).total_seconds() / 3600 for row in rows if row["stage"] == stage]
            for stage in STAGES}
    return {"count": {stage: len(ages[stage]) for stage in STAGES},
            "median_age_hours": {stage: round(statistics.median(ages[stage]), 1) if ages[stage] else None
                                 for stage in STAGES},
            "takeover": sum(row["takeover"] for row in rows)}


def retry_after(headers: dict, wall: float) -> float:
    """The seconds a refused answer's headers (*headers*, by lower-case name) ask to wait, *wall* being the time in
    seconds since the epoch: Retry-After, in seconds (any digits, an endless wait past nine) or as an HTTP date; else,
    once x-ratelimit-remaining is 0, until x-ratelimit-reset; else RETRY_DEFAULT. One at least."""
    value = headers.get("retry-after")
    try:
        if value is not None:
            if re.fullmatch(r"[0-9]+", value.strip()):
                digits = value.strip().lstrip("0") or "0"
                return float("inf") if len(digits) > 9 else max(1.0, float(digits))
            return max(1.0, email.utils.parsedate_to_datetime(value).timestamp() - wall)
        if headers.get("x-ratelimit-remaining") == "0" and "x-ratelimit-reset" in headers:
            return max(1.0, float(headers["x-ratelimit-reset"]) - wall)
    except (TypeError, ValueError, AttributeError):
        pass
    return float(RETRY_DEFAULT)


def rate_limited(status: int, headers: dict, body: bytes) -> bool:
    """Whether a refusal comes from GitHub's rate limits: HTTP 429; or a 403 with Retry-After, with no points left, or
    whose body says it hit a secondary rate limit (the body is only searched, never kept or printed). Any other 403
    refuses the token itself."""
    return status == 429 or status == 403 and (
        "retry-after" in headers or headers.get("x-ratelimit-remaining") == "0"
        or b"secondary rate limit" in body[:4096].lower())


class GraphQL:
    """GitHub's GraphQL API with *token*, as index() calls it: a query and its variables in, the repository part of
    GitHub's answer out. Queries go one at a time, PACE seconds apart at least; one that GitHub's rate limits refuse
    (rate_limited, or an answer with an error of type RATE_LIMITED) is sent again as RETRIES says, then raises
    Limited; any other error stops the run, as a partial answer could drop a claim. `remaining` is the points the last
    answer said were left (None before one). Only error types, counts and the rate-limit headers' numbers are printed,
    never text from GitHub. *clock* (monotonic) times the pace and the waits; *wall* (seconds since the epoch) reads
    x-ratelimit-reset and dates; *sleep* waits."""

    def __init__(self, token: str, sleep=time.sleep, clock=time.monotonic, wall=time.time):
        self.token, self.sleep, self.clock, self.wall = token, sleep, clock, wall
        self.last: float | None = None
        self.remaining: int | None = None

    def __call__(self, query: str, variables: dict) -> dict:
        data = json.dumps({"query": query, "variables": variables}).encode()
        first = None
        for attempt in range(RETRIES + 1):
            if self.last is not None and (gap := self.last + PACE - self.clock()) > 0:
                self.sleep(gap)
            first = self.clock() if first is None else first
            headers: dict = {}
            try:
                answer, status = json.loads(request(f"{API}/graphql", self.token, data, received=headers)), 200
            except urllib.error.HTTPError as error:
                headers = {name.lower(): value for name, value in (error.headers or {}).items()}
                try:
                    body = error.read() or b""
                except (OSError, ValueError, http.client.HTTPException):
                    body = b""
                if not rate_limited(error.code, headers, body):
                    raise Failure(f"GitHub's GraphQL API answered HTTP {error.code}") from None
                answer, status = None, error.code
            except (OSError, ValueError) as error:
                raise Failure(f"GitHub's GraphQL API could not be read: {type(error).__name__}") from None
            self.last = self.clock()
            errors = answer.get("errors") if isinstance(answer, dict) else None
            if status == 200 and not any(isinstance(e, dict) and e.get("type") == "RATE_LIMITED"
                                         for e in (errors if isinstance(errors, list) else ())):
                break
            shown = [(name, headers.get(name)) for name in ("x-ratelimit-remaining", "x-ratelimit-reset",
                                                            "retry-after")]
            print(f"graphql: rate limited (HTTP {status}); " + ", ".join(
                f"{name} {value if isinstance(value, str) and re.fullmatch(r'[0-9]{1,12}', value) else '-'}"
                for name, value in shown), file=sys.stderr)
            wait = retry_after(headers, self.wall())
            if attempt == RETRIES or wait > RETRY_WAIT or self.last + wait - first > RETRY_TOTAL:
                raise Limited(f"GitHub's rate limits refused a query {attempt + 1} times")
            self.sleep(wait)
        if not isinstance(answer, dict) or answer.get("errors") or not isinstance(answer.get("data"), dict):
            types = sorted({str(e.get("type")) for e in answer.get("errors") or [] if isinstance(e, dict)}) \
                if isinstance(answer, dict) else []
            raise Failure(f"GitHub's GraphQL API refused the query ({', '.join(types) or 'no data'})")
        cost = answer["data"].get("rateLimit") or {}
        self.remaining = cost.get("remaining") if type(cost.get("remaining")) is int else None
        print(f"graphql: cost {cost.get('cost')}, remaining {cost.get('remaining')}", file=sys.stderr)
        return answer["data"]["repository"]


def required_checks(token: str) -> list[dict] | None:
    """The checks main's rules require, in their order, each with the app that must report it (`app`, None for any),
    from one read of GitHub's rules for the branch (any token may read them; a full page of 100, which may not hold
    them all, counts as unreadable); None, with a warning, when they cannot be read or name none: then no row is
    ready-to-merge, rather than one that GitHub's merge rules block. Only error types are printed, never text from
    GitHub."""
    try:
        rules = json.loads(request(f"{API}/repos/{REPOSITORY}/rules/branches/main?per_page=100", token))
        need(isinstance(rules, list) and len(rules) < 100)
        found: list[dict] = []
        for rule in rules:
            if rule["type"] == "required_status_checks":
                listed = rule["parameters"]["required_status_checks"]
                need(isinstance(listed, list))
                for item in listed:
                    entry = {"context": item["context"], "app": item.get("integration_id")}
                    need(isinstance(entry["context"], str) and CHECK.fullmatch(entry["context"])
                         and (entry["app"] is None or (type(entry["app"]) is int and entry["app"] > 0)))
                    if entry not in found:
                        found.append(entry)
        need(found)
        return found
    except (OSError, ValueError, KeyError, TypeError, http.client.HTTPException) as error:
        # an HTTP error is an OSError; a body cut short, an HTTPException
        why = f"HTTP {error.code}" if isinstance(error, urllib.error.HTTPError) else type(error).__name__
        message = f"main's required checks could not be read ({why}): no pull request is ready-to-merge in this list"
        print(f"warning: {message}", file=sys.stderr)
        annotate(message, "warning")
        return None


def walk(api, fields: str, states: list[str], field: str, direction: str, stop: datetime | None,
         since: datetime | None = None):
    """The pull requests GitHub lists in that order, until one updated before *stop*."""
    owner, name = REPOSITORY.split("/")
    cursor, seen = None, set()
    while True:
        variables = {"owner": owner, "name": name, "states": states, "field": field, "direction": direction,
                     "first": PAGE, "after": cursor, **({"since": stamp(since)} if since else {})}
        page = api(list_query(fields), variables)["pullRequests"]
        for node in page["nodes"]:
            if stop is not None and moment(node["updatedAt"]) < stop:
                return
            yield node
        cursor = page["pageInfo"]["endCursor"]
        if not page["pageInfo"]["hasNextPage"]:
            return
        if not cursor or cursor in seen:
            raise Failure("GitHub's GraphQL API repeated a page")
        seen.add(cursor)


def full_pass(api, after: str | None) -> tuple[list[dict], str | None]:
    """At most FULL_PAGES pages of open pull requests by creation, from the cursor *after*, and the cursor to resume
    from, None once the last page is read."""
    owner, name = REPOSITORY.split("/")
    found: list[dict] = []
    for _ in range(FULL_PAGES):
        page = api(list_query(FIELDS), {"owner": owner, "name": name, "states": ["OPEN"], "field": "CREATED_AT",
                                        "direction": "ASC", "first": HEAVY, "after": after})["pullRequests"]
        found += page["nodes"]
        if not page["pageInfo"]["hasNextPage"]:
            return found, None
        after = page["pageInfo"]["endCursor"]
        if not isinstance(after, str) or not CURSOR.fullmatch(after):
            raise Failure("GitHub's GraphQL API gave no usable cursor")
    return found, after


def details(api, numbers: list[int]) -> list[dict]:
    """The pull requests *numbers*, with FIELDS, HEAVY at a time."""
    owner, name = REPOSITORY.split("/")
    found = []
    for start in range(0, len(numbers), HEAVY):
        batch = numbers[start:start + HEAVY]
        answer = api(detail_query(batch), {"owner": owner, "name": name})
        for number in batch:
            node = answer.get(f"p{number}")
            if not isinstance(node, dict) or node.get("number") != number:
                raise Failure(f"GitHub's GraphQL API gave no pull request #{number}")
            found.append(node)
    return found


def label_only(node: dict, previous: dict | None, since: datetime) -> bool:
    """Whether the only change to an open pull request since *since* is a stage label this workflow wrote."""
    events = node.get("timelineItems") or {}
    edited = node.get("lastEditedAt")
    return (previous is not None and (edited is None or moment(edited) < since)
            and 0 < (events.get("totalCount") or 0) <= len(events.get("nodes") or [])
            and all(item.get("__typename") in ("LabeledEvent", "UnlabeledEvent")
                    and login(item.get("actor")) == LABEL_ACTOR for item in events["nodes"]))


def index(api, tasks_json: object, previous: object, cut_json: object, legacy_json: object, onboarded: set[str],
          now: datetime, full: bool = False, entries: dict[str, str] | None = None,
          required: list[dict] | None = None, clock=time.monotonic, report: dict | None = None) -> dict:
    """The new in-progress list (see the module docstring), with main's merge areas (`entries`, as
    scripts/landing/merge_areas.py loads them) and main's required checks (`required`, as required_checks reads them,
    None when they could not be read); *api* answers one GraphQL query with the repository part, and its `remaining`,
    if it has one, is the points its last answer said were left; *clock* times the details phase; *report*, when
    given, gets `carried`, how many pull requests the run carried."""
    tasks = load_tasks(tasks_json)
    commit_date = moment(tasks[0]["commit_date"])
    old = previous if isinstance(previous, dict) and previous.get("schema") == SCHEMA else None
    before = {row["pr"]: row for row in old["rows"]} if old else {}
    rows = dict(before)
    merged = {row["pr"]: row for row in old["merged"]} if old else {}
    cursor = "" if full or old is None else old.get("cursor")  # "": start a full pass; None: none under way
    reread: set[int] = set()
    legacy = load_legacy(legacy_json, tasks)

    def take(node: dict) -> None:
        number = node["number"]
        if node["state"] == "OPEN":
            rows[number] = row_of(node, tasks, onboarded, before.get(number), now, entries, required)
            reread.add(number)
            return
        rows.pop(number, None)
        merged.pop(number, None)
        if node["state"] == "MERGED" and node.get("baseRefName") == "main" and moment(node["mergedAt"]) >= commit_date:
            author = login(node.get("author"))
            cap = None if author and author.lower() in onboarded else OUTSIDER_CAP
            merged[number] = {"pr": number, "author": author, "created": stamp(moment(node["createdAt"])),
                              "merged": stamp(moment(node["mergedAt"])),
                              "claims": claims_of(node.get("body"), tasks[1], tasks[2], cap)}
    if cursor is not None:
        found, cursor = full_pass(api, cursor or None)
        for node in found:
            take(node)
    stop = (moment(old["indexed_through"]) if old else min(now, commit_date)) - OVERLAP
    # Read again: the pull requests whose required checks were pending (a finished check does not change a pull
    # request's update time), and those updated since their row was read, unless only by this workflow's labels.
    wanted = [n for n in (old or {}).get("pending", []) if n in rows and n not in reread]
    for node in walk(api, LIGHT, ["OPEN", "CLOSED", "MERGED"], "UPDATED_AT", "DESC", stop, stop):
        number, row = node["number"], rows.get(node["number"])
        if node["state"] == "OPEN":
            if row is not None and moment(node["updatedAt"]) <= moment(row["updated"]):
                continue
            if label_only(node, row, stop):
                rows[number] = dict(row, updated=stamp(moment(node["updatedAt"])), labels=sorted(
                    {label.get("name") for label in node["labels"]["nodes"]} & set(LABELS)))
                continue
        else:
            rows.pop(number, None)
            if node["state"] != "MERGED" or node.get("baseRefName") != "main" \
                    or moment(node["mergedAt"]) < commit_date:
                merged.pop(number, None)
                continue
            if number in merged:
                continue
        if number not in wanted:
            wanted.append(number)
    # And the rows least recently read, enough of them that every row is read again about daily (80 runs a day).
    taken = reread | set(wanted)
    stale = sorted((row["verified_at"], number) for number, row in rows.items() if number not in taken)
    daily = [number for _, number in stale[:min(MAX_REFRESH, len(rows) // 80 + 1)]]
    # And, out of what MAX_REFRESH leaves, CATCH_UP at most of the next rows in that order (least recently read, then
    # number, none already read or wanted) that claim nothing, were opened less than CATCH_UP_AGE ago and were read
    # at or before the job list was built: a claim line may name an id that only a later job list lists, and no text
    # is kept to match it again. The selected row has no claim to lose; a stalled holder can be taken over sooner
    # under existing policy.
    built = built_at(tasks[0], now)
    unclaimed = [] if built is None else [
        number for read, number in stale[len(daily):] if moment(read) <= built and not claimed_ids(rows[number])
        and now - moment(rows[number]["created"]) < CATCH_UP_AGE]
    # Read them in full, HEAVY at a time: first, whatever it costs, the wanted ones the list holds no row for (opened,
    # merged into main, or closed since), as no row can stand for them; then the other wanted ones, least recently
    # read first (so those an earlier run carried go before those it read), and the daily and catch-up reads, while
    # the points left stay at RATE_RESERVE or more, a query and its retries would end within DETAIL_SECONDS and
    # GitHub's rate limits let the queries through. The wanted ones left are carried in `pending`, their rows as they
    # are (claims as below); the daily and catch-up reads are picked again.
    deadline = clock() + DETAIL_SECONDS
    fresh = [number for number in wanted if number not in rows]
    known = sorted((number for number in wanted if number in rows), key=lambda n: (rows[n]["verified_at"], n))
    for start in range(0, len(fresh), HEAVY):
        for node in details(api, fresh[start:start + HEAVY]):
            take(node)
    order = known + daily + unclaimed[:min(CATCH_UP, MAX_REFRESH - len(daily))]
    done, why = 0, None
    while done < len(order):
        remaining = getattr(api, "remaining", None)
        why = "points" if remaining is not None and remaining < RATE_RESERVE else \
            "time" if clock() + TIMEOUT + RETRY_TOTAL > deadline else None
        if why:
            break
        try:
            found = details(api, order[done:done + HEAVY])
        except Limited:
            why = "rate limit"
            break
        for node in found:
            take(node)
        done += len(found)
    carried = known[done:]
    held = frozenset(carried)  # their rows stand as they were
    if report is not None:
        report["carried"] = len(carried)
    print(f"details: read {len(fresh) + done}, carried {len(carried)}" + (f" (budget: {why})" if why else ""),
          file=sys.stderr)
    cut = load_cut(cut_json)
    names = set(entries.values()) | {"other"} if entries else set()
    # Rows of an older list, until each is read again within a day: the fields it lacked; and, read against other
    # required checks than these (or before the list kept them, or while main's rules could not be read), their check
    # facts: the missing ones are unknown, never ready-to-merge meanwhile, and a failure stands only while its check's
    # rule is the same. One from a list before the header goes at once, as such lists counted a cancelled run, or one
    # that needs an action, as a failure; one read while the rules could not be read cannot be judged: it stays while
    # these cannot be read either, and goes once they can. A row that loses a failure is read again on the next run.
    same = required is not None and old is not None and old.get("required_checks") == required
    old_rules = old.get("required_checks") if old else None
    predates = old is not None and "required_checks" not in old

    def stands(name: str) -> bool:
        if predates:
            return False
        if required is None:
            return True
        rule = [item for item in required if item["context"] == name]
        return bool(rule) and old_rules is not None and rule == [item for item in old_rules if item["context"] == name]
    for number, row in rows.items():
        row.setdefault("truncated", False)
        row.setdefault("author_acted", row["updated"])  # never earlier than the author's last action
        if number not in reread and not same:
            standing = [name for name in row["checks_failed"] if stands(name)]
            row["checks_pending"] = row["checks_pending"] or standing != row["checks_failed"]
            row["checks_failed"], row["checks_missing"] = standing, None
        row.setdefault("queued", False)
        row["labels"] = [label for label in row["labels"] if label in LABELS]  # an older list's labels go
        if not set(row.get("merge_task", {}).get("areas", [])) <= names:  # main's map no longer names an area
            row.pop("merge_task")
    excluded = over_cap(list(rows.values()), onboarded, now)
    holders = merge_holders(rows.values(), names, onboarded, now)
    out = []
    for number in sorted(rows):
        row = rows[number]
        # Claims shrink as tasks.json moves on: a task done or no longer ready is no longer claimed.
        row["claims"] = {kind: [i for i in row["claims"][kind] if i in tasks[1] | tasks[2]] for kind in row["claims"]}
        row.pop("legacy", None)
        if moment(row["created"]) < LEGACY_CUTOVER and number in legacy:
            cap = None if row["author"] and row["author"].lower() in onboarded else OUTSIDER_CAP
            extra = [(k, i) for k in ("tasks", "nodes") for i in legacy[number][k] if i not in row["claims"][k]]
            room = len(extra) if cap is None else max(0, cap - sum(map(len, row["claims"].values())))
            if extra[:room]:
                row["legacy"] = {k: [i for kk, i in extra[:room] if kk == k] for k in ("tasks", "nodes")}
        done = classify({k: v for k, v in row.items() if k not in ("stage", "since", "waiting_on", "review",
                                                                    "lapsed", "takeover", "taken_over_by")},
                        cut, onboarded, set(rows), now,
                        excluded.get(number, set()))
        prior = before.get(number)
        if prior and prior.get("stage") == done["stage"]:
            done["since"] = prior["since"]
        else:
            done["since"] = stamp(max(moment(done["created"]), min(now, moment(done["updated"])))
                                  if number in reread else now)
        if number in held:  # changed since it was read: no new lapse or takeover on its old facts (handovers below)
            done.update(lapsed=done["lapsed"] and (prior or {}).get("lapsed") is True,
                        takeover=done["takeover"] and (prior or {}).get("takeover") is True)
        out.append(done)
    kept = [row for _, row in sorted(merged.items()) if moment(row["merged"]) >= commit_date]
    for row in kept:  # as for the open rows: a later job list can drop a task a merged pull request claimed
        row["claims"] = {kind: [i for i in row["claims"][kind] if i in tasks[1] | tasks[2]] for kind in row["claims"]}
    hand_over(out, kept, held, {n: row["taken_over_by"] for n, row in before.items() if row.get("taken_over_by")})
    return {"schema": SCHEMA, "indexed_through": stamp(now), "tasks_commit": tasks[0]["commit"],
            "built_at": stamp(datetime.now(timezone.utc)), "cursor": cursor,
            "legacy_open": sum(moment(row["created"]) < LEGACY_CUTOVER for row in out),
            "pending": list(dict.fromkeys([row["pr"] for row in out if row["checks_pending"] and not row["draft"]]
                                          + carried)),
            "merge_tasks": {area: {"pr": row["pr"], "author": row["author"], "since": row["created"]} if row else None
                            for area, row in holders.items()},
            "required_checks": required, "stats": stats(out, now), "rows": out, "merged": kept}


def label_plan(progress: dict) -> list[dict]:
    """The pull requests whose stage labels, as last read, are not their stage's, each with the stage label it should
    carry (`label`, None for a draft), in LABEL_ORDER, the longest in its stage first, as many as LABEL_WRITES writes
    put right; later runs take the rest, and any hand edit."""
    plan, writes = [], 0
    for row in sorted(progress["rows"], key=lambda row: (LABEL_ORDER.index(row["stage"]), row["since"], row["pr"])):
        want = None if row["stage"] == "in-work" else LABEL_PREFIX + row["stage"]
        # One request adds its label, one removes each other.
        cost = (want is not None and want not in row["labels"]) + sum(label != want for label in row["labels"])
        if writes + cost > LABEL_WRITES:
            break
        if cost:
            plan.append({"pr": row["pr"], "label": want})
            writes += cost
    return plan


def unchanged(progress: dict, previous: object) -> bool:
    """Whether *progress* says nothing *previous* did not: then the run publishes nothing."""
    keys = ("tasks_commit", "cursor", "legacy_open", "pending", "merge_tasks", "required_checks", "rows", "merged")
    return isinstance(previous, dict) and all(key in previous and progress[key] == previous[key] for key in keys)


def check(progress: object, tasks: object | None = None, names: set[str] = frozenset()) -> dict:
    """*progress* when it holds only what an in-progress list may: metadata of the shapes above, claims of known ids,
    and the merge areas main names (`names`, `other` among them)."""
    def ok_time(text: object) -> bool:
        try:
            return isinstance(text, str) and moment(text).tzinfo is not None
        except ValueError:
            return False
    ids = None
    if tasks is not None:
        _, task_ids, node_ids = load_tasks(tasks)
        ids = task_ids | node_ids

    def ok_claims(claims: object) -> bool:
        return (isinstance(claims, dict) and set(claims) == {"tasks", "nodes"}
                and all(isinstance(v, list) and all(isinstance(i, str) and (ids is None or i in ids) for i in v)
                        for v in claims.values())
                and all(ARTICLE_ID.fullmatch(i) for i in claims["tasks"]))

    def ok_login(name: object, empty: bool = False) -> bool:
        return (empty and name is None) or (isinstance(name, str) and LOGIN.fullmatch(name) is not None)

    def ok_required(required: object) -> bool:
        """main's required checks as required_checks gives them: a name and an app id (or None), each pair once."""
        return (isinstance(required, list) and bool(required)
                and all(isinstance(item, dict) and set(item) == {"context", "app"} and isinstance(item["context"], str)
                        and CHECK.fullmatch(item["context"]) is not None
                        and (item["app"] is None or (type(item["app"]) is int and item["app"] > 0))
                        for item in required)
                and len({(item["context"], item["app"]) for item in required}) == len(required))

    def ok_checks(names: object, known: set[str] | None) -> bool:
        """Names of required checks: main's (*known*), or any check's while those are unknown (None)."""
        return isinstance(names, list) and all(isinstance(name, str) and CHECK.fullmatch(name)
                                               and (known is None or name in known) for name in names)
    row_keys = {"pr", "author", "draft", "base", "head", "created", "updated", "pushed", "claims", "reviewers",
                "checks_failed", "checks_pending", "checks_missing", "conflict", "queued", "labels", "stage", "since",
                "waiting_on", "review", "lapsed", "verified_at", "truncated", "author_acted", "takeover",
                "taken_over_by"}
    try:
        good = (isinstance(progress, dict) and progress["schema"] == SCHEMA and ok_time(progress["indexed_through"])
                and ok_time(progress["built_at"]) and OID.fullmatch(progress["tasks_commit"])
                and type(progress["legacy_open"]) is int and all(type(n) is int for n in progress["pending"])
                and (progress["cursor"] is None or CURSOR.fullmatch(progress["cursor"]))
                and set(progress) == {"schema", "indexed_through", "tasks_commit", "built_at", "cursor",
                                      "legacy_open", "pending", "merge_tasks", "required_checks", "stats", "rows",
                                      "merged"}
                and (progress["required_checks"] is None or ok_required(progress["required_checks"]))
                and set(progress["merge_tasks"]) <= names and all(
                    holder is None or (set(holder) == {"pr", "author", "since"} and type(holder["pr"]) is int
                                       and ok_login(holder["author"]) and ok_time(holder["since"]))
                    for holder in progress["merge_tasks"].values())
                and set(progress["stats"]) == {"count", "median_age_hours", "takeover"}
                and set(progress["stats"]["count"]) == set(progress["stats"]["median_age_hours"]) == set(STAGES)
                and all(type(n) is int and n >= 0 for n in progress["stats"]["count"].values())
                and all(age is None or (isinstance(age, (int, float)) and not isinstance(age, bool))
                        for age in progress["stats"]["median_age_hours"].values())
                and type(progress["stats"]["takeover"]) is int)
        known = None if progress["required_checks"] is None else {item["context"]
                                                                  for item in progress["required_checks"]}
        for row in progress["rows"]:
            good = good and (set(row) - {"legacy", "merge_task"} == row_keys and type(row["pr"]) is int
                             and row["pr"] > 0 and (row.get("merge_task") is None or (
                                 set(row["merge_task"]) == {"areas"} and isinstance(row["merge_task"]["areas"], list)
                                 and row["merge_task"]["areas"] and set(row["merge_task"]["areas"]) <= names))
                             and ok_login(row["author"], True) and type(row["draft"]) is bool
                             and row["base"] in ("main", "other") and OID.fullmatch(row["head"])
                             and all(ok_time(row[k]) for k in ("created", "updated", "pushed", "since",
                                                               "verified_at", "author_acted"))
                             and ok_claims(row["claims"]) and ok_claims(row.get("legacy", {"tasks": [], "nodes": []}))
                             and all(set(r) == {"login", "claimed", "acted", "verdict", "at"} and ok_login(r["login"])
                                     and ok_time(r["claimed"]) and ok_time(r["acted"])
                                     and r["verdict"] in (None, "approved", "changes_requested")
                                     and (r["at"] is None or OID.fullmatch(r["at"])) for r in row["reviewers"])
                             and ok_checks(row["checks_failed"], known)
                             and (row["checks_missing"] is None  # always, while main's rules are unknown
                                  or (known is not None and ok_checks(row["checks_missing"], known)))
                             and (row["stage"] != "ready-to-merge"  # only on known checks, none failed or missing
                                  or (row["checks_missing"] == [] and row["checks_failed"] == []))
                             and type(row["conflict"]) is bool and type(row["checks_pending"]) is bool
                             and type(row["queued"]) is bool
                             and type(row["truncated"]) is bool
                             and all(label in LABELS for label in row["labels"])
                             and row["stage"] in STAGES and all(ok_login(name) for name in row["waiting_on"])
                             and (row["review"] is None or (set(row["review"]) == {"claimed_by", "verdict", "at"}
                                                            and ok_login(row["review"]["claimed_by"])))
                             and type(row["lapsed"]) is bool and type(row["takeover"]) is bool
                             and (row["taken_over_by"] is None
                                  or (type(row["taken_over_by"]) is int and row["taken_over_by"] > 0)))
        for row in progress["merged"]:
            good = good and (set(row) - {"legacy"} == {"pr", "author", "created", "merged", "claims"}
                             and type(row["pr"]) is int and ok_login(row["author"], True)
                             and ok_time(row["created"]) and ok_time(row["merged"]) and ok_claims(row["claims"]))
    except (KeyError, TypeError, AttributeError):
        good = False
    if not good:
        raise Failure(f"not an in-progress list of the format {SCHEMA}")
    return progress


def budget_low(headers: dict) -> str | None:
    """Why the label writer should stop when GitHub's REST budget for its token, which every workflow of the
    repository shares, is below half its limit after an answer with these headers (x-ratelimit-*); else None."""
    try:
        remaining, limit = int(headers["x-ratelimit-remaining"]), int(headers["x-ratelimit-limit"])
    except (KeyError, ValueError):
        return None
    return f"GitHub's REST budget is below half ({remaining} of {limit} left)" if remaining < limit / 2 else None


def sync_labels(plan: object, token: str) -> int:
    """Give each pull request of *plan* its stage label and take its other stage labels off, touching no other label.
    Its labels are read first, in one read of 100 (a full page, which may not hold them all, counts as a refusal), so
    that only what is still to change is sent, whatever another run wrote since the list read them; then each write,
    success or not, is followed by a second's pause, LABEL_WRITES at most. The writes made; Failure at the first
    refusal or malformed read, saying how many were made before it; Paused, sending nothing more, once an answer shows
    the REST budget below half (budget_low)."""
    if not isinstance(plan, list) or len(plan) > LABEL_WRITES or not all(
            isinstance(entry, dict) and set(entry) == {"pr", "label"} and type(entry["pr"]) is int and entry["pr"] > 0
            and (entry["label"] is None or entry["label"] in LABELS) for entry in plan):
        raise Failure("the label plan is malformed")
    writes = 0
    for entry in plan:
        issue = f"{API}/repos/{REPOSITORY}/issues/{entry['pr']}/labels"
        headers: dict = {}
        try:
            answer = json.loads(request(f"{issue}?per_page=100", token, received=headers))
            need(isinstance(answer, list) and len(answer) < 100
                 and all(isinstance(label, dict) and isinstance(label.get("name"), str) for label in answer))
        except (OSError, ValueError) as error:  # an HTTP error is an OSError; a malformed answer, a ValueError
            why = f"HTTP {error.code}" if isinstance(error, urllib.error.HTTPError) else \
                "a malformed answer" if isinstance(error, ValueError) else type(error).__name__
            raise Failure(f"#{entry['pr']}'s labels could not be read ({why}) after {writes} label writes") from None
        if why := budget_low(headers):
            raise Paused(f"{why}: stopped after {writes} label writes; the next scheduled run goes on")
        have = {label["name"] for label in answer} & set(LABELS)
        calls = [(issue, json.dumps({"labels": [entry["label"]]}).encode(), "POST")] \
            if entry["label"] and entry["label"] not in have else []
        calls += [(f"{issue}/{urllib.parse.quote(label)}", None, "DELETE") for label in sorted(have - {entry["label"]})]
        for url, data, method in calls:
            if writes == LABEL_WRITES:
                return writes
            headers = {}
            try:
                request(url, token, data, method, headers)
            except urllib.error.HTTPError as error:
                if error.code != 404 or method != "DELETE":  # a label already gone is no refusal
                    raise Failure(f"GitHub answered HTTP {error.code} on #{entry['pr']} after {writes} label "
                                  "writes") from None
                headers = {name.lower(): value for name, value in (error.headers or {}).items()}
            except OSError as error:
                raise Failure(f"#{entry['pr']}: {type(error).__name__} after {writes} label writes") from None
            writes += 1
            time.sleep(1)
            if why := budget_low(headers):
                raise Paused(f"{why}: stopped after {writes} label writes; the next scheduled run goes on")
    return writes


def annotate(message: str, level: str = "error") -> None:
    """In GitHub Actions, *message* as an annotation too (an error, or *level*), escaped as GitHub reads one: anyone
    can read a check run's annotations, where a job's log may stay out of reach. Failure messages hold no pull request
    text."""
    if os.environ.get("GITHUB_ACTIONS") == "true":
        escaped = message.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
        print(f"::{level} title=work-in-progress::{escaped}")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--tasks", metavar="FILE_OR_URL", help="tasks.json.gz (default the release asset)")
    parser.add_argument("--previous", metavar="FILE_OR_URL", default=RELEASE + "in-progress.json.gz",
                        help="the previous progress (default the release asset)")
    parser.add_argument("--full", action="store_true",
                        help="start a full pass over every open pull request, which goes on over the next runs")
    parser.add_argument("--output", metavar="FILE", help="where to write in-progress.json.gz")
    parser.add_argument("--labels-out", metavar="FILE", help="where to write the label changes")
    parser.add_argument("--plan", action="store_true", help="print the label changes")
    parser.add_argument("--check", metavar="FILE", help="only check an in-progress list (with --tasks, its claims too)")
    parser.add_argument("--legacy", metavar="FILE_OR_URL",
                        help="LEGACY: the claims today's picker gave, its --type author --json report (default the "
                             "release asset; with --check and --tasks, check this file)")
    parser.add_argument("--sync-labels", metavar="FILE", help="make the label changes of this plan")
    args = parser.parse_args(argv)
    token = os.environ.get("GITHUB_TOKEN") or os.environ.get("GH_TOKEN")
    try:
        if args.check:
            progress = check(download(args.check), download(args.tasks) if args.tasks else None, main_areas()[1])
            if args.legacy and args.tasks:
                load_legacy(download(args.legacy), load_tasks(download(args.tasks)))
            print(f"ok: {len(progress['rows'])} open and {len(progress['merged'])} merged pull requests, "
                  f"indexed through {progress['indexed_through']}")
            return 0
        if args.sync_labels:
            if not token:
                raise Failure("syncing labels needs GITHUB_TOKEN")
            try:
                print(f"labels: {sync_labels(download(args.sync_labels), token)} writes")
            except Paused as pause:  # the step passes, with a notice: the next scheduled run goes on
                print(f"labels: {pause}")
                annotate(str(pause), "notice")
            except Failure as stop:  # the step fails, with a warning: the next scheduled run goes on
                print(f"error: {stop}", file=sys.stderr)
                annotate(str(stop), "warning")
                return 1
            return 0
        if not args.output or not token:
            parser.error("indexing needs --output and GITHUB_TOKEN")
        tasks = download(args.tasks or RELEASE + "tasks.json.gz")
        if tasks is None:  # no job list published yet (or no such file): nothing to index against, and no error
            print("no job list yet: nothing to index")
            return 0
        load_tasks(tasks)  # a malformed job list stops the run before GitHub is read
        previous = download(args.previous)
        entries, names = main_areas()
        report: dict = {}
        progress = index(GraphQL(token), tasks, previous,
                         download(RELEASE + "cut.json"), download(args.legacy or RELEASE + "legacy-claims.json"),
                         owners(CHECKOUT / ".github" / "CODEOWNERS"),
                         datetime.now(timezone.utc).replace(microsecond=0), full=args.full, entries=entries,
                         required=required_checks(token), report=report)
        check(progress, tasks, names)
        # A run that carried pull requests publishes its new indexed_through, even with nothing else new, so that the
        # next run lists from there rather than again from the previous one.
        if unchanged(progress, previous) and not report.get("carried"):
            print(f"no change since {previous['indexed_through']}: nothing to publish")
            return 0
        plan = label_plan(progress)
        Path(args.output).write_bytes(gzip.compress(json.dumps(progress, separators=(",", ":")).encode(), mtime=0))
        if args.labels_out:
            Path(args.labels_out).write_text(json.dumps(plan), encoding="utf-8")
        if args.plan:
            for entry in plan:
                print(f"#{entry['pr']}: {entry['label'] or 'no stage label'}")
    except Failure as failure:
        print(f"error: {failure}", file=sys.stderr)
        annotate(str(failure))
        return 1
    stages = {stage: sum(row["stage"] == stage for row in progress["rows"]) for stage in STAGES}
    print(f"in-progress list: {len(progress['rows'])} open, {len(progress['merged'])} merged, "
          f"{len(plan)} label changes; "
          + ", ".join(f"{k} {v}" for k, v in stages.items()))
    return 0


if __name__ == "__main__":
    sys.exit(main())
