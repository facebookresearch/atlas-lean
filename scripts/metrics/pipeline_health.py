#!/usr/bin/env python3
"""Where is the pull-request pipeline slow, and why?

    python3 -I scripts/metrics/pipeline_health.py [--json] [--out FILE] [--html FILE] [--dump-data FILE]
    python3 -I scripts/metrics/pipeline_health.py --data FILE [--as-of TIME] [--json] [--out FILE] [--html FILE]

Merge throughput is one number at the end of a queue: a fall in it says that something is wrong without
saying what. This script measures each stage of a pull request's life on its own -- how fast pull requests
arrive in it and leave it, how many are in it now and how long they have waited, and how long a spell in it
takes -- over the last day (--window) against the fourteen days before it (--baseline), and names the cause
of a fall in merges: a stage backing up, fewer pull requests arriving, both, or neither. It also reports
where merged pull requests spent their time, why pull requests left the merge queue, who opens, approves
and queues them, how long the ready tasks would last at the current pace, and how CI is doing.
scripts/metrics/pipeline_health.md says how to read it and how each number is made.

The repository has no lifecycle labels, so a pull request's stage at any instant is rebuilt from its GitHub
timeline (draft toggles, reviews and their dismissals, merge-queue entries and removals, merge, close and
reopen) and from the runs of the CI workflow on its head commits. The arithmetic over the stages is that of
Tau Ceti's pipeline_health.py (see NOTICE).

A live run reads GitHub with GH_TOKEN or GITHUB_TOKEN, else with `gh auth token`, and the checkout's task
snapshot, work/tasks.jsonl and work/graph-tasks.jsonl (--site URL reads a published tasks.json and
graph-tasks.json instead). It takes twenty to thirty minutes, about 500 points of the hourly GraphQL
budget and 1,800 REST requests. --dump-data keeps what it read; --data replays such a snapshot without the
network, measured as at the time it was taken unless --as-of says otherwise. It only ever reads.
"""

from __future__ import annotations

import argparse
import email.utils
import http.client
import json
import math
import os
import random
import re
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from pathlib import Path

REPO = "facebookresearch/atlas-lean"
# The task lists come from the checkout's work snapshot (docs/contributing/picking-work.md), committed at a known
# commit; a published copy is read only when --site names it.
CHECKOUT = Path(__file__).resolve().parents[2]
WORK_TASKS = "work/tasks.jsonl"
WORK_GRAPH = "work/graph-tasks.jsonl"
WORK_SCHEMA = "atlas-work-snapshot/v1"
TASKS_SCHEMA = "autoform-work/v2"  # the records' formats, as scripts/graph/next_task.py names them
NODES_SCHEMA = "autoform-work-nodes/v1"
CI_WORKFLOW = "ci.yml"
SNAPSHOT_SCHEMA = "atlas-pipeline-health-snapshot/v2"
RESULT_SCHEMA = 1
UTC = timezone.utc

# The checks main's rules require (docs/infra/checks.md, Required checks). A live run reads them from the rules
# and keeps them in the snapshot; this list is the fallback when the rules cannot be read.
REQUIRED_CHECKS = ("repository integrity", "build", "check the graph", "source-diagnostics", "guard")

# The stages, in pipeline order: a stage is only the bottleneck if the ones feeding it keep up.
STAGE_ORDER = ["awaiting-CI", "awaiting-review", "approved", "in-merge-queue",
               "ci-failed", "changes-requested", "draft"]
# Waiting on the author: reported, never blamed, and one waiting clock for both.
STATE_AUTHOR_ACTION = frozenset({"ci-failed", "changes-requested"})
# Not in the pipeline yet: a draft claims its tasks while its author works.
STATE_INACTIVE = frozenset({"draft"})
OWNED_BY_PROJECT = [s for s in STAGE_ORDER if s not in STATE_AUTHOR_ACTION | STATE_INACTIVE]
STAGE_DESCRIPTION = {
    "awaiting-CI": "no CI result on the head that counts yet",
    "awaiting-review": "CI green; no decision at the exact head, or a change request on an earlier head still stands",
    "approved": "approved at the exact head with CI green, not yet in the merge queue",
    "in-merge-queue": "in GitHub's merge queue: the merge group builds, then lands",
    "ci-failed": "the CI run on the head commit failed; the author has to act",
    "changes-requested": "a reviewer requested changes at the exact head; the author has to act",
    "draft": "a draft pull request: a claim, or work in progress",
}

# Tau Ceti's thresholds, unchanged (scripts/metrics/pipeline_health.md says what each one decides).
SURVIVAL_TOLERANCE = 1e-9
MIN_COMPLETIONS = 3
MIN_STALL_COHORT = 20
GROWTH_PER_HOUR = 0.05
GROWTH_FRACTION = 0.05
GROWTH_DRAIN_HOURS = 0.5
GROWTH_MIN_NET = 1.0
SLOWDOWN_FACTOR = 2.0
THROUGHPUT_FRACTION = 0.75

# A merged pull request naming more task ids than this is a graph or maintenance change, not this many
# completed tasks; the runway's pace leaves it out.
MAX_TASKS_PER_PR = 25
# preflight.py refuses a head whose CI run is older than this (scripts/landing/preflight.py, --max-age-hours).
PREFLIGHT_MAX_AGE_HOURS = 6.0
# The diagnosis is replayed at the same hour on each of this many days before the snapshot.
REPLAY_DAYS = 7
# No CI run lasts longer: its longest path is a 10-minute job and the 360-minute build, plus a wait for a runner.
# GitHub moves a failed run's updated_at to when its pull request closes, so that is no finish time past this.
RUN_MAX_HOURS = 7.0
# The conclusions of a run that failed.
FAILED = ("failure", "timed_out", "startup_failure")
# The live state describes the instant it was read; it is used for a measure within this of that instant.
LIVE_TOLERANCE_SECONDS = 600

# As next_task.py matches an article id.
AF_ID = re.compile(r"(?<![0-9A-Za-z])af_[0-9a-f]{24}(?![0-9A-Za-z])", re.IGNORECASE)
TASKS_LINE = re.compile(r"^Tasks:(.*)$", re.M)
BATCH_LINE = re.compile(r"^Graph:\s*batch\b", re.M | re.I)


def parse_dt(value: str | None) -> datetime | None:
    return datetime.fromisoformat(value.replace("Z", "+00:00")) if value else None


def parse_instant(value: str) -> datetime:
    """An --as-of time: ISO 8601, read as UTC when it carries no offset."""
    moment = parse_dt(value.strip()) if value and value.strip() else None
    if moment is None:
        raise ValueError("an empty time")
    return moment if moment.tzinfo else moment.replace(tzinfo=UTC)


def iso(value: datetime | None) -> str | None:
    return value.astimezone(UTC).strftime("%Y-%m-%dT%H:%M:%SZ") if value else None


def hours(delta: timedelta) -> float:
    return delta.total_seconds() / 3600


def finished_at(run: dict) -> datetime:
    """When a completed run finished: its updated_at, which GitHub may move later (see RUN_MAX_HOURS)."""
    start = parse_dt(run.get("started_at") or run["created_at"])
    return min(parse_dt(run["updated_at"]), start + timedelta(hours=RUN_MAX_HOURS))


def day(value: datetime) -> str:
    return value.astimezone(UTC).date().isoformat()


def percentile(values: list[float], q: float) -> float | None:
    """Linear interpolation between order statistics, as Tau Ceti's pr_stats_graphs does."""
    if not values:
        return None
    ordered = sorted(values)
    position = (len(ordered) - 1) * q
    low, high = math.floor(position), math.ceil(position)
    if low == high:
        return ordered[low]
    return ordered[low] + (ordered[high] - ordered[low]) * (position - low)


def log(*parts: object) -> None:
    print(datetime.now(UTC).strftime("%H:%M:%S"), *parts, file=sys.stderr, flush=True)


# --------------------------------------------------------------------------------------------- GitHub


def read_token() -> str:
    for name in ("GH_TOKEN", "GITHUB_TOKEN"):
        if os.environ.get(name):
            return os.environ[name]
    try:
        token = subprocess.run(["gh", "auth", "token", "--hostname", "github.com"], capture_output=True, text=True,
                               timeout=20, check=True).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        token = ""
    if not token:
        raise SystemExit("pipeline_health: set GH_TOKEN or GITHUB_TOKEN, or log in with `gh auth login`")
    return token


class GitHub:
    """A small read-only client: GraphQL and REST, retried on rate limits, server errors and lost connections.

    urllib's default opener honours the https_proxy environment variable, so a proxy needs no option here.
    """

    API = "https://api.github.com"

    def __init__(self, token: str):
        self.token = token
        self.opener = urllib.request.build_opener()
        self.lock = threading.Lock()
        self.graphql_cost = 0
        self.rest_calls = 0

    def _get_json(self, url: str, data: bytes | None = None, attempts: int = 8):
        for attempt in range(attempts):
            request = urllib.request.Request(url, data=data, headers={
                "Accept": "application/vnd.github+json", "User-Agent": "atlas-lean-pipeline-health",
                "X-GitHub-Api-Version": "2022-11-28"})
            # Unredirected: urllib would otherwise forward the token to wherever a redirect points.
            request.add_unredirected_header("Authorization", f"bearer {self.token}")
            try:
                with self.opener.open(request, timeout=120) as response:
                    body = response.read()
                return json.loads(body)
            except urllib.error.HTTPError as error:
                body = error.read()[:400].decode("utf-8", "replace")
                limited = error.code in (403, 429) and ("rate limit" in body.lower()
                                                        or error.headers.get("retry-after"))
                if limited and attempt < attempts - 1:
                    time.sleep(self._backoff(error.headers))
                    continue
                if error.code >= 500 and attempt < attempts - 1:
                    time.sleep(2 + 3 * attempt)
                    continue
                raise RuntimeError(f"GitHub answered {error.code} for {url}: {body}") from None
            except (urllib.error.URLError, TimeoutError, ConnectionError, http.client.IncompleteRead,
                    json.JSONDecodeError):
                if attempt < attempts - 1:
                    time.sleep(2 + 3 * attempt)
                    continue
                raise
        raise RuntimeError(f"no answer from {url}")

    @staticmethod
    def _backoff(headers) -> float:
        """How long to wait after a rate-limit answer: its retry-after, else until the budget resets."""
        if headers.get("retry-after"):
            wait = retry_after_seconds(headers["retry-after"])
            if wait > 900:
                raise RuntimeError(f"GitHub asks to wait {wait:.0f} s before the next request")
            return wait
        reset = headers.get("x-ratelimit-reset")
        if headers.get("x-ratelimit-remaining") == "0" and reset:
            wait = float(reset) - time.time() + 2
            if wait > 900:
                raise RuntimeError("GitHub's hourly API budget is spent; it resets at "
                                   + datetime.fromtimestamp(float(reset), UTC).strftime("%H:%M UTC"))
            return max(wait, 1.0)
        return 60.0

    def graphql(self, query: str, variables: dict) -> dict:
        payload = json.dumps({"query": query, "variables": variables}).encode()
        for attempt in range(6):
            answer = self._get_json(f"{self.API}/graphql", payload)
            errors = answer.get("errors")
            if errors:
                text = json.dumps(errors)[:400]
                transient = any(word in text.lower() for word in ("timeout", "something went wrong", "secondary"))
                if transient and attempt < 5:
                    time.sleep(3 + 5 * attempt)
                    continue
                raise RuntimeError(f"GraphQL error: {text}")
            cost = ((answer.get("data") or {}).get("rateLimit") or {}).get("cost")
            if cost:
                with self.lock:
                    self.graphql_cost += cost
            return answer["data"]
        raise RuntimeError("GraphQL kept failing")

    def rest(self, path: str, params: dict | None = None):
        query = ("?" + urllib.parse.urlencode(params)) if params else ""
        with self.lock:
            self.rest_calls += 1
        return self._get_json(f"{self.API}/{path}{query}")


def retry_after_seconds(value: str) -> float:
    """A retry-after header, in seconds or as an HTTP date, as a wait of at least a second; 60 if unreadable."""
    try:
        wait = float(value)
    except ValueError:
        try:
            wait = (email.utils.parsedate_to_datetime(value) - datetime.now(UTC)).total_seconds()
        except (TypeError, ValueError):
            return 60.0
    return max(wait, 0.0) + 1


def fetch_url_json(url: str):
    """A public file of the site; no token."""
    request = urllib.request.Request(url, headers={"User-Agent": "atlas-lean-pipeline-health"})
    with urllib.request.urlopen(request, timeout=300) as response:
        return json.loads(response.read())


# ------------------------------------------------------------------------------------------ fetching

TIMELINE_TYPES = ("READY_FOR_REVIEW_EVENT CONVERT_TO_DRAFT_EVENT PULL_REQUEST_REVIEW REVIEW_DISMISSED_EVENT "
                  "ADDED_TO_MERGE_QUEUE_EVENT REMOVED_FROM_MERGE_QUEUE_EVENT MERGED_EVENT CLOSED_EVENT "
                  "REOPENED_EVENT HEAD_REF_FORCE_PUSHED_EVENT PULL_REQUEST_COMMIT").split()
TIMELINE_FIELDS = """
  pageInfo { hasNextPage endCursor }
  nodes {
    __typename
    ... on ReadyForReviewEvent { createdAt }
    ... on ConvertToDraftEvent { createdAt }
    ... on PullRequestReview { state submittedAt createdAt author { login } commit { oid } }
    ... on ReviewDismissedEvent { createdAt previousReviewState review { author { login } commit { oid } } }
    ... on AddedToMergeQueueEvent { createdAt actor { login } }
    ... on RemovedFromMergeQueueEvent { createdAt reason }
    ... on MergedEvent { createdAt }
    ... on ClosedEvent { createdAt }
    ... on ReopenedEvent { createdAt }
    ... on HeadRefForcePushedEvent { createdAt afterCommit { oid } }
    ... on PullRequestCommit { commit { oid committedDate } }
  }"""
PR_FIELDS = f"""
  id number title createdAt closedAt mergedAt state isDraft author {{ login }}
  baseRefName headRefName headRepositoryOwner {{ login }} headRefOid body
  timelineItems(first: 100, itemTypes: [{", ".join(TIMELINE_TYPES)}]) {{ {TIMELINE_FIELDS} }}"""
SEARCH_QUERY = f"""
query($q: String!, $after: String, $n: Int!) {{
  rateLimit {{ cost }}
  search(type: ISSUE, query: $q, first: $n, after: $after) {{
    pageInfo {{ hasNextPage endCursor }}
    nodes {{ ... on PullRequest {{ {PR_FIELDS} }} }}
  }}
}}"""
COUNT_QUERY = "query($q: String!) { rateLimit { cost } search(type: ISSUE, query: $q, first: 1) { issueCount } }"
MORE_TIMELINE_QUERY = f"""
query($id: ID!, $after: String) {{
  rateLimit {{ cost }}
  node(id: $id) {{ ... on PullRequest {{
    timelineItems(first: 100, after: $after, itemTypes: [{", ".join(TIMELINE_TYPES)}]) {{ {TIMELINE_FIELDS} }} }} }}
}}"""
OPEN_QUERY = """
query($owner: String!, $name: String!, $after: String) {
  rateLimit { cost }
  repository(owner: $owner, name: $name) {
    pullRequests(states: OPEN, first: 40, after: $after) {
      pageInfo { hasNextPage endCursor }
      nodes {
        number isDraft mergeable mergeQueueEntry { state }
        commits(last: 1) { nodes { commit { oid statusCheckRollup { contexts(first: 100) {
          pageInfo { hasNextPage }
          nodes { __typename ... on CheckRun { name status conclusion startedAt } } } } } } }
      }
    }
    mergeQueue(branch: "main") { entries(first: 1) { totalCount } }
  }
}"""


def search_windows(gh: GitHub, base: str, start: datetime, end: datetime, cap: int = 900):
    """Split [start, end) by creation time until each piece holds at most `cap` results: a search returns
    at most 1,000."""
    def count(lo, hi):
        q = f"{base} created:{iso(lo)}..{iso(hi - timedelta(seconds=1))}"
        return gh.graphql(COUNT_QUERY, {"q": q})["search"]["issueCount"]

    pending, windows = [(start, end)], []
    while pending:
        lo, hi = pending.pop()
        n = count(lo, hi)
        if n > cap and hi - lo > timedelta(minutes=20):
            mid = lo + (hi - lo) / 2
            pending += [(lo, mid), (mid, hi)]
        elif n:
            if n > 1000:
                log(f"warning: {n} pull requests created in {iso(lo)}..{iso(hi)}; a search returns 1,000")
            windows.append((lo, hi, n))
    return windows


def fetch_window(gh: GitHub, base: str, lo: datetime, hi: datetime, expected: int) -> list[dict]:
    q = f"{base} created:{iso(lo)}..{iso(hi - timedelta(seconds=1))}"
    found, after, size = [], None, 40
    while True:
        try:
            page = gh.graphql(SEARCH_QUERY, {"q": q, "after": after, "n": size})["search"]
        except RuntimeError:
            if size > 10:
                size //= 2  # a page of long timelines can time out; ask for fewer
                continue
            raise
        found += [node for node in page["nodes"] if node]
        if not page["pageInfo"]["hasNextPage"]:
            break
        after = page["pageInfo"]["endCursor"]
    if len({node["number"] for node in found}) != expected:
        log(f"warning: read {len({node['number'] for node in found})} distinct pull requests created in "
            f"{iso(lo)}..{iso(hi)}, search counted {expected}")
    return [complete_timeline(gh, node) for node in found]


def complete_timeline(gh: GitHub, node: dict) -> dict:
    """Read the rest of a pull request's timeline when it has more than one page."""
    timeline = node["timelineItems"]
    while timeline["pageInfo"]["hasNextPage"]:
        more = gh.graphql(MORE_TIMELINE_QUERY, {"id": node["id"], "after": timeline["pageInfo"]["endCursor"]})
        more = more["node"]["timelineItems"]
        timeline["nodes"] += more["nodes"]
        timeline["pageInfo"] = more["pageInfo"]
    return node


def fetch_prs(gh: GitHub, repo: str, since: datetime, now: datetime, created: datetime) -> dict[int, dict]:
    """Every pull request touched since `since`, and every open one, with its timeline, normalized."""
    bases = [f"repo:{repo} is:pr updated:>={iso(since)} sort:created-asc",
             f"repo:{repo} is:pr is:open updated:<{iso(since)} sort:created-asc"]
    jobs = []
    for base in bases:
        jobs += [(base, lo, hi, n) for lo, hi, n in search_windows(gh, base, created, now)]
    log(f"pull requests: {len(jobs)} search windows")
    found = {}
    with ThreadPoolExecutor(4) as pool:
        for nodes in pool.map(lambda job: fetch_window(gh, *job), jobs):
            for node in nodes:
                found[node["number"]] = normalize_pr(node)
    log(f"pull requests: {len(found)} read, GraphQL cost so far {gh.graphql_cost}")
    return found


def by_number_query(numbers: list[int], fields: str) -> str:
    aliases = " ".join(f"p{n}: pullRequest(number: {int(n)}) {{ {fields} }}" for n in numbers)
    return ("query($owner: String!, $name: String!) { rateLimit { cost } "
            f"repository(owner: $owner, name: $name) {{ {aliases} }} }}")


def fetch_by_number(gh: GitHub, repo: str, numbers: list[int], fields: str, batch: int) -> list[dict]:
    owner, name = repo.split("/")
    found = []
    for i in range(0, len(numbers), batch):
        answer = gh.graphql(by_number_query(numbers[i:i + batch], fields), {"owner": owner, "name": name})
        found += [node for node in answer["repository"].values() if node]
    return found


def fetch_open(gh: GitHub, repo: str, required: list[str]) -> tuple[list[dict], int]:
    owner, name = repo.split("/")
    nodes, after, queued = [], None, 0
    while True:
        answer = gh.graphql(OPEN_QUERY, {"owner": owner, "name": name, "after": after})["repository"]
        queued = answer["mergeQueue"]["entries"]["totalCount"] if answer.get("mergeQueue") else 0
        page = answer["pullRequests"]
        nodes += page["nodes"]
        if not page["pageInfo"]["hasNextPage"]:
            break
        after = page["pageInfo"]["endCursor"]
    # GitHub works mergeability out lazily and answers UNKNOWN until it has; asking again after a pause
    # settles most of them. What is still UNKNOWN is reported as such.
    unknown = [node["number"] for node in nodes if node.get("mergeable") == "UNKNOWN"]
    if unknown:
        time.sleep(20)
        settled = {n["number"]: n["mergeable"] for n in fetch_by_number(gh, repo, unknown, "number mergeable", 50)}
        for node in nodes:
            node["mergeable"] = settled.get(node["number"], node.get("mergeable"))
    return [normalize_open(node, required) for node in nodes], queued


def fetch_required_checks(gh: GitHub, repo: str) -> list[str]:
    try:
        rules = gh.rest(f"repos/{repo}/rules/branches/main")
    except RuntimeError:
        return list(REQUIRED_CHECKS)
    names = [check["context"] for rule in rules if rule.get("type") == "required_status_checks"
             for check in (rule.get("parameters") or {}).get("required_status_checks", [])]
    return names or list(REQUIRED_CHECKS)


def fetch_ci_runs(gh: GitHub, repo: str, since: datetime, now: datetime) -> list[dict]:
    """The CI workflow's runs created since `since`, an hour at a time: a filtered listing returns at most
    1,000 runs, so a busier hour is split."""
    def window(lo, hi):
        created = f"{iso(lo)}..{iso(hi - timedelta(seconds=1))}"
        path = f"repos/{repo}/actions/workflows/{CI_WORKFLOW}/runs"
        first = gh.rest(path, {"created": created, "per_page": 100, "page": 1})
        if first["total_count"] > 1000 and hi - lo > timedelta(minutes=10):
            mid = lo + (hi - lo) / 2
            return window(lo, mid) + window(mid, hi)
        runs, page = list(first["workflow_runs"]), 2
        while len(runs) < min(first["total_count"], 1000) and page <= 10:
            more = gh.rest(path, {"created": created, "per_page": 100, "page": page})["workflow_runs"]
            if not more:
                break
            runs += more
            page += 1
        return [normalize_run(run) for run in runs]

    edges, t = [], since
    while t < now:
        edges.append(t)
        t += timedelta(hours=1)
    # Every window ends in the past, so runs created while it is paged cannot shift its pages.
    edges.append(now)
    found = {}
    with ThreadPoolExecutor(4) as pool:
        for runs in pool.map(lambda pair: window(*pair), zip(edges, edges[1:])):
            for run in runs:
                found[run["id"]] = run
    log(f"CI runs: {len(found)} read, {gh.rest_calls} REST requests so far")
    return sorted(found.values(), key=lambda run: run["created_at"])


def fetch_ci_jobs(gh: GitHub, repo: str, runs: list[dict], per_day: int, seed: int = 7) -> list[dict]:
    """Job timings for a sample of finished pull-request and merge-group runs: up to `per_day` of each a day."""
    buckets = defaultdict(list)
    for run in runs:
        if (run["status"] == "completed" and run["conclusion"] not in ("cancelled", "skipped")
                and run["event"] in ("pull_request", "merge_group")):
            buckets[(run["created_at"][:10], run["event"])].append(run)
    rng = random.Random(seed)
    sample = [run for key in sorted(buckets) for run in rng.sample(buckets[key], min(per_day, len(buckets[key])))]

    def jobs(run):
        try:
            answer = gh.rest(f"repos/{repo}/actions/runs/{run['id']}/jobs", {"per_page": 50, "filter": "latest"})
        except (RuntimeError, OSError, http.client.HTTPException, ValueError) as error:  # timings are a sample
            log(f"warning: no job timings for run {run['id']}: {str(error)[:120]}")
            return None
        return {"run_id": run["id"], "event": run["event"], "created_at": run["created_at"],
                "conclusion": run["conclusion"],
                "jobs": [{key: job.get(key) for key in ("name", "conclusion", "created_at", "started_at",
                                                        "completed_at")} for job in answer.get("jobs", [])]}
    with ThreadPoolExecutor(4) as pool:
        found = [run for run in pool.map(jobs, sample) if run]
    log(f"CI jobs: {len(found)} runs sampled")
    return found


def fetch_site(site: str) -> dict:
    """What the runway needs from the site's task lists: no more, as tasks.json alone is several megabytes."""
    tasks = fetch_url_json(f"{site}/tasks.json")
    graph = fetch_url_json(f"{site}/graph-tasks.json")
    return {"tasks_commit_date": tasks.get("commit_date"),
            "ready": sorted({item["article_id"] for item in tasks.get("items", []) if item.get("article_id")}),
            "phases": dict(Counter(item.get("phase") for item in tasks.get("items", []))),
            "nodes_to_expand": len(graph.get("nodes", []))}


def read_site(site: str) -> dict | None:
    """The site's task lists, or None with a warning: the runway is not worth losing the rest of a read for."""
    try:
        return fetch_site(site)
    except (OSError, http.client.HTTPException, ValueError, KeyError) as error:
        log(f"warning: no runway, the site's task lists could not be read: {error!r}")
        return None


def snapshot_file(root: Path, name: str, kind: str, schema: str) -> tuple[dict, list[dict]]:
    """The header and records of the work snapshot *name* under *root*: JSON Lines whose first record is a
    WORK_SCHEMA header of *kind* whose records are in the Autoform format *schema* (next_task.py checks the
    same), then one JSON object a line. A symlinked file or work/ folder is refused, as next_task.py refuses it."""
    path = root / name
    if path.parent.is_symlink() or path.is_symlink():
        raise ValueError(f"{name} or its folder is a symlink")
    lines = path.read_text(encoding="utf-8").splitlines()
    header = json.loads(lines[0]) if lines else None
    if not isinstance(header, dict) or header.get("schema") != WORK_SCHEMA or header.get("kind") != kind \
            or header.get("autoform_schema") != schema:
        raise ValueError(f"{name} does not open with a {WORK_SCHEMA} header of the {kind} list ({schema})")
    records = [json.loads(line) for line in lines[1:] if line.strip()]
    if not all(isinstance(record, dict) for record in records):
        raise ValueError(f"{name} has a record that is not a JSON object")
    return header, records


def commit_id(value) -> str | None:
    """*value* if it is a full commit id (40 lowercase hex digits), else None: a snapshot's header is data."""
    return value if isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value) else None


def fetch_checkout(root: Path) -> dict:
    """What the runway needs from the checkout's work snapshot, in the shape fetch_site gives."""
    header, items = snapshot_file(root, WORK_TASKS, "tasks", TASKS_SCHEMA)
    _, nodes = snapshot_file(root, WORK_GRAPH, "graph-tasks", NODES_SCHEMA)
    date = header.get("commit_date")
    return {"tasks_commit_date": date if isinstance(date, str) else None,
            "tasks_commit": commit_id(header.get("commit")),
            "ready": sorted({item["article_id"] for item in items if isinstance(item.get("article_id"), str)}),
            "phases": dict(Counter(item.get("phase") for item in items)),
            "nodes_to_expand": len(nodes)}


def read_checkout(root: Path) -> dict | None:
    """The checkout's task lists, or None with a warning, as read_site."""
    if not (root / WORK_TASKS).exists() and not (root / WORK_TASKS).is_symlink():
        log(f"warning: no runway, this checkout has no {WORK_TASKS} (the task snapshot); "
            "pass --site URL to read a published copy of the task lists instead")
        return None
    try:
        return fetch_checkout(root)
    except (OSError, ValueError, KeyError, TypeError) as error:
        log(f"warning: no runway, the checkout's task snapshot could not be read: {error!r}")
        return None


def fetch_snapshot(repo: str, history_days: float, window_hours: float, baseline_hours: float,
                   jobs_per_day: int, site: str | None, checkout: Path | None = CHECKOUT) -> dict:
    """*site* reads the task lists from that published copy; otherwise they come from *checkout*'s work
    snapshot, and neither means no runway."""
    gh = GitHub(read_token())
    site_data = read_site(site) if site else read_checkout(checkout) if checkout else None
    created = parse_dt(gh.rest(f"repos/{repo}")["created_at"])
    required = fetch_required_checks(gh, repo)
    # The live state first. The snapshot is as of the end of that read, and the history is read up to it, so
    # that live and rebuilt stages describe the same instant.
    open_prs, queued = fetch_open(gh, repo, required)
    now = datetime.now(UTC).replace(microsecond=0)
    since_prs = max(created, now - timedelta(days=history_days))
    # The CI history must cover the earliest replay's baseline, and a day more for the heads pushed before it.
    since_ci = max(created, now - timedelta(hours=window_hours + baseline_hours + (REPLAY_DAYS + 1) * 24))
    found = fetch_prs(gh, repo, since_prs, now, created)
    # Search lags by minutes: the newest open pull requests may not be in it yet, so read those by number.
    missing = sorted({pr["number"] for pr in open_prs} - set(found))
    for node in fetch_by_number(gh, repo, missing, PR_FIELDS, 10):
        found[node["number"]] = normalize_pr(complete_timeline(gh, node))
    prs = [found[n] for n in sorted(found)]
    runs = fetch_ci_runs(gh, repo, since_ci, now)
    recent = [run for run in runs if parse_dt(run["created_at"]) >= now - timedelta(hours=window_hours + baseline_hours)]
    jobs = fetch_ci_jobs(gh, repo, recent, jobs_per_day) if jobs_per_day > 0 else []
    snapshot = {"schema": SNAPSHOT_SCHEMA, "repo": repo, "fetched_at": iso(now), "prs_since": iso(since_prs),
                "ci_since": iso(since_ci), "required_checks": required, "prs": prs,
                "open": {"fetched_at": iso(now), "prs": open_prs, "merge_queue_entries": queued},
                "ci_runs": runs, "ci_jobs": jobs, "site": site_data}
    log(f"done: GraphQL cost {gh.graphql_cost}, REST requests {gh.rest_calls}")
    return snapshot


# --------------------------------------------------------------------------------------- normalizing


def task_claims(body: str) -> list[str]:
    """The task ids a pull request takes, on its `Tasks:` lines (docs/contributing/picking-work.md, Claim the work you start)."""
    return sorted({m.lower() for m in AF_ID.findall(" ".join(TASKS_LINE.findall(body or "")))})


def normalize_pr(node: dict) -> dict:
    """One pull request as the analysis reads it, from its GraphQL node.

    A review that was later dismissed reads DISMISSED on GitHub; it is kept with the state it had and the
    time it was dismissed, matched to its ReviewDismissedEvent by author and commit."""
    events, commits, pushes, raw_reviews = [], [], [], []
    dismissals = defaultdict(list)
    kinds = {"ReadyForReviewEvent": "ready", "ConvertToDraftEvent": "draft", "MergedEvent": "merged",
             "ClosedEvent": "closed", "ReopenedEvent": "reopened"}
    for item in node["timelineItems"]["nodes"]:
        if not item:
            continue
        kind = item["__typename"]
        if kind in kinds:
            events.append({"at": item["createdAt"], "kind": kinds[kind]})
        elif kind == "AddedToMergeQueueEvent":
            events.append({"at": item["createdAt"], "kind": "enqueue",
                           "actor": (item.get("actor") or {}).get("login")})
        elif kind == "RemovedFromMergeQueueEvent":
            events.append({"at": item["createdAt"], "kind": "dequeue",
                           "reason": (item.get("reason") or "unknown").lower()})
        elif kind == "HeadRefForcePushedEvent" and item.get("afterCommit"):
            pushes.append({"at": item["createdAt"], "oid": item["afterCommit"]["oid"]})
        elif kind == "PullRequestCommit" and item.get("commit"):
            commits.append({"at": item["commit"]["committedDate"], "oid": item["commit"]["oid"]})
        elif kind == "ReviewDismissedEvent":
            review = item.get("review") or {}
            key = ((review.get("author") or {}).get("login"), (review.get("commit") or {}).get("oid"))
            dismissals[key].append((item["createdAt"], item.get("previousReviewState")))
        elif kind == "PullRequestReview":
            raw_reviews.append(item)
    reviews = []
    for item in raw_reviews:
        at = item.get("submittedAt") or item.get("createdAt")
        author = (item.get("author") or {}).get("login")
        oid = (item.get("commit") or {}).get("oid")
        state, dismissed = item["state"], None
        if state == "DISMISSED":
            later = sorted(d for d in dismissals.get((author, oid), []) if at and d[0] >= at)
            if later:
                dismissed, previous = later[0]
                dismissals[(author, oid)].remove(later[0])
                state = previous if previous in ("APPROVED", "CHANGES_REQUESTED") else "COMMENTED"
            else:
                state = "COMMENTED"
        if at and state in ("APPROVED", "CHANGES_REQUESTED"):
            reviews.append({"at": at, "author": author, "state": state, "commit": oid, "dismissed_at": dismissed})
    body = node.get("body") or ""
    return {
        "number": node["number"], "created_at": node["createdAt"], "closed_at": node.get("closedAt"),
        "merged_at": node.get("mergedAt"), "state": node["state"], "is_draft": bool(node.get("isDraft")),
        "author": (node.get("author") or {}).get("login"), "base_ref": node.get("baseRefName"),
        "head_ref": node.get("headRefName"),
        "head_owner": (node.get("headRepositoryOwner") or {}).get("login"), "head_oid": node.get("headRefOid"),
        "claims": task_claims(body), "batch": bool(BATCH_LINE.search(body)),
        # What next_task.py matches a pull request on: any task id in its title, body or branch.
        "mentions": sorted({m.lower() for m in AF_ID.findall(" ".join([node.get("title") or "", body,
                                                                    node.get("headRefName") or ""]))}),
        "events": sorted(events, key=lambda e: e["at"]), "reviews": sorted(reviews, key=lambda r: r["at"]),
        "commits": commits, "force_pushes": pushes,
    }


def normalize_open(node: dict, required: list[str]) -> dict:
    commit = (((node.get("commits") or {}).get("nodes") or [{}])[0] or {}).get("commit") or {}
    rollup = (commit.get("statusCheckRollup") or {}).get("contexts") or {}
    contexts = rollup.get("nodes") or []
    checks = [{"name": c["name"], "status": c.get("status"), "conclusion": c.get("conclusion"),
               "started_at": c.get("startedAt")}
              for c in contexts if c and c.get("__typename") == "CheckRun" and c.get("name") in required]
    return {"number": node["number"], "is_draft": bool(node.get("isDraft")), "mergeable": node.get("mergeable"),
            "in_queue": bool(node.get("mergeQueueEntry")), "head_oid": commit.get("oid"), "checks": checks,
            # More than a page of check runs: the latest of each required check may be missing.
            "checks_complete": not (rollup.get("pageInfo") or {}).get("hasNextPage")}


def normalize_run(run: dict) -> dict:
    return {"id": run["id"], "event": run.get("event"), "status": run.get("status"),
            "conclusion": run.get("conclusion"), "head_sha": run.get("head_sha"),
            "head_branch": run.get("head_branch"),
            "head_owner": ((run.get("head_repository") or {}).get("owner") or {}).get("login"),
            "created_at": run.get("created_at"), "started_at": run.get("run_started_at"),
            "updated_at": run.get("updated_at"),
            "prs": [pr["number"] for pr in run.get("pull_requests") or []]}


# ------------------------------------------------------------------------------------------ lifecycle


def runs_by_pull_request(prs: list[dict], runs: list[dict]) -> dict[int, list[dict]]:
    """The CI workflow's pull_request runs, by the pull request they ran for.

    A run of a fork's pull request lists no pull request, so it is matched by its head commit, and failing
    that by its head repository's owner and branch."""
    by_sha, by_branch = defaultdict(set), defaultdict(set)
    numbers = {pr["number"] for pr in prs}
    created = {pr["number"]: parse_dt(pr["created_at"]) for pr in prs}
    closed = {pr["number"]: parse_dt(pr["closed_at"]) for pr in prs}
    for pr in prs:
        for commit in pr["commits"] + pr["force_pushes"]:
            by_sha[commit["oid"]].add(pr["number"])
        if pr.get("head_oid"):
            by_sha[pr["head_oid"]].add(pr["number"])
        by_branch[(pr.get("head_owner"), pr.get("head_ref"))].add(pr["number"])
    found = defaultdict(list)
    for run in runs:
        if run["event"] != "pull_request":
            continue
        branch = by_branch.get((run.get("head_owner"), run.get("head_branch")), set())
        matches = set(run.get("prs") or ()) & numbers
        if not matches:
            matches = set(by_sha.get(run["head_sha"], ()))
            if len(matches) > 1:  # a commit shared by stacked pull requests: the one whose branch ran it
                matches = (matches & branch) or matches
        if not matches:
            at = parse_dt(run["created_at"])
            matches = {n for n in branch if created[n] <= at + timedelta(minutes=5)
                       and (closed[n] is None or closed[n] >= at)}
        for number in matches:
            found[number].append(run)
    return found


class Lifecycle:
    """A pull request's stage at any instant, rebuilt from its timeline and the CI runs on its heads."""

    def __init__(self, pr: dict, runs: list[dict], ci_since: datetime):
        self.pr = pr
        self.created = parse_dt(pr["created_at"])
        self.events = [(parse_dt(e["at"]), e["kind"], e.get("actor") or e.get("reason")) for e in pr["events"]]
        # A closed pull request whose timeline does not end closed still closes, at its merge or close time.
        closing = parse_dt(pr.get("merged_at") or pr.get("closed_at")) if pr["state"] != "OPEN" else None
        last = [kind for _, kind, _ in self.events if kind in ("merged", "closed", "reopened")]
        if closing and (not last or last[-1] == "reopened"):
            self.events = sorted(self.events + [(closing, "merged" if pr.get("merged_at") else "closed", None)],
                                 key=lambda e: e[0])
        toggles = [kind for _, kind, _ in self.events if kind in ("ready", "draft")]
        # Whether it opened as a draft: its first toggle says so, and without one it never changed.
        self.initial_draft = toggles[0] == "ready" if toggles else pr["is_draft"]
        # Head pushes, as (time, commit): a CI run is created by the push of its head, so each run's creation
        # is one; force pushes are others. Before the CI history, a commit's time is the best guess at its push.
        self.runs = defaultdict(list)
        pushes = []
        for run in sorted(runs, key=lambda r: r["created_at"]):
            self.runs[run["head_sha"]].append(run)
            pushes.append((parse_dt(run["created_at"]), run["head_sha"]))
        pushes += [(parse_dt(push["at"]), push["oid"]) for push in pr["force_pushes"]]
        # A run from before the opening was matched by a shared commit and ran for another branch: it is no push
        # of this pull request's head, though its result still counts for that commit.
        pushes = [push for push in pushes if push[0] >= self.created]
        self.ci_cover = ci_since + timedelta(hours=1)
        seen = {oid for _, oid in pushes}
        soon = self.created + timedelta(minutes=1)
        pushes += [(parse_dt(c["at"]), c["oid"]) for c in pr["commits"]
                   if soon < parse_dt(c["at"]) < self.ci_cover and c["oid"] not in seen]
        pushes.sort(key=lambda push: push[0])
        if pushes and pushes[0][0] <= self.created + timedelta(minutes=5):
            # CI runs on opening: the first run's head is the head it opened with.
            pushes[0] = (self.created, pushes[0][1])
        elif not pushes or pushes[0][0] > self.created:
            # Otherwise its last commit in timeline order dated by then. When none is (a rewritten history), None
            # stands in: passed if before the CI history, waiting for CI after it.
            opened_with = [c["oid"] for c in pr["commits"] if parse_dt(c["at"]) <= soon]
            first = opened_with[-1] if opened_with else (None if pushes else pr.get("head_oid"))
            pushes.insert(0, (self.created, first))
        # Each head's tenure starts at the push that made it the head; pushing it again changes nothing, and a
        # push back to an earlier commit makes that commit the head again.
        self.heads = []
        for at, oid in pushes:
            if not self.heads or self.heads[-1][1] != oid:
                self.heads.append((at, oid))
        self.reviews = [(parse_dt(r["at"]), r["author"], r["state"], r["commit"], parse_dt(r.get("dismissed_at")))
                        for r in pr["reviews"]]

    def head_at(self, at: datetime) -> tuple[str | None, datetime | None]:
        """The head commit at that instant, and when its tenure as the head began."""
        head = pushed = None
        for when, oid in self.heads:
            if when > at:
                break
            head, pushed = oid, when
        return head, pushed

    def ci_state(self, sha: str | None, at: datetime, pushed: datetime | None) -> str:
        """pass, fail, pending or cancelled for the head, from its runs that had begun by then, newest first.

        Cancelled runs are skipped. A run still going, or waiting for approval to run, makes the head pending
        unless an older run on it passed: CI runs again on an unchanged head when a draft is marked ready, and
        that re-run is no new wait. A head whose runs were all cancelled is `cancelled`: Codex, while it ran,
        cancelled the run of a head it requested changes on, and the stage then follows the review."""
        begun = [r for r in self.runs.get(sha, []) if parse_dt(r["created_at"]) <= at] if sha else []
        running = cancelled = False
        for run in sorted(begun, key=lambda r: r["created_at"], reverse=True):
            if (run["status"] != "completed" or finished_at(run) > at
                    or run["conclusion"] == "action_required"):
                running = True
            elif run["conclusion"] == "cancelled":
                cancelled = True
            elif run["conclusion"] in ("success", "skipped", "neutral"):
                return "pass"
            else:
                return "pending" if running else "fail"
        # Pushed before the CI history: its first runs were not read, so it is taken to have passed, and a later
        # run on the unchanged head reopens nothing.
        if pushed is not None and pushed < self.ci_cover:
            return "pass"
        return "cancelled" if cancelled and not running else "pending"

    def standing_reviews(self, at: datetime) -> dict[str, tuple[str, str, datetime]]:
        """Each reviewer's latest approval or change request by then, unless dismissed: (state, commit, when)."""
        latest = {}
        for when, author, state, commit, dismissed in self.reviews:
            if when > at:
                break
            latest[author] = None if dismissed is not None and dismissed <= at else (state, commit, when)
        return {author: review for author, review in latest.items() if review}

    def review_state(self, sha: str | None, at: datetime) -> str | None:
        """The review state of the head: `changes` when a reviewer's latest review requests changes on the
        head; `stale-changes` when one requests changes on an earlier head, which blocks the queue until that
        reviewer looks again or it is dismissed (preflight checks this for every reviewer); `approved` when a
        reviewer's latest review approves the exact head and none requests changes; otherwise None."""
        standing = self.standing_reviews(at).values()
        if any(state == "CHANGES_REQUESTED" and commit == sha for state, commit, _ in standing):
            return "changes"
        if any(state == "CHANGES_REQUESTED" for state, _, _ in standing):
            return "stale-changes"
        if any(state == "APPROVED" and commit == sha for state, commit, _ in standing):
            return "approved"
        return None

    def stage_at(self, at: datetime) -> tuple[str | None, str | None]:
        """(stage, head) at that instant; the stage is None while the pull request is closed."""
        is_open, draft, queued = True, self.initial_draft, False
        for when, kind, detail in self.events:
            if when > at:
                break
            if kind == "ready":
                draft = False
            elif kind == "draft":
                draft = True
            elif kind == "enqueue":
                queued = True
            elif kind == "dequeue" and detail != "merged":
                # GitHub removes a merging pull request from the queue a second before the merge: it stays
                # queued until the merge, rather than looking approved and unqueued for that second.
                queued = False
            elif kind in ("merged", "closed"):
                is_open, queued = False, False
            elif kind == "reopened":
                is_open = True
        if not is_open:
            return None, None
        sha, pushed = self.head_at(at)
        if draft:
            return "draft", sha
        if queued:
            return "in-merge-queue", sha
        ci = self.ci_state(sha, at, pushed)
        review = self.review_state(sha, at)
        if ci == "cancelled" and review == "changes":
            return "changes-requested", sha
        if ci in ("pending", "cancelled"):
            return "awaiting-CI", sha
        if ci == "fail":
            return "ci-failed", sha
        if review == "changes":
            return "changes-requested", sha
        return ("approved" if review == "approved" else "awaiting-review"), sha

    def spells(self, until: datetime) -> list[tuple[str, datetime, datetime | None]]:
        """Atomic stage spells up to `until`: (stage, entered, left or None while still in it). A new head
        starts a new awaiting-CI spell, as a re-applied lifecycle label would."""
        times = {self.created, *(when for when, _, _ in self.events), *(when for when, _ in self.heads)}
        times.update(r[0] for r in self.reviews)
        times.update(r[4] for r in self.reviews if r[4])
        for runs in self.runs.values():
            for run in runs:
                times.add(parse_dt(run["created_at"]))
                if run["status"] == "completed":
                    times.add(finished_at(run))
        found, current = [], None
        for at in sorted(t for t in times if t and self.created <= t <= until):
            stage, sha = self.stage_at(at)
            key = (stage, sha if stage == "awaiting-CI" else None)
            if current is not None and current[0] == key:
                continue
            if current is not None and current[0][0] is not None:
                found.append((current[0][0], current[1], at))
            current = (key, at)
        if current is not None and current[0][0] is not None:
            found.append((current[0][0], current[1], None))
        return found


def group_of(stage: str) -> str:
    """The waiting clock a stage shares: the author's two stages do not restart it."""
    return "author-action" if stage in STATE_AUTHOR_ACTION else stage


def episodes(spells: list[tuple]) -> list[tuple]:
    """Grouped waiting spells, for how long a pull request has been waiting; rates use the atomic spells."""
    found = []
    for stage, entered, left in spells:
        group = group_of(stage)
        if found and found[-1][0] == group and found[-1][2] == entered:
            found[-1] = (group, found[-1][1], left)
        else:
            found.append((group, entered, left))
    return found


def check_state(runs: list[dict]) -> str:
    """pass, fail, pending or cancelled for one required check from its runs on the head, by Lifecycle.ci_state's
    rules: newest first, cancelled runs skipped, a run going after an older pass reopening nothing, and
    `cancelled` when every run was cancelled."""
    running = cancelled = False
    for check in sorted(runs, key=lambda c: c.get("started_at") or "~", reverse=True):  # not started: newest
        if check.get("status") != "COMPLETED":
            running = True
        elif check.get("conclusion") == "CANCELLED":
            cancelled = True
        elif check.get("conclusion") in ("SUCCESS", "SKIPPED", "NEUTRAL"):
            return "pass"
        else:
            return "pending" if running else "fail"
    return "cancelled" if cancelled and not running else "pending"


def live_stage(pr: dict, required: list[str], review: str | None) -> str:
    """An open pull request's stage from its live state (draft, queue entry, required checks on the head) and
    `review`, Lifecycle.review_state of that head. GitHub's own review decision is not used: main has no rule
    that dismisses an approval when a new head is pushed, so it still reads APPROVED after one."""
    if pr["is_draft"]:
        return "draft"
    if pr["in_queue"]:
        return "in-merge-queue"
    ci = live_ci_state(pr, required)
    if ci == "fail":
        return "ci-failed"
    if ci == "pending":
        return "awaiting-CI"
    if ci == "cancelled":
        return "changes-requested" if review == "changes" else "awaiting-CI"
    if review == "changes":
        return "changes-requested"
    return "approved" if review == "approved" else "awaiting-review"


def live_ci_state(pr: dict, required: list[str]) -> str:
    """pass, fail, pending or cancelled for the head's required checks together, each read by check_state."""
    by_name = defaultdict(list)
    for check in pr["checks"]:
        by_name[check["name"]].append(check)
    states = [check_state(by_name.get(name, [])) for name in required]
    if "fail" in states:
        return "fail"
    if "pending" in states:
        return "pending"
    return "cancelled" if "cancelled" in states else "pass"


# ------------------------------------------------------------------- Tau Ceti's per-stage arithmetic


def median_dwell(completed: list[float], censored: list[float]) -> float | None:
    """Median spell length by Kaplan-Meier, counting the spells that have not ended as censored.

    The caller passes an inception cohort: spells selected by when they began, censored at the end of the
    period. The median is the first duration at which survival is a half or below; None when survival
    never falls that far, which is the honest answer for a stage where most spells are still running."""
    observations = sorted([(h, 1) for h in completed] + [(h, 0) for h in censored])
    total, survival, index = len(observations), 1.0, 0
    while index < total:
        duration, after, events = observations[index][0], index, 0
        while after < total and observations[after][0] == duration:
            events += observations[after][1]
            after += 1
        if events:
            survival *= 1 - events / (total - index)
            if survival <= 0.5 + SURVIVAL_TOLERANCE:
                return duration
        index = after
    return None


def survival_at(completed: list[float], censored: list[float], horizon: float) -> tuple[float | None, int]:
    """Kaplan-Meier survival at `horizon`, and how many spells were still at risk there.

    Asked instead of a recent median because it needs follow-up only as far as the horizon. None when
    follow-up ran out before the horizon on a spell still running."""
    observations = sorted([(h, 1) for h in completed] + [(h, 0) for h in censored])
    if not observations:
        return None, 0
    if observations[-1][0] < horizon and not observations[-1][1]:
        return None, 0
    total, survival, index = len(observations), 1.0, 0
    while index < total and observations[index][0] < horizon:
        duration, after, events = observations[index][0], index, 0
        while after < total and observations[after][0] == duration:
            events += observations[after][1]
            after += 1
        if events:
            survival *= 1 - events / (total - index)
        index = after
    return survival, sum(1 for h, _ in observations if h >= horizon)


def rate(count: int, span: float) -> float:
    return count / span if span > 0 else 0.0


def growth_margin(entered_per_hour: float) -> float:
    return max(GROWTH_PER_HOUR, GROWTH_FRACTION * (entered_per_hour or 0.0))


def added_drain_hours(growth: float, baseline_left_per_hour: float, window_hours: float) -> float | None:
    """Hours of extra work the window's net arrivals added at the stage's normal pace; None without a pace."""
    if not baseline_left_per_hour or baseline_left_per_hour <= 0:
        return None
    return growth * window_hours / baseline_left_per_hour


def anomalies(result: dict) -> list[dict]:
    """Every project-owned stage that is filling faster than it drains or has stalled, worst first."""
    found = []
    for stage in result["stages"]:
        if not stage["owned_by_project"] or not stage["depth"]:
            continue
        growth = stage["entered_per_hour"] - stage["left_per_hour"]
        normal = stage["baseline_median_dwell_hours"]
        enough = (stage["baseline_dwell_completions"] >= MIN_STALL_COHORT
                  and stage["dwell_cohort"] >= MIN_STALL_COHORT)
        surviving = stage["stall_horizon_surviving"]
        recent = stage["median_dwell_hours"]
        established = stage["baseline_left_count"] >= MIN_COMPLETIONS or stage["baseline_entered_per_hour"] > 0
        margin = growth_margin(stage["entered_per_hour"])
        net = growth * result["window_hours"]
        drain = added_drain_hours(growth, stage["baseline_left_per_hour"], result["window_hours"])
        if drain is None:
            filling = established and growth > margin
        else:
            filling = established and net >= GROWTH_MIN_NET and drain > GROWTH_DRAIN_HOURS
        stalled = enough and surviving is not None and surviving > 0.5 + SURVIVAL_TOLERANCE
        if not (filling or stalled):
            continue
        reasons = []
        if filling:
            detail = (f"a gap of {growth:.2f}/h against the {margin:.2f}/h this stage's traffic requires"
                      if drain is None else
                      f"{net:.0f} more in than out, which is {drain:.1f}h of extra work at its normal pace")
            reasons.append(f"arriving at {stage['entered_per_hour']:.2f}/h and leaving at "
                           f"{stage['left_per_hour']:.2f}/h, {detail}, so it is filling faster than it drains")
        if stalled:
            reasons.append(f"{surviving:.0%} of the spells that began in it are still running at "
                           f"{stage['stall_horizon_hours']:.1f}h, {SLOWDOWN_FACTOR:g}x its {normal:.1f}h normal dwell")
        found.append({"stage": stage["stage"], "depth": stage["depth"], "growth_per_hour": growth,
                      "growth_margin_per_hour": margin, "filling": filling, "stalled": stalled,
                      "added_drain_hours": drain,
                      "slowdown_factor": recent / normal if enough and normal and recent else None,
                      "surviving_at_stall_horizon": surviving, "why": "; ".join(reasons)})
    found.sort(key=lambda a: (a["filling"], (a["added_drain_hours"] or 0.0) if a["filling"] else 0.0,
                              a["surviving_at_stall_horizon"] or 0.0, a["growth_per_hour"]), reverse=True)
    return found


def find_cause(result: dict) -> dict | None:
    """Why throughput is down, when it is: a stage, a thinner intake, both, or unexplained."""
    baseline = result["baseline_merged_per_hour"]
    if not baseline or result["baseline_merged_count"] < MIN_COMPLETIONS:
        return {"kind": "insufficient_data", "stage": None, "why": "not enough baseline data to judge"}
    if result["merged_per_hour"] >= baseline * THROUGHPUT_FRACTION:
        return None
    found = result["anomalies"]
    opened, opened_baseline = result["opened_per_hour"], result["baseline_opened_per_hour"]
    intake_down = bool(opened_baseline and opened < opened_baseline * THROUGHPUT_FRACTION
                       and result["baseline_opened_count"] >= MIN_COMPLETIONS)
    if intake_down and not found:
        return {"kind": "intake", "stage": None,
                "why": f"fewer pull requests are arriving: {opened:.2f}/h against {opened_baseline:.2f}/h, "
                       "and no stage was measured to be stuck; there is less to merge"}
    if found:
        primary = dict(found[0], kind="stage")
        if intake_down:
            primary["why"] += (f". Arrivals are also down, at {opened:.2f}/h against {opened_baseline:.2f}/h, "
                               "so the queue is both thinner and slower")
        return primary
    return {"kind": "unexplained", "stage": None,
            "why": f"arrivals are steady at {opened:.2f}/h and no stage was measured to be backing up, "
                   "so the fall is not explained by the queue"}


def measure(prs: list[dict], spells: dict[int, list], now: datetime, window_hours: float, baseline_hours: float,
            current: dict[int, str] | None = None, observable_since: datetime | None = None) -> dict:
    """The per-stage table, throughput and diagnosis as at `now`.

    `current` gives each open pull request's live stage; without it, as in a replay of an earlier instant,
    the rebuilt stage is all there is. Rates divide by the hours of each period that the history covers."""
    window_start = now - timedelta(hours=window_hours)
    baseline_end, baseline_start = window_start, window_start - timedelta(hours=baseline_hours)

    def observable(start, end):
        start = max(start, observable_since) if observable_since else start
        return max(hours(end - start), 0.0)
    window_span, baseline_span = observable(window_start, now), observable(baseline_start, baseline_end)
    entered = defaultdict(lambda: [0, 0])
    left = defaultdict(lambda: [0, 0])
    dwell = defaultdict(lambda: ([], []))
    censored = defaultdict(lambda: ([], []))
    depth, label_depth, oldest, waits = Counter(), Counter(), {}, defaultdict(list)
    for number, all_spells in spells.items():
        clipped = [(s, a, e if e is not None and e <= now else None) for s, a, e in all_spells if a <= now]
        rebuilt = clipped[-1][0] if clipped and clipped[-1][2] is None else None
        stage = (current or {}).get(number) if current is not None else rebuilt
        if stage:
            depth[stage] += 1
        if rebuilt:
            label_depth[rebuilt] += 1
        if stage and stage == rebuilt:
            # How long it has waited is a question about its spell, so the author's stages share a clock.
            waited = hours(now - episodes(clipped)[-1][1])
            oldest[stage] = max(oldest.get(stage, 0.0), waited)
            waits[stage].append(waited)
        for name, start, end in clipped:
            if observable_since and start < observable_since:
                # Begun before the history covers: neither an arrival nor part of a cohort; its departure,
                # inside the history, still counts.
                if end is not None and end >= observable_since:
                    if baseline_start <= end < baseline_end:
                        left[name][1] += 1
                    if end >= window_start:
                        left[name][0] += 1
                continue
            if baseline_start <= start < baseline_end:
                entered[name][1] += 1
                if end is None or end >= baseline_end:
                    censored[name][1].append(hours(baseline_end - start))
                else:
                    dwell[name][1].append(hours(end - start))
            if start >= window_start:
                entered[name][0] += 1
                (censored[name][0].append(hours(now - start)) if end is None
                 else dwell[name][0].append(hours(end - start)))
            if end is not None:
                if baseline_start <= end < baseline_end:
                    left[name][1] += 1
                if end >= window_start:
                    left[name][0] += 1

    def counted(field, start, end):
        start = max(start, observable_since) if observable_since else start
        return sum(1 for pr in prs if pr.get(field) and start <= parse_dt(pr[field]) < end)

    def unmerged_closes(start, end):
        start = max(start, observable_since) if observable_since else start
        return sum(1 for pr in prs if pr["state"] == "CLOSED" and pr["closed_at"]
                   and start <= parse_dt(pr["closed_at"]) < end)
    stages = []
    for name in STAGE_ORDER:
        normal = median_dwell(*[dwell[name][1], censored[name][1]])
        horizon = SLOWDOWN_FACTOR * normal if normal else None
        surviving, at_risk = (survival_at(dwell[name][0], censored[name][0], horizon) if horizon else (None, 0))
        stages.append({
            "stage": name, "owned_by_project": name in OWNED_BY_PROJECT, "description": STAGE_DESCRIPTION[name],
            "depth": depth[name], "label_depth": label_depth[name],
            "oldest_waiting_hours": oldest.get(name, 0.0), "waiting_count": len(waits[name]),
            "median_waiting_hours": percentile(waits[name], 0.5), "p90_waiting_hours": percentile(waits[name], 0.9),
            "entered_per_hour": rate(entered[name][0], window_span), "left_per_hour": rate(left[name][0], window_span),
            "baseline_entered_per_hour": rate(entered[name][1], baseline_span),
            "baseline_left_per_hour": rate(left[name][1], baseline_span),
            "left_count": left[name][0], "baseline_left_count": left[name][1],
            "dwell_completions": len(dwell[name][0]), "baseline_dwell_completions": len(dwell[name][1]),
            "dwell_cohort": len(dwell[name][0]) + len(censored[name][0]),
            "baseline_dwell_cohort": len(dwell[name][1]) + len(censored[name][1]),
            "median_dwell_hours": median_dwell(dwell[name][0], censored[name][0]),
            "baseline_median_dwell_hours": normal, "stall_horizon_hours": horizon,
            "stall_horizon_surviving": surviving, "stall_horizon_at_risk": at_risk,
        })
    result = {
        "as_of": iso(now), "window_hours": window_hours, "baseline_hours": baseline_hours,
        "observable_window_hours": window_span, "observable_baseline_hours": baseline_span,
        "opened_per_hour": rate(counted("created_at", window_start, now), window_span),
        "baseline_opened_per_hour": rate(counted("created_at", baseline_start, baseline_end), baseline_span),
        "merged_per_hour": rate(counted("merged_at", window_start, now), window_span),
        "baseline_merged_per_hour": rate(counted("merged_at", baseline_start, baseline_end), baseline_span),
        "closed_unmerged_per_hour": rate(unmerged_closes(window_start, now), window_span),
        "baseline_closed_unmerged_per_hour": rate(unmerged_closes(baseline_start, baseline_end), baseline_span),
        "opened_count": counted("created_at", window_start, now),
        "baseline_opened_count": counted("created_at", baseline_start, baseline_end),
        "merged_count": counted("merged_at", window_start, now),
        "baseline_merged_count": counted("merged_at", baseline_start, baseline_end),
        "stages": stages,
    }
    result["anomalies"] = anomalies(result)
    result["cause"] = find_cause(result)
    return result


# ------------------------------------------------------------------------------------------- analysis


def coverage_start(snapshot: dict) -> datetime:
    """The earliest instant the snapshot describes in full: its pull-request history, and an hour into its CI
    history (before which heads are taken to have passed)."""
    return max(parse_dt(snapshot["prs_since"]), parse_dt(snapshot["ci_since"]) + timedelta(hours=1))


def check_coverage(snapshot: dict, window_hours: float, baseline_hours: float, as_of: datetime | None) -> str | None:
    """Why the snapshot cannot be measured as asked, or None when it can."""
    taken = parse_dt(snapshot["fetched_at"])
    now = as_of or taken
    if now > taken:
        return f"--as-of {iso(now)} is after the snapshot was taken ({iso(taken)})"
    if now - timedelta(hours=window_hours + baseline_hours) < coverage_start(snapshot):
        return (f"the window and baseline before {iso(now)} start before the snapshot's history "
                f"({iso(coverage_start(snapshot))})")
    return None


def analyse(snapshot: dict, window_hours: float = 24.0, baseline_hours: float = 336.0,
            as_of: datetime | None = None) -> dict:
    """Everything the report shows, as at `as_of` (default: when the snapshot was taken). check_coverage says
    whether the snapshot covers that; replays it does not cover are left out of the history."""
    now = (as_of or parse_dt(snapshot["fetched_at"])).astimezone(UTC)
    prs = [pr for pr in snapshot["prs"] if parse_dt(pr["created_at"]) <= now]
    by_number = {pr["number"]: pr for pr in prs}
    ci_since = parse_dt(snapshot["ci_since"])
    runs = [run for run in snapshot["ci_runs"] if parse_dt(run["created_at"]) <= now]
    pr_runs = runs_by_pull_request(prs, runs)
    lifecycles = {pr["number"]: Lifecycle(pr, pr_runs.get(pr["number"], []), ci_since) for pr in prs}
    spells = {number: life.spells(now) for number, life in lifecycles.items()}
    required = snapshot.get("required_checks") or list(REQUIRED_CHECKS)

    # The live state is evidence only about the instant it was read.
    live = snapshot.get("open") or {}
    live_at = parse_dt(live.get("fetched_at"))
    taken = parse_dt(snapshot["fetched_at"])
    use_live = bool(live_at and now == taken and abs((live_at - now).total_seconds()) <= LIVE_TOLERANCE_SECONDS)
    current, drift, agree, conflicting = None, Counter(), 0, Counter()
    if use_live:
        current = {}
        for pr in live["prs"]:
            if pr["number"] not in by_number:
                continue
            life = lifecycles[pr["number"]]
            own = spells[pr["number"]]
            rebuilt = own[-1][0] if own and own[-1][2] is None else None
            if pr.get("checks_complete", True):
                stage = live_stage(pr, required, life.review_state(pr.get("head_oid") or life.head_at(now)[0], now))
            else:
                stage = rebuilt  # more check runs than one page: the required ones may be missing
            current[pr["number"]] = stage
            agree += stage == rebuilt
            if stage != rebuilt:
                drift[f"{rebuilt}→{stage}"] += 1
            if pr.get("mergeable") == "CONFLICTING":
                conflicting[stage] += 1
    observable_since = coverage_start(snapshot)
    result = measure(prs, spells, now, window_hours, baseline_hours, current, observable_since)
    result.update({"schema": RESULT_SCHEMA, "repo": snapshot.get("repo"), "generated_at": iso(now),
                   "snapshot_fetched_at": snapshot.get("fetched_at"),
                   "open_prs": sum(1 for pr in prs if not pr["closed_at"] or parse_dt(pr["closed_at"]) > now
                                   or pr["state"] == "OPEN"),
                   "thresholds": {"growth_drain_hours": GROWTH_DRAIN_HOURS, "min_stall_cohort": MIN_STALL_COHORT,
                                  "slowdown_factor": SLOWDOWN_FACTOR, "throughput_fraction": THROUGHPUT_FRACTION,
                                  "preflight_max_age_hours": PREFLIGHT_MAX_AGE_HOURS}})
    result["history"] = []
    for days_back in range(REPLAY_DAYS, 0, -1):
        then = now - timedelta(days=days_back)
        if then - timedelta(hours=window_hours + baseline_hours) < observable_since:
            result["history"].append({"as_of": iso(then), "covered": False})
            continue
        past = measure(prs, spells, then, window_hours, baseline_hours, None, observable_since)
        result["history"].append({key: past[key] for key in ("as_of", "merged_per_hour", "baseline_merged_per_hour",
                                                             "opened_per_hour", "cause")}
                                 | {"covered": True,
                                    "anomalies": [{"stage": a["stage"], "why": a["why"]} for a in past["anomalies"]]})
    week_ago = now - timedelta(days=7)
    horizon = now - timedelta(hours=window_hours + baseline_hours)
    result["live"] = live_summary(snapshot, current, agree, drift, conflicting, by_number) if use_live else None
    result["series_daily"] = daily_series(prs, now, observable_since)
    read_days = int(hours(now - observable_since) // 24) if observable_since else 30
    result["latency"] = latency_by_day(lifecycles, now, days=max(1, min(35, read_days)))
    result["latency_7d"] = latency_since(lifecycles, week_ago, now)
    result["age"] = age_histogram(lifecycles, current, now) if use_live else None
    result["review_rounds"] = review_rounds(lifecycles, spells, horizon, now)
    result["hourly"] = hourly_depth(spells, now, start=max(now - timedelta(days=16), observable_since))
    result["queue"] = queue_exits(lifecycles, horizon, now)
    result["people"] = people(lifecycles, week_ago, now)
    result["stage_time_7d"] = stage_time(spells, by_number, week_ago, now)
    result["approval_gaps"] = approval_gaps(lifecycles, max(now - timedelta(days=14), observable_since), now)
    jobs = [run for run in snapshot.get("ci_jobs") or [] if horizon <= parse_dt(run["created_at"]) <= now]
    result["ci"] = ci_health([r for r in as_of_now(runs, now) if parse_dt(r["created_at"]) >= horizon], jobs, now)
    result["merge_groups"] = merge_group_failures([r for r in as_of_now(runs, now)
                                                   if parse_dt(r["created_at"]) >= horizon], lifecycles, now)
    site = snapshot.get("site")
    # The ready list is as of the snapshot: it does not describe an earlier instant.
    result["runway"] = runway(prs, site, now) if site and use_live else None
    result["unqueued"] = unqueued(lifecycles, current, live, now, required) if use_live else None
    result["stale_claims"] = stale_claims(lifecycles, current, site, now) if use_live else None
    return result


def as_of_now(runs: list[dict], now: datetime) -> list[dict]:
    """The runs as they stood at `now`: one that finished later was still going then, with no outcome yet."""
    return [run if run["status"] != "completed" or finished_at(run) <= now
            else dict(run, status="in_progress", conclusion=None) for run in runs]


def live_summary(snapshot, current, agree, drift, conflicting, by_number) -> dict:
    live = snapshot["open"]
    drafts = sum(1 for pr in live["prs"] if pr["number"] in by_number and pr["is_draft"])
    return {"fetched_at": live["fetched_at"], "open": len(current), "open_draft": drafts,
            "merge_queue_entries": live.get("merge_queue_entries"),
            "mergeable": dict(Counter(pr.get("mergeable") or "UNKNOWN" for pr in live["prs"] if pr["number"] in by_number)),
            "conflicting_by_stage": dict(conflicting), "rebuilt_agrees": agree,
            "disagreements": drift.most_common(12)}


def daily_series(prs, now, since) -> list[dict]:
    """Opened, merged and closed-unmerged per day, with trailing seven-day sums, over the history read."""
    merged = Counter(day(parse_dt(pr["merged_at"])) for pr in prs if pr["merged_at"] and parse_dt(pr["merged_at"]) <= now)
    opened = Counter(day(parse_dt(pr["created_at"])) for pr in prs)
    closed = Counter(day(parse_dt(pr["closed_at"])) for pr in prs
                     if pr["state"] == "CLOSED" and pr["closed_at"] and parse_dt(pr["closed_at"]) <= now)
    since = since or now - timedelta(days=30)
    start = since.replace(hour=0, minute=0, second=0, microsecond=0)
    if start < since:
        start += timedelta(days=1)  # whole days only
    series, at = [], start
    while at + timedelta(days=1) <= now:  # whole days only: today is not over
        key = day(at)
        last7 = [day(at - timedelta(days=i)) for i in range(7)]
        series.append({"day": key, "merged": merged[key], "opened": opened[key], "closed_unmerged": closed[key],
                       "merged_7d": sum(merged[d] for d in last7), "opened_7d": sum(opened[d] for d in last7),
                       "complete_7d": at - timedelta(days=6) >= start})
        at += timedelta(days=1)
    return series


def merged_times(life: Lifecycle, now: datetime) -> dict | None:
    merged = parse_dt(life.pr["merged_at"])
    if not merged or merged > now:
        return None
    queued = [when for when, kind, _ in life.events if kind == "enqueue" and when <= merged]
    ready = [when for when, kind, _ in life.events if kind == "ready" and when <= merged]
    since_ready = ready[-1] if ready else (None if life.initial_draft else life.created)
    return {"merged": merged, "open_to_merge": hours(merged - life.created),
            "open_to_admission": hours(queued[0] - life.created) if queued else None,
            "admission_to_merge": hours(merged - queued[0]) if queued else None,
            "ready_to_merge": hours(merged - since_ready) if since_ready else None}


def quartiles(values: list[float]) -> dict:
    return {"p25": percentile(values, 0.25), "p50": percentile(values, 0.5), "p75": percentile(values, 0.75),
            "n": len(values)}


LATENCY_KEYS = ("open_to_merge", "open_to_admission", "admission_to_merge", "ready_to_merge")


def latency_by_day(lifecycles, now, days) -> list[dict]:
    per_day = defaultdict(lambda: defaultdict(list))
    for life in lifecycles.values():
        times = merged_times(life, now)
        if times:
            for key in LATENCY_KEYS:
                if times[key] is not None:
                    per_day[day(times["merged"])][key].append(times[key])
    rows = []
    for back in range(days, 0, -1):  # whole days: today is not over
        key = day(now - timedelta(days=back))
        rows.append({"day": key, "n": len(per_day[key]["open_to_merge"]),
                     **{metric: quartiles(per_day[key][metric]) for metric in LATENCY_KEYS}})
    return rows


def latency_since(lifecycles, start, now) -> dict:
    found, drafted = defaultdict(list), 0
    for life in lifecycles.values():
        times = merged_times(life, now)
        if times and times["merged"] >= start:
            drafted += life.initial_draft
            for key in LATENCY_KEYS:
                if times[key] is not None:
                    found[key].append(times[key])
    return {**{key: quartiles(found[key]) for key in LATENCY_KEYS}, "opened_as_draft": drafted}


AGE_BUCKETS = [("<1h", 1), ("1–6h", 6), ("6–24h", 24), ("1–3d", 72), ("3–7d", 168), ("1–2w", 336),
               ("2–4w", 672), (">4w", math.inf)]


def age_histogram(lifecycles, current, now) -> list[dict]:
    rows = [{"bucket": name, "ready": 0, "draft": 0} for name, _ in AGE_BUCKETS]
    for number, stage in current.items():
        age = hours(now - lifecycles[number].created)
        index = next(i for i, (_, limit) in enumerate(AGE_BUCKETS) if age < limit)
        rows[index]["draft" if stage == "draft" else "ready"] += 1
    return rows


def review_rounds(lifecycles, spells, start, now) -> dict:
    """For pull requests merged since `start`: change requests received plus one, and how many were approved
    while their CI still ran, so that they never waited in awaiting-review."""
    rounds, during_ci, total = Counter(), 0, 0
    for number, life in lifecycles.items():
        merged = parse_dt(life.pr["merged_at"])
        if not merged or not start <= merged <= now:
            continue
        total += 1
        rounds[min(1 + sum(1 for r in life.reviews if r[2] == "CHANGES_REQUESTED" and r[0] <= merged), 6)] += 1
        during_ci += not any(stage == "awaiting-review" for stage, _, _ in spells[number])
    return {"n": total, "rounds": {str(k): rounds[k] for k in sorted(rounds)}, "approved_during_ci": during_ci}


def hourly_depth(spells, now, start) -> dict:
    whole = start.replace(minute=0, second=0, microsecond=0)
    start = whole if whole == start else whole + timedelta(hours=1)
    count = int(hours(now - start)) + 1
    depth = {stage: [0] * count for stage in STAGE_ORDER}
    for own in spells.values():
        for stage, entered, left in own:
            left = left or now + timedelta(seconds=1)
            first = max(0, math.ceil(hours(entered - start)))
            last = min(count - 1, math.ceil(hours(left - start)) - 1)
            for i in range(first, last + 1):
                if entered <= start + timedelta(hours=i) < left:
                    depth[stage][i] += 1
    return {"start": iso(start), "depth": depth}


def queue_exits(lifecycles, start, now) -> dict:
    exits, queued_for = Counter(), defaultdict(list)
    for life in lifecycles.values():
        entered = None
        for when, kind, detail in life.events:
            if when > now:
                break
            if kind == "enqueue":
                entered = when
            elif kind == "dequeue":
                if when >= start:
                    exits[detail] += 1
                    if entered:
                        queued_for[detail].append(hours(when - entered))
                entered = None
    return {"exits": dict(exits.most_common()),
            "queued_hours": {reason: quartiles(values) for reason, values in queued_for.items()}}


def people(lifecycles, start, now) -> dict:
    """Who opened pull requests, who approved and who queued them, since `start`."""
    approvals, admissions, opened = Counter(), Counter(), defaultdict(Counter)
    for life in lifecycles.values():
        pr = life.pr
        if start <= life.created <= now:
            row = opened[pr.get("author") or "ghost"]
            row["opened"] += 1
            merged, closed = parse_dt(pr["merged_at"]), parse_dt(pr["closed_at"])
            if merged and merged <= now:
                row["merged"] += 1
            elif pr["state"] == "CLOSED" and closed and closed <= now:
                row["closed"] += 1
            else:
                row["open"] += 1
                row["open_draft"] += life.stage_at(now)[0] == "draft"
        for when, kind, actor in life.events:
            if kind == "enqueue" and start <= when <= now:
                admissions[actor or "unknown"] += 1
        for when, author, state, _, _ in life.reviews:
            if state == "APPROVED" and start <= when <= now:
                approvals[author or "unknown"] += 1
    submissions = sorted(({"author": author, **{k: row[k] for k in ("opened", "merged", "open", "open_draft", "closed")}}
                          for author, row in opened.items()), key=lambda r: (-r["opened"], r["author"]))
    return {"submissions": submissions, "approvals": approvals.most_common(), "admissions": admissions.most_common()}


def stage_time(spells, by_number, start, now) -> dict:
    """Where the pull requests merged since `start` spent their open time."""
    totals = defaultdict(list)
    for number, own in spells.items():
        merged = parse_dt(by_number[number]["merged_at"])
        if not merged or not start <= merged <= now:
            continue
        spent = Counter()
        for stage, entered, left in own:
            spent[stage] += hours((left or now) - entered)
        for stage in STAGE_ORDER:
            totals[stage].append(spent[stage])
    grand = sum(sum(values) for values in totals.values()) or 1.0
    return {stage: {"share": sum(totals[stage]) / grand, "median_hours": percentile(totals[stage], 0.5),
                    "mean_hours": sum(totals[stage]) / len(totals[stage]) if totals[stage] else None}
            for stage in STAGE_ORDER}


def approval_gaps(lifecycles, start, now, top=5) -> list[dict]:
    """The longest stretches with no approval since `start`, the one still running at `now` included."""
    times = sorted(r[0] for life in lifecycles.values() for r in life.reviews
                   if r[2] == "APPROVED" and start <= r[0] <= now)
    edges = [start] + times + [now]
    gaps = sorted(((hours(b - a), a, b) for a, b in zip(edges, edges[1:])), reverse=True)[:top]
    return [{"hours": g, "from": iso(a), "to": iso(b), "ongoing": b == now, "from_period_start": a == start}
            for g, a, b in gaps]


def ci_health(runs, jobs, now) -> dict:
    """Per day: CI runs by event and outcome, failure rate, run time; and, from the sampled jobs, the build
    job's time and how long jobs waited for a runner."""
    per_day = defaultdict(lambda: defaultdict(Counter))
    minutes = defaultdict(lambda: defaultdict(list))
    for run in runs:
        if run["event"] not in ("pull_request", "merge_group", "push"):
            continue
        key = run["created_at"][:10]
        per_day[key][run["event"]][run["conclusion"] or run["status"]] += 1
        if run["status"] == "completed" and run["conclusion"] in ("success", "failure") and run.get("started_at"):
            minutes[key][run["event"]].append(hours(finished_at(run) - parse_dt(run["started_at"])) * 60)
    daily = []
    # Whole days only: the history read rarely starts at midnight.
    first = min((parse_dt(run["created_at"]) for run in runs), default=None)
    whole_from = None
    if first:
        midnight = first.replace(hour=0, minute=0, second=0, microsecond=0)
        whole_from = (midnight if midnight == first else midnight + timedelta(days=1)).date().isoformat()
    today = day(now)
    for key in sorted(per_day):
        if (whole_from and key < whole_from) or key >= today:
            continue
        row = {"day": key}
        for event in ("pull_request", "merge_group", "push"):
            counts = per_day[key][event]
            failed = sum(counts[c] for c in FAILED)
            finished = counts["success"] + failed
            row[event] = {"runs": sum(counts.values()), "success": counts["success"], "failure": failed,
                          "cancelled": counts["cancelled"], "failure_rate": failed / finished if finished else None,
                          "minutes_p50": percentile(minutes[key][event], 0.5),
                          "minutes_p90": percentile(minutes[key][event], 0.9)}
        daily.append(row)
    sampled = defaultdict(lambda: defaultdict(list))
    for run in jobs:
        for job in run["jobs"]:
            if not (job.get("created_at") and job.get("started_at") and job.get("completed_at")):
                continue
            if parse_dt(job["completed_at"]) > now:
                continue  # not finished by the instant measured
            if job.get("conclusion") == "skipped":
                continue
            started, finished = parse_dt(job["started_at"]), parse_dt(job["completed_at"])
            key = (run["created_at"][:10], run["event"])
            sampled[key]["wait"].append(max(hours(started - parse_dt(job["created_at"])) * 60, 0.0))
            if job["name"] == "build":
                sampled[key]["build"].append(max(hours(finished - started) * 60, 0.0))
    job_rows = []
    for key in sorted(k for k in {k[0] for k in sampled} if (not whole_from or k >= whole_from) and k < today):
        row = {"day": key}
        for event in ("pull_request", "merge_group"):
            for metric in ("build", "wait"):
                values = sampled[(key, event)][metric]
                row[f"{event}.{metric}"] = {"p50": percentile(values, 0.5), "p90": percentile(values, 0.9),
                                            "n": len(values)}
        job_rows.append(row)
    return {"daily": daily, "jobs": job_rows, "sampled_runs": len(jobs)}


def merge_group_failures(runs, lifecycles, now) -> dict:
    """Failed merge-group runs, and what became of the pull request each group was built for. One that
    breaks the build fails every group built behind it, so most failed groups end in a later merge."""
    group = [run for run in runs if run["event"] == "merge_group"]
    fate = Counter()
    for run in group:
        if run["conclusion"] not in FAILED:
            continue
        match = re.search(r"pr-(\d+)-", run.get("head_branch") or "")
        life = lifecycles.get(int(match.group(1))) if match else None
        exits = [detail for when, kind, detail in (life.events if life else [])
                 if kind == "dequeue" and parse_dt(run["created_at"]) <= when <= now]
        fate[exits[0] if exits else "unknown"] += 1
    return {"runs": len(group), "failed": sum(1 for run in group if run["conclusion"] in FAILED),
            "fate": dict(fate.most_common())}


def runway(prs, site, now) -> dict:
    """The ready tasks against the pace at which merged pull requests take tasks, over 7 complete days."""
    taken = defaultdict(set)
    for pr in prs:
        merged = parse_dt(pr["merged_at"])
        if not merged or merged > now or pr["batch"] or not 0 < len(pr["claims"]) <= MAX_TASKS_PER_PR:
            continue
        taken[day(merged)] |= set(pr["claims"])
    last7 = [day(now - timedelta(days=i)) for i in range(1, 8)]
    pace = sum(len(taken.get(d, ())) for d in last7) / 7
    ready = len(site["ready"])
    date = site.get("tasks_commit_date")
    return {"tasks_commit_date": date if isinstance(date, str) else None,
            "tasks_commit": commit_id(site.get("tasks_commit")),
            "ready_tasks": ready,
            "phases": site.get("phases") or {}, "nodes_to_expand": site.get("nodes_to_expand"),
            "taken_per_day_7d": pace, "runway_days": ready / pace if pace else None,
            "taken_by_day": {day(now - timedelta(days=i)): len(taken.get(day(now - timedelta(days=i)), ()))
                             for i in range(14, -1, -1)}}


UNQUEUED_REASONS = ("stacked on another pull request's branch", "merge conflict with main",
                    "a change request still stands", "approved only by a workflow login",
                    f"CI on the head is over {PREFLIGHT_MAX_AGE_HOURS:g} h old (preflight wants a fresh run)",
                    "GitHub has not worked out whether it merges cleanly",
                    "nothing visible: approved, green, fresh CI")
QUEUEABLE = UNQUEUED_REASONS[-1]


def unqueued(lifecycles, current, live, now, required) -> dict:
    """Open pull requests out of the queue with green CI and a standing approval of their exact head, by the
    first thing GitHub shows that stands between them and the queue under docs/infra/merging.md's rules and
    scripts/landing/preflight.py's checks. CI's age counts from the creation of the head's latest passing run, as
    preflight counts it."""
    by_number = {pr["number"]: pr for pr in live["prs"]}
    found = []
    for number, stage in current.items():
        if stage not in ("approved", "awaiting-review", "changes-requested"):
            continue
        life, pr = lifecycles[number], by_number[number]
        sha = pr.get("head_oid") or life.head_at(now)[0]
        standing = life.standing_reviews(now)
        approvals = {author: when for author, (state, commit, when) in standing.items()
                     if state == "APPROVED" and commit == sha}
        green = (live_ci_state(pr, required) == "pass" if pr.get("checks_complete", True)
                 else life.ci_state(sha, now, life.head_at(now)[1]) == "pass")
        if not approvals or not green:
            continue
        passed = [parse_dt(run["created_at"]) for run in life.runs.get(sha, [])
                  if run["status"] == "completed" and run["conclusion"] in ("success", "skipped", "neutral")
                  and finished_at(run) <= now]
        if (life.pr.get("base_ref") or "main") != "main":
            reason = UNQUEUED_REASONS[0]  # a stack is queued from its top pull request
        elif pr.get("mergeable") == "CONFLICTING":
            reason = UNQUEUED_REASONS[1]
        elif life.review_state(sha, now) in ("changes", "stale-changes"):
            reason = UNQUEUED_REASONS[2]
        elif all((author or "").startswith("github-actions") for author in approvals):
            reason = UNQUEUED_REASONS[3]
        elif not passed or hours(now - max(passed)) > PREFLIGHT_MAX_AGE_HOURS:
            reason = UNQUEUED_REASONS[4]
        elif pr.get("mergeable") != "MERGEABLE":
            reason = UNQUEUED_REASONS[5]
        else:
            reason = QUEUEABLE
        found.append({"pr": number, "reason": reason, "hours_since_approval": hours(now - min(approvals.values()))})
    reasons = Counter(item["reason"] for item in found)
    return {"total": len(found), "queueable": reasons[QUEUEABLE],
            "reasons": {r: reasons[r] for r in UNQUEUED_REASONS if reasons[r]},
            "median_hours_since_approval": percentile([i["hours_since_approval"] for i in found], 0.5),
            "prs": sorted(found, key=lambda item: item["pr"])}


def stale_claims(lifecycles, current, site, now) -> dict:
    """Open drafts, how long since their last push, and the ready tasks they name (next_task.py skips them)."""
    ready = set(site["ready"]) if site else set()
    drafts = idle3 = idle7 = 0
    held, held7 = set(), set()
    for number, stage in current.items():
        if stage != "draft":
            continue
        life = lifecycles[number]
        idle = hours(now - max([when for when, _ in life.heads] + [life.created])) / 24
        named = set(life.pr["mentions"]) & ready
        drafts += 1
        held |= named
        idle3 += idle > 3
        if idle > 7:
            idle7 += 1
            held7 |= named
    return {"drafts": drafts, "no_push_3d": idle3, "no_push_7d": idle7,
            "ready_tasks_named": len(held) if site else None, "ready_tasks_named_idle_7d": len(held7) if site else None}


# --------------------------------------------------------------------------------------------- output


def rounded(value, digits: int = 3):
    """Round floats for output only: every comparison above runs on the raw values."""
    if isinstance(value, float):
        return round(value, digits)
    if isinstance(value, dict):
        return {key: rounded(item, digits) for key, item in value.items()}
    if isinstance(value, list):
        return [rounded(item, digits) for item in value]
    if isinstance(value, tuple):
        return [rounded(item, digits) for item in value]
    return value


def fmt_hours(value: float | None) -> str:
    if value is None:
        return "-"
    if value < 1:
        return f"{value * 60:.0f}m"
    return f"{value:.1f}h" if value < 48 else f"{value / 24:.1f}d"


def report(result: dict) -> str:
    merged, baseline = result["merged_per_hour"], result["baseline_merged_per_hour"]
    share = f"{merged / baseline:.0%} of baseline" if baseline else "no baseline"
    lines = [f"{result['repo']}  ({result['open_prs']} open)  as of {result['generated_at']}",
             f"  merged {merged:.2f}/h over the last {result['window_hours']:.0f}h against {baseline:.2f}/h over "
             f"{result['baseline_hours'] / 24:.0f}d: {share}",
             f"  opened {result['opened_per_hour']:.2f}/h against {result['baseline_opened_per_hour']:.2f}/h", ""]
    header = f"  {'stage':<20}{'depth':>6}{'waiting':>9}{'oldest':>9}{'in/h':>8}{'out/h':>8}{'dwell':>8}{'normal':>8}"
    lines += [header, "  " + "-" * (len(header) - 2)]
    for stage in result["stages"]:
        mark = " " if stage["owned_by_project"] else "*"
        lines.append(f"  {mark}{stage['stage']:<19}{stage['depth']:>6}{fmt_hours(stage['median_waiting_hours']):>9}"
                     f"{fmt_hours(stage['oldest_waiting_hours'] if stage['waiting_count'] else None):>9}"
                     f"{stage['entered_per_hour']:>8.2f}"
                     f"{stage['left_per_hour']:>8.2f}{fmt_hours(stage['median_dwell_hours']):>8}"
                     f"{fmt_hours(stage['baseline_median_dwell_hours']):>8}")
    lines += ["", "  * waiting on the author, or a draft: reported, never blamed", ""]
    live = result.get("live")
    if live:
        lines.append(f"  live stage agrees with the rebuilt one for {live['rebuilt_agrees']} of {live['open']} open "
                     f"pull requests; {live['merge_queue_entries']} in the merge queue")
    shares = result.get("stage_time_7d") or {}
    if shares:
        lines.append("  where merged pull requests spent their open time (7 days): " + ", ".join(
            f"{stage} {shares[stage]['share']:.0%}" for stage in STAGE_ORDER if shares[stage]["share"] >= 0.005))
    waiting = result.get("unqueued")
    if waiting and waiting["total"]:
        lines.append(f"  approved at the head but not queued: {waiting['total']} ("
                     + "; ".join(f"{n} {reason}" for reason, n in waiting["reasons"].items()) + ")")
    cause, found = result["cause"], result["anomalies"]
    if cause and cause["kind"] == "insufficient_data":
        lines.append("  not enough baseline data to judge throughput")
        lines += [f"  building:  {a['stage']} — {a['why']}" for a in found]
    elif cause and cause["kind"] == "stage":
        lines.append(f"  cause: {cause['stage']} — {cause['why']}")
        lines += [f"  also:  {a['stage']} — {a['why']}" for a in found[1:]]
    elif cause:
        lines.append(f"  cause: {cause['why']}")
        lines += [f"  also:  {a['stage']} — {a['why']}" for a in found]
    elif found:
        lines.append(f"  throughput is holding at {share}, but the queue is building:")
        lines += [f"  building:  {a['stage']} — {a['why']}" for a in found]
    else:
        lines.append("  throughput is normal; no stage is backing up")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--repo", default=REPO)
    parser.add_argument("--data", type=Path, help="replay a snapshot that --dump-data wrote; no network")
    parser.add_argument("--dump-data", type=Path, help="write the snapshot a live run read")
    parser.add_argument("--as-of", type=parse_instant,
                        help="with --data: measure as at this instant (default: the snapshot's time)")
    parser.add_argument("--window", type=float, default=24.0, help="recent window, hours (default 24)")
    parser.add_argument("--baseline", type=float, default=14 * 24.0, help="baseline before it, hours (default 336)")
    parser.add_argument("--history-days", type=float, default=30.0,
                        help="read pull requests touched in this many days (default 30)")
    parser.add_argument("--jobs-per-day", type=int, default=20,
                        help="CI runs a day, of each event, whose job timings are read (default 20; 0 skips)")
    parser.add_argument("--site", default=None,
                        help="read tasks.json and graph-tasks.json from this published copy instead of the "
                             f"checkout's {WORK_TASKS} and {WORK_GRAPH} ('' skips the runway)")
    parser.add_argument("--json", action="store_true", help="print the result as JSON instead of the report")
    parser.add_argument("--out", type=Path, help="also write the result as JSON here")
    parser.add_argument("--html", type=Path, help="also write a standalone HTML page here")
    args = parser.parse_args(argv)
    if not all(math.isfinite(x) and x > 0 for x in (args.window, args.baseline, args.history_days)):
        parser.error("--window, --baseline and --history-days must be positive numbers")
    if args.as_of and not args.data:
        parser.error("--as-of measures a saved snapshot: give it with --data")
    if args.dump_data and args.data:
        parser.error("--dump-data saves what a live run reads; it does not go with --data")
    if args.data:
        snapshot = json.loads(args.data.read_text(encoding="utf-8"))
        if snapshot.get("schema") != SNAPSHOT_SCHEMA:
            parser.error(f"{args.data} is not a {SNAPSHOT_SCHEMA} snapshot")
        problem = check_coverage(snapshot, args.window, args.baseline, args.as_of)
        if problem:
            parser.error(f"{args.data}: {problem}")
    else:
        if args.history_days * 24 < args.window + args.baseline + (REPLAY_DAYS + 1) * 24:
            parser.error(f"--history-days must cover the window, the baseline and {REPLAY_DAYS + 1} days more")
        snapshot = fetch_snapshot(args.repo, args.history_days, args.window, args.baseline, args.jobs_per_day,
                                  args.site or None, None if args.site == "" else CHECKOUT)
        if args.dump_data:  # before anything can refuse it: the read took minutes
            args.dump_data.write_text(json.dumps(snapshot), encoding="utf-8")
        problem = check_coverage(snapshot, args.window, args.baseline, None)
        if problem:
            parser.error(problem)
    result = analyse(snapshot, args.window, args.baseline, args.as_of)
    if args.out:
        args.out.write_text(json.dumps(rounded(result), indent=1, ensure_ascii=False), encoding="utf-8")
    if args.html:
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        import pipeline_health_html
        args.html.write_text(pipeline_health_html.render(result), encoding="utf-8")
    print(json.dumps(rounded(result), indent=1, ensure_ascii=False) if args.json else report(result))
    return 0


if __name__ == "__main__":
    sys.exit(main())
