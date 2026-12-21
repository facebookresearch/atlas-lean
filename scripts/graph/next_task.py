#!/usr/bin/env python3
"""Pick ATLAS work: what waits on you, then a pull request its author left, then a review or a free task.

    python3 scripts/graph/next_task.py [--json] [-n N] [--mine] [--login LOGIN] [--type TYPE] [--domain AREA]...
                                       [--active-review PR] [--data DIR_OR_URL] [--claims DIR_OR_URL] [--allow-stale]
    python3 scripts/graph/next_task.py --merge [--ready] [--json] [--data DIR_OR_URL]

docs/contributing/picking-work.md says how to pick and claim; docs/infra/work-in-progress.md describes the
in-progress list and its stages. The picker downloads tasks.json.gz (the job list) and in-progress.json.gz (the work
under way) from the release `work-data`, with no token, trying a failed download once more; --data reads them from a
folder or another address. It prints both files' ages, warns when the in-progress list is more than an hour old
or still being built, and refuses takeovers and new work past six hours unless --allow-stale. It writes nothing.

1. What waits on you: the open pull requests whose `waiting_on` holds your login (--login, else the token's).
   --mine prints only these.
2. Takeovers: awaiting-author pull requests that claim work and whose author has been silent for a week (the
   list's `takeover`, never one another author's pull request has taken over, `taken_over_by`), longest silent
   first, none that you opened or reviewed (so it needs your login), and with --domain only those claiming work
   there. Not with an explicit --type other than author. Their tasks are not free tasks: they are offered only here.
   With a token, the same one search as step 4's, for the first takeover's first claimed id: it is dropped when a
   pull request by another author than its own already names that id (the next list shows it taken over).
3. Reviews or new work. An account whose token shows WRITE, MAINTAIN or ADMIN on upstream ATLAS and the `repo` or
   `public_repo` scope of a classic or OAuth token (other tokens cannot show one) reviews when the list's `stats`
   show the awaiting-review backlog's median age over REVIEW_AGE hours, or more than REVIEW_RATIO times as many
   pull requests awaiting review as drafts in work: awaiting-review pull requests you did not open, oldest first.
   `allocation.review_backlog` gives the numbers and the decision. Not with --active-review PR (the review you hold)
   or another --type than all.
4. Free tasks: claimed by no open pull request (a draft with no push for 7 days claims nothing) and by none merged
   since tasks.json's commit (a pull request taken over holds nothing; one that can be taken over holds its claims);
   by area weight (graph/priorities.json; load_priorities and priority below), statements
   before proofs, then tasks.json's order. Toward one graph task in four, the picker replays every claiming pull
   request of the list, oldest first, from a balance of 0: +1 for a formalization claim, -3 for a graph one, each
   step bounded to +/-45; graph when the balance is at least 0. It draws among all the free tasks of that kind that
   come first by those rules (the top weight, and statements when there are), one area at a time, so that agents
   picking at the same moment spread over the areas, and lists -n alternatives after it (--seed fixes the draw).
   With a token, one GitHub search for the chosen task among the open pull requests updated since the list's
   `indexed_through`; if one of them claims it on a `Tasks:` or `Nodes:` line, the task is dropped and the next one
   drawn is chosen. Nor is a task free that claims-public.json.gz (the branch public-claims, or --claims) lists:
   work taken without a pull request yet. The picker reads it once and goes on without it, saying so, when it
   cannot; it warns too when that file is more than an hour old.

--merge prints the merge tasks instead (docs/infra/merging.md#merge-tasks): each merge area's holder in the list, or
free, read with no token; with --ready, the ready-to-merge pull requests, the longest waiting first, one number a line.
Maintainers assign merge tasks, so the picker never offers one otherwise: a merge task's row is `merging`.

--type statement, proof, formalization or graph picks that kind, for work you were assigned; author skips the
reviews; all is the default. --domain narrows takeovers and new work to node ids at or under an area. The token
comes from ATLAS_GITHUB_LOGIN (that gh account's token, and no other; GH_TOKEN and GITHUB_TOKEN are then ignored,
with a note), else GH_TOKEN or GITHUB_TOKEN. It goes only to api.github.com; a redirect elsewhere drops it. Standard
library only.
"""

from __future__ import annotations

import argparse
import gzip
import http.client
import json
import math
import os
import random
import re
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zlib
from datetime import datetime, timedelta, timezone
from pathlib import Path

REPOSITORY = "facebookresearch/atlas-lean"
API = "https://api.github.com"
RELEASE = f"https://github.com/{REPOSITORY}/releases/download/work-data/"
CLAIMS = f"https://raw.githubusercontent.com/{REPOSITORY}/public-claims/"
CLAIMS_SCHEMA = "atlas-public-claims/v1"
TASKS_SCHEMA = "atlas-work-tasks/v1"
PROGRESS_SCHEMA = "atlas-in-progress/v1"
PRIORITIES_SCHEMA = "atlas-task-priorities/v1"
STAGES = ("in-work", "merging", "awaiting-dependency", "awaiting-author", "needs-maintainer", "ready-to-merge",
          "ongoing-review", "awaiting-review")
# Who may review reviews first when the awaiting-review backlog's median age is over REVIEW_AGE hours, or when it
# holds more than REVIEW_RATIO times as many pull requests as the drafts in work; else new work comes first.
REVIEW_AGE, REVIEW_RATIO = 24, 1
STALE, REFUSE = timedelta(hours=1), timedelta(hours=6)  # in-progress list ages that warn, and that stop new-work picks
MERGE_LAPSE = timedelta(hours=24)  # a merge task holds for this long from its creation, as work_in_progress.MERGE_LAPSE
SNAPSHOT = ("the in-progress list's snapshot: preflight --merge-task decides, live, at each enqueue, and a holder "
            "needs write access GitHub confirms")
LOGIN = re.compile(r"[A-Za-z0-9][A-Za-z0-9-]{0,38}")
# As the in-progress list reads them: a claim line in linear time, in a body's first BODY_MAX characters only.
CLAIM_LINE = re.compile(r"^[ \t]*(Tasks|Nodes):([^\n]*)$", re.MULTILINE)
BODY_MAX = 65536
HTML_COMMENT = re.compile(r"<!--.*?(?:-->|\Z)", re.DOTALL)
# The feedback balance toward one graph task in four (step 3).
FORMALIZATION_UNIT, GRAPH_UNIT, FEEDBACK_BOUND = 1, 3, 45


def wiki_folder(root: Path) -> str:
    """The wiki's folder of the checkout at *root*: graph when it has graph/roadmap, else blueprint, as
    scripts/graph/graph_folder.py decides."""
    return "graph" if (root / "graph" / "roadmap").is_dir() else "blueprint"


CHECKOUT = Path(__file__).resolve().parents[2]
VAULT = wiki_folder(CHECKOUT)
PRIORITIES = CHECKOUT / VAULT / "priorities.json"


class Failure(Exception):
    """Why the picker stops."""


class SameOriginRedirects(urllib.request.HTTPRedirectHandler):
    """Follow a redirect, without the token when it leads away from the GitHub API."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        new = super().redirect_request(req, fp, code, msg, headers, newurl)
        if new is not None and urllib.parse.urlsplit(newurl)[:2] != urllib.parse.urlsplit(API)[:2]:
            new.remove_header("Authorization")
        return new


OPENER = urllib.request.build_opener(SameOriginRedirects)


def request(url: str, token: str | None = None, data: bytes | None = None, received: dict | None = None) -> bytes:
    """The body *url* answers with; only a request to the GitHub API carries *token*. *received*, when given, gets the
    answer's headers by their names in lower case."""
    headers = {"User-Agent": "atlas-next-task"}
    if url.startswith(API + "/"):
        headers.update({"Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"})
        if token:
            headers["Authorization"] = f"Bearer {token}"
    if data is not None:
        headers["Content-Type"] = "application/json"
    try:
        with OPENER.open(urllib.request.Request(url, data=data, headers=headers), timeout=60) as answer:
            if received is not None:
                received.update((name.lower(), value) for name, value in answer.headers.items())
            return answer.read()
    except urllib.error.HTTPError as error:
        if error.code in (403, 429) and error.headers.get("X-RateLimit-Remaining") == "0":
            raise Failure("GitHub's API limit is used up") from None
        raise Failure(f"{url.split('?')[0]}: HTTP {error.code}") from None
    except OSError as error:
        raise Failure(f"{url.split('?')[0]}: {getattr(error, 'reason', None) or error}") from None


def fetch(source: str, name: str) -> object:
    """The JSON file *name* (gzipped or not) in the folder or at the address *source*, tried twice."""
    url = re.match(r"https?://", source) is not None
    where = source.rstrip("/") + "/" + name if url else os.path.join(source, name)
    for attempt in (1, 2):
        try:
            data = request(where) if url else Path(where).read_bytes()
            return json.loads(gzip.decompress(data) if data[:2] == b"\x1f\x8b" else data)
        except (Failure, OSError, ValueError, EOFError) as error:
            if attempt == 2:
                raise Failure(f"{where}: {error}") from None
            time.sleep(0 if not url else 2)


def load_data(source: str) -> tuple[dict, dict]:
    """tasks.json and in-progress.json, with the shapes the picker reads; anything else stops it."""
    tasks, progress = fetch(source, "tasks.json.gz"), fetch(source, "in-progress.json.gz")
    try:
        if tasks["schema"] != TASKS_SCHEMA or progress["schema"] != PROGRESS_SCHEMA:
            raise ValueError
        for task in tasks["tasks"]:
            if not (re.fullmatch(r"af_[0-9a-f]{24}", task["id"]) and isinstance(task["node"], str)
                    and task["phase"] in ("statement", "proof") and isinstance(task["lean"], list)):
                raise ValueError
        if not all(isinstance(node["id"], str) for node in tasks["nodes"]):
            raise ValueError
        for row in progress["rows"] + progress["merged"]:
            if type(row["pr"]) is not int or not all(isinstance(i, str) for claims in (row["claims"],
                                                                                        row.get("legacy", {}))
                                                     for ids in claims.values() for i in ids):
                raise ValueError
        for row in progress["rows"]:
            if row["stage"] not in STAGES or not isinstance(row["waiting_on"], list) \
                    or not isinstance(row["head"], str) \
                    or (row.get("takeover") is True and not isinstance(row["author_acted"], str)) \
                    or row.get("taken_over_by") is not None and type(row["taken_over_by"]) is not int:
                raise ValueError
        holders = progress.get("merge_tasks")  # none in a list written before them
        if holders is not None and not all(re.fullmatch(r"[a-z][a-z0-9-]*", area) and (holder is None or (
                type(holder["pr"]) is int and LOGIN.fullmatch(holder["author"]) and isinstance(holder["since"], str)))
                for area, holder in holders.items()):
            raise ValueError
        stats = progress.get("stats")  # none in a list written before them
        if stats is not None and not (type(stats["count"]["awaiting-review"]) is type(stats["count"]["in-work"]) is int
                                      and isinstance(stats["median_age_hours"]["awaiting-review"],
                                                     (int, float, type(None)))):
            raise ValueError
        moment(progress["indexed_through"]), moment(tasks["built_at"])
    except (KeyError, TypeError, ValueError, AttributeError):
        raise Failure(f"{source} does not hold a job list ({TASKS_SCHEMA}) and an in-progress list "
                      f"({PROGRESS_SCHEMA})") from None
    return tasks, progress


def held_elsewhere(source: str, notes: list[str]) -> set[str]:
    """The ids claims-public.json.gz (CLAIMS_SCHEMA) in the folder or at the address *source* lists, read once; none,
    with a note, when it cannot be read or is malformed, and a note too when it is more than an hour old."""
    url = re.match(r"https?://", source) is not None
    where = source.rstrip("/") + "/claims-public.json.gz" if url else os.path.join(source, "claims-public.json.gz")
    try:
        data = request(where) if url else Path(where).read_bytes()
        claims = json.loads(gzip.decompress(data) if data[:2] == b"\x1f\x8b" else data)
        if claims["schema"] != CLAIMS_SCHEMA or not isinstance(claims["claimed_ids"], dict):
            raise ValueError
        age = datetime.now(timezone.utc) - moment(claims["generated_at"])
    except (Failure, OSError, EOFError, ValueError, KeyError, TypeError, AttributeError, zlib.error,
            http.client.HTTPException):
        notes.append(f"no claims-public.json.gz read from {source}: tasks taken without a pull request are not skipped")
        return set()
    if age > STALE:
        notes.append(f"claims-public.json.gz is {int(age.total_seconds() // 60)} min old: newer claims may be missing")
    return {i for i in claims["claimed_ids"] if isinstance(i, str)}


def moment(text: str) -> datetime:
    when = datetime.fromisoformat(text.replace("Z", "+00:00"))
    if when.tzinfo is None:
        raise ValueError(text)
    return when


def weight(value: object) -> bool:
    """Whether *value* can be a priority: a positive number, neither infinite nor a boolean."""
    return isinstance(value, (int, float)) and not isinstance(value, bool) and 0 < value < math.inf


def area_name(text: str) -> bool:
    """Whether *text* names an area: a node id or the start of one that ends before a slash, each part nonempty and
    without spaces around it. priorities.json and --domain name areas so."""
    return all(part != "" and part.strip() == part for part in text.split("/"))


def load_priorities(source: str | os.PathLike) -> dict:
    """graph/priorities.json from a URL or a file, checked: its schema, an optional `about`, the `default` priority
    and the `weights`, each a positive number for an area (see area_name). A key given twice is refused."""
    source = os.fspath(source)

    def unique(pairs: list) -> dict:
        if len({key for key, _ in pairs}) != len(pairs):
            raise ValueError("a key is given twice")
        return dict(pairs)

    def not_json(constant: str) -> float:
        raise ValueError(f"{constant} is not JSON")
    try:
        data = request(source) if re.match(r"https?://", source) else Path(source).read_bytes()
        priorities = json.loads(data, object_pairs_hook=unique, parse_constant=not_json)
    except OSError as error:
        raise Failure(f"{source}: {error.strerror or error}") from None
    except ValueError as error:
        raise Failure(f"{source} is not JSON with each key once: {error}") from None
    if not isinstance(priorities, dict) or priorities.get("schema") != PRIORITIES_SCHEMA:
        raise Failure(f"{source} is not a list of priorities ({PRIORITIES_SCHEMA})")
    if set(priorities) - {"schema", "about", "default", "weights"} or not isinstance(priorities.get("about", ""), str):
        raise Failure(f"{source} has a key it should not, or an about that is not a text")
    if not weight(priorities.get("default")) or not isinstance(priorities.get("weights"), dict):
        raise Failure(f"{source}: its default is not a positive number, or its weights are not an object")
    for key, value in priorities["weights"].items():
        if not area_name(key) or not weight(value):
            raise Failure(f"{source}: {key!r} is not an area with a positive weight")
    return priorities


def priority(item: dict, priorities: dict | None) -> int | float:
    """A task's priority: the weight *priorities* gives its node id, or else the longest start of it that ends
    before a slash and has one, or else their default; 1 without priorities."""
    if priorities is None:
        return 1
    parts = str(item.get("node_id") or "").split("/")
    for end in range(len(parts), 0, -1):
        found = priorities["weights"].get("/".join(parts[:end]))
        if found is not None:
            return found
    return priorities["default"]


def within(node_id: str, domains: list[str]) -> bool:
    """Whether *node_id* is one of *domains* or under one, compared without regard to case."""
    parts = node_id.casefold().split("/")
    return not domains or any(parts[:len(names)] == names for names in (name.casefold().split("/") for name in domains))


def gh_token(user: str) -> str | None:
    """The token gh keeps for *user* on github.com (a gh that keeps several accounts), if it has one."""
    try:
        done = subprocess.run(["gh", "auth", "token", "--hostname", "github.com", "--user", user],
                              stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=10, check=True)
    except (OSError, subprocess.SubprocessError, ValueError):
        return None
    token = done.stdout.strip()
    return token if re.fullmatch(r"[A-Za-z0-9_]+", token) else None


def github_token() -> tuple[str | None, str | None, list[str]]:
    """The token, the account ATLAS_GITHUB_LOGIN names (None without it) and the notes to print."""
    named = os.environ.get("ATLAS_GITHUB_LOGIN")
    if named:
        if not LOGIN.fullmatch(named):
            raise Failure("ATLAS_GITHUB_LOGIN is not a GitHub login")
        token = gh_token(named)
        if not token:
            raise Failure(f"gh gave no token for ATLAS_GITHUB_LOGIN={named} (it needs gh 2.40 or later, signed in to "
                          "that account); no other account is used")
        ignored = [name for name in ("GH_TOKEN", "GITHUB_TOKEN") if os.environ.get(name)]
        verb = "is" if len(ignored) == 1 else "are"
        notes = [f"ATLAS_GITHUB_LOGIN is set, so {' and '.join(ignored)} {verb} not used"] if ignored else []
        return token, named, notes
    return os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN"), None, []


def viewer(token: str, named: str | None) -> tuple[str | None, str | None]:
    """The token's login, and why it may not take review turns (None when it may): one GraphQL query that reads its
    permission on upstream ATLAS, and the scopes GitHub lists for it. Nothing is written to find out."""
    owner, name = REPOSITORY.split("/")
    query = ("query($owner: String!, $name: String!) { viewer { login } "
             "repository(owner: $owner, name: $name) { nameWithOwner viewerPermission } }")
    headers: dict[str, str] = {}
    try:
        answer = json.loads(request(f"{API}/graphql", token, json.dumps(
            {"query": query, "variables": {"owner": owner, "name": name}}).encode(), headers))
        data = answer["data"]
        login, repo = data["viewer"]["login"], data["repository"]
    except Failure as failure:
        return None, f"the account could not be read ({failure})"
    except (ValueError, KeyError, TypeError):
        return None, "GitHub did not say whose token this is"
    if not isinstance(login, str) or not LOGIN.fullmatch(login):
        return None, "GitHub did not say whose token this is"
    if named and login.casefold() != named.casefold():
        raise Failure(f"the token of ATLAS_GITHUB_LOGIN={named} belongs to {login}")
    scopes = {scope.strip() for scope in headers.get("x-oauth-scopes", "").split(",")}
    if not isinstance(repo, dict) or repo.get("nameWithOwner") != REPOSITORY \
            or repo.get("viewerPermission") not in ("WRITE", "MAINTAIN", "ADMIN"):
        return login, "GitHub shows no write access to upstream ATLAS for this account"
    if not scopes & {"repo", "public_repo"}:
        return login, "the token shows no repo or public_repo scope (only classic and OAuth tokens can)"
    return login, None


def pr_url(number: int) -> str:
    return f"https://github.com/{REPOSITORY}/pull/{number}"


def waiting(progress: dict, login: str) -> list[dict]:
    """Step 1: the open pull requests that wait on *login*, oldest first."""
    rows = [row for row in progress["rows"] if row["stage"] != "in-work"
            and login.casefold() in (name.casefold() for name in row["waiting_on"])]
    return [{"phase": "mine", "number": row["pr"], "stage": row["stage"], "head": row["head"], "url": pr_url(row["pr"]),
             "role": "author" if (row.get("author") or "").casefold() == login.casefold() else "reviewer"}
            for row in sorted(rows, key=lambda row: (row["since"], row["pr"]))]


def reviews(progress: dict, logins: set[str], count: int) -> list[dict]:
    """Step 2: awaiting-review pull requests none of *logins* opened, oldest first."""
    rows = [row for row in progress["rows"] if row["stage"] == "awaiting-review"
            and (row.get("author") or "").casefold() not in logins]
    return [{"phase": "review", "number": row["pr"], "head": row["head"], "url": pr_url(row["pr"]),
             "since": row["since"]} for row in sorted(rows, key=lambda row: (row["created"], row["pr"]))][:count]


def takeovers(progress: dict, logins: set[str], domains: list[str], tasks: dict, count: int) -> list[dict]:
    """Step 2: the pull requests the list marks `takeover`, longest silent first, none that one of *logins* opened or
    reviewed, and with *domains* only those claiming work there."""
    node_of = {task["id"]: task["node"] for task in tasks["tasks"]}
    rows = []
    for row in progress["rows"]:
        nodes = [node_of.get(i, i) for part in (row["claims"], row.get("legacy", {})) for ids in part.values()
                 for i in ids]
        if (row.get("takeover") is True and not row.get("taken_over_by")
                and (row.get("author") or "").casefold() not in logins
                and not any(str(r.get("login")).casefold() in logins for r in row.get("reviewers", []))
                and (not domains or any(within(node, domains) for node in nodes))):
            rows.append(row)
    return [{"phase": "takeover", "number": row["pr"], "head": row["head"], "url": pr_url(row["pr"]),
             "author": row.get("author"), "silent_since": row["author_acted"], "claims": row_claims(row)}
            for row in sorted(rows, key=lambda row: (row["author_acted"], row["pr"]))[:count]]


def row_claims(row: dict) -> dict:
    """A row's claims with its legacy ones, each id once: what a pull request taking it over names."""
    return {kind: list(dict.fromkeys(list(row["claims"][kind]) + list(row.get("legacy", {}).get(kind, []))))
            for kind in ("tasks", "nodes")}


def takeover_check(token: str | None, rows: list[dict], since: str) -> tuple[list[dict], dict]:
    """Step 2's live check, step 4's search for the first takeover's first claimed id: *rows* without it when a pull
    request by another author than its own already names the id, and the check's report."""
    first = rows[0]
    ids = first["claims"]["tasks"] + first["claims"]["nodes"]
    if not ids:
        return rows, {"pr": first["number"], "task": None, "status": "nothing to check"}
    status = search(token, ids[0], since, skip=(first["number"], first["author"])) if token else "no token"
    return (rows[1:] if status == "claimed" else rows), {"pr": first["number"], "task": ids[0], "status": status}


def review_turn(progress: dict, list_age: timedelta) -> dict:
    """Step 3, for one who may review: review when the awaiting-review backlog's median age, as of now, is over
    REVIEW_AGE hours, or when it holds more than REVIEW_RATIO times the drafts in work; else new work. A list
    without stats (written before them) keeps reviews first."""
    stats = progress.get("stats")
    if stats is None:
        return {"decision": "review", "reason": "no_stats"}
    count, median = stats["count"], stats["median_age_hours"]["awaiting-review"]
    age = None if median is None else round(median + list_age.total_seconds() / 3600, 1)
    reason = ("backlog_old" if age is not None and age > REVIEW_AGE
              else "backlog_large" if count["awaiting-review"] > REVIEW_RATIO * count["in-work"] else "backlog_small")
    return {"decision": "new_work" if reason == "backlog_small" else "review", "reason": reason,
            "awaiting_review": count["awaiting-review"], "median_age_hours": age, "in_work": count["in-work"],
            "age_threshold_hours": REVIEW_AGE, "ratio": REVIEW_RATIO}


def claimed(progress: dict) -> tuple[set[str], list[tuple[datetime, int, bool]]]:
    """The ids that live claims hold (open rows whose claims have not lapsed, and the rows merged since tasks.json's
    commit), and the claiming pull requests, as (created, number, graph). A pull request taken over holds nothing,
    as a lapsed draft; one that can be taken over keeps its ids out of the free tasks, as only its takeover row
    offers them."""
    ids: set[str] = set()
    recent = []
    for row in progress["rows"] + progress["merged"]:
        if row.get("lapsed") or row.get("taken_over_by"):
            continue
        claims = {kind: list(row["claims"][kind]) + list(row.get("legacy", {}).get(kind, [])) for kind in row["claims"]}
        ids.update(claims["tasks"] + claims["nodes"])
        if claims["tasks"] or claims["nodes"]:
            recent.append((moment(row["created"]), row["pr"], bool(claims["nodes"])))
    return ids, recent


def balance(recent: list[tuple[datetime, int, bool]]) -> int:
    value = 0
    for _, _, graph in sorted(recent):
        value = max(-FEEDBACK_BOUND, min(FEEDBACK_BOUND, value - GRAPH_UNIT if graph else value + FORMALIZATION_UNIT))
    return value


def allocate(value: int, formalization_free: bool, graph_free: bool) -> dict:
    """Toward one graph task in four: graph when the balance is at least 0, unless that pool is empty."""
    preferred = "graph" if value >= 0 else "formalization"
    other = "formalization" if preferred == "graph" else "graph"
    available = {"formalization": formalization_free, "graph": graph_free}
    chosen = preferred if available[preferred] else other if available[other] else None
    return {"graph_share": {"numerator": 1, "denominator": 4},
            "feedback": {"balance": value, "bound": FEEDBACK_BOUND, "formalization_unit": FORMALIZATION_UNIT,
                         "graph_unit": -GRAPH_UNIT},
            "preferred_type": preferred, "next_type": chosen,
            "reason": "share" if chosen == preferred else f"{preferred}_pool_empty" if chosen else "no_free_tasks"}


def claim_ids(body: object) -> set[str]:
    """The items of the `Tasks:` and `Nodes:` lines of a body, outside HTML comments, read as the in-progress list
    reads them."""
    found: set[str] = set()
    text = body[:BODY_MAX].replace("\r\n", "\n").replace("\r", "\n") if isinstance(body, str) else ""
    for kind, value in CLAIM_LINE.findall(HTML_COMMENT.sub("", text)):
        value = value.strip()
        if kind == "Tasks":
            found.update(item.strip("`") for item in re.split(r"[\s,]+", value))
        else:
            found.add(value.strip("`").strip())
            found.update(item.strip().removeprefix("`").removesuffix("`").strip() for item in value.split(","))
    return found


def search(token: str, task: str, since: str, skip: tuple[int, str | None] | None = None) -> str:
    """Step 4: one GitHub search for *task* among the open pull requests updated since *since*: "claimed" when a
    result names it on a `Tasks:` or `Nodes:` line, "free" when none does in a complete answer, else why the search
    failed: a search that GitHub cut short says nothing of the results it left out. *skip*, a pull request's number
    and author, leaves out that pull request and the others of that author (a takeover's own claims)."""
    if '"' in task:
        return "failed: the id holds a quote, which a search cannot spell"
    query = f'repo:{REPOSITORY} is:pr is:open updated:>={since} "{task}"'
    try:
        answer = json.loads(request(f"{API}/search/issues?" + urllib.parse.urlencode({"q": query, "per_page": 100}),
                                    token))
        found = set().union(*(claim_ids(item.get("body")) for item in answer["items"] if not skipped(item, skip)))
        complete = answer.get("incomplete_results") is False and answer.get("total_count") == len(answer["items"])
    except Failure as failure:
        return f"failed: {failure}"
    except (ValueError, KeyError, TypeError, AttributeError):
        return "failed: GitHub's search did not answer as expected"
    return "claimed" if task in found else "free" if complete else "failed: GitHub cut the search short"


def skipped(item: dict, skip: tuple[int, str | None] | None) -> bool:
    """Whether a search result is the pull request *skip* names, or another of its author's."""
    if skip is None:
        return False
    login = (item.get("user") or {}).get("login")
    return item.get("number") == skip[0] or (bool(skip[1]) and isinstance(login, str)
                                             and login.casefold() == skip[1].casefold())


def shown(value: object) -> str:
    """*value* as text that cannot steer a terminal."""
    return "".join(c if c.isprintable() else c.encode("unicode_escape").decode("ascii") for c in str(value))


def positive(text: str) -> int:
    if not text.isdigit() or int(text) < 1:
        raise argparse.ArgumentTypeError("expected a positive whole number")
    return int(text)


def domain(text: str) -> str:
    if not area_name(text):
        raise argparse.ArgumentTypeError("expected a node id or the start of one, such as Biology")
    return text


def annotate(message: str) -> None:
    """In GitHub Actions, *message* as an error annotation too, escaped as GitHub reads one: anyone can read a check
    run's annotations, where a job's log may stay out of reach. Failure messages hold no pull request text."""
    if os.environ.get("GITHUB_ACTIONS") == "true":
        escaped = message.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
        print(f"::error title=next-task::{escaped}")


def draw(pool: list[dict], key, rng: random.Random) -> list[dict]:
    """*pool*, which is sorted by *key*: the tasks that come first by *key* in random order, one area at a time (a
    random area's random task, then another area's, and so on), so that agents picking at once spread out; then the
    others, in order."""
    best = [row for row in pool if key(row) == key(pool[0])] if pool else []
    by_area: dict[str, list[dict]] = {}
    for row in best:
        by_area.setdefault(row["node_id"].split("/")[0], []).append(row)
    areas = list(by_area)
    rng.shuffle(areas)
    for rows in by_area.values():
        rng.shuffle(rows)
    drawn = []
    while len(drawn) < len(best):
        for area in areas:
            if by_area[area]:
                drawn.append(by_area[area].pop())
    return drawn + pool[len(best):]


def merge_tasks(progress: dict, as_json: bool, ready: bool) -> int:
    """--merge: each merge area's holder in the in-progress list, or free, or unknown when the list predates merge
    tasks (docs/infra/merging.md#merge-tasks); with --ready, the ready-to-merge pull requests instead, the longest
    waiting first, one number a line. The holders are candidates, the list's snapshot (SNAPSHOT): one that has lapsed
    since the list was built shows as free, and preflight alone decides who holds an area."""
    now = datetime.now(timezone.utc)
    holders = progress.get("merge_tasks")
    if holders is not None:
        holders = {area: holder if holder and now - moment(holder["since"]) < MERGE_LAPSE else None
                   for area, holder in holders.items()}
    numbers = [row["pr"] for row in sorted(progress["rows"], key=lambda row: (row["since"], row["pr"]))
               if row["stage"] == "ready-to-merge"]
    age = now - moment(progress["indexed_through"])
    if age > STALE:
        print(f"note: the in-progress list is {int(age.total_seconds() // 60)} min old: it may be stale",
              file=sys.stderr)
    if as_json:
        print(json.dumps({"indexed_through": progress["indexed_through"], "merge_tasks": holders, "note": SNAPSHOT}
                         | ({"ready": numbers} if ready else {}), indent=2))
    elif ready:
        print("\n".join(map(str, numbers)))
    elif holders is None:
        print("Merge tasks: unknown (the in-progress list was written before merge tasks)")
    else:
        print(f"Merge tasks as of {shown(progress['indexed_through'])}, {SNAPSHOT} "
              "(docs/infra/merging.md#merge-tasks):")
        for area, holder in sorted(holders.items()):
            print(f"  {area}: " + (f"#{holder['pr']} by {holder['author']} since {shown(holder['since'])} "
                                   f"{pr_url(holder['pr'])}" if holder else "free"))
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("-n", "--count", type=positive, default=5,
                        help="how many alternatives for one task or review (default 5)")
    parser.add_argument("--json", action="store_true", help="print JSON for agents")
    parser.add_argument("--mine", action="store_true", help="only list the pull requests waiting on you")
    parser.add_argument("--merge", action="store_true",
                        help="only list the merge tasks: each merge area's holder, or free")
    parser.add_argument("--ready", action="store_true",
                        help="with --merge, list the ready-to-merge pull requests instead, the longest waiting first")
    parser.add_argument("--login", type=lambda t: t if LOGIN.fullmatch(t) else parser.error("--login: not a login"),
                        help="your GitHub login, for step 1 (default the token's account)")
    parser.add_argument("--type", choices=("statement", "proof", "formalization", "graph", "author", "all"),
                        default="all", help="the kind of work you were assigned (default all)")
    parser.add_argument("--domain", action="append", type=domain, default=[], metavar="AREA",
                        help="authoring under this node id or area only, such as Biology; repeat for several")
    parser.add_argument("--active-review", type=positive, metavar="PR",
                        help="the review you hold: no review turn while you wait on it")
    parser.add_argument("--data", metavar="DIR_OR_URL", default=RELEASE,
                        help="where tasks.json.gz and in-progress.json.gz are (default the release work-data)")
    parser.add_argument("--claims", metavar="DIR_OR_URL",
                        help="where claims-public.json.gz is (default public-claims, or --data when given)")
    parser.add_argument("--allow-stale", action="store_true",
                        help="pick new work even from an in-progress list more than six hours old")
    parser.add_argument("--seed", type=int, help="fix the draw among the first tasks, for tests (default random)")
    args = parser.parse_args(argv)
    now = datetime.now(timezone.utc)
    notes: list[str] = []
    try:
        if args.merge:  # the holders alone: no token, no account, no priorities
            return merge_tasks(load_data(args.data)[1], args.json, args.ready)
        token, named, notes = github_token()
        login, refusal = viewer(token, named) if token else (None, "no token")
        tasks, progress = load_data(args.data)
        priorities = load_priorities(PRIORITIES) if PRIORITIES.is_file() else None
    except Failure as failure:
        print(f"error: {shown(failure)}", file=sys.stderr)
        annotate(shown(failure))
        return 1
    age = {"tasks": now - moment(tasks["built_at"]), "progress": now - moment(progress["indexed_through"])}
    minutes = {name: int(value.total_seconds() // 60) for name, value in age.items()}
    notes.append(f"tasks.json is {minutes['tasks']} min old (commit {tasks['commit'][:12]}); in-progress.json is "
                 f"{minutes['progress']} min old")
    if priorities is None:
        notes.append(f"no priorities file at {PRIORITIES} (a checkout without graph/roadmap?), so area weights are "
                     "not applied: every area weighs the same")
    if age["progress"] > STALE:
        notes.append("the in-progress list is more than an hour old: claims made since may be missing")
    if progress.get("cursor") is not None:
        notes.append("the in-progress list is still being built (a full pass is under way): claims may be missing")
    if progress["tasks_commit"] != tasks["commit"]:
        notes.append("the in-progress list was computed against another tasks.json commit; it is catching up")
    me = args.login or login
    report: dict = {"viewer_login": login, "data": {
        "source": args.data, "commit": tasks["commit"], "commit_date": tasks["commit_date"],
        "built_at": tasks["built_at"], "indexed_through": progress["indexed_through"],
        "tasks_age_minutes": minutes["tasks"], "in_progress_age_minutes": minutes["progress"]}}
    mine = waiting(progress, me) if me else []
    if not me:
        notes.append("no login (pass --login or a token), so neither what waits on you nor takeovers are listed")
    unassigned = args.type in ("all", "author")
    logins = {name.casefold() for name in (me, login) if name}
    stale = age["progress"] > REFUSE and not args.allow_stale
    turn = review_turn(progress, age["progress"]) if args.type == "all" and args.active_review is None \
        and refusal is None else None
    if args.mine or (mine and unassigned):
        report.update(allocation={"next_type": "mine" if mine else None, "reason": "waiting_on_you"}, next=mine)
    elif unassigned and logins and not stale \
            and (left := takeovers(progress, logins, args.domain, tasks, args.count + 1)) \
            and (checked := takeover_check(token, left, progress["indexed_through"]))[0]:
        # The one search went to the first takeover; one just taken by someone else gives way to the next, or to
        # reviews or new work when it was the only one (whose own search is then a second one).
        report.update(allocation={"next_type": "takeover", "reason": "author_silent"}, next=checked[0][:args.count],
                      check=checked[1])
    elif turn and turn["decision"] == "review" and (found := reviews(progress, logins, args.count)):
        report.update(allocation={"next_type": "review", "reason": turn["reason"], "review_backlog": turn},
                      next=found)
    elif stale:
        for note in notes:
            print(f"note: {shown(note)}", file=sys.stderr)
        print("error: the in-progress list is more than six hours old, so its claims cannot be trusted for new work; "
              "try again later, or pass --allow-stale", file=sys.stderr)
        return 1
    else:
        if refusal and args.type == "all" and args.active_review is None:
            notes.append(f"reviews: {refusal}")
        elif turn:
            notes.append("reviews: the backlog is small and fresh, so new work comes first"
                         if turn["decision"] == "new_work" else
                         "reviews: no awaiting-review pull request on the in-progress list that you did not open")
        held, recent = claimed(progress)
        held |= held_elsewhere(args.claims if args.claims is not None
                               else (CLAIMS if args.data.rstrip("/") == RELEASE.rstrip("/") else args.data), notes)
        kinds = {"statement": ("statement",), "proof": ("proof",), "formalization": ("statement", "proof")}

        def formal_key(task: dict) -> tuple:
            return -priority(task, priorities), task["phase"] != "statement"

        def graph_key(node: dict) -> int | float:
            return -priority(node, priorities)

        formal = sorted((dict(task, node_id=task["node"]) for task in tasks["tasks"]
                         if task["id"] not in held and within(task["node"], args.domain)
                         and task["phase"] in kinds.get(args.type, ("statement", "proof"))), key=formal_key)
        graph = sorted((dict(node, node_id=node["id"]) for node in tasks["nodes"]
                        if node["id"] not in held and within(node["id"], args.domain)), key=graph_key)
        if unassigned:
            allocation = allocate(balance(recent), bool(formal), bool(graph))
        else:
            kind = "graph" if args.type == "graph" else "formalization"
            allocation = {"next_type": kind if (graph if kind == "graph" else formal) else None,
                          "reason": "assigned"}
        pool = graph if allocation["next_type"] == "graph" else formal if allocation["next_type"] else []
        rng = random.Random(args.seed if args.seed is not None else os.urandom(16))
        drawn = draw(pool, graph_key if allocation["next_type"] == "graph" else formal_key, rng)
        chosen = [row["node_id"] if allocation["next_type"] == "graph" else row["id"] for row in drawn]
        report["check"] = {"task": chosen[0] if chosen else None,
                           "status": search(token, chosen[0], progress["indexed_through"]) if token and chosen
                           else "no token" if chosen else "nothing to check"}
        if report["check"]["status"] == "claimed":
            chosen = chosen[1:]
        chosen = chosen[:args.count]
        by_id = {row["node_id"] if allocation["next_type"] == "graph" else row["id"]: row for row in pool}
        rows = []
        for item in chosen:
            row = by_id[item]
            common = {"node_id": row["node_id"], "article_path": f"{VAULT}/roadmap/{row['node_id']}.md",
                      "priority": priority(row, priorities)}
            if allocation["next_type"] == "graph":
                rows.append({"phase": "graph", "claim_target": row["node_id"], **common})
            else:
                rows.append({"phase": row["phase"], "article_id": row["id"], "claim_target": row["id"],
                             "lean_targets": [{"declaration": name} for name in row["lean"]], **common})
        if turn:
            allocation["review_backlog"] = turn
        report.update(allocation=allocation, next=rows)
    for note in notes:
        print(f"note: {shown(note)}", file=sys.stderr)
    if args.json:
        print(json.dumps(report, indent=2))  # ASCII only: nothing downloaded reaches the terminal unescaped
        return 0
    kind = report["allocation"]["next_type"]
    if kind in ("mine", None) and (args.mine or kind == "mine"):
        print("Waiting on you:" if report["next"] else "Nothing waits on you.")
        for row in report["next"]:
            print(f"  #{row['number']} {row['stage']} ({row['role']}) {row['url']}")
    elif kind == "takeover":
        print("Next: take over a pull request its author left (silent for a week); say so on it first, and check "
              "that neither you nor whoever runs you reviewed it:")
        for row in report["next"]:
            print(f"  #{row['number']} by {shown(row['author'])}, silent since {row['silent_since']} {row['url']}")
    elif kind == "review":
        print(f"Next: review as {shown(login)}. Check and claim one with atlas-review-pr:")
        for row in report["next"]:
            print(f"  #{row['number']} awaiting review since {row['since']} {row['url']}")
    elif kind is None:
        print("No free task.")
    else:
        print(f"Next: {kind} ({report['allocation']['reason']}; search: {shown(report['check']['status'])}).")
        for row in report["next"]:
            print(f"  {row['phase']}: {shown(row['claim_target'])}  node {shown(row['node_id'])}  priority "
                  f"{row['priority']}")
        anchor = "graph-tasks" if kind == "graph" else "claim-the-work-you-start"
        print(f"Claim the first with a draft pull request naming its claim_target on a "
              f"{'Nodes:' if kind == 'graph' else 'Tasks:'} line (docs/contributing/picking-work.md#{anchor}).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
