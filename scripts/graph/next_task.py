#!/usr/bin/env python3
"""Pick unassigned ATLAS work: review first when eligible; otherwise target 1/4 graph authoring.

    python3 scripts/graph/next_task.py [-n N] [--json] [--tasks FILE_OR_URL] [--priorities FILE_OR_URL]
                                       [--repo OWNER/NAME] [--domain NODE_ID_START]... [--active-review PR]
                                       [--type statement|proof|formalization|graph|author|all] [--graph] [--use-gh-login]
                                       [--lookup [--saved-claims FILE_OR_URL]]
    python3 scripts/graph/next_task.py --branch-check FILE

An unassigned caller with verified upstream GitHub write access and no active review gets review suggestions first.
A review turn lists only PR candidates (phase "review") in next. Follow atlas-review-pr to check eligibility, claim
one and follow it; this script does not post or reserve anything. After your first verdict, pass the PR number
with --active-review on subsequent picks to get authoring work while you hold the review. This state is per
agent, not per GitHub account.
If the offered candidates cannot be claimed, --type author uses the usual authoring allocation without a review
lookup. Review discovery runs before the authoring inventories are read. --domain filters authoring work only.

The task list holds the articles Autoform finds ready to state or to prove (docs/graph/rules.md, What the tools own),
as `autoform work list --json` lists them on a build of main, with the commit they come from. By default this script
reads the work snapshot committed in its checkout, work/tasks.jsonl and work/graph-tasks.jsonl, with no network: JSON
Lines, a header record (SNAPSHOT_SCHEMA: the landed main the lists were computed on, its commit date, when they were
built, and the trees of graph/, of the Lean libraries and of autoform/ there), then one task or node a line. A checkout
without a snapshot reads the copies the site publishes, with a note. --tasks and --graph-tasks read another file or URL,
in either form. When the snapshot's trees differ from HEAD's, a note gives the commits between; with --strict, a list
whose commit is not an ancestor of HEAD, or that was built more than 24 hours ago, stops the script. It then
lists through the GitHub API the repository's open pull
requests, whatever their base, and those merged into main since that commit, whose work the list may not show yet:
GitHub's times are to the second, so one merged in the commit's second counts too. It finds those with GitHub's
search, by the time they were merged, and among the pull requests merged into main and updated in the last ten
minutes, which the search may not show yet: it assumes that the search shows a merged pull request within ten
minutes. So it reads what main merged, however many other pull requests were closed or touched meanwhile.
Such a pull request takes a task when its title, body or branch name holds, as a whole word:

- the task's article id (af_...), or one of its Lean declarations in full; or
- the end of such a declaration, its last components (`Faltings.genus`) or its last one alone (`fejer` for
  `MathlibExt.Analysis.FourierConvergenceWanted.Analysis.fejer`), when no other task's declaration ends the same
  way (two end with `JacobianChallenge.genus`, so that takes neither) and it is in the title, the branch name or code:
  a code span of the title, or a code block or span of the body as GitHub renders it. A last
  component alone also has to hold an underscore or a digit, or come with another component of the declaration
  that at most five tasks' declarations share (`FourierConvergenceWanted`, say). Older pull requests name the
  declaration they prove that way; a common word alone, such as `c` or `add`, takes nothing.

In code a name counts as written, but for a dot after it (`Foo.bar.{u}`); in prose it also counts without a stop after
it and without the quotes or the emphasis around it. A prime is part of a name, and `_root_.` before one changes
nothing. The pull requests are listed with their bodies as GitHub renders them, so that the code of a body is what
GitHub shows as code: an HTML comment, a link's title, or a block that GitHub shows as text, is none. An article id
or a full declaration counts wherever the body's Markdown holds it, though, and counts as written there.

A pull request also takes a task, or a node, when it comes from the task's claim branch, whatever its title and body
say: claim/ and the article id for a statement or a proof (claim/af_...), and claim/node- and the first 24 hex digits
of the SHA-256 of the node id, in UTF-8, for a node to expand, as a node id may hold characters that a branch name
cannot (docs/contributing/picking-work.md, Claim the work you start). Each suggestion gives its claim branch, in JSON
as claim_branch.

Formalization tasks keep their order: statements to write first, then proofs; within each phase, higher
priorities first, with ties in tasks.json's order. graph/priorities.json weighs the graph's subjects and fields
(docs/contributing/picking-work.md, Which areas come first). A longer node-id prefix overrides a shorter one, and
default weighs the rest. --priorities reads another file or URL; without one all tasks have the same priority. Graph
tasks use the same priorities, with ties in graph-tasks.json's order.

Automatic authoring reads both task lists. The graph one lists the nodes still to expand (docs/graph/rules.md, Nodes
still to expand), with the same commit and commit date as the other, as `autoform work nodes --json` lists them. A
missing, malformed or mismatched list stops the picker; it is not silently treated as an empty graph pool. A PR takes
a graph node when its body names the node's claim_target exactly on a `Nodes:` line (several separated by commas),
compared as a whole string with the inventory's node ids, when its title, body or branch names its node id or page
path as a whole word, or, as for a task, when its title, body or branch holds the node's article id, as a hold list
does. A node id may hold any character but a line break, which such a line cannot spell: publication and
this script refuse one.

Automatic allocation replays the claiming PRs created since tasks.json's commit date as a bounded chronological
feedback balance. The selected domains choose which PRs enter: those that take a selected task or node. A PR's
category comes from the whole inventories: it is graph when it takes any expansion node anywhere in the graph,
even with related task mentions or a node outside the selected domains, and formalization otherwise. Each PR
counts once, in order of creation instant and then PR number, and bulk mentions in one PR are still one unit.
Older holds still exclude tasks but do not enter the balance. Starting from 0, each formalization PR adds 1 and
each graph PR subtracts 3, and every update is clamped to [-45, 45]; select graph when the balance is at least
0, otherwise formalization. Fresh sequential claims go graph, formalization, formalization,
formalization. After a large all-formalization cohort, the clamp limits the graph catch-up: with immediate
visibility and no other arrivals, at most 16 graph claims come first, and sequential claims then settle into the
same one-in-four rhythm without recurring bursts. That is not a maximum streak for one caller: formalization-only
arrivals from others, simultaneous readers or claims not yet visible can still give a caller consecutive graph
turns or a longer run of either category. All N suggestions are alternatives for ONE task of that category, not
a mixed menu. JSON puts them in next; graph rows have phase "graph" and node-id claim_target, formalization rows
their validated article id. allocation reports the 1/4 target, the feedback balance with its bound and units,
the full category counts since the cutoff (diagnostics only), the inventory cutoff and the decision.

An empty-but-valid selected pool can fall back to the other, with the reason reported. Both empty gives no
suggestion. The input task list must still be nonempty, as publication requires. This is a read-only share target,
not an atomic reservation or completed-work ledger. Simultaneous readers can overshoot and collide before their
claims become visible; subsequent feedback can correct that mix. Small cohorts cannot realize exactly 1/4,
and inventory refreshes or closed claims change the observed cohort.

--domain narrows the selected areas by node id or a slash-delimited prefix, without regard to case; it can be
repeated. PR matching still uses the complete inventories before filtering, so narrowing does not make an ambiguous
short declaration name specific. --type statement, proof, formalization or graph selects a specific kind of work;
formalization is the old statements-and-proofs pool. These modes are for explicitly assigned work, not to evade
automatic allocation. --type all and the compatibility spelling --graph try review first, as the default does.
--type author keeps the authoring split when review isn't part of the assignment or no suggestion can be claimed.
--graph goes with no other --type. --domain or --type adds authoring selection counts (and graph.selection for graph
work); the existing global counts continue to describe their respective pools. With another --repo the default
stays formalization-only, since Atlas's graph must not be matched against another repository's PRs. --t still names
--tasks, as it did before --type began with the same letter.

The picker reads GH_TOKEN or GITHUB_TOKEN. Only --use-gh-login allows it to look up an existing github.com gh
login if neither variable supplies a token. The token goes only to the GitHub API; redirects away drop it.
Authenticated authoring reads open pull requests through GitHub GraphQL, so one closing on a previous page does
not shift the later pages. Without a token, a dated task list stops before any API reads. An undated list can
use REST pagination, which stops before the later pages if the first response shows too little quota.
Automatic reviews require a named GitHub viewer, WRITE, MAINTAIN or ADMIN on upstream Atlas, and an OAuth/classic
token whose scopes include repo or public_repo. Other token types cannot qualify by this check. A review result
names that viewer in viewer_login. The picker uses the Python standard library; gh is optional.

--lookup reads no list of pull requests. It asks GitHub's GraphQL API which pull requests come from each candidate's
claim branch, a hundred branches to a request, in the order the script would suggest the candidates and only as far as
it needs: N free ones of the selected pool, or with automatic allocation one free task and one free node, and then N
of the category chosen. A pull request then takes a task only by its claim branch: an open one whatever its base, or
one merged into main since the task list's commit. A claim that comes from no claim branch, such as one made before the
rule, one that takes several tasks or a hold, counts only through --saved-claims: a saved --json report of a run
without --lookup, whose taken_by and graph.taken_by count as taken. Automatic allocation then replays the claim
branches of the hundred newest pull requests, open or merged into main, in place of every claiming pull request since
the task list's commit. taken, free and taken_by then count only the tasks looked up and those --saved-claims names, and
lookup says how many tasks and nodes were looked up and in how many requests. --lookup needs a token.

--branch-check FILE does nothing else: it reads one pull request, a GitHub pull_request event or a JSON object with
the pull request's body and branch, and says whether it comes from the branch its claim names, as a warning that a
GitHub Actions workflow shows when it runs in one. A description that names one node on its `Nodes:` lines claims
that node, and one that names no node and one article id on its `Tasks:` lines claims that task. It fails only on a
file it cannot read.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import html.parser
import json
import math
import os
import re
import string
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter
from datetime import datetime, timedelta, timezone
from pathlib import Path

TASKS = "https://facebookresearch.github.io/atlas-lean/tasks.json"
# The nodes still to expand, as the site publishes them with tasks.json's commit, and the format of that file.
SITE = "https://facebookresearch.github.io/atlas-lean/"
GRAPH_TASKS = SITE + "graph-tasks.json"
GRAPH_SCHEMA = "atlas-graph-tasks/v1"
# The work snapshot's header record, and the format of the nodes `autoform work nodes --json` lists.
SNAPSHOT_SCHEMA = "atlas-work-snapshot/v1"
NODES_SCHEMA = "autoform-work-nodes/v1"
# The parts of the checkout a snapshot's lists are computed from, which its header records as Git object ids: the
# graph, the Lean libraries with Lake's files, and the engine.
LEAN_PARTS = ("MathlibExt", "CSLibExt", "PhyslibExt", "Domains", "WantedExt", "lakefile.toml", "lake-manifest.json",
              "lean-toolchain")
# The oldest snapshot --strict accepts.
STRICT_AGE = timedelta(hours=24)
REPOSITORY = "facebookresearch/atlas-lean"
API = "https://api.github.com"
# The branch tasks.json is built from, whose merged pull requests are read.
MAIN = "main"
# The `autoform work list --json` format tasks.json has; another one may mean other fields.
SCHEMA = "autoform-work/v2"


def wiki_folder(root: Path) -> str:
    """The wiki's folder of the checkout at *root*: graph when it has a directory graph/roadmap, else blueprint, as
    scripts/graph/graph_folder.py decides for constants (its expected(), a checkout with both aside). Written out here:
    AutoformBot loads this file alone, as the work loop's taken_module, with nothing beside it importable."""
    return "graph" if (root / "graph" / "roadmap").is_dir() else "blueprint"


# The checkout this script is in, and its wiki's folder, graph/ or blueprint/.
CHECKOUT = Path(__file__).resolve().parents[2]
VAULT = wiki_folder(CHECKOUT)
# The work snapshot a cut commits into main: the ready tasks and the nodes still to expand.
SNAPSHOT_NAME = "work/tasks.jsonl"
SNAPSHOT_TASKS = CHECKOUT / SNAPSHOT_NAME
SNAPSHOT_GRAPH = CHECKOUT / "work" / "graph-tasks.jsonl"
# The priorities of the graph's areas, in the checkout this script is in, and the format of that file.
PRIORITIES = CHECKOUT / VAULT / "priorities.json"
PRIORITIES_SCHEMA = "atlas-task-priorities/v1"
PER_PAGE = 100
# Open pull requests are read a page at a time up to the last page, every one of them; a listing longer than this
# many pages stops the script, a bound only against a listing that never ends. GitHub's search lists at most this many
# pages of results, so a span of merge times with more is searched in two halves. As the search may not show the
# latest merges yet, the pull requests merged into main and updated in the last LAG are listed too, through GitHub's
# GraphQL API, at most this many pages: the search is assumed to show a merged pull request within LAG. The pull
# requests merged are read this many at a time through GitHub's GraphQL API.
OPEN_PAGES = 1000
SEARCH_PAGES = 10
TAIL_PAGES = 30
LAG = timedelta(minutes=10)
BATCH = 100
GRAPHQL = f"{API}/graphql"
# How to give this script a token, which it says whenever it stops for want of one.
TOKEN_HELP = ("set GH_TOKEN or GITHUB_TOKEN to a GitHub token (or run `gh auth login` and pass "
              "GH_TOKEN=$(gh auth token))")
# A component of a declaration shared by at most this many tasks' declarations is specific enough to say which
# task a short name means (see taken).
RARE = 5
# An article id, and a run of the characters a Lean name is written with, dots, primes, "!" and "?" included.
ARTICLE_ID = re.compile(r"(?<![0-9A-Za-z])af_[0-9a-f]{24}(?![0-9A-Za-z])", re.IGNORECASE)
WORD = re.compile(r"[\w.'!?]+")
# A run of the characters a node id of the graph is usually written with.
NODE_RUN = re.compile(r"[\w/-]+")
# A claim line of a body, `Nodes: <claim_target>`, several node ids separated by commas, each possibly in backticks.
NODES_LINE = re.compile(r"^[ \t]*Nodes:(.*)$", re.MULTILINE)
# A claim line of a body for statements and proofs, `Tasks: af_...`, with one article id or several.
TASKS_LINE = re.compile(r"^[ \t]*Tasks:(.*)$", re.MULTILINE)
# A claim branch (see claim_branch): claim/ and an article id, or claim/node- and this many hex digits of the SHA-256
# of a node id.
CLAIM = "claim/"
NODE_DIGITS = 24
# The API's media type for pull requests with their bodies as GitHub renders them (body_html), besides their Markdown.
RENDERED = "application/vnd.github.full+json"
# In a body as GitHub renders it, the elements that hold code, and those that run inside a line of text, whose text
# joins the text on either side of them; the text on either side of any other element, or of code, is not one word.
CODE = {"pre", "code"}
INLINE = {"a", "abbr", "b", "bdi", "bdo", "cite", "code", "del", "dfn", "em", "g-emoji", "i", "ins", "kbd", "mark",
          "math-renderer", "q", "s", "samp", "small", "span", "strong", "time", "tt", "u", "var"}
# In a title, as CommonMark reads it, a run of backticks that no backslash escapes opens a code span, which the next
# run of the same length closes; a backslash escapes punctuation, but not in a span.
TICKS = re.compile(r"`+")
ESCAPABLE = frozenset(string.punctuation)


class Failure(Exception):
    """Why the script stops, for its reader."""


class TemporaryFailure(Failure):
    """The server had a transient error, rather than refusing access or reporting a quota."""


class SameOriginRedirects(urllib.request.HTTPRedirectHandler):
    """Follow a redirect, without the token when it leads away from the GitHub API."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        new = super().redirect_request(req, fp, code, msg, headers, newurl)
        if new is not None and urllib.parse.urlsplit(newurl)[:2] != urllib.parse.urlsplit(API)[:2]:
            new.remove_header("Authorization")
        return new


OPENER = urllib.request.build_opener(SameOriginRedirects)


def request(url: str, token: str | None = None, media: str = "application/vnd.github+json",
            data: bytes | None = None, received: dict | None = None) -> bytes:
    """The body *url* answers with, compressed on the way when the server can, to a POST of the JSON *data* when
    there is some; only a request to the GitHub API sends *token*, and asks for *media*. *received*, when given, gets
    the answer's headers, by their names in lower case."""
    headers = {"User-Agent": "atlas-next-task", "Accept-Encoding": "gzip"}
    if data is not None:
        headers["Content-Type"] = "application/json"
    if url.startswith(API + "/"):
        headers.update({"Accept": media, "X-GitHub-Api-Version": "2022-11-28"})
        if token:
            headers["Authorization"] = f"Bearer {token}"
    try:
        with OPENER.open(urllib.request.Request(url, data=data, headers=headers), timeout=60) as response:
            body = response.read()
            if received is not None:
                received.update((name.lower(), value) for name, value in response.headers.items())
            return gzip.decompress(body) if response.headers.get("Content-Encoding") == "gzip" else body
    except urllib.error.HTTPError as error:
        if error.code in (403, 429) and error.headers.get("X-RateLimit-Remaining") == "0":
            reset = error.headers.get("X-RateLimit-Reset", "")
            when = (datetime.fromtimestamp(int(reset), timezone.utc).strftime(" until %H:%M UTC")
                    if reset.isdigit() else "")
            raise Failure(f"GitHub's API limit is used up{when}; set GH_TOKEN to a GitHub token to read it with a "
                          "higher limit") from None
        error_type = (TemporaryFailure if error.code in (500, 502, 503, 504)
                      and not error.headers.get("Retry-After") else Failure)
        raise error_type(f"{url}: HTTP {error.code} {error.reason}") from None
    except OSError as error:
        # URLError can also wrap a proxy refusal; do not treat it as a transient server response.
        raise Failure(f"{url}: {getattr(error, 'reason', None) or error}") from None


def read_source(source: str) -> bytes:
    """The bytes of a task list at a URL or in a file."""
    try:
        return request(source) if re.match(r"https?://", source) else Path(source).read_bytes()
    except OSError as error:
        raise Failure(f"{source}: {error.strerror or error}") from None


def snapshot_records(data: bytes, source: str, kind: str, schema: str) -> dict | None:
    """The header of a work snapshot of *kind* ("tasks" or "graph-tasks") and its records, as `{"header": ...,
    "records": [...]}`: JSON Lines whose first record is a SNAPSHOT_SCHEMA header naming *kind* and the format
    *schema* of the records. None for content whose first line is no such header, as a JSON task list's is not."""
    try:
        lines = data.decode("utf-8").splitlines()
        header = json.loads(lines[0]) if lines else None
    except ValueError:
        return None
    if not isinstance(header, dict) or header.get("schema") != SNAPSHOT_SCHEMA:
        return None
    if header.get("kind") != kind or header.get("autoform_schema") != schema:
        raise Failure(f"{source} is a work snapshot, but not of the {kind} list ({schema})")
    records = []
    for number, line in enumerate(lines[1:], 2):
        try:
            records.append(json.loads(line))
        except ValueError:
            raise Failure(f"{source}: line {number} is not one JSON record") from None
    return {"header": header, "records": records}


def load_tasks(source: str) -> dict:
    """The task list from a URL or a file, checked to be an `autoform work list --json` list: that JSON, or a work
    snapshot of it, whose header gives the list's commit and commit date (kept whole under "snapshot")."""
    data = read_source(source)
    snapshot = snapshot_records(data, source, "tasks", SCHEMA)
    if snapshot is not None:
        header = snapshot["header"]
        tasks = {"schema": SCHEMA, "items": snapshot["records"], "snapshot": header,
                 **{key: header[key] for key in ("open_statements", "source_revision", "commit", "commit_date")
                    if key in header}}
    else:
        try:
            tasks = json.loads(data)
        except ValueError:
            raise Failure(f"{source} is not JSON") from None
    if not isinstance(tasks, dict) or tasks.get("schema") != SCHEMA or not isinstance(tasks.get("items"), list):
        raise Failure(f"{source} is not a task list as `autoform work list --json` writes it ({SCHEMA})")
    items = tasks["items"]
    if not items:
        raise Failure(f"{source} lists no task")
    if not all(map(usable, items)):
        raise Failure(f"{source} holds a task without its node, article id, ready phase or Lean declarations")
    for key in ("node_id", "article_id"):
        if len({item[key] for item in items}) != len(items):
            raise Failure(f"{source} gives two tasks one {key}")
    commit = tasks.get("commit")
    if commit is not None and not isinstance(commit, str):
        raise Failure(f"{source}: its commit {commit!r} is not a commit name")
    date = tasks.get("commit_date")
    if date is not None:
        try:
            dated = isinstance(date, str) and moment(date).tzinfo is not None
        except ValueError:
            dated = False
        if not dated:
            raise Failure(f"{source}: its commit_date {date!r} is not a time with its offset")
    return tasks


def usable(item: object) -> bool:
    """Whether a task is one Autoform writes, with what this script reads: a node, an article id, a ready phase and
    the Lean declarations, which only a statement still to write may lack. The publication step checks the same."""
    return (isinstance(item, dict) and isinstance(item.get("node_id"), str) and item["node_id"].strip() != ""
            and isinstance(item.get("article_id"), str)
            and re.fullmatch(r"af_[0-9a-f]{24}", item["article_id"]) is not None
            and item.get("ready") is True
            and (item.get("phase"), item.get("state")) in (("statement", "can_state"), ("proof", "can_prove"))
            and isinstance(item.get("lean_targets"), list) and (item["lean_targets"] != [] or item["phase"] != "proof")
            and all(isinstance(target, dict) and isinstance(target.get("declaration"), str)
                    and target["declaration"].strip() != "" for target in item["lean_targets"]))


class Repeated(Exception):
    """A key that a JSON object gives twice."""


def unique(pairs: list[tuple[str, object]]) -> dict:
    """A JSON object, refused when it gives a key twice, whose first value JSON would otherwise silently drop."""
    found: dict = {}
    for key, value in pairs:
        if key in found:
            raise Repeated(key)
        found[key] = value
    return found


def not_json(constant: str) -> float:
    """Refuse NaN and the infinities, which are not JSON, though Python's reader takes them."""
    raise ValueError(f"{constant} is not JSON")


def weight(value: object) -> bool:
    """Whether *value* can be a priority: a positive number, neither infinite nor a boolean."""
    return isinstance(value, (int, float)) and not isinstance(value, bool) and 0 < value < math.inf


def area_name(text: str) -> bool:
    """Whether *text* names an area of the graph: a node id or the start of one that ends before a slash, each part a
    nonempty text without spaces around it. priorities.json names its areas so, and --domain takes the same names."""
    return all(part != "" and part.strip() == part for part in text.split("/"))


def load_priorities(source: str | os.PathLike) -> dict:
    """graph/priorities.json from a URL or a file, checked: its schema, an optional `about` text, the `default`
    priority and the `weights`, each a priority for a subject, a field or a page, named as a node id or as the start
    of one that ends before a slash. Each priority is a positive number."""
    source = os.fspath(source)
    try:
        data = request(source) if re.match(r"https?://", source) else Path(source).read_bytes()
        priorities = json.loads(data, object_pairs_hook=unique, parse_constant=not_json)
    except OSError as error:
        raise Failure(f"{source}: {error.strerror or error}") from None
    except Repeated as repeated:
        raise Failure(f"{source} gives {repeated.args[0]!r} twice") from None
    except ValueError:
        raise Failure(f"{source} is not JSON") from None
    if not isinstance(priorities, dict) or priorities.get("schema") != PRIORITIES_SCHEMA:
        raise Failure(f"{source} is not a list of priorities ({PRIORITIES_SCHEMA})")
    unknown = sorted(set(priorities) - {"schema", "about", "default", "weights"})
    if unknown:
        raise Failure(f"{source} has a key it should not: {unknown[0]!r}")
    if not isinstance(priorities.get("about", ""), str):
        raise Failure(f"{source}: its about is not a text")
    if not weight(priorities.get("default")):
        raise Failure(f"{source}: its default {priorities.get('default')!r} is not a positive number")
    weights = priorities.get("weights")
    if not isinstance(weights, dict):
        raise Failure(f"{source}: its weights are not an object")
    for key, value in weights.items():
        if not area_name(key):
            raise Failure(f"{source}: {key!r} is not a node id or the start of one")
        if not weight(value):
            raise Failure(f"{source}: the weight of {key!r}, {value!r}, is not a positive number")
    return priorities


def priority(item: dict, priorities: dict | None) -> int | float:
    """A task's priority: the weight that *priorities* gives its node id, or else the longest start of it that ends
    before a slash and has one, or else their default; 1 when there are no priorities."""
    if priorities is None:
        return 1
    parts = str(item.get("node_id") or "").split("/")
    for end in range(len(parts), 0, -1):
        found = priorities["weights"].get("/".join(parts[:end]))
        if found is not None:
            return found
    return priorities["default"]


def moment(text: str) -> datetime:
    """A time as GitHub and Git write it, with its offset."""
    return datetime.fromisoformat(text.replace("Z", "+00:00"))


def listed(url: str, token: str | None, media: str = "application/vnd.github+json",
           received: dict | None = None) -> list[dict]:
    """The rows *url* lists, a JSON array; *received*, when given, gets the answer's headers (see request)."""
    try:
        rows = json.loads(request(url, token, media=media, received=received))
    except ValueError:
        rows = None
    if not isinstance(rows, list) or not all(isinstance(row, dict) for row in rows):
        raise Failure(f"{url} did not list what it should")
    return rows


def open_pulls(repository: str, token: str | None) -> list[dict]:
    """Read open PRs on all branches. With a token, use a creation-ordered cursor, not an offset
    into a shrinking list: closing an earlier PR must not make us skip a still-open claim."""
    if not token:
        found: list[dict] = []
        received: dict[str, str] = {}
        for number in range(1, OPEN_PAGES + 1):
            url = f"{API}/repos/{repository}/pulls?state=open&per_page={PER_PAGE}&page={number}"
            rows = listed(url, None, RENDERED, received if number == 1 else None)
            found += rows
            if len(rows) < PER_PAGE:
                return found
            if number == 1:
                headroom(repository, received)
    else:
        owner, _, name = repository.partition("/")
        query = ("query($owner: String!, $name: String!, $after: String) { repository(owner: $owner, name: $name) { "
                 "pullRequests(states: [OPEN], orderBy: {field: CREATED_AT, direction: ASC}, "
                 f"first: {PER_PAGE}, after: $after) {{ pageInfo {{ endCursor hasNextPage }} "
                 "nodes { number title body bodyHTML headRefName baseRefName createdAt mergedAt } } } }")
        found_by_number: dict[int, dict] = {}
        cursor = None
        seen: set[str] = set()
        for _ in range(OPEN_PAGES):
            page = graphql(query, {"owner": owner, "name": name, "after": cursor}, token).get("pullRequests")
            try:
                rows = page["nodes"]
                more, cursor = page["pageInfo"]["hasNextPage"], page["pageInfo"]["endCursor"]
                if not isinstance(more, bool) or not isinstance(rows, list):
                    raise TypeError
                for row in rows:
                    if not isinstance(row["number"], int):
                        raise TypeError
                    found_by_number[row["number"]] = pull_row(row)
                if more and (not rows or not isinstance(cursor, str) or not cursor or cursor in seen):
                    raise ValueError
            except (KeyError, TypeError, ValueError):
                raise Failure("GitHub's GraphQL API did not list the open pull requests") from None
            if not more:
                return list(found_by_number.values())
            seen.add(cursor)
    raise Failure(f"GitHub lists {repository}'s open pull requests on more than {OPEN_PAGES} pages of {PER_PAGE}, more "
                  "than this script reads")


def headroom(repository: str, received: dict[str, str]) -> None:
    """Stop before the other pages of the open pull requests, read without a token, when GitHub's answer to the first
    page, *received*, says that its unauthenticated limit has fewer requests left than they may take. Its Link
    header's rel="last" page is the last one, L, and X-RateLimit-Remaining the requests left. As the reading stops on
    a short page, it takes floor(open/100) + 1 requests in all: after the first, the pages up to L and, when L is
    full, one more, empty, so at most L. Without either header, or with one that is not a number, the headroom is
    unknown and the pages are read: a limit used up on the way still stops the script, with GitHub's reset time (see
    request), rather than give a partial list."""
    last = re.search(r'<([^>]*)>\s*;\s*rel="last"', received.get("link", ""))
    pages = urllib.parse.parse_qs(urllib.parse.urlsplit(last.group(1)).query).get("page", [""])[-1] if last else ""
    remaining = received.get("x-ratelimit-remaining", "")
    if all(text.isascii() and text.isdigit() for text in (pages, remaining)) and int(remaining) < int(pages):
        raise Failure(f"reading {repository}'s {pages} pages of open pull requests without a token takes up to {pages} "
                      f"more requests, and GitHub's unauthenticated limit has {remaining} left: {TOKEN_HELP}")


def pull_row(node: dict) -> dict:
    """Translate a GraphQL pull request to the fields used by the task matcher."""
    return {"number": node["number"], "title": node["title"], "body": node["body"], "body_html": node["bodyHTML"],
            "head": {"ref": node["headRefName"]}, "base": {"ref": node["baseRefName"]},
            "created_at": node["createdAt"], "merged_at": node["mergedAt"]}


def pull_requests(repository: str, since: str | None, token: str | None) -> list[dict]:
    """The repository's open pull requests, whatever their base, and, when *since* is a time, those merged into MAIN
    after it. Those need a token, so without one the script stops before it reads anything from the API."""
    if since and not token:
        raise Failure("reading the pull requests merged into main since tasks.json was computed needs a token, as "
                      f"they come from GitHub's GraphQL API: {TOKEN_HELP}")
    found = open_pulls(repository, token)
    if since:
        cutoff = moment(since)
        now = datetime.now(timezone.utc).replace(microsecond=0)
        # Those merged and updated in the last LAG, then all those merged since the cutoff that the search shows, up
        # to now.
        numbers = recently_merged(repository, max(cutoff, now - LAG), cutoff, token)
        numbers |= merged_numbers(repository, cutoff.astimezone(timezone.utc).replace(microsecond=0), now, token)
        ordered = sorted(numbers)
        for start in range(0, len(ordered), BATCH):
            found += [row for row in merged_pulls(repository, ordered[start:start + BATCH], token)
                      if merged_into_main(row, cutoff)]
    return found


def merged_into_main(row: dict, cutoff: datetime) -> bool:
    """Whether the pull request *row* was merged into MAIN at or after *cutoff*. The commit's second counts, as the
    commit and GitHub's merge times are both to the second."""
    return (bool(row.get("merged_at")) and moment(row["merged_at"]) >= cutoff
            and (row.get("base") or {}).get("ref") == MAIN)


def graphql(query: str, variables: dict, token: str | None, what: str = "the pull requests merged into main") -> dict:
    """The repository GitHub's GraphQL API gives for *query*, which asks for *what*. Any error stops the script, as a
    partial answer could leave a task free."""
    data = json.dumps({"query": query, "variables": variables}).encode()
    try:
        answer = json.loads(request(GRAPHQL, token, data=data))
    except ValueError:
        answer = None
    found = (answer.get("data") or {}).get("repository") if isinstance(answer, dict) else None
    errors = answer.get("errors") if isinstance(answer, dict) else None
    if errors or not isinstance(found, dict):
        raise Failure(f"GitHub's GraphQL API did not give {what}: {shown(errors)}")
    return found


def recently_merged(repository: str, window: datetime, cutoff: datetime, token: str | None) -> set[int]:
    """The numbers of the pull requests merged into MAIN at or after *cutoff* and updated at or after *window*, from
    GitHub's GraphQL API, which lists the pull requests merged into MAIN by their last update, newest first. One
    merged at or after *window* was updated then too, so it is among them, whether or not the search shows it yet.

    A merged pull request stays merged, and each page starts after a cursor that holds the last one's update and id,
    so one that is updated while they are read moves ahead of the cursor and makes no other one skip past it. As it
    may be missed itself, the first page is read once more at the end. One updated since the first read was updated
    at or after the newest update that read showed, so the page holds it if the page reaches past that time; as times
    are to the second, one updated in that very second may come after a page that ends in it, and the script stops
    then, as it does when it would need more pages than it reads. It assumes that GitHub lists an update as soon as it
    records it."""
    owner, _, name = repository.partition("/")
    query = ("query($owner: String!, $name: String!, $after: String) { repository(owner: $owner, name: $name) { "
             f'pullRequests(states: [MERGED], baseRefName: "{MAIN}", orderBy: {{field: UPDATED_AT, direction: DESC}}, '
             f"first: {PER_PAGE}, after: $after) {{ pageInfo {{ endCursor hasNextPage }} "
             "nodes { number updatedAt mergedAt } } } }")
    numbers: set[int] = set()

    def read(after: str | None) -> tuple[list[tuple[int, str, datetime]], bool, str | None]:
        found = graphql(query, {"owner": owner, "name": name, "after": after}, token).get("pullRequests")
        try:
            rows = [(node["number"], node["updatedAt"], moment(node["updatedAt"]), node["mergedAt"])
                    for node in found["nodes"]]
            more, cursor = found["pageInfo"]["hasNextPage"] is True, found["pageInfo"]["endCursor"]
            if not all(isinstance(number, int) for number, *_ in rows):
                raise TypeError
            numbers.update(number for number, _, _, merged in rows if merged and moment(merged) >= cutoff)
        except (KeyError, TypeError, ValueError, AttributeError):
            raise Failure("GitHub's GraphQL API did not list the pull requests merged into main") from None
        return [(number, updated, when) for number, updated, when, _ in rows], more, cursor

    rows, more, cursor = read(None)
    newest = max((when for _, _, when in rows), default=None)
    pages = 1
    while more and rows and rows[-1][2] >= window:
        if pages == TAIL_PAGES:
            raise Failure(f"more than {TAIL_PAGES * PER_PAGE} pull requests merged into main were updated since "
                          f"{window.isoformat()}, more than this script reads; run it again in a few minutes")
        rows, more, cursor = read(cursor)
        pages += 1
    if pages > 1:
        rows, more, _ = read(None)
        if more and rows and rows[-1][2] >= newest:
            raise Failure("so many pull requests merged into main were updated while this script read them that it "
                          "may have missed one; run it again")
    return numbers


def merged_numbers(repository: str, start: datetime, end: datetime, token: str | None) -> set[int]:
    """The numbers of the pull requests merged into MAIN from *start* to *end*, both to the second and included, as
    GitHub's search finds them by their merge times. A span with more than the search lists is searched in two
    halves. A search that timed out, or that listed fewer than it counted, on any page or in its halves, stops the
    script."""
    stamp = "%Y-%m-%dT%H:%M:%SZ"
    query = f"repo:{repository} is:pr is:merged base:{MAIN} merged:{start.strftime(stamp)}..{end.strftime(stamp)}"
    numbers: set[int] = set()
    total = 0
    for page in range(1, SEARCH_PAGES + 1):
        url = f"{API}/search/issues?" + urllib.parse.urlencode(
            {"q": query, "sort": "created", "order": "asc", "per_page": PER_PAGE, "page": page})
        try:
            answer = json.loads(request(url, token))
        except ValueError:
            answer = None
        items = answer.get("items") if isinstance(answer, dict) else None
        if (not isinstance(items, list) or not isinstance(answer.get("total_count"), int)
                or not all(isinstance(item, dict) and isinstance(item.get("number"), int) for item in items)):
            raise Failure(f"GitHub's search did not list the pull requests merged into main: {url}")
        if answer.get("incomplete_results"):
            raise Failure("GitHub's search timed out before it listed every pull request merged into main since "
                          "tasks.json was computed; run this script again")
        total = max(total, answer["total_count"])
        if total > SEARCH_PAGES * PER_PAGE:
            if end <= start:
                raise Failure(f"more than {SEARCH_PAGES * PER_PAGE} pull requests were merged into main at "
                              f"{start.strftime(stamp)}, more than this script reads")
            middle = start + timedelta(seconds=int((end - start).total_seconds()) // 2)
            numbers |= (merged_numbers(repository, start, middle, token)
                        | merged_numbers(repository, middle + timedelta(seconds=1), end, token))
            break
        numbers |= {item["number"] for item in items}
        if len(items) < PER_PAGE:
            break
    if len(numbers) < total:
        raise Failure("GitHub's search listed fewer pull requests merged into main than it counted, as some were "
                      "merged while it listed them; run this script again")
    return numbers


def merged_pulls(repository: str, numbers: list[int], token: str | None) -> list[dict]:
    """The pull requests *numbers*, through GitHub's GraphQL API, with the fields that the API's list of pull
    requests gives (RENDERED). An error, or a number it gives no pull request for, stops the script."""
    owner, _, name = repository.partition("/")
    fields = "number title body bodyHTML headRefName baseRefName createdAt mergedAt"
    query = ("query($owner: String!, $name: String!) { repository(owner: $owner, name: $name) { "
             + " ".join(f"p{number}: pullRequest(number: {number}) {{ {fields} }}" for number in numbers) + " } }")
    found = graphql(query, {"owner": owner, "name": name}, token)
    rows = []
    for number in numbers:
        pull = found.get(f"p{number}")
        if not isinstance(pull, dict) or pull.get("number") != number:
            raise Failure(f"GitHub's GraphQL API gave no pull request #{number}, which it found merged")
        rows.append(pull_row(pull))
    return rows


def words(text: str, code: bool = False) -> set[str]:
    """The whole words of *text* that could be Lean names. In code a word counts as written but for the dots after it
    (as in `Foo.bar.{u}`), as "?" and "!" can end a Lean name. In prose it also counts without a stop after it,
    without its quotes when it is quoted, and without the underscores around it when they mark emphasis (_name_). A
    prime always stays, as it is part of the name (`foo'` is not `foo`), and Lean's `_root_.` prefix names the same
    declaration as the name without it."""
    found = set()
    for word in WORD.findall(text):
        variants = {word.rstrip(".") if code else word}
        if not code:
            trimmed = word.rstrip(".?!")
            variants.add(trimmed)
            if len(trimmed) > 2 and trimmed[0] == trimmed[-1] == "'":
                variants.add(trimmed[1:-1])
            variants |= {variant.strip("_") for variant in variants
                         if len(variant) > 2 and variant[0] == variant[-1] == "_"}
        variants |= {variant.removeprefix("_root_.") for variant in variants}
        found |= variants
    return found


def code_spans(title: str) -> tuple[list[str], str]:
    """A title's code spans, as CommonMark reads them (see TICKS), and its prose, the rest."""
    code, prose, start, at = [], [], 0, 0
    while at < len(title):
        if title[at] == "\\" and title[at + 1:at + 2] in ESCAPABLE:
            at += 2
        elif title[at] == "`":
            run = TICKS.match(title, at).group()
            closing = next((match for match in TICKS.finditer(title, at + len(run)) if match.group() == run), None)
            if closing is None:
                at += len(run)
            else:
                prose.append(title[start:at])
                code.append(title[at + len(run):closing.start()])
                start = at = closing.end()
        else:
            at += 1
    prose.append(title[start:])
    return code, " ".join(prose)


class Rendered(html.parser.HTMLParser):
    """A body as GitHub renders it: the text of each pre or code element, its code, and the rest of its text, its
    prose. An attribute, such as a link's title, is neither."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.code: list[list[str]] = []
        self.prose: list[str] = []
        self.depth = 0

    def handle_starttag(self, tag: str, attrs: list) -> None:
        self.boundary(tag)
        if tag in CODE:
            if not self.depth:
                self.prose.append(" ")
                self.code.append([])
            self.depth += 1

    def handle_endtag(self, tag: str) -> None:
        if tag in CODE and self.depth:
            self.depth -= 1
            if not self.depth:
                self.prose.append(" ")
        self.boundary(tag)

    def boundary(self, tag: str) -> None:
        if tag not in INLINE:
            self.handle_data("\n")

    def handle_data(self, data: str) -> None:
        (self.code[-1] if self.depth else self.prose).append(data)


def rendered(body_html: object) -> tuple[list[str], str]:
    """The code and the prose of a body that GitHub rendered as *body_html* (see Rendered): none if it rendered none."""
    if not isinstance(body_html, str):
        return [], ""
    reader = Rendered()
    reader.feed(body_html)
    reader.close()
    return ["".join(block) for block in reader.code], "".join(reader.prose)


def declarations(item: dict) -> list[str]:
    return [target["declaration"] for target in item.get("lean_targets", []) if target.get("declaration")]


def taken(items: list[dict], pulls: list[dict]) -> dict[str, list[int]]:
    """The pull requests that take each task (see the module docstring), by node id, for the tasks some pull request
    takes."""
    # How many tasks have a declaration that ends with each run of last components, or holds each component.
    ends: Counter[str] = Counter()
    shared: Counter[str] = Counter()
    for item in items:
        parts = [name.split(".") for name in declarations(item)]
        ends.update({".".join(names[k:]) for names in parts for k in range(len(names))})
        shared.update({part for names in parts for part in names[:-1]})
    by_word: dict[str, set[int]] = {}
    by_end: dict[str, set[int]] = {}
    parts_of: dict[int, set[str]] = {}
    for pull in pulls:
        title, body, branch = (part if isinstance(part, str) else ""
                               for part in (pull.get("title"), pull.get("body"), (pull.get("head") or {}).get("ref")))
        (title_code, title_prose), (body_code, body_prose) = code_spans(title), rendered(pull.get("body_html"))
        code = {word for block in title_code + body_code for word in words(block, code=True)}
        ids = {match.group(0).lower() for match in ARTICLE_ID.finditer("\n".join((title, body, branch)))}
        # An article id or a full declaration counts wherever the body's Markdown holds it, as written.
        every = words("\n".join((title_prose, body_prose, branch))) | words(body, code=True) | code | ids
        for word in every:
            by_word.setdefault(word, set()).add(pull["number"])
        # The end of a declaration counts where code is meant: the title, the branch name and the code.
        for word in words(title_prose) | words(branch) | code:
            by_end.setdefault(word, set()).add(pull["number"])
        parts_of[pull["number"]] = {part for word in every for part in word.split(".")}
    found: dict[str, list[int]] = {}
    for item in items:
        numbers = set(by_word.get(item["article_id"].lower(), ()))
        for name in declarations(item):
            numbers |= by_word.get(name, set())
            parts = name.split(".")
            for k in range(1, len(parts)):
                end = ".".join(parts[k:])
                if ends[end] != 1:
                    continue
                for number in by_end.get(end, ()):
                    if (k < len(parts) - 1 or re.search(r"[_\d]", end)
                            or any(shared[part] <= RARE and part in parts_of[number] for part in parts[:-1])):
                        numbers.add(number)
        if numbers:
            found[item["node_id"]] = sorted(numbers)
    return found


def load_graph(tasks: dict, source: str = GRAPH_TASKS) -> list[dict]:
    """The nodes still to expand, from *source* (the site's graph-tasks.json, a file, or a work snapshot of the nodes),
    which has to come from the build that wrote *tasks*: with its commit, so that the pull requests merged since the
    task list's commit are those the graph misses."""
    data = read_source(source)
    snapshot = snapshot_records(data, source, "graph-tasks", NODES_SCHEMA)
    if snapshot is not None:
        header = snapshot["header"]
        graph = {"schema": GRAPH_SCHEMA, "commit": header.get("commit"), "commit_date": header.get("commit_date"),
                 "nodes": snapshot["records"]}
    else:
        try:
            graph = json.loads(data)
        except ValueError:
            graph = None
    nodes = graph.get("nodes") if isinstance(graph, dict) and graph.get("schema") == GRAPH_SCHEMA else None
    # A node id may hold any character but a line break, which its `Nodes:` claim line could not spell.
    if not isinstance(nodes, list) or not all(isinstance(node, dict) and isinstance(node.get("node_id"), str)
                                              and node["node_id"].strip() != ""
                                              and not {"\n", "\r"} & set(node["node_id"]) for node in nodes):
        raise Failure(f"{source} is not a list of nodes to expand ({GRAPH_SCHEMA}), each with its node id on "
                      "one line")
    if len({node["node_id"] for node in nodes}) != len(nodes):
        raise Failure(f"{source} lists one node twice")
    if not tasks.get("commit") or not tasks.get("commit_date"):
        raise Failure("graph allocation needs a task list with its publication commit and commit_date; "
                      "for a standalone --tasks file use --type formalization")
    if graph.get("commit") != tasks.get("commit") or not same_time(graph, tasks):
        raise Failure(f"{source} comes from commit {shown(graph.get('commit'))} of "
                      f"{shown(graph.get('commit_date'))}, and the task list from {shown(tasks.get('commit'))} of "
                      f"{shown(tasks.get('commit_date'))}: the site may be deploying, so run this script again in a "
                      "few minutes")
    if {node["node_id"] for node in nodes} & {item["node_id"] for item in tasks.get("items", [])}:
        raise Failure("the task list and the nodes to expand list a node in both work pools")
    # A node's article id, when the list gives a well-formed one, lets a pull request that names it take the node.
    return [{"node_id": node["node_id"], "title": node.get("title"),
             "article_path": f"{VAULT}/roadmap/{node['node_id']}.md", "page": page(node.get("page")),
             **({"article_id": node["article_id"]} if isinstance(node.get("article_id"), str)
                and ARTICLE_ID.fullmatch(node["article_id"]) else {})}
            for node in nodes]


def same_time(graph: dict, tasks: dict) -> bool:
    """Whether the two lists give one commit date, as instants, so that it is the cutoff of both."""
    try:
        return moment(graph["commit_date"]) == moment(tasks["commit_date"])
    except (KeyError, TypeError, AttributeError, ValueError):
        return False


def page(path: object) -> str | None:
    """The address of a node's page, from its path on the site; none for a path that is not a usable text."""
    if not isinstance(path, str) or not path.strip():
        return None
    try:
        return urllib.parse.urljoin(SITE, path)
    except ValueError:
        return None


def claim_lines(body: str, ids: set[str]) -> tuple[set[str], str]:
    """The node ids that the `Nodes:` lines of *body* name exactly, compared as whole strings with the complete
    inventory, and *body* without them. A line's whole value is tried first: exactly as written after `Nodes: `, so
    that an id with spaces around it still counts, then without the spaces around it, so that an id holding a comma
    or other punctuation counts; otherwise each comma-separated item, also without one pair of backticks around it.
    Items that name no node exactly stay in the body for the other matching, as before."""
    found: set[str] = set()

    def exact(text: str) -> str | None:
        text = text.strip()
        if text in ids:
            return text
        if len(text) > 1 and text[0] == text[-1] == "`":
            text = text[1:-1].strip()
        return text if text in ids else None

    def rest(line: re.Match) -> str:
        value = line.group(1)
        whole = value[1:] if value[:1] == " " and value[1:] in ids else exact(value)
        items = [whole] if whole is not None else value.split(",")
        left = []
        for text in items:
            name = text if text is whole else exact(text)
            if name is None:
                left.append(text.strip())
            else:
                found.add(name)
        return "Nodes: " + ", ".join(left) if left else ""

    return found, NODES_LINE.sub(rest, body.replace("\r\n", "\n").replace("\r", "\n"))


def graph_taken(items: list[dict], pulls: list[dict]) -> dict[str, list[int]]:
    """The pull requests that take each node to expand, by node id: those whose body names its node id exactly on a
    `Nodes:` line (the claim_target), those whose title, body or branch name holds its node id as a whole word,
    as in its page's path (`graph/roadmap/<node id>.md`), and those whose title, body or branch name holds its article
    id, as a hold list's lines do. Node ids are matched against the complete inventory as
    whole strings on a `Nodes:` line, so an id written with other characters (`Algebra/part.v2`) is taken by its
    claim line, and that line does not also take a shorter id it starts with (`Algebra/part`). A pull request that comes
    from a node's claim branch takes it too (claim_branch)."""
    ids = {item["node_id"] for item in items}
    by_branch = {claim_branch(node_id): node_id for node_id in ids}
    by_article = {item["article_id"].lower(): item["node_id"] for item in items if item.get("article_id")}
    by_id: dict[str, set[int]] = {}
    texts = {}
    for pull in pulls:
        branch = (pull.get("head") or {}).get("ref")
        if isinstance(branch, str) and branch in by_branch:
            by_id.setdefault(by_branch[branch], set()).add(pull["number"])
        body = pull.get("body") if isinstance(pull.get("body"), str) else ""
        whole = "\n".join(part for part in (pull.get("title"), body, (pull.get("head") or {}).get("ref"))
                          if isinstance(part, str))
        for match in ARTICLE_ID.finditer(whole):
            if (node_id := by_article.get(match.group(0).lower())) is not None:
                by_id.setdefault(node_id, set()).add(pull["number"])
        exact, body = claim_lines(body, ids)
        for name in exact:
            by_id.setdefault(name, set()).add(pull["number"])
        texts[pull["number"]] = "\n".join(part for part in (pull.get("title"), body,
                                                            (pull.get("head") or {}).get("ref"))
                                          if isinstance(part, str))
    for number, text in texts.items():
        # Each run of the characters node ids are written with, and each of its ends that starts after a slash.
        for run in NODE_RUN.findall(text):
            parts = run.split("/")
            for k in range(len(parts)):
                end = "/".join(parts[k:])
                if end in ids:
                    by_id.setdefault(end, set()).add(number)
    return {item["node_id"]: sorted(by_id[item["node_id"]]) for item in items if item["node_id"] in by_id}


def claim_branch(target: str) -> str:
    """The claim branch of a claim_target (docs/contributing/picking-work.md, Claim the work you start): claim/ and the
    article id for a statement or a proof, whose claim_target is its article id, and claim/node- and the first
    NODE_DIGITS hex digits of the SHA-256 of the node id's UTF-8 for a node to expand, whose claim_target is its node
    id, which may hold characters that a branch name cannot."""
    if ARTICLE_ID.fullmatch(target):
        return CLAIM + target.lower()
    return f"{CLAIM}node-{hashlib.sha256(target.encode()).hexdigest()[:NODE_DIGITS]}"


def branch_claims(repository: str, branches: list[str], since: str | None, token: str | None) -> dict[str, list[int]]:
    """The numbers of the pull requests that come from each of *branches* and take its task, by branch, for the
    branches some pull request takes: an open one whatever its base, and, when *since* is a time, one merged into MAIN
    at or after it (see merged_into_main). GitHub's GraphQL API matches a branch's whole name, from any fork; it is
    asked BATCH branches at a time. A branch with more pull requests than one answer lists stops the script, as any
    error does."""
    owner, _, name = repository.partition("/")
    cutoff = moment(since) if since else None
    found: dict[str, list[int]] = {}
    for start in range(0, len(branches), BATCH):
        batch = branches[start:start + BATCH]
        query = ("query($owner: String!, $name: String!" + "".join(f", $b{k}: String!" for k in range(len(batch)))
                 + ") { repository(owner: $owner, name: $name) { "
                 + " ".join(f"b{k}: pullRequests(headRefName: $b{k}, states: [OPEN, MERGED], first: {PER_PAGE}) "
                            "{ totalCount nodes { number state baseRefName mergedAt } }" for k in range(len(batch)))
                 + " } }")
        variables = {"owner": owner, "name": name} | {f"b{k}": branch for k, branch in enumerate(batch)}
        answer = graphql(query, variables, token, "the pull requests of the claim branches")
        for k, branch in enumerate(batch):
            numbers = []
            try:
                rows = answer[f"b{k}"]["nodes"]
                if not isinstance(rows, list) or answer[f"b{k}"]["totalCount"] != len(rows):
                    raise ValueError
                for row in rows:
                    if type(row["number"]) is not int or row["state"] not in ("OPEN", "MERGED"):
                        raise TypeError
                    merged = {"merged_at": row["mergedAt"], "base": {"ref": row["baseRefName"]}}
                    if row["state"] == "OPEN" or (cutoff is not None and merged_into_main(merged, cutoff)):
                        numbers.append(row["number"])
            except (KeyError, TypeError, ValueError, AttributeError):
                raise Failure(f"GitHub's GraphQL API did not list the pull requests of {shown(branch)}") from None
            if numbers:
                found[branch] = sorted(numbers)
    return found


class Lookup:
    """One pool's candidates, in the order the script would suggest them, whose claim branches it looks up BATCH at a
    time, as far as it needs free ones (--lookup). *key* names the field that is a candidate's claim_target. *held*
    gets, by node id, the pull requests that take each candidate found taken; free holds the others found so far,
    checked counts the candidates looked up, and requests the requests that took."""

    def __init__(self, repository: str, candidates: list[dict], key: str, since: str | None, token: str | None,
                 held: dict[str, list[int]]) -> None:
        self.repository, self.candidates, self.key, self.since, self.token = repository, candidates, key, since, token
        self.held = held
        self.free: list[dict] = []
        self.checked = 0
        self.requests = 0

    def first(self, count: int) -> list[dict]:
        """The first *count* free candidates, or every one there is when fewer, looking up those still unknown."""
        while len(self.free) < count and self.checked < len(self.candidates):
            batch = self.candidates[self.checked:self.checked + BATCH]
            branches = [claim_branch(item[self.key]) for item in batch]
            claims = branch_claims(self.repository, branches, self.since, self.token)
            self.requests += 1
            for item, branch in zip(batch, branches):
                if branch in claims:
                    self.held[item["node_id"]] = claims[branch]
                else:
                    self.free.append(item)
            self.checked += len(batch)
        return self.free[:count]


def recent_claims(repository: str, token: str | None,
                  branches: dict[str, str]) -> tuple[list[dict], dict[str, list[int]]]:
    """The pull requests among the PER_PAGE created last, open or merged into MAIN, that come from one of *branches*,
    claim branches each mapped to the node id of its task or node: as rows recent_work reads, and their numbers by node
    id. --lookup's allocation replays them in place of every claiming pull request since tasks.json's commit."""
    owner, _, name = repository.partition("/")
    query = ("query($owner: String!, $name: String!) { repository(owner: $owner, name: $name) { "
             "pullRequests(states: [OPEN, MERGED], orderBy: {field: CREATED_AT, direction: DESC}, "
             f"first: {PER_PAGE}) {{ nodes {{ number state headRefName baseRefName createdAt }} }} }} }}")
    found = graphql(query, {"owner": owner, "name": name}, token, "the newest pull requests")
    rows: list[dict] = []
    held: dict[str, list[int]] = {}
    try:
        for node in found["pullRequests"]["nodes"]:
            if type(node["number"]) is not int or node["state"] not in ("OPEN", "MERGED"):
                raise TypeError
            target = branches.get(node["headRefName"])
            if target is None or (node["state"] == "MERGED" and node["baseRefName"] != MAIN):
                continue
            rows.append({"number": node["number"], "created_at": node["createdAt"]})
            held.setdefault(target, []).append(node["number"])
    except (KeyError, TypeError, AttributeError):
        raise Failure("GitHub's GraphQL API did not list the newest pull requests") from None
    return rows, held


def load_claims(source: str) -> tuple[dict[str, list[int]], dict[str, list[int]]]:
    """What a saved --json report of a run without --lookup lists as taken: the pull requests that take each task, by
    node id and, when a row gives one, by article id (taken_by), and those that take each node to expand, by node id
    (graph.taken_by). These are the claims that --lookup cannot find by a branch. A report that --lookup wrote lists
    only the tasks it looked up, and is refused."""
    try:
        data = request(source) if re.match(r"https?://", source) else Path(source).read_bytes()
        report = json.loads(data)
    except OSError as error:
        raise Failure(f"{source}: {error.strerror or error}") from None
    except ValueError:
        raise Failure(f"{source} is not JSON") from None
    if not isinstance(report, dict) or "taken_by" not in report or "lookup" in report:
        raise Failure(f"{source} is not the --json report of a run of this script without --lookup")

    def rows(value: object, what: str) -> dict[str, list[int]]:
        if not isinstance(value, list) or not all(
                isinstance(row, dict) and isinstance(row.get("node_id"), str)
                and isinstance(row.get("pull_requests"), list) and row["pull_requests"]
                and all(type(number) is int and number > 0 for number in row["pull_requests"]) for row in value):
            raise Failure(f"{source}: its {what} is not a list of node ids with the pull requests that take them")
        found: dict[str, list[int]] = {}
        for row in value:
            for key in (row["node_id"], row.get("article_id")):
                if isinstance(key, str) and key:
                    found[key] = sorted(set(found.get(key, [])) | set(row["pull_requests"]))
        return found

    graph = report.get("graph", {})
    return (rows(report["taken_by"], "taken_by"),
            rows(graph.get("taken_by", []) if isinstance(graph, dict) else None, "graph.taken_by"))


def claimed(body: str) -> tuple[list[str], list[str]]:
    """The article ids that the `Tasks:` lines of *body* name, and the node ids that its `Nodes:` lines name, separated
    by commas, each without the spaces and one pair of backticks around it: each list in order, without repeats."""
    body = body.replace("\r\n", "\n").replace("\r", "\n")
    ids = list(dict.fromkeys(match.group(0).lower() for line in TASKS_LINE.finditer(body)
                             for match in ARTICLE_ID.finditer(line.group(1))))
    nodes: list[str] = []
    for line in NODES_LINE.finditer(body):
        for text in line.group(1).split(","):
            text = text.strip()
            if len(text) > 1 and text[0] == text[-1] == "`":
                text = text[1:-1].strip()
            if text and text not in nodes:
                nodes.append(text)
    return ids, nodes


def branch_problem(body: str, branch: str) -> tuple[str, str] | None:
    """What the rule of claim branches (docs/contributing/picking-work.md, Claim the work you start) says of a pull
    request whose description is *body* and whose branch is *branch*: a level, warning or notice, and a message; None
    when it has nothing to say. A description that names one node on its `Nodes:` lines claims that node, and one that
    names no node and one article id on its `Tasks:` lines claims that task: the pull request should come from that
    claim's branch. One that names several claims none of them by a branch, which --lookup sees only through
    --saved-claims; one that names none should not come from a claim branch."""
    ids, nodes = claimed(body)
    target = nodes[0] if len(nodes) == 1 else ids[0] if not nodes and len(ids) == 1 else None
    if target is not None:
        expected = claim_branch(target)
        if branch == expected:
            return None
        return ("warning", f"this pull request claims {target}, so it should come from the branch {expected}, not "
                           f"{branch}: next_task.py --lookup finds a claim by its branch alone")
    if ids or nodes:
        what = f"{len(nodes)} nodes" if nodes else f"{len(ids)} tasks"
        return ("notice", f"this pull request claims {what}: a branch names one claim, so next_task.py --lookup sees "
                          "these only through --saved-claims")
    if branch.startswith(CLAIM):
        return ("warning", f"this pull request comes from the claim branch {branch} but names no task on a Tasks: line "
                           "or node on a Nodes: line")
    return None


def check_branch(source: str) -> int:
    """--branch-check: what branch_problem says of the pull request that the file *source* holds, a GitHub
    pull_request event or an object with its body and branch, as a workflow command when it runs in GitHub Actions. It
    only advises: it fails only when it cannot read the pull request."""
    try:
        data = json.loads(Path(source).read_bytes())
        pull = data["pull_request"] if isinstance(data, dict) and "pull_request" in data else data
        body = pull.get("body") or ""
        branch = (pull.get("head") or {}).get("ref") if "head" in pull else pull.get("branch")
        if not isinstance(body, str) or not isinstance(branch, str) or not branch:
            raise ValueError
    except (OSError, ValueError, AttributeError, TypeError, KeyError):
        print(f"error: {shown(source)} holds no pull request with its body and branch", file=sys.stderr)
        return 1
    found = branch_problem(body, branch)
    if found is None:
        print(f"{shown(branch)}: nothing to say")
        return 0
    level, message = found
    # shown() escapes line breaks, which would end a workflow command; a % would start one of its escapes.
    text = shown(message)
    print(f"::{level} title=Claim branch::{text.replace('%', '%25')}" if os.environ.get("GITHUB_ACTIONS") == "true"
          else f"{level}: {text}")
    return 0


def shown(value: object) -> str:
    """*value* as text that cannot steer a terminal: each character that is not printable, such as ESC, BEL or a line
    end, is written as its escape (`\\x1b`, `\\x07`, `\\n`)."""
    return "".join(c if c.isprintable() else c.encode("unicode_escape").decode("ascii") for c in str(value))


def ordered(items: list[dict], priorities: dict | None = None) -> list[dict]:
    """The statements still to write first, then the proofs; among each, by priority, highest first, then in
    tasks.json's order."""
    return sorted(items, key=lambda item: (item.get("phase") != "statement", -priority(item, priorities)))


def domain(text: str) -> str:
    """A --domain: an area's name (see area_name)."""
    if not area_name(text):
        raise argparse.ArgumentTypeError("expected a node id or the start of one, such as Biology or "
                                         "Biology/population-genetics")
    return text


def within(node_id: str, domains: list[str]) -> bool:
    """Whether *node_id* is one of *domains* or under one: its first parts are the parts of a domain, compared without
    regard to case. With no domains, every node id is."""
    parts = node_id.casefold().split("/")
    return not domains or any(parts[:len(names)] == names for names in (name.casefold().split("/") for name in domains))


# The feedback balance: each formalization claim adds FORMALIZATION_UNIT, each graph claim subtracts GRAPH_UNIT,
# and every update is clamped to [-FEEDBACK_BOUND, FEEDBACK_BOUND]. 3:1 targets 1/4 graph work.
FORMALIZATION_UNIT = 1
GRAPH_UNIT = 3
FEEDBACK_BOUND = 45


def clamped(balance: int) -> int:
    return max(-FEEDBACK_BOUND, min(FEEDBACK_BOUND, balance))


def recent_work(pulls: list[dict], formal_prs: set[int], graph_prs: set[int], since: str) -> dict:
    """Replay the claiming PRs created since the inventory as a clamped feedback balance, one unit per PR.

    The caller picks the PRs (those taking a selected task or node) and their categories (graph when taking any
    expansion node in the whole graph). Each PR counts once, in order of creation instant and then PR number,
    and bulk mentions in one PR are still one unit. Older holds still exclude
    tasks but do not enter the balance. Starting at 0, a formalization PR adds 1 and a graph PR subtracts 3, and
    EACH update is clamped to [-45, 45]; clamping only the final totals would let an old surplus drive future
    selections. The full counts since the cutoff are diagnostics only.
    """
    cutoff = moment(since)
    recent: dict[int, tuple[datetime, str]] = {}
    for pull in pulls:
        number = pull["number"]
        if number not in formal_prs and number not in graph_prs:
            continue
        try:
            created = moment(pull["created_at"])
            if created.tzinfo is None:
                raise ValueError
        except (KeyError, TypeError, ValueError, AttributeError):
            raise Failure("a claiming pull request has no valid created_at for task allocation") from None
        # A PR listed twice counts once, at its earliest valid creation instant.
        if number not in recent or created < recent[number][0]:
            recent[number] = (created, "graph" if number in graph_prs else "formalization")
    recent = {number: row for number, row in recent.items() if row[0] >= cutoff}
    balance = 0
    for number in sorted(recent, key=lambda number: (recent[number][0], number)):
        balance = clamped(balance - GRAPH_UNIT if recent[number][1] == "graph" else balance + FORMALIZATION_UNIT)
    kinds = [kind for _, kind in recent.values()]
    return {"balance": balance, "formalization": kinds.count("formalization"), "graph": kinds.count("graph")}


def allocate(balance: int, formalization_free: bool, graph_free: bool) -> dict:
    """Feedback toward 1/4 graph work from the clamped chronological balance: graph when it is at least 0."""
    if isinstance(balance, bool) or not isinstance(balance, int) or clamped(balance) != balance:
        raise ValueError(f"the feedback balance must be a whole number in [-{FEEDBACK_BOUND}, {FEEDBACK_BOUND}]")
    preferred = "graph" if balance >= 0 else "formalization"
    available = {"formalization": formalization_free, "graph": graph_free}
    other = "formalization" if preferred == "graph" else "graph"
    chosen = preferred if available[preferred] else other if available[other] else None
    reason = "share" if chosen == preferred else f"{preferred}_pool_empty" if chosen else "no_free_tasks"
    return {"graph_share": {"numerator": 1, "denominator": 4},
            "feedback": {"balance": balance, "bound": FEEDBACK_BOUND, "formalization_unit": FORMALIZATION_UNIT,
                         "graph_unit": -GRAPH_UNIT},
            "preferred_type": preferred, "next_type": chosen, "reason": reason}


def gh_token() -> str | None:
    """Use only the existing github.com login, if gh is installed and signed in."""
    try:
        result = subprocess.run(["gh", "auth", "token", "--hostname", "github.com"],
                                stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                text=True, timeout=5, check=True)
    except (OSError, subprocess.SubprocessError, ValueError):
        return None
    token = result.stdout.strip()
    return token if re.fullmatch(r"[A-Za-z0-9_]+", token) else None


def github_token(use_gh_login: bool = False) -> str | None:
    return os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN") or (gh_token() if use_gh_login else None)


def review_data(query: str, variables: dict, token: str, received: dict | None = None) -> dict:
    """Read review data without accepting a partial GraphQL answer."""
    try:
        answer = json.loads(request(GRAPHQL, token, data=json.dumps({"query": query, "variables": variables}).encode(),
                                    received=received))
    except ValueError:
        return {}
    if not isinstance(answer, dict):
        return {}
    errors = answer.get("errors")
    if isinstance(errors, list) and any(isinstance(error, dict) and error.get("type") in (
            "RATE_LIMITED", "FORBIDDEN", "UNAUTHORIZED", "RESOURCE_LIMITS_EXCEEDED") for error in errors):
        raise Failure("GitHub refused the review lookup or reported an API limit")
    if errors or not isinstance(answer.get("data"), dict):
        return {}
    return answer["data"]


def reviewer_login(token: str) -> str | None:
    """Verify an upstream role and a credential scope that permits review; do not try writing to find out."""
    owner, name = REPOSITORY.split("/", 1)
    query = ("query($owner: String!, $name: String!) { viewer { login } "
             "repository(owner: $owner, name: $name) { nameWithOwner viewerPermission } }")
    headers: dict[str, str] = {}
    data = review_data(query, {"owner": owner, "name": name}, token, headers)
    viewer, repo = data.get("viewer"), data.get("repository")
    if not isinstance(viewer, dict) or not isinstance(repo, dict):
        return None
    login, permission = viewer.get("login"), repo.get("viewerPermission")
    scopes = {scope.strip() for scope in headers.get("x-oauth-scopes", "").split(",")}
    if (isinstance(login, str) and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9-]{0,38}", login)
            and repo.get("nameWithOwner") == REPOSITORY and permission in ("WRITE", "MAINTAIN", "ADMIN")
            and scopes & {"repo", "public_repo"}):
        return login
    return None


def review_candidate(pr: dict, login: str) -> dict | None:
    """Accept only ready, apparently unclaimed upstream PRs with a known head."""
    try:
        number, head, author = pr["number"], pr["headRefOid"], pr["author"]["login"]
        comments, prior_reviews = pr["comments"], pr["reviews"]["totalCount"]
        if (type(number) is not int or number <= 0 or not isinstance(head, str)
                or not re.fullmatch(r"[0-9a-f]{40}", head) or not isinstance(author, str) or not author
                or author.casefold() == login.casefold() or pr["viewerDidAuthor"] is not False
                or pr["repository"]["nameWithOwner"] != REPOSITORY or pr["baseRefName"] != MAIN or pr["state"] != "OPEN"
                or pr["isDraft"] is not False or pr["mergeQueueEntry"] is not None
                or pr["reviewDecision"] not in (None, "REVIEW_REQUIRED")
                or type(prior_reviews) is not int or prior_reviews != 0
                or comments["pageInfo"]["hasNextPage"] is not False or not isinstance(comments["nodes"], list)
                or any(comment["author"]["login"] != author for comment in comments["nodes"])
                or not isinstance(pr["title"], str)):
            return None
    except (KeyError, TypeError):
        return None
    return {"phase": "review", "number": number, "title": pr["title"], "head": head,
            "url": f"https://github.com/{REPOSITORY}/pull/{number}"}


def review_candidates(login: str, token: str, count: int) -> list[dict]:
    """A bounded shortlist, not a reservation; atlas-review-pr checks each PR before claiming it."""
    query = ("query($query: String!, $first: Int!, $after: String) { "
             "search(query: $query, type: ISSUE, first: $first, after: $after) { "
             "pageInfo { hasNextPage endCursor } "
             "nodes { ... on PullRequest { number title state isDraft viewerDidAuthor headRefOid baseRefName "
             "author { login } repository { nameWithOwner } mergeQueueEntry { id } reviewDecision "
             "reviews(first: 1) { totalCount } "
             "comments(first: 10) { pageInfo { hasNextPage } nodes { author { login } } } } } } }")
    terms = f"repo:{REPOSITORY} is:pr is:open base:{MAIN} draft:false review:none -author:{login} sort:created-asc"
    first = min(50, max(20, count * 3))
    found: dict[int, dict] = {}
    cursor = None
    seen: set[str] = set()
    for _ in range(3):
        search = review_data(query, {"query": terms, "first": first, "after": cursor}, token).get("search")
        try:
            nodes = search["nodes"]
            more, cursor = search["pageInfo"]["hasNextPage"], search["pageInfo"]["endCursor"]
            if not isinstance(nodes, list) or not isinstance(more, bool):
                return []
            if more and (not nodes or not isinstance(cursor, str) or not cursor or cursor in seen):
                return []
        except (KeyError, TypeError):
            return []
        for pr in nodes:
            if candidate := review_candidate(pr, login):
                found.setdefault(candidate["number"], candidate)
                if len(found) == count:
                    return list(found.values())
        if not more:
            break
        seen.add(cursor)
    return list(found.values())


GIT = "/usr/bin/git"
# git's whole environment: a fixed PATH, no system or user configuration, no replacement objects or grafts. Nothing
# from the caller's environment reaches it.
GIT_ENV = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": "/dev/null",
           "GIT_NO_REPLACE_OBJECTS": "1", "GIT_GRAFT_FILE": "/dev/null"}


def git(*args: str) -> subprocess.CompletedProcess | None:
    """git run in the checkout this script is in, its output captured; None when git cannot be run."""
    try:
        return subprocess.run([GIT, "-c", "core.useReplaceRefs=false", "-C", str(CHECKOUT), *args],
                              env=dict(GIT_ENV), stdin=subprocess.DEVNULL, capture_output=True, text=True,
                              timeout=120, check=False)
    except (OSError, subprocess.SubprocessError):
        return None


def git_value(*args: str) -> str | None:
    """git's output in the checkout, stripped, when it succeeds."""
    done = git(*args)
    return done.stdout.strip() if done is not None and done.returncode == 0 else None


def utc_now() -> datetime:
    """The time now, in UTC."""
    return datetime.now(timezone.utc)


def default_sources() -> tuple[str, str, str | None]:
    """The task lists read without --tasks: the work snapshot committed in this checkout, else the copies the site
    publishes, with a note saying so. A snapshot file or folder that is a symbolic link is not followed: it could
    lead out of the checkout, so the site's copies are read instead, with a note."""
    snapshot = (SNAPSHOT_TASKS, SNAPSHOT_GRAPH)
    linked = [path for path in snapshot if path.is_symlink() or path.parent.is_symlink()]
    if linked:
        return TASKS, GRAPH_TASKS, (f"the work snapshot's {linked[0].name} is a symbolic link or in one, which this "
                                    f"script does not follow, so the copies {SITE} publishes are read")
    if SNAPSHOT_TASKS.is_file():
        return str(SNAPSHOT_TASKS), str(SNAPSHOT_GRAPH), None
    return TASKS, GRAPH_TASKS, (f"this checkout has no work snapshot ({SNAPSHOT_NAME}), so the copies {SITE} "
                                "publishes are read")


def graph_source(tasks_source: str) -> str:
    """The nodes to expand that go with a task list given by --tasks: the graph snapshot beside a task snapshot file,
    else the site's copy."""
    path = Path(tasks_source)
    if not re.match(r"https?://", tasks_source) and path.name == SNAPSHOT_TASKS.name:
        beside = path.with_name(SNAPSHOT_GRAPH.name)
        if beside.is_file():
            return str(beside)
    return GRAPH_TASKS


def freshness(tasks: dict, now: datetime) -> tuple[dict, list[str], str | None]:
    """What this checkout's HEAD says of the task list: a report, the notes to print, and why --strict refuses the
    list (None when it accepts it). A snapshot records the trees it was computed from; when one differs from HEAD's,
    a note gives the commits between, which is expected after a cut (pull requests merged since the list's commit are
    skipped as usual). --strict refuses a list whose commit is not an ancestor of HEAD, or that was built (for a list
    without a built time, committed) more than STRICT_AGE ago."""
    header = tasks.get("snapshot") if isinstance(tasks.get("snapshot"), dict) else {}
    commit = tasks.get("commit") if isinstance(tasks.get("commit"), str) else None
    head = git_value("rev-parse", "--verify", "-q", "HEAD^{commit}")
    report: dict = {"commit": commit, "head": head, "ancestor": None, "behind": None, "changed": []}
    notes: list[str] = []
    if head and commit and re.fullmatch(r"[0-9a-f]{40}", commit):
        done = git("merge-base", "--is-ancestor", commit, head)
        report["ancestor"] = done is not None and done.returncode == 0
        if report["ancestor"]:
            behind = git_value("rev-list", "--count", f"{commit}..{head}")
            report["behind"] = int(behind) if behind and behind.isdigit() else None
    if header:
        # Each recorded part, by name, and its path in the checkout.
        recorded = {"graph": (header.get("graph_tree"), VAULT), "autoform": (header.get("autoform_tree"), "autoform")}
        lean = header.get("lean_tree")
        recorded.update({part: (lean.get(part), part) for part in LEAN_PARTS} if isinstance(lean, dict) else {})
        report["changed"] = [part for part, (value, path) in recorded.items()
                             if not head or value != git_value("rev-parse", "-q", "--verify", f"HEAD:{path}")]
        if report["changed"]:
            behind = report["behind"]
            notes.append(f"the work snapshot comes from {shown((commit or '')[:12]) or 'an unrecorded commit'}"
                         + (f", {behind} commits before HEAD" if behind is not None else ", not an ancestor of HEAD"
                            if report["ancestor"] is False else "")
                         + f"; since then {', '.join(map(shown, report['changed']))} changed. Pull requests merged "
                           "since its commit are skipped as usual.")
    refusal = None
    if report["ancestor"] is not True:
        refusal = (f"the task list's commit {shown((commit or '')[:12]) or '(none)'} is not an ancestor of this "
                   "checkout's HEAD: fetch main, or pass the list of the commit you work on")
    else:
        built = header.get("built_at") or tasks.get("commit_date")
        try:
            when = moment(built) if isinstance(built, str) else None
        except ValueError:
            when = None
        if when is None or when.tzinfo is None or now - when > STRICT_AGE:
            refusal = (f"the task list was built {shown(built) if built else 'at an unrecorded time'}, more than "
                       f"{int(STRICT_AGE.total_seconds() // 3600)} hours ago")
    return report, notes, refusal


def positive(text: str) -> int:
    if not text.isdigit() or int(text) < 1:
        raise argparse.ArgumentTypeError("expected a positive whole number")
    return int(text)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("-n", "--count", type=positive, default=5, help="how many tasks to print (default 5)")
    parser.add_argument("--json", action="store_true", help="print JSON for agents")
    parser.add_argument("--use-gh-login", action="store_true",
                        help="read the token of your local github.com gh login (gh auth token) when GH_TOKEN and "
                             "GITHUB_TOKEN are unset; it is sent only to api.github.com")
    # --t is named as well: it abbreviated --tasks until --type also began with it.
    parser.add_argument("--tasks", "--t", metavar="FILE_OR_URL",
                        help=f"the task list, as `autoform work list --json` writes it or as a work snapshot (default "
                             f"{SNAPSHOT_NAME} in the checkout this script is in, else {TASKS})")
    parser.add_argument("--graph-tasks", metavar="FILE_OR_URL",
                        help="the nodes still to expand, from the same commit as the task list (default the snapshot "
                             f"beside a task snapshot, else {GRAPH_TASKS})")
    parser.add_argument("--strict", action="store_true",
                        help="stop when the task list's commit is not an ancestor of this checkout's HEAD, or when it "
                             f"was built more than {int(STRICT_AGE.total_seconds() // 3600)} hours ago")
    parser.add_argument("--priorities", metavar="FILE_OR_URL",
                        help=f"the priorities of the graph's areas (default {VAULT}/priorities.json in the checkout "
                             "this script is in, if there is one; without it all tasks have the same priority)")
    parser.add_argument("--repo", default=REPOSITORY, metavar="OWNER/NAME",
                        help=f"the repository whose pull requests take tasks (default {REPOSITORY})")
    # --g, --gr, --gra and --grap are named as well: they abbreviated --graph until --graph-tasks also began so.
    parser.add_argument("--graph", "--g", "--gr", "--gra", "--grap", action="store_true",
                        help="compatibility spelling of --type all (the default Atlas allocation)")
    parser.add_argument("--domain", action="append", type=domain, default=[], metavar="NODE_ID_START",
                        help="print only the tasks and nodes whose node id is this or starts with it and a slash, "
                             "such as Biology or Biology/population-genetics, without regard to case; give it more "
                             "than once for several")
    parser.add_argument("--active-review", type=positive, metavar="PR",
                        help="the review this agent holds; pick authoring work while waiting after the first verdict")
    parser.add_argument("--type", choices=("statement", "proof", "formalization", "graph", "author", "all"),
                        help="select assigned authoring work; author keeps the graph/formalization allocation "
                             "without looking for a review; all is the default Atlas allocation")
    parser.add_argument("--lookup", action="store_true",
                        help="find the tasks that pull requests take by looking up the candidates' claim branches, as "
                             "far as the suggestions need, rather than by reading every pull request (needs a token)")
    parser.add_argument("--saved-claims", metavar="FILE_OR_URL",
                        help="with --lookup, also count as taken what a saved --json report of a run without --lookup "
                             "lists as taken: the claims that come from no claim branch")
    parser.add_argument("--branch-check", metavar="FILE",
                        help="only say whether the pull request in FILE (a GitHub pull_request event, or an object "
                             "with its body and branch) comes from the claim branch its description names")
    args = parser.parse_args(argv)
    if args.branch_check is not None:
        return check_branch(args.branch_check)
    if args.saved_claims is not None and not args.lookup:
        parser.error("--saved-claims goes with --lookup")
    if args.graph and args.type not in (None, "all"):
        parser.error(f"--graph uses the automatic allocation, as --type all does, so it does not go with "
                     f"--type {args.type}")
    # GitHub compares owner and repository names without regard to case: any spelling of this repository is it.
    canonical = args.repo.casefold() == REPOSITORY.casefold()
    if canonical:
        args.repo = REPOSITORY
    kind = args.type or ("all" if args.graph or canonical else "formalization")
    with_graph = kind in ("graph", "author", "all")
    if with_graph and not canonical:
        # The graph is this repository's, so its pull requests are the ones that take its nodes.
        parser.error(f"{'--graph' if args.graph else '--type ' + kind} lists this repository's graph, so it reads this "
                     "repository's pull requests, not --repo")
    narrowed = bool(args.domain) or args.type is not None
    domains: list[str] = []
    for name in args.domain:
        if all(name.casefold() != other.casefold() for other in domains):
            domains.append(name)
    phases = {"statement": ("statement",), "proof": ("proof",), "graph": ()}.get(kind, ("statement", "proof"))
    token = github_token(args.use_gh_login)
    source = args.priorities if args.priorities is not None else str(PRIORITIES) if PRIORITIES.is_file() else None
    try:
        if kind == "all" and args.active_review is None and token:
            try:
                login = reviewer_login(token)
                reviews = review_candidates(login, token, args.count) if login else []
            except TemporaryFailure:
                # Optional review discovery must not stop authoring on a transient GitHub server error.
                reviews = []
            if reviews:
                if args.json:
                    print(json.dumps({"allocation": {"next_type": "review", "reason": "review_first"},
                                      "viewer_login": login, "next": reviews}, indent=2))
                else:
                    print(f"Next: review as {login}. Check and claim one PR with atlas-review-pr.")
                    for pr in reviews:
                        print(f"\nPR #{pr['number']}: {shown(pr['title'])}\n  {pr['url']}")
                    print("\nAfter your first verdict, pass --active-review PR to pick authoring work while waiting.")
                return 0
        if args.tasks is None:
            args.tasks, graph_default, default_note = default_sources()
        else:
            graph_default, default_note = graph_source(args.tasks), None
        if default_note:
            print(f"note: {default_note}", file=sys.stderr)
        tasks = load_tasks(args.tasks)
        graph_tasks = args.graph_tasks or graph_default
        graph = load_graph(tasks, graph_tasks) if with_graph else []
        fresh = None
        if "snapshot" in tasks or args.strict:
            fresh, notes, refusal = freshness(tasks, utc_now())
            for note in notes:
                print(f"note: {note}", file=sys.stderr)
            if args.strict and refusal:
                raise Failure(f"--strict: {refusal}")
        priorities = None if source is None else load_priorities(source)
        if args.lookup and not token:
            raise Failure(f"--lookup asks GitHub's GraphQL API, which needs a token: {TOKEN_HELP}")
        claims, graph_claims = load_claims(args.saved_claims) if args.saved_claims is not None else ({}, {})
        pulls = [] if args.lookup else pull_requests(args.repo, tasks.get("commit_date"), token)
    except Failure as failure:
        print(f"error: {shown(failure)}", file=sys.stderr)
        return 1

    def kept(item: dict) -> bool:
        return item["phase"] in phases and within(item["node_id"], domains)

    picked = [item for item in tasks["items"] if kept(item)]
    graph_picked = [item for item in graph if within(item["node_id"], domains)]
    by_priority = ordered(tasks["items"], priorities)
    graph_by_priority = sorted(graph, key=lambda item: -priority(item, priorities))
    lookups: tuple[Lookup, Lookup] | None = None
    requests = 0
    try:
        if args.lookup:
            # Only candidates are looked up, as far as the suggestions need; what --saved-claims names is taken.
            held = {item["node_id"]: claims.get(item["node_id"]) or claims[item["article_id"]]
                    for item in tasks["items"] if item["node_id"] in claims or item["article_id"] in claims}
            graph_held = {item["node_id"]: graph_claims[item["node_id"]] for item in graph
                          if item["node_id"] in graph_claims}
            lookups = (Lookup(args.repo, [item for item in by_priority if kept(item) and item["node_id"] not in held],
                              "article_id", tasks.get("commit_date"), token, held),
                       Lookup(args.repo, [item for item in graph_by_priority
                                          if within(item["node_id"], domains) and item["node_id"] not in graph_held],
                              "node_id", tasks.get("commit_date"), token, graph_held))
            # Automatic allocation needs only to know whether each pool has a free task.
            wanted = 1 if kind in ("all", "author") else args.count
            picked_free, graph_picked_free = lookups[0].first(wanted), lookups[1].first(wanted)
            free, graph_free = lookups[0].free, lookups[1].free
        else:
            # Every task and every node is matched, whatever --domain and --type keep: they only narrow what is
            # printed.
            held = taken(tasks["items"], pulls)
            free = [item for item in by_priority if item["node_id"] not in held]
            picked_free = [item for item in free if kept(item)]
            graph_held = graph_taken(graph, pulls) if graph else {}
            graph_free = [item for item in graph_by_priority if item["node_id"] not in graph_held]
            graph_picked_free = [item for item in graph_free if within(item["node_id"], domains)]
        allocation = None
        if kind in ("all", "author"):
            claimers, graph_claimers = held, graph_held
            if args.lookup:
                # The claim branches of the newest pull requests stand in for every claiming PR since the cutoff.
                branches = {claim_branch(item["article_id"]): item["node_id"] for item in tasks["items"]}
                graph_branches = {claim_branch(item["node_id"]): item["node_id"] for item in graph}
                pulls, recent = recent_claims(args.repo, token, branches | graph_branches)
                requests += 1
                graph_ids = set(graph_branches.values())
                claimers = {node_id: numbers for node_id, numbers in recent.items() if node_id not in graph_ids}
                graph_claimers = {node_id: numbers for node_id, numbers in recent.items() if node_id in graph_ids}
            # --domain narrows which claiming PRs form the cohort; a PR's category is global: graph when it takes any
            # expansion node anywhere in the complete graph, even one outside the selected domains.
            cohort = ({number for item in picked for number in claimers.get(item["node_id"], [])}
                      | {number for item in graph_picked for number in graph_claimers.get(item["node_id"], [])})
            graph_anywhere = {number for numbers in graph_claimers.values() for number in numbers}
            graph_prs = cohort & graph_anywhere
            formal_prs = cohort - graph_anywhere
            counts = recent_work(pulls, formal_prs, graph_prs, tasks["commit_date"])
            allocation = allocate(counts["balance"], bool(picked_free), bool(graph_picked_free))
            # Diagnostics: every claiming PR since the cutoff, one unit each; the balance alone decides.
            allocation["recent_work"] = {"formalization": counts["formalization"], "graph": counts["graph"]}
            allocation["recent_work_prs"] = counts["formalization"] + counts["graph"]
            allocation["since"] = tasks["commit_date"]
            if lookups is not None:
                if allocation["next_type"] == "formalization":
                    picked_free = lookups[0].first(args.count)
                if allocation["next_type"] == "graph":
                    graph_picked_free = lookups[1].first(args.count)
    except Failure as failure:
        print(f"error: {shown(failure)}", file=sys.stderr)
        return 1
    if lookups is not None:
        requests += lookups[0].requests + lookups[1].requests
    chosen = [dict(item, claim_target=item["article_id"]) for item in picked_free[:args.count]]
    graph_chosen = graph_picked_free[:args.count]
    if allocation is not None:
        if allocation["next_type"] != "formalization":
            chosen = []
        if allocation["next_type"] != "graph":
            graph_chosen = []
    # One dispatch field for both kinds of work. Never expose off-category alternatives in automatic mode.
    dispatch = [dict(row, claim_branch=claim_branch(row["claim_target"]))
                for row in chosen + [dict(item, phase="graph", claim_target=item["node_id"]) for item in graph_chosen]]
    if args.json:
        report = {
            "tasks": args.tasks, "commit": tasks.get("commit"), "commit_date": tasks.get("commit_date"),
            "priorities": source, "ready": len(tasks["items"]),
            "taken": len(held), "free": len(free), "next": dispatch,
            "priority": {item["node_id"]: priority(item, priorities) for item in dispatch},
            "taken_by": [{"node_id": node_id, "pull_requests": numbers} for node_id, numbers in held.items()],
        }
        if narrowed:
            report["selection"] = {
                "domains": domains, "type": kind or "formalization", "ready": len(picked),
                "taken": sum(item["node_id"] in held for item in picked), "free": len(picked_free),
            }
        if with_graph:
            report["graph"] = {
                "to_expand": len(graph), "taken": len(graph_held), "free": len(graph_free),
                "next": [dict(item, priority=priority(item, priorities), claim_branch=claim_branch(item["node_id"]))
                         for item in graph_chosen],
                "taken_by": [{"node_id": node_id, "pull_requests": numbers}
                             for node_id, numbers in graph_held.items()],
            }
            if narrowed:
                report["graph"]["selection"] = {
                    "to_expand": len(graph_picked),
                    "taken": sum(item["node_id"] in graph_held for item in graph_picked),
                    "free": len(graph_picked_free),
                }
        if allocation is not None:
            report["allocation"] = allocation
        if lookups is not None:
            report["lookup"] = {"tasks": lookups[0].checked, "nodes": lookups[1].checked, "requests": requests,
                                "saved_claims": args.saved_claims}
        if "snapshot" in tasks:
            report["snapshot"] = {"graph_tasks": graph_tasks if with_graph else None,
                                  "built_at": tasks["snapshot"].get("built_at"), **(fresh or {})}
        print(json.dumps(report, indent=2))  # ASCII only, so no character of the list reaches the terminal unescaped.
        return 0
    # The list comes from a download or a file: its fields are shown escaped.
    commit = shown((tasks.get("commit") or "")[:12]) or "an unrecorded commit"
    if lookups is not None:
        print(f"{len(tasks['items'])} ready tasks at {commit}; looked up the claim branches of {lookups[0].checked} of "
              f"them and of {lookups[1].checked} nodes to expand, in {requests} requests"
              + (f", with the claims of {shown(args.saved_claims)}" if args.saved_claims is not None else "")
              + f": {len(held)} tasks taken, {len(free)} free.")
    else:
        print(f"{len(tasks['items'])} ready tasks at {commit}; pull requests take {len(held)} of them, so {len(free)} "
              "are free.")
    under = f" under {', '.join(map(shown, domains))}" if domains else ""
    if narrowed and kind != "graph" and lookups is None:
        what = {"statement": "statements to write", "proof": "proofs"}.get(kind, "tasks")
        print(f"Selected the {what}{under}: {len(picked)} ready; pull requests take "
              f"{sum(item['node_id'] in held for item in picked)} of them, so {len(picked_free)} are free.")
    if not tasks.get("commit_date"):
        print("This task list records no commit date, so pull requests merged since it was computed are not read.")
    print(f"Priorities from {shown(source)}." if source is not None else
          "No priorities, so all tasks have the same priority.")
    if allocation is not None:
        counts = allocation["recent_work"]
        print(f"Allocation targets 1/4 graph work: {counts['formalization']} formalization and {counts['graph']} "
              f"graph claiming PRs since {shown(allocation['since'])} give a feedback balance of "
              f"{allocation['feedback']['balance']} (bounded to +/-{FEEDBACK_BOUND}; graph when at least 0). "
              f"Next: {allocation['next_type'] or 'no free work'}.")
        if allocation["reason"].endswith("_pool_empty"):
            print(f"No free {allocation['preferred_type']} work; using {allocation['next_type']} instead.")
    for item in chosen:
        print(f"\n{shown(item['phase'])}: {shown(item.get('title'))}\n  article id   {shown(item['article_id'])}\n"
              f"  node         {shown(item['node_id'])}\n  Lean         {shown(', '.join(declarations(item)) or '-')}\n"
              f"  article      {shown(item.get('article_path'))}\n  priority     {shown(priority(item, priorities))}\n"
              f"  claim branch {shown(claim_branch(item['article_id']))}")
    if chosen:
        print("\nTo take one, open a draft pull request from its claim branch that names its article id "
              "(docs/contributing/picking-work.md, Picking a task).")
    if with_graph:
        if lookups is not None:
            print(f"\n{len(graph)} nodes to expand; {len(graph_held)} taken, {len(graph_free)} free.")
        else:
            print(f"\n{len(graph)} nodes to expand; pull requests take {len(graph_held)} of them, so {len(graph_free)} "
                  "are free.")
        if narrowed and lookups is None:
            print(f"Selected the nodes{under}: {len(graph_picked)} to expand; pull requests take "
                  f"{sum(item['node_id'] in graph_held for item in graph_picked)} of them, so "
                  f"{len(graph_picked_free)} are free.")
        for item in graph_chosen:
            print(f"\nexpand: {shown(item.get('title'))}\n  node         {shown(item['node_id'])}\n"
                  f"  page         {shown(item.get('page'))}\n  article      {shown(item['article_path'])}\n"
                  f"  priority     {shown(priority(item, priorities))}\n"
                  f"  claim branch {shown(claim_branch(item['node_id']))}")
        if graph_chosen:
            print("\nTo take one, open a draft pull request from its claim branch that names its node id "
                  "(docs/contributing/picking-work.md, Picking a task). Read its page's `## Expansion` section first: "
                  "it may only ask for a missing link.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
