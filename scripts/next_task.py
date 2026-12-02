#!/usr/bin/env python3
"""Print the next ready formalization tasks of ATLAS that no pull request has taken, and with --graph the next
nodes of the graph still to expand.

    python3 scripts/next_task.py [-n N] [--json] [--graph] [--tasks FILE_OR_URL] [--priorities FILE_OR_URL]
                                 [--repo OWNER/NAME] [--domain NODE_ID_START]... [--type statement|proof|graph|all]

The site publishes tasks.json: the articles Autoform finds ready to state or to prove (docs/BLUEPRINT.md,
What the tools own), as `autoform work list --json` lists them on the last main build, with the commit they come
from. This script downloads it, or reads a local copy, and lists through the GitHub API the repository's open pull
requests, whatever their base, and those merged into main since that commit, whose work tasks.json may not show yet:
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

A statement whose page links no declaration yet also waits, and is skipped, when a Lean pull request merged into main at
any time, before tasks.json's commit too, names its article id on its `Graph:` line: one that added lines to a Lean file
of one of the five libraries whose declarations get pages (MathlibExt, CSLibExt, PhyslibExt, Domains, WantedExt) and
changed none of the graph's files but the annotation files of blueprint/links/, whose rows a Lean pull request updates
for the declarations it renames, moves or removes (CONTRIBUTING.md, Lean pull requests and graph pull requests). As a
graph pull request may change annotations too, such as a page's counterpart, a pull request that changes an annotation
file takes only the statements its `Tasks:` line names as well, read as its `Graph:` line is. A renamed file other than
a Lean file counts as a graph file, as GitHub's GraphQL API does not say where it was, and a file renamed to a Lean file
counts as a Lean file. Such a line lists the ready tasks the pull request takes (CONTRIBUTING.md, Say how a pull request
touches the graph): the policy, a proxy for what the pull request took, is that the task is then taken, and stays so
until tasks.json links its page or drops it, whether the next graph-sync batch links the page, leaves it for the graph
editor, or leaves it unchanged (docs/BLUEPRINT.md, Graph-sync batches). A `Graph:` line counts as the batch reads it
(scripts/graph_batch.py): only as a line of plain text in a top-level paragraph of the description as GitHub renders it,
with its label `Graph:` as written and the id as `af_` and 24 lower-case hexadecimal digits, a word of its own, in no
description edited after the merge; and the id must be written so in the description's Markdown too, as the search below
finds only such ids. A graph pull request that names a page there, such as one that fixes the page's text or links
declarations, and a pull request that adds no Lean to those libraries, such as one that changes only tests, do not make
the statement wait. These pull requests are found with GitHub's search, through its GraphQL API, so only with a token:
by the article ids of the free statements, in the order they would be printed, a few ids a search, until N of the tasks
are left, reading every file of each pull request that names one, unless one makes it a graph pull request. This check
is best effort. It assumes that the search shows a pull request merged before tasks.json's commit, which the time
between the published list's commit and its publication usually allows, but which may fail for one merged in the minutes
before a list computed just now; a miss leaves the statement free. It reads only which files a pull request changes and
how many lines it adds to each, so a Lean pull request that names a page without stating it, or one whose only change is
a comment, takes the statement too, and one that only removes a `@[deprecated]` attribute does not. A statement whose
page was linked once and is planned again, as when its declaration was removed with no successor, stays taken by the
pull request that first stated it. A proof, or a statement whose page links a def_wanted still to implement, is not
looked up: its page is linked already. The counts of taken and free tasks are those of the rules above, without this
check, as how far it looks depends on N and on --domain and --type: --json lists the statements it skips as `waiting`,
with how many statements it looked up.

Of the free tasks it prints the next N: the statements still to write first, as they are what the results still
waiting are waiting for, then the proofs. Among the statements, and among the proofs, the tasks of higher priority
come first, and those of equal priority in tasks.json's order. blueprint/priorities.json gives the priorities
(CONTRIBUTING.md, Picking a task): a weight for a subject or a field of the graph, named as the start of the node
ids under it (`NumberTheory/zeta-l-functions`), which counts for each task under it that no longer name covers, and
a default for the others. --priorities reads another such file, or a URL; without one, as when this script runs
outside the repository, all tasks have the same priority. --json prints the tasks for agents, with Autoform's
fields, and their priorities.

--graph also lists the graph-building tasks: the nodes still to expand (docs/BLUEPRINT.md, Nodes still to expand),
which the site publishes as graph-tasks.json from the same build as tasks.json, with the same commit. It stops if
the two commits differ, as the pull requests merged since tasks.json's commit would then not be those that the graph
misses. A pull request takes a node when its title, body or branch name holds the node id
(`Logic/modal-logic/epistemic-logic/common-knowledge`), or the path of its page, as a whole word. Of the free ones it
prints the next N too, by priority, highest first, then in graph-tasks.json's order.

--domain and --type narrow what it prints. They apply after the pull requests are matched against every task and
every node, so a name is as specific as it is among all the tasks (an end two tasks' declarations share still takes
neither, even when only one of them is shown), and the counts of all the tasks and nodes stay as they are. --domain
names an area of the graph by the start of its node ids: a subject, a field or a node id (`Biology`,
`Biology/population-genetics`), each part a text without spaces around it. A task or a node is in it when its node id
is that, or starts with it and a slash; the parts are compared without regard to case, so `biology` names `Biology`
too. Given more than once, it keeps the tasks and nodes of any of them. It names node ids only, not the Lean library
or namespace a declaration is in. --type statement or proof prints only the statements still to write or only the
proofs; graph prints only the nodes to expand, reading graph-tasks.json as --graph does, and no ready task; all
prints both, as --graph does. --graph goes with no other --type. With either option, --json adds a `selection`: the
domains, the type (the --type given, `all` with --graph and no --type, or else `formalization`, the statements and
the proofs) and the ready, taken and free counts of the tasks it narrows to; and, with the nodes to expand, a
`graph.selection` with the to_expand, taken and free counts of the nodes it narrows to. --graph alone lists what
--type all lists but adds neither, as it narrows nothing. Of those it prints the next N as above, N of the tasks and
N of the nodes. --t still names --tasks, as it did before --type began with the same letter.

Reading the open pull requests uses GitHub GraphQL when GH_TOKEN (or GITHUB_TOKEN) is set, so a pull request
closing on an earlier page does not shift the remaining pages. Without a token the open list still uses REST
pagination, and only a task list without a commit date can be used. Every request to the API sends the token when
set, and a redirect away from it drops the token. Only the Python standard library is used.
"""

from __future__ import annotations

import argparse
import gzip
import html.parser
import json
import math
import os
import re
import string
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
REPOSITORY = "facebookresearch/atlas-lean"
API = "https://api.github.com"
# The branch tasks.json is built from, whose merged pull requests are read.
MAIN = "main"
# The `autoform work list --json` format tasks.json has; another one may mean other fields.
SCHEMA = "autoform-work/v2"
# The priorities of the graph's areas, in the checkout this script is in, and the format of that file.
PRIORITIES = Path(__file__).resolve().parent.parent / "blueprint" / "priorities.json"
PRIORITIES_SCHEMA = "atlas-task-priorities/v1"
PER_PAGE = 100
# Open pull requests are read a page at a time, at most this many pages. GitHub's search lists at most this many
# pages of results, so a span of merge times with more is searched in two halves. As the search may not show the
# latest merges yet, the pull requests merged into main and updated in the last LAG are listed too, through GitHub's
# GraphQL API, at most this many pages: the search is assumed to show a merged pull request within LAG. The pull
# requests merged are read this many at a time through GitHub's GraphQL API.
OPEN_PAGES = 30
SEARCH_PAGES = 10
TAIL_PAGES = 30
LAG = timedelta(minutes=10)
BATCH = 100
GRAPHQL = f"{API}/graphql"
# A component of a declaration shared by at most this many tasks' declarations is specific enough to say which
# task a short name means (see taken).
RARE = 5
# An article id, and a run of the characters a Lean name is written with, dots, primes, "!" and "?" included.
ARTICLE_ID = re.compile(r"(?<![0-9A-Za-z])af_[0-9a-f]{24}(?![0-9A-Za-z])", re.IGNORECASE)
WORD = re.compile(r"[\w.'!?]+")
# A run of the characters a node id of the graph is written with.
NODE_RUN = re.compile(r"[\w/-]+")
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
# A `Graph:` line and an article id on it, as the graph-sync batch reads them (scripts/graph_batch.py, GRAPH and
# ARTICLE): the label as written, and `af_` with 24 lower-case hexadecimal digits, a word of its own.
GRAPH_LINE = re.compile(r"Graph:[ \t]*(.*?)[ \t]*")
# A `Tasks:` line, which names the ready tasks a pull request takes (CONTRIBUTING.md, Claim the work you start), read
# the same way.
TASKS_LINE = re.compile(r"Tasks:[ \t]*(.*?)[ \t]*")
LINE_ARTICLE = re.compile(r"(?<![0-9A-Za-z_])af_[0-9a-f]{24}(?![0-9A-Za-z_])")
# GitHub's search takes a query of at most this many characters, with at most this many operators, so a search names
# that many article ids and one more, joined by OR. It finds pull requests through GraphQL, which gives their fields
# with them.
QUERY_LENGTH = 256
QUERY_OPERATORS = 5
FILES = ("files(first: 100, after: $files) { totalCount pageInfo { endCursor hasNextPage } nodes { path additions "
         "changeType } }")
SEARCH = ("query($q: String!, $after: String, $files: String) { search(query: $q, type: ISSUE, first: 100, after: "
          "$after) { issueCount pageInfo { endCursor hasNextPage } nodes { ... on PullRequest { number title body "
          f"bodyHTML headRefName baseRefName mergedAt lastEditedAt {FILES} }} }} }} }}")
# The next files of one pull request, after the first ones.
MORE_FILES = ("query($owner: String!, $name: String!, $number: Int!, $files: String) { repository(owner: $owner, name: "
              f"$name) {{ pullRequest(number: $number) {{ {FILES} }} }} }}")
# The five libraries whose documented declarations get pages (generate_wiki.LIBRARIES), as their folders.
LIBRARIES = ("MathlibExt", "CSLibExt", "PhyslibExt", "Domains", "WantedExt")
# The graph's files outside blueprint/, and the folder of the card move ledger's fragments, as ci_scope.py reads them:
# a pull request that changes one, or a file under blueprint/, is a graph pull request (CONTRIBUTING.md, Lean pull
# requests and graph pull requests).
GRAPH_FILES = frozenset({"scripts/taxonomy.json", "scripts/wiki-sync.json", "scripts/card-moves.jsonl",
                         "scripts/mathgraph-map.jsonl"})
FRAGMENTS = "scripts/card-moves.d/"
# The annotation files, whose rows a Lean pull request updates for the declarations it renames, moves or removes, and
# stays one (sync_wiki.LINKS_FILE).
LINKS_FILE = re.compile(r"blueprint/links/[^/]+\.jsonl")
# Elements that hold no content and have no end tag.
VOID = {"area", "base", "br", "col", "embed", "hr", "img", "input", "link", "meta", "source", "track", "wbr"}


class Failure(Exception):
    """Why the script stops, for its reader."""


class SameOriginRedirects(urllib.request.HTTPRedirectHandler):
    """Follow a redirect, without the token when it leads away from the GitHub API."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        new = super().redirect_request(req, fp, code, msg, headers, newurl)
        if new is not None and urllib.parse.urlsplit(newurl)[:2] != urllib.parse.urlsplit(API)[:2]:
            new.remove_header("Authorization")
        return new


OPENER = urllib.request.build_opener(SameOriginRedirects)


def request(url: str, token: str | None = None, media: str = "application/vnd.github+json",
            data: bytes | None = None) -> bytes:
    """The body *url* answers with, compressed on the way when the server can, to a POST of the JSON *data* when
    there is some; only a request to the GitHub API sends *token*, and asks for *media*."""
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
            return gzip.decompress(body) if response.headers.get("Content-Encoding") == "gzip" else body
    except urllib.error.HTTPError as error:
        if error.code in (403, 429) and error.headers.get("X-RateLimit-Remaining") == "0":
            reset = error.headers.get("X-RateLimit-Reset", "")
            when = (datetime.fromtimestamp(int(reset), timezone.utc).strftime(" until %H:%M UTC")
                    if reset.isdigit() else "")
            raise Failure(f"GitHub's API limit is used up{when}; set GH_TOKEN to a GitHub token to read it with a "
                          "higher limit") from None
        raise Failure(f"{url}: HTTP {error.code} {error.reason}") from None
    except OSError as error:
        # URLError, a timeout or a dropped connection.
        raise Failure(f"{url}: {getattr(error, 'reason', None) or error}") from None


def load_tasks(source: str) -> dict:
    """tasks.json from a URL or a file, checked to be an `autoform work list --json` list."""
    try:
        data = request(source) if re.match(r"https?://", source) else Path(source).read_bytes()
        tasks = json.loads(data)
    except OSError as error:
        raise Failure(f"{source}: {error.strerror or error}") from None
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
    """blueprint/priorities.json from a URL or a file, checked: its schema, an optional `about` text, the `default`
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


def listed(url: str, token: str | None, media: str = "application/vnd.github+json") -> list[dict]:
    """The rows *url* lists, a JSON array."""
    try:
        rows = json.loads(request(url, token, media=media))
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
        for number in range(1, OPEN_PAGES + 1):
            rows = listed(f"{API}/repos/{repository}/pulls?state=open&per_page={PER_PAGE}&page={number}", None, RENDERED)
            found += rows
            if len(rows) < PER_PAGE:
                return found
    else:
        owner, _, name = repository.partition("/")
        query = ("query($owner: String!, $name: String!, $after: String) { repository(owner: $owner, name: $name) { "
                 "pullRequests(states: [OPEN], orderBy: {field: CREATED_AT, direction: ASC}, "
                 f"first: {PER_PAGE}, after: $after) {{ pageInfo {{ endCursor hasNextPage }} "
                 "nodes { number title body bodyHTML headRefName baseRefName mergedAt } } } }")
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
    raise Failure(f"{repository} has more than {OPEN_PAGES * PER_PAGE} open pull requests, more than this script reads")


def pull_row(node: dict) -> dict:
    """Translate a GraphQL pull request to the fields used by the task matcher."""
    return {"number": node["number"], "title": node["title"], "body": node["body"], "body_html": node["bodyHTML"],
            "head": {"ref": node["headRefName"]}, "base": {"ref": node["baseRefName"]}, "merged_at": node["mergedAt"],
            "edited_at": node.get("lastEditedAt")}


def pull_requests(repository: str, since: str | None, token: str | None) -> list[dict]:
    """The repository's open pull requests, whatever their base, and, when *since* is a time, those merged into MAIN
    after it."""
    found = open_pulls(repository, token)
    if since:
        if not token:
            raise Failure("reading the pull requests merged into main since tasks.json was computed needs a token, as "
                          "they come from GitHub's GraphQL API: set GH_TOKEN to a GitHub token")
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


def graphql(query: str, variables: dict, token: str | None, field: str = "repository") -> dict:
    """The repository GitHub's GraphQL API gives for *query*, or its *field* (`search`). Any error stops the script, as
    a partial answer could leave a task free."""
    data = json.dumps({"query": query, "variables": variables}).encode()
    try:
        answer = json.loads(request(GRAPHQL, token, data=data))
    except ValueError:
        answer = None
    found = (answer.get("data") or {}).get(field) if isinstance(answer, dict) else None
    errors = answer.get("errors") if isinstance(answer, dict) else None
    if errors or not isinstance(found, dict):
        raise Failure(f"GitHub's GraphQL API did not give the pull requests merged into main: {shown(errors)}")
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
    fields = "number title body bodyHTML headRefName baseRefName mergedAt"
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


class PlainLines(html.parser.HTMLParser):
    """The lines of plain text of a rendered description's top-level paragraphs, split at `<br>`: what GitHub shows as
    lines of their own, as the graph-sync batch reads them (graph_batch.VisibleLines). A line that holds any element (a
    link, code, emphasis, an image), or that an element spans, is left out, as is everything in another element: a
    list, a quotation, a table, a code block, a `<details>`."""

    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.lines: list[str] = []
        self.depth, self.inner, self.paragraph, self.tainted, self.current = 0, 0, False, False, []

    def flush(self) -> None:
        text = "".join(self.current).strip(" \t\n")
        if text and not self.tainted:
            self.lines.append(text)
        self.current, self.tainted = [], self.inner > 0

    def handle_starttag(self, tag: str, attrs: list) -> None:
        if self.paragraph:
            if tag == "br":
                self.flush()
                return
            self.tainted = True
            self.inner += tag not in VOID
        elif tag == "p" and self.depth == 0:
            self.paragraph, self.inner, self.tainted, self.current = True, 0, False, []
        elif tag not in VOID:
            self.depth += 1

    def handle_startendtag(self, tag: str, attrs: list) -> None:
        self.handle_starttag(tag, attrs)
        if tag not in VOID:
            self.handle_endtag(tag)

    def handle_endtag(self, tag: str) -> None:
        if self.paragraph:
            if tag == "p" and self.inner == 0:
                self.flush()
                self.paragraph = False
            elif tag not in VOID and self.inner:
                self.inner -= 1
        elif tag not in VOID and self.depth:
            self.depth -= 1

    def handle_data(self, data: str) -> None:
        if self.paragraph:
            self.current.append(data)


def graph_lines(body_html: object, label: re.Pattern = GRAPH_LINE) -> list[str]:
    """The values of the `Graph:` lines, or of the lines *label* matches, that GitHub's rendering *body_html* of a
    description shows as lines of plain text (PlainLines), as the graph-sync batch reads them: none without a
    rendering."""
    if not isinstance(body_html, str):
        return []
    reader = PlainLines()
    reader.feed(body_html)
    reader.close()
    return [match.group(1) for line in reader.lines if (match := label.fullmatch(line))]


def stated(pull: dict, label: re.Pattern = GRAPH_LINE) -> set[str]:
    """The article ids that the `Graph:` lines, or the lines *label* matches, of a pull request merged into MAIN name,
    as GitHub shows them and as its Markdown writes them (see the module docstring): none for one whose description
    was edited after its merge, which the batch does not read."""
    merged, edited = pull.get("merged_at"), pull.get("edited_at")
    if not merged or (pull.get("base") or {}).get("ref") != MAIN or (edited and moment(edited) > moment(merged)):
        return set()
    shown = {article for value in graph_lines(pull.get("body_html"), label) for article in LINE_ARTICLE.findall(value)}
    return shown & set(LINE_ARTICLE.findall(pull.get("body") or ""))


def graph_file(path: str) -> bool:
    """Whether *path* is one of the graph's files, as ci_scope.graph says."""
    return (path.startswith("blueprint/") or path in GRAPH_FILES
            or path.startswith(FRAGMENTS) and path.count("/") == 2 and path.endswith(".jsonl"))


def graph_change(file: dict) -> bool:
    """Whether a pull request's *file*, as GraphQL lists it, makes it a graph pull request: a graph file other than an
    annotation file (LINKS_FILE), or a renamed file other than a Lean file, as GraphQL does not say where it was."""
    path = file["path"]
    return graph_file(path) and not LINKS_FILE.fullmatch(path) or file["changeType"] == "RENAMED" and \
        not path.endswith(".lean")


def adds_lean(file: dict) -> bool:
    """Whether a pull request's *file*, as GraphQL lists it, adds lines to a Lean file of one of the LIBRARIES."""
    return (file["path"].endswith(".lean") and file["path"].split("/", 1)[0] in LIBRARIES and "/" in file["path"]
            and file["changeType"] != "DELETED" and file["additions"] > 0)


def file_page(connection: object, first: bool) -> tuple[list[dict], int, str | None]:
    """The files of one page of a pull request's files, how many files it counts, and the cursor of the next page, if
    any. A page it cannot read, or a later page with no file, stops the script, as a pull request whose files are
    unknown could leave a statement free."""
    try:
        nodes, total, info = connection["nodes"], connection["totalCount"], connection["pageInfo"]
        more, cursor = info["hasNextPage"], info["endCursor"]
        if not isinstance(nodes, list) or not isinstance(total, int) or not isinstance(more, bool) \
                or more and not (isinstance(cursor, str) and cursor) or not (first or nodes):
            raise TypeError
        files = [{"path": node["path"], "additions": node["additions"], "changeType": node["changeType"]}
                 for node in nodes]
        if not all(isinstance(file["path"], str) and isinstance(file["additions"], int)
                   and isinstance(file["changeType"], str) for file in files):
            raise TypeError
    except (KeyError, TypeError):
        raise Failure("GitHub's GraphQL API did not list the files of a merged pull request that names one of the "
                      "next statements") from None
    return files, total, cursor if more else None


def lean_pull(repository: str, number: int, connection: object, token: str | None) -> str | None:
    """Whether the merged pull request *number*, whose first page of files is *connection*, is a Lean pull request that
    adds Lean: one that adds lines to a Lean file of one of the LIBRARIES (adds_lean) and no file that makes it a graph
    pull request (graph_change). "lean" if so, "annotations" if it also changes an annotation file (LINKS_FILE), else
    None. It reads its next pages until it finds a graph change or has read as many files as GitHub counts."""
    owner, _, name = repository.partition("/")
    files, total, cursor = file_page(connection, first=True)
    paths, cursors, lean, annotations = set(), set(), False, False
    while True:
        if any(graph_change(file) for file in files):
            return None
        lean = lean or any(adds_lean(file) for file in files)
        annotations = annotations or any(LINKS_FILE.fullmatch(file["path"]) for file in files)
        paths |= {file["path"] for file in files}
        if not cursor:
            break
        if cursor in cursors:
            raise Failure(f"GitHub's GraphQL API listed the files of #{number} in a loop")
        cursors.add(cursor)
        found = graphql(MORE_FILES, {"owner": owner, "name": name, "number": number, "files": cursor}, token)
        files, count, cursor = file_page((found.get("pullRequest") or {}).get("files"), first=False)
        if count != total:
            raise Failure(f"GitHub's GraphQL API counted more or fewer files of #{number} from one page to the next")
    if len(paths) != total:
        raise Failure(f"GitHub's GraphQL API listed more or fewer files of #{number} than it counted")
    return ("annotations" if annotations else "lean") if lean else None


def search_groups(prefix: str, articles: list[str]) -> list[list[str]]:
    """*articles* in order, in as few groups as GitHub's search takes, each a query of *prefix* and its ids joined by
    OR, with at most QUERY_OPERATORS operators and QUERY_LENGTH characters: GitHub answers a longer query with no
    result and no error."""
    groups: list[list[str]] = []
    for article in articles:
        if groups and len(groups[-1]) <= QUERY_OPERATORS and \
                len(f"{prefix} {' OR '.join(groups[-1] + [article])}") <= QUERY_LENGTH:
            groups[-1].append(article)
        elif len(f"{prefix} {article}") <= QUERY_LENGTH:
            groups.append([article])
        else:
            raise Failure(f"a search for {article} would be longer than GitHub's search takes")
    return groups


def searched(query: str, token: str | None) -> list[tuple[dict, object]]:
    """The pull requests GitHub's search finds for *query*, through its GraphQL API, every page of them, each with
    the first page of its files. An answer it cannot read, a count that changes from one page to the next, a pull
    request listed twice, or more or fewer pull requests than it counts stops the script: one may have been missed."""
    rows: dict[int, tuple[dict, object]] = {}
    cursor, count, cursors = None, None, set()
    for _ in range(SEARCH_PAGES):
        page = graphql(SEARCH, {"q": query, "after": cursor, "files": None}, token, "search")
        try:
            nodes, more, cursor = page["nodes"], page["pageInfo"]["hasNextPage"], page["pageInfo"]["endCursor"]
            if not isinstance(nodes, list) or not isinstance(more, bool) or not isinstance(page["issueCount"], int):
                raise TypeError
            for node in nodes:
                if not isinstance(node["number"], int):
                    raise TypeError
                if node["number"] in rows:
                    raise ValueError
                rows[node["number"]] = (pull_row(node), node.get("files"))
            if more and (not nodes or not isinstance(cursor, str) or not cursor or cursor in cursors):
                raise ValueError
        except (KeyError, TypeError, ValueError):
            raise Failure("GitHub's search did not list the merged pull requests that name the next "
                          "statements") from None
        if count is not None and page["issueCount"] != count:
            raise Failure("GitHub's search counted more or fewer merged pull requests from one page to the next; run "
                          "this script again")
        count = page["issueCount"]
        cursors.add(cursor)
        if not more:
            if len(rows) != count:
                raise Failure("GitHub's search listed more or fewer merged pull requests than it counted; run this "
                              "script again")
            return list(rows.values())
    raise Failure(f"GitHub's search found more than {SEARCH_PAGES * PER_PAGE} merged pull requests that name the next "
                  "statements, more than this script reads")


def unlinked_statement(item: dict) -> bool:
    """Whether the task *item* is a statement whose page links no declaration yet: one whose page links a def_wanted
    that is still to implement is a statement too."""
    return item["phase"] == "statement" and not item.get("lean_targets")


def unlinked(repository: str, items: list[dict], count: int, token: str | None) -> tuple[dict[str, list[int]], int]:
    """By node id, the pull requests merged into MAIN that make each unlinked statement of *items* wait (stated,
    lean_pull), and how many statements it looked up: it looks them up in *items*' order, as many at a time as are
    still needed for *count* tasks, a search for each group of their ids (search_groups), and stops once *count* are
    left."""
    prefix = f"repo:{repository} is:pr is:merged base:{MAIN}"
    found: dict[str, list[int]] = {}
    kinds: dict[int, str | None] = {}
    left = at = looked = 0
    while left < count and at < len(items):
        window = items[at:at + count - left]
        at += len(window)
        wanted = [item["article_id"] for item in window if unlinked_statement(item)]
        looked += len(wanted)
        naming: dict[str, set[int]] = {}
        for group in search_groups(prefix, wanted):
            ids = set(group)
            for pull, files in searched(f"{prefix} {' OR '.join(group)}", token):
                if not (named := stated(pull) & ids):
                    continue
                if pull["number"] not in kinds:
                    kinds[pull["number"]] = lean_pull(repository, pull["number"], files, token)
                # A pull request that also edits annotations, as a graph pull request may, takes only the tasks its
                # `Tasks:` lines name too.
                if kinds[pull["number"]] == "annotations":
                    named &= stated(pull, TASKS_LINE)
                if kinds[pull["number"]]:
                    for article in named:
                        naming.setdefault(article, set()).add(pull["number"])
        for item in window:
            if unlinked_statement(item) and item["article_id"] in naming:
                found[item["node_id"]] = sorted(naming[item["article_id"]])
            else:
                left += 1
    return found, looked


def load_graph(tasks: dict) -> list[dict]:
    """The nodes still to expand, from the site's graph-tasks.json, which has to come from the build that wrote
    *tasks*: with its commit, so that the pull requests merged since tasks.json's commit are those the graph misses."""
    try:
        graph = json.loads(request(GRAPH_TASKS))
    except ValueError:
        graph = None
    nodes = graph.get("nodes") if isinstance(graph, dict) and graph.get("schema") == GRAPH_SCHEMA else None
    if not isinstance(nodes, list) or not all(isinstance(node, dict) and isinstance(node.get("node_id"), str)
                                              and node["node_id"].strip() != "" for node in nodes):
        raise Failure(f"{GRAPH_TASKS} is not a list of nodes to expand ({GRAPH_SCHEMA}), each with its node id")
    if len({node["node_id"] for node in nodes}) != len(nodes):
        raise Failure(f"{GRAPH_TASKS} lists one node twice")
    if not tasks.get("commit") or graph.get("commit") != tasks.get("commit") or not same_time(graph, tasks):
        raise Failure(f"{GRAPH_TASKS} comes from commit {shown(graph.get('commit'))} of "
                      f"{shown(graph.get('commit_date'))}, and tasks.json from {shown(tasks.get('commit'))} of "
                      f"{shown(tasks.get('commit_date'))}: the site may be deploying, so run this script again in a "
                      "few minutes")
    return [{"node_id": node["node_id"], "title": node.get("title"),
             "article_path": f"blueprint/roadmap/{node['node_id']}.md", "page": page(node.get("page"))}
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


def graph_taken(items: list[dict], pulls: list[dict]) -> dict[str, list[int]]:
    """The pull requests that take each node to expand, by node id: those whose title, body or branch name holds its
    node id as a whole word, as in its page's path (`blueprint/roadmap/<node id>.md`)."""
    texts = {pull["number"]: "\n".join(part for part in (pull.get("title"), pull.get("body"),
                                                         (pull.get("head") or {}).get("ref"))
                                       if isinstance(part, str))
             for pull in pulls}
    ids = {item["node_id"] for item in items}
    by_id: dict[str, set[int]] = {}
    for number, text in texts.items():
        # Each run of the characters node ids are written with, and each of its ends that starts after a slash.
        for run in NODE_RUN.findall(text):
            parts = run.split("/")
            for k in range(len(parts)):
                end = "/".join(parts[k:])
                if end in ids:
                    by_id.setdefault(end, set()).add(number)
    return {item["node_id"]: sorted(by_id[item["node_id"]]) for item in items if item["node_id"] in by_id}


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


def positive(text: str) -> int:
    if not text.isdigit() or int(text) < 1:
        raise argparse.ArgumentTypeError("expected a positive whole number")
    return int(text)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("-n", "--count", type=positive, default=5, help="how many tasks to print (default 5)")
    parser.add_argument("--json", action="store_true", help="print JSON for agents")
    # --t is named as well: it abbreviated --tasks until --type also began with it.
    parser.add_argument("--tasks", "--t", default=TASKS, metavar="FILE_OR_URL",
                        help=f"the task list (default {TASKS})")
    parser.add_argument("--priorities", metavar="FILE_OR_URL",
                        help="the priorities of the graph's areas (default blueprint/priorities.json in the checkout "
                             "this script is in, if there is one; without it all tasks have the same priority)")
    parser.add_argument("--repo", default=REPOSITORY, metavar="OWNER/NAME",
                        help=f"the repository whose pull requests take tasks (default {REPOSITORY})")
    parser.add_argument("--graph", action="store_true",
                        help="also print the next nodes of the graph still to expand, the graph-building tasks")
    parser.add_argument("--domain", action="append", type=domain, default=[], metavar="NODE_ID_START",
                        help="print only the tasks and nodes whose node id is this or starts with it and a slash, "
                             "such as Biology or Biology/population-genetics, without regard to case; give it more "
                             "than once for several")
    parser.add_argument("--type", choices=("statement", "proof", "graph", "all"),
                        help="print only the statements to write, only the proofs, only the nodes to expand (graph), "
                             "or the tasks and the nodes (all, as --graph does)")
    args = parser.parse_args(argv)
    if args.graph and args.type not in (None, "all"):
        parser.error(f"--graph prints the tasks and the nodes to expand, as --type all does, so it does not go with "
                     f"--type {args.type}")
    kind = args.type or ("all" if args.graph else None)
    with_graph = kind in ("graph", "all")
    if with_graph and args.repo != REPOSITORY:
        # The graph is this repository's, so its pull requests are the ones that take its nodes.
        parser.error(f"{'--graph' if args.graph else '--type ' + kind} lists this repository's graph, so it reads this "
                     "repository's pull requests, not --repo")
    narrowed = bool(args.domain) or args.type is not None
    domains: list[str] = []
    for name in args.domain:
        if all(name.casefold() != other.casefold() for other in domains):
            domains.append(name)
    phases = {"statement": ("statement",), "proof": ("proof",), "graph": ()}.get(kind, ("statement", "proof"))
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN") or None
    source = args.priorities if args.priorities is not None else str(PRIORITIES) if PRIORITIES.is_file() else None
    try:
        tasks = load_tasks(args.tasks)
        graph = load_graph(tasks) if with_graph else []
        priorities = None if source is None else load_priorities(source)
        pulls = pull_requests(args.repo, tasks.get("commit_date"), token)
    except Failure as failure:
        print(f"error: {shown(failure)}", file=sys.stderr)
        return 1
    # Every task and every node is matched, whatever --domain and --type keep: they only narrow what is printed.
    held = taken(tasks["items"], pulls)
    free = [item for item in ordered(tasks["items"], priorities) if item["node_id"] not in held]

    def kept(item: dict) -> bool:
        return item["phase"] in phases and within(item["node_id"], domains)

    picked = [item for item in tasks["items"] if kept(item)]
    picked_free = [item for item in free if kept(item)]
    # The free statements, in the order they come, that wait for the graph to link their pages, as far as the first N
    # free tasks; the counts leave them out. Without a token none are looked up.
    try:
        waiting, looked = unlinked(args.repo, picked_free, args.count, token) if token else ({}, 0)
    except Failure as failure:
        print(f"error: {shown(failure)}", file=sys.stderr)
        return 1
    chosen = [item for item in picked_free if item["node_id"] not in waiting][:args.count]
    graph_held = graph_taken(graph, pulls) if graph else {}
    graph_free = sorted((item for item in graph if item["node_id"] not in graph_held),
                        key=lambda item: -priority(item, priorities))
    graph_picked = [item for item in graph if within(item["node_id"], domains)]
    graph_picked_free = [item for item in graph_free if within(item["node_id"], domains)]
    graph_chosen = graph_picked_free[:args.count]
    if args.json:
        report = {
            "tasks": args.tasks, "commit": tasks.get("commit"), "commit_date": tasks.get("commit_date"),
            "autoform_ref": tasks.get("autoform_ref"), "priorities": source, "ready": len(tasks["items"]),
            "taken": len(held), "free": len(free), "next": chosen,
            "priority": {item["node_id"]: priority(item, priorities) for item in chosen},
            "taken_by": [{"node_id": node_id, "pull_requests": numbers} for node_id, numbers in held.items()],
            "waiting": {"looked_up": looked, "taken_by": [{"node_id": node_id, "pull_requests": numbers}
                                                          for node_id, numbers in waiting.items()]},
        }
        if narrowed:
            report["selection"] = {
                "domains": domains, "type": kind or "formalization", "ready": len(picked),
                "taken": sum(item["node_id"] in held for item in picked), "free": len(picked_free),
            }
        if with_graph:
            report["graph"] = {
                "to_expand": len(graph), "taken": len(graph_held), "free": len(graph_free),
                "next": [dict(item, priority=priority(item, priorities)) for item in graph_chosen],
                "taken_by": [{"node_id": node_id, "pull_requests": numbers}
                             for node_id, numbers in graph_held.items()],
            }
            if narrowed:
                report["graph"]["selection"] = {
                    "to_expand": len(graph_picked),
                    "taken": sum(item["node_id"] in graph_held for item in graph_picked),
                    "free": len(graph_picked_free),
                }
        print(json.dumps(report, indent=2))  # ASCII only, so no character of the list reaches the terminal unescaped.
        return 0
    # The list comes from a download or a file: its fields are shown escaped.
    commit = shown((tasks.get("commit") or "")[:12]) or "an unrecorded commit"
    print(f"{len(tasks['items'])} ready tasks at {commit}; pull requests take {len(held)} of them, so {len(free)} "
          "are free.")
    under = f" under {', '.join(map(shown, domains))}" if domains else ""
    if narrowed and kind != "graph":
        what = {"statement": "statements to write", "proof": "proofs"}.get(kind, "tasks")
        print(f"Selected the {what}{under}: {len(picked)} ready; pull requests take "
              f"{sum(item['node_id'] in held for item in picked)} of them, so {len(picked_free)} are free.")
    if waiting:
        print(f"Skipped {len(waiting)} of the {looked} free statements it looked up: a pull request merged into main "
              "names each on its `Graph:` line, and tasks.json links no declaration to its page.")
    if not tasks.get("commit_date"):
        print("This task list records no commit date, so pull requests merged since it was computed are not read.")
    if not token:
        print("Without a token, the `Graph:` lines of merged pull requests are not read.")
    print(f"Priorities from {shown(source)}." if source is not None else
          "No priorities, so all tasks have the same priority.")
    for item in chosen:
        print(f"\n{shown(item['phase'])}: {shown(item.get('title'))}\n  article id   {shown(item['article_id'])}\n"
              f"  node         {shown(item['node_id'])}\n  Lean         {shown(', '.join(declarations(item)) or '-')}\n"
              f"  article      {shown(item.get('article_path'))}\n  priority     {shown(priority(item, priorities))}")
    if chosen:
        print("\nTo take one, open a draft pull request that names its article id (CONTRIBUTING.md, Picking a task).")
    if with_graph:
        print(f"\n{len(graph)} nodes to expand; pull requests take {len(graph_held)} of them, so {len(graph_free)} "
              "are free.")
        if narrowed:
            print(f"Selected the nodes{under}: {len(graph_picked)} to expand; pull requests take "
                  f"{sum(item['node_id'] in graph_held for item in graph_picked)} of them, so "
                  f"{len(graph_picked_free)} are free.")
        for item in graph_chosen:
            print(f"\nexpand: {shown(item.get('title'))}\n  node         {shown(item['node_id'])}\n"
                  f"  page         {shown(item.get('page'))}\n  article      {shown(item['article_path'])}\n"
                  f"  priority     {shown(priority(item, priorities))}")
        if graph_chosen:
            print("\nTo take one, open a draft pull request that names its node id (CONTRIBUTING.md, Picking a "
                  "task). Read its page's `## Expansion` section first: it may only ask for a missing link.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
