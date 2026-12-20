#!/usr/bin/env python3
"""Check whether a pull request is ready for the merge queue, and optionally queue it.

    python3 -I scripts/landing/preflight.py <PR> [--merge-task PR] [--json] [--enqueue] [--max-files N]
        [--git-dir DIR]

Run main's copy, from a clean checkout of upstream main, never the copy on a pull request's branch:
a pull request may change this script, and it runs with your GitHub token. `-I` keeps Python from
importing modules from the script's directory or the environment; it loads merge_areas.py from its own
folder, and scripts/checks/import_policy.py, by path. Its git commands ignore your global git configuration: a proxy
must come from the environment (https_proxy). When this file, merge_areas.py or import_policy.py differs from main's
copy, or cannot be checked against it, it does not queue.

It prints READY or NOT READY, the reason for each failed check, and what to do next. It only reads,
unless --enqueue is given: then it queues the pull request with GitHub's `enqueuePullRequest`, pinned
to the head it checked (`expectedHeadOid`). It does so only if the verdict is READY, and only if
the following are unchanged since the check: main, the queue's entries and heads, the pull request,
and its reviews' change requests (none), and an approval of the head that the check counted still
stands. It sends that request once. When the outcome is unclear, it reads the queue to report what
happened. Exit status: 0 for READY (and
queued, with --enqueue), 1 for NOT READY or an enqueue that was refused or failed, 2 when the check
itself could not run.

Every merge group behind an entry contains that entry's change. If the change breaks the build, all
of those groups fail until GitHub removes it, which it does only once every entry ahead of it has
merged. Each removal restarts every build behind it. The checks, in order:

1. State: the pull request is open, targets main, is not a draft, is not queued already, and GitHub
   has found it mergeable; its author is an onboarded contributor, one main's CODEOWNERS names (checked
   with the reviews), and it changes nothing under .github/, which lands by the maintainers' push alone
   (docs/infra/merging.md), by its own diff or by any merge the queue may make of it.
2. Reviews: an approval counts when it is at the exact head and its author has write access to the
   repository and is a code owner of every changed path that main's CODEOWNERS covers, as GitHub
   counts code owners; for a pull request that changes no covered path, an approval by someone with
   write access counts; nothing else (docs/infra/merging.md, Who may approve). Write access is, in
   order: the collaborator permission GitHub reports (write, maintain or admin; read, triage or none
   does not count, and ends there); when GitHub refuses to say (403 or 404), a login that main's
   CODEOWNERS lists as an owner; otherwise an owner, member or collaborator of the repository by the
   review's author_association. No reviewer's latest review may request changes. The pull
   request's author never approves it, and (EXCLUDE_COMMIT_WRITERS, REQUIRE_ATTRIBUTED_COMMITS) nor
   does anyone who wrote one of its commits. A `[bot]` login is shared by every workflow that posts
   as it, so its approval counts for nothing: it neither approves nor clears a change request, while
   each of its change requests blocks until it is dismissed.
3. Required checks: every check that main's rules require passed on the head, in its latest run that is this
   pull request's (see Provenance), reported by the app the rules name. A skipped or neutral run passes, as GitHub
   counts them: CI skips three of them on pull requests, and the merge group runs every required check and decides.
   A failed, timed-out, cancelled, stale or missing one does not. A commit status of the check's name must not fail
   or be pending either; as it names no app, it passes, or stands in for a missing run, only for a check whose rule
   names none. Advisory checks are never waited for; a failed one is a warning.
4. Conflicts: main, then the head of every queued pull request in queue order, then this one,
   merged with `git merge-tree --write-tree` the way the queue builds its merge groups. A queued
   pull request that conflicts with the entries ahead of it is left out, as the queue removes it.
   But it stays if the entries it conflicts with leave first, and the entries behind then merge on
   top. So this one must also merge with the queue without each combination of those entries'
   blockers. The check fails for a left-out entry that no such queue keeps, and when the search for
   those blockers, or the distinct queues without them (at most 31), would exceed its bound.
5. Duplicate declarations: the public names that merging this pull request adds to, or moves
   into, a file of MathlibExt, CSLibExt, PhyslibExt, Domains or WantedExt.
   - Such a name counts when the merged tree also declares it elsewhere: in any of main's library
     files, as main's declaration-name index has it (main_names: every such file at main, however
     many, so an old merge base needs no merge of main), in a file that a queued pull request
     changes, or twice in one file. An index that cannot be read fails the check, closed.
   - Names are qualified with their enclosing namespaces. In a `module` file only public
     declarations count.
   - It reads the merge onto the whole queue. If the pull request conflicts with an entry, it reads
     the merge onto the entries ahead of that one. It also reads the merges onto the queue without
     the blockers of left-out entries (see 5). If it conflicts with main, there is no merged tree to
     read: the check fails as not done, never as a pass. If it conflicts with an entry, that entry
     and those behind it are not compared: the check fails as incomplete.
   - Reading merged trees covers what the merge does to the other side's files, such as a rename or
     a changed namespace.
   - Names that Lean generates count too: the fields, constructor and `toParent` projections of a
     structure or class, an inductive's constructors, those of `@[to_additive foo]`, `@[reassoc]`,
     `@[elementwise]` and `@[ext]` on a structure, and an anonymous instance's name, approximated from
     its class and types. Two new
     anonymous instances of one class in one namespace count as a possible collision. The names that
     `@[to_additive]` without a name, `@[simps]` and similar attributes generate cannot be predicted:
     they leave the check incomplete. Main's own such names and markers count as main added them since
     the merge base (every file main changed since then), and a definition's reserved equation names
     and a structure's parent projections as all of main has them.
   - Known limitation: the instances that `deriving` generates are not compared (see declarations).
     Lean names them from the elaborated terms; a clash there is rare, and the merge group's build
     reports it.
   - CI imports those libraries together, so a name declared twice fails the merge group that
     brings in the second.
6. Imports: each Lean file of the audited libraries, test libraries included, that the pull request adds or changes,
   as its head has it, imports only the libraries that main's import policy allows its own: import_policy.py reads the
   mayImport table of main's scripts/checks/check_axioms.lean, which the build's compiled audit applies, and those
   files' import headers, as text. Such a file that is not UTF-8, or not a regular file, fails the check too; a table it
   cannot read leaves a hand check.
7. The code behind the required checks: every file that is not data (see is_check_code). A pull
   request that changes one, or this script, needs a maintainer's hand check: the checks may run or
   read it, and its runs used its own copy. The content listed in DATA (the taxonomy,
   the mathgraph map, the card-move ledger, the blueprint's pages and links),
   documentation and Lean modules are data: the merge group checks them with the rest, so a
   change to them, by the pull request, on main or in the queue, counts for neither. Nothing is
   traced, and anything unlisted counts as code: it fails closed.
8. The merge task, with --merge-task, which --enqueue needs (docs/infra/merging.md#merge-tasks; merge_task): it
   is open, opened less than 24 hours ago by the login whose token runs preflight, whom main's CODEOWNERS names,
   from a head branch that names its areas; GitHub's search lists it, and no live merge task opened before it names
   one of them; and every path that landing the pull request changes, by its own diff or by its merges into main and
   onto the queue ahead, lies in those areas, as main's .github/merge-areas.json maps them. --enqueue checks the merge
   task again right before it queues.

--only CHECKS runs the state check and the named ones alone (reviews, checks, conflicts, duplicates,
workflows, imports), reading only what they need. `--only conflicts` reads the pull request and the queue in
one GraphQL request, plus the sizes of any files a cold clone must download. A partial verdict
covers its checks, never says to queue, and --enqueue refuses it.

Evidence that cannot be read never passes. That covers main's rules, a queue of more than 500 entries,
more than ten pages of reviews or checks, and main's declaration-name index. Each makes its check fail or
the run stop.

The heads it merges, this pull request's and each queued one's, come from refs/pull/N/head, which it lists first
(`git ls-remote`, so that it never reads git's error text, whatever its language). GitHub can lack that ref: the head
that GitHub reports is then fetched by its commit, which must be the second parent of refs/pull/N/merge when that ref
exists (GitHub drops it while a pull request conflicts). A head it cannot fetch, or one that ref contradicts, makes
the verdict NOT READY with the reason, and nothing that needs the heads is checked.

Warnings do not block. They advise queueing when the queue is short, so that few entries rebuild behind a
failure. They cover:
- a change to a hub module, one that about 1,900 modules import;
- a change to a module that takes minutes to build;
- more than --max-files changed files (50 by default);
- a change to the pins or to a workflow;
- failed advisory checks.

GitHub is read with GH_TOKEN or GITHUB_TOKEN. Without them it uses `gh auth token`, else the active
github.com account in gh's hosts.yml.

Git work runs in a bare blobless clone with full history, created on first use under
$XDG_CACHE_HOME/atlas-lean-preflight (default ~/.cache). A shallow clone finds false conflicts on old
branches, because it misses their merge bases. Runs on one machine take turns on the clone, from
reading the queue to queueing. Before queueing, a run reads main and the queue again and stops if
either changed. Runs on different machines can still race in the seconds between that read and the
enqueue.

It needs git 2.45 or later and network access to github.com; set https_proxy if your network needs a
proxy. A full check makes about 10 requests to GitHub's API, --merge-task four more and one per merge task
found, --only conflicts one, plus the sizes of files a cold clone downloads; it prints how many. Beside the clone,
a cache keeps what cannot change between runs (blob sizes, the merge of two commits, so the merges of main and the
queue ahead serve every run until either moves) and main's rules for 10 minutes, which --enqueue reads again. A
store beside it keeps the declarations of each of main's library files (blob_entries), each entry authenticated
with a key derived from the GitHub token, which that directory does not hold: the first run, and the first after
this script or Python changes, read every file, which takes minutes; later runs read only those that changed.
"""
from __future__ import annotations

import argparse
import base64
import collections
import contextlib
import datetime as dt
import fnmatch
import hashlib
import hmac
import http.client
import importlib.util
import json
import os
import re
import shlex
import subprocess
import sys
import tempfile
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path

REPO = "facebookresearch/atlas-lean"
API = "https://api.github.com"
PIN_FILES = ("lean-toolchain", "lake-manifest.json", "lakefile.toml")
# The conclusions with which a required check's run passes, as GitHub counts them: a skipped run passes too (CI skips
# three of the required checks on pull requests and runs them in merge groups, docs/infra/github-ci.md), and so does a
# neutral one.
PASSED = ("success", "neutral", "skipped")
ACTIONS_APP_ID = 15368  # GitHub Actions
# Who may approve a pull request: the rule that summarize_reviews applies, mechanically.
APPROVAL_RULES = "docs/infra/merging.md, Who may approve"
# Where GitHub reads a branch's code owners, in the order it looks (the first that exists is used), read from main as
# the queue was read against it.
CODEOWNERS_FILES = (".github/CODEOWNERS", "CODEOWNERS", "docs/CODEOWNERS")
# Write access to the repository: only approvals by someone with it count, a code owner's included (GitHub counts a code
# owner's review only with write access). First, as GET /repos/{repo}/collaborators/{login}/permission reports it (its
# role_name, or the base permission of a custom role), whose answer, when GitHub gives one, decides. That read needs
# push access: under a token without it GitHub refuses with a 403 saying so, and then (or on a plain 404) an owner
# listed in main's CODEOWNERS has write access (GitHub honours only CODEOWNERS entries with write access), and
# otherwise an owner, member or collaborator by the review's author_association (a private member of the organization
# shows as CONTRIBUTOR there). No other answer opens that fallback: a rate limit's 403, primary or secondary (sent with
# x-ratelimit-remaining: 0 or naming the limit), or any other error, fails the check.
WRITE_PERMISSIONS = ("admin", "maintain", "write")
APPROVER_ASSOCIATIONS = ("OWNER", "MEMBER", "COLLABORATOR")
# The client's Failure for a permission read GitHub refused: its request line and the status GitHub answered, 403 or
# 404, at the start of the text, then GitHub's message, so that a body quoting a status (in a 5xx, say) never passes
# for one. A 403 counts as a refusal only when its message is GitHub's push-access refusal, and neither a 403 nor a 404
# whose message names a rate limit does.
PERMISSION_REFUSED_STATUS = re.compile(r"GET \S+: HTTP (40[34])(?:\s+(.*)|$)", re.S)
PUSH_ACCESS_REFUSAL = re.compile(r"must have push access", re.I)
RATE_LIMITED = re.compile(r"rate limit", re.I)
# Why GitHub may refuse to say a login's permission, named where an approval is set aside for it.
PERMISSION_REFUSED = ("the token preflight runs with may lack push access, which GitHub requires to read collaborator "
                      "permissions")
# The client's Failure when a file is absent at a ref in GitHub's contents API: a 404 whose message is "Not Found", and
# nothing else (a missing ref, say, answers "No commit found for the ref ...").
FILE_ABSENT = re.compile(r"GET \S+: HTTP 404 Not Found$")
LISTED_FILES = 3000  # the most files GitHub lists for a pull request (/pulls/N/files)
# The author and committer exclusion, a separable rule (docs/infra/merging.md, Who may approve): an approver who
# authored, committed or co-authored one of the pull request's commits does not count (commit_writers).
EXCLUDE_COMMIT_WRITERS = True
# Its companion, separable too: when preflight cannot name every commit's writers (an author or committer that is no
# GitHub account, a co-author line in another form, or as many commits as GitHub lists), the approval needs a hand
# check that its approvers wrote none of them.
REQUIRE_ATTRIBUTED_COMMITS = True
LISTED_COMMITS = 250  # the most commits GitHub lists for a pull request (/pulls/N/commits)
# A line of a commit message that names a co-author: one that starts, after any blank space, with "co-authored-by" in
# any case, however it goes on (a Co-authored-by trailer, well formed or not).
CO_AUTHOR_LINE = re.compile(r"\s*co-authored-by\b", re.I)
# The one form of such a line whose co-author preflight can name: "Co-authored-by:", a name, and the noreply address of
# the co-author's GitHub account in angle brackets, `[<id>+]<login>@users.noreply.github.com`, which names its login;
# with any blank space around them.
CO_AUTHOR = re.compile(r"\s*co-authored-by\s*:[^<>@]*<\s*(?:\d+\+)?([A-Za-z0-9](?:[A-Za-z0-9-]*[A-Za-z0-9])?)"
                       r"@users\.noreply\.github\.com\s*>\s*", re.I)
# The checks that --only can select. `state` always runs: the others mean nothing for a closed or queued
# pull request.
CHECKS = ("reviews", "checks", "conflicts", "duplicates", "workflows", "imports")
RULES_TTL = 600  # seconds that main's rules are kept between runs, except before an enqueue
DEFAULT_MAX_FILES = 50
MAX_QUEUE_PAGES = 5  # of 100 entries
MAX_ALTERNATIVES = 31  # distinct queues without the blockers of left-out entries that are explored
# The merges (cached ones too) that the blocker searches of left-out entries may make together. It is checked before
# each search, so the last search may pass it by up to its own merges: at most 13 per entry ahead, plus one. Five
# searches in a queue of 500 entries stay within it, so every queue that leaves out 5 entries or fewer is searched in
# full, as before this bound replaced that limit.
MAX_ADMISSION_MERGES = 40000
MAX_BLOB_BYTES = 8 << 20  # the largest Lean file in the libraries is about 0.4 MB
# What a simulated merge downloads for git alone to merge, which preflight never reads: graph data files
# that both sides change, such as a links file, may be larger than what it parses. A bound on downloads:
# a blob the clone already has is merged whatever its size.
MAX_MERGE_BLOB_BYTES = 64 << 20
MAX_FILES_READ = 20000  # library files whose declarations one change set may need
MAX_BLOBS_BYTES = 512 << 20
# The libraries that CI's declaration-collision check imports together (scripts/checks/list_v2_modules.sh).
# Test modules are built one by one, so two of them may declare the same name.
LIBRARIES = ("MathlibExt", "CSLibExt", "PhyslibExt", "Domains", "WantedExt")
# Their sources are under library/ (lakefile.toml's srcDir).
LEAN_PATHSPEC = tuple(f":(glob)library/{library}/**/*.lean" for library in LIBRARIES)  # every module, however nested
ZERO_OID = "0" * 40
EMPTY_TREE = "4b825dc642cb6eb9a060e54bf8d69288fbee4904"
# Modules that about 1,900 other modules import: a change to one's interface rebuilds them in every
# merge group behind it (measured 23 November 2026).
HUB_MODULES = (
    "library/MathlibExt/Computability/Complexity.lean",
    "library/MathlibExt/Computability/BinaryNatEncoding.lean",
    "library/CSLibExt/Computability/CookLevin.lean",
    "library/CSLibExt/Computability/Complexity/Defs.lean",
    "library/CSLibExt/Logics/Propositional/CNF/Basic.lean",
)
# Path prefixes of modules that take five minutes or more to build on a CI runner, or that ci.yml
# builds one at a time for memory ("Build memory-heavy modules one at a time").
HEAVY_MODULES = (
    "library/MathlibExt/Combinatorics/Enumerative/Nontrivial1234_3412Classes",
    "library/MathlibExt/Combinatorics/Words/TernaryAbelianCubeFreeLowerBound",
    "library/tests/MathlibExtTest/Combinatorics/InfiniteWord/CrochemoreSquarefreeCriterion",
    "library/tests/MathlibExtTest/Combinatorics/TensorNetwork/Grid",
    "library/MathlibExt/NumberTheory/PrimeInterval/Breusch/Grid",
    "library/PhyslibExt/CondensedMatter/IsingModel/Sharpness/ClusterLowerBound",
    "library/MathlibExt/NumberTheory/Digits/HappySixMin",
)


class Failure(Exception):
    """The check could not run (exit status 2)."""


def parse_time(value: str | None) -> dt.datetime | None:
    if not value:
        return None
    return dt.datetime.fromisoformat(value.replace("Z", "+00:00"))


def iso(moment: dt.datetime) -> str:
    return moment.astimezone(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def short(sha: str | None) -> str:
    return (sha or "?")[:10]


def shown(value: object) -> str:
    """`value` as text that cannot steer a terminal: each character that is not printable, such as ESC
    or a line end (a file name may hold one), is written as its escape (`\\x1b`, `\\n`)."""
    return "".join(c if c.isprintable() else c.encode("unicode_escape").decode("ascii") for c in str(value))


# --------------------------------------------------------------------------------------------------
# GitHub


def read_token() -> str | None:
    for name in ("GH_TOKEN", "GITHUB_TOKEN"):
        if os.environ.get(name):
            return os.environ[name]
    try:
        out = subprocess.run(["gh", "auth", "token", "--hostname", "github.com"], capture_output=True,
                             text=True, timeout=20)
        if out.returncode == 0 and out.stdout.strip():
            return out.stdout.strip()
    except (OSError, subprocess.SubprocessError):
        pass
    config = Path(os.environ.get("GH_CONFIG_DIR") or Path.home() / ".config" / "gh") / "hosts.yml"
    try:
        return hosts_token(config.read_text())
    except OSError:
        return None


def hosts_token(text: str) -> str | None:
    """The token of the active github.com account in gh's hosts.yml, which needs only a YAML subset."""
    top: dict[str, str] = {}
    users: dict[str, str] = {}
    in_block, indent, section, user = False, None, None, None
    for line in text.splitlines():
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        depth = len(line) - len(line.lstrip())
        key, _, value = line.strip().partition(":")
        value = value.strip().strip("'\"")
        if depth == 0:
            in_block, indent = key == "github.com", None
        elif in_block:
            indent = depth if indent is None else indent
            if depth == indent:
                top[key], section, user = value, key, None
            elif section == "users" and not value:
                user = key
            elif section == "users" and user and key == "oauth_token":
                users[user] = value
    if top.get("oauth_token"):
        return top["oauth_token"]  # gh keeps the active account's token at the top of the block
    if top.get("user"):
        return users.get(top["user"])  # never another account's token
    return next(iter(users.values())) if len(users) == 1 else None


class GitHub:
    """A small GitHub REST and GraphQL client. Redirects never carry the token."""

    def __init__(self, token: str, repo: str = REPO):
        self.token = token
        self.repo = repo
        self.calls = 0  # requests sent, GraphQL ones included
        self.graphql_calls = 0
        self.read_once: dict[str, object] = {}  # a workflow run or job, read once per run (see get)
        self.opener = urllib.request.build_opener()

    def _open(self, method: str, url: str, body: dict | None = None, attempts: int = 3):
        data = None if body is None else json.dumps(body).encode()
        for attempt in range(attempts):
            request = urllib.request.Request(url, data=data, method=method)
            request.add_header("Accept", "application/vnd.github+json")
            request.add_header("X-GitHub-Api-Version", "2022-11-28")
            request.add_header("User-Agent", "atlas-lean-preflight")
            request.add_unredirected_header("Authorization", f"Bearer {self.token}")
            if data is not None:
                request.add_header("Content-Type", "application/json")
            self.calls += 1
            self.graphql_calls += url == API + "/graphql"
            try:
                return self.opener.open(request, timeout=60)
            except urllib.error.HTTPError as error:
                if error.code >= 500 and attempt < attempts - 1:
                    time.sleep(2 * (attempt + 1))
                    continue
                body_text = error.read().decode(errors="replace")
                try:
                    body_text = json.loads(body_text).get("message") or body_text
                except (ValueError, AttributeError):
                    pass
                raise Failure(f"{method} {url.replace(API, '', 1)}: HTTP {error.code} {str(body_text)[:200]}") from None
            except OSError as error:  # a network error or a timeout
                if attempt < attempts - 1:
                    time.sleep(2 * (attempt + 1))
                    continue
                raise Failure(f"{method} {url.replace(API, '', 1)}: {error}") from None
        raise AssertionError("unreachable")

    def get(self, path: str):
        if path in self.read_once:  # the provenance checks of several required checks read the same runs
            return self.read_once[path]
        with self._open("GET", API + path) as response:
            value = json.load(response)
        if _READ_ONCE.match(path):
            self.read_once[path] = value
        return value

    def paged(self, path: str, key: str | None = None, max_pages: int = 10, stop=None) -> list:
        """Every page of a list, or the pages up to the first for which `stop(items)` is true."""
        items: list = []
        url = API + path + ("&" if "?" in path else "?") + "per_page=100"
        for _ in range(max_pages):
            with self._open("GET", url) as response:
                page = json.load(response)
                link = response.headers.get("Link") or ""
            items.extend(page[key] if key else page)
            found = re.search(r'<([^>]+)>;\s*rel="next"', link)
            if not found or (stop and stop(page[key] if key else page)):
                return items
            url = found.group(1)
        raise Failure(f"GET {path}: more than {max_pages} pages")

    def graphql(self, query: str, variables: dict, attempts: int = 3) -> dict:
        """Run a query; pass attempts=1 for a mutation, which must not be sent twice."""
        with self._open("POST", API + "/graphql", {"query": query, "variables": variables}, attempts) as response:
            return json.load(response)

_READ_ONCE = re.compile(r"^/repos/[^/]+/[^/]+/actions/(?:runs|jobs)/\d+$")

QUEUE_QUERY = """
query($owner: String!, $name: String!, $branch: String!, $qualified: String!, $number: Int!, $after: String) {
  repository(owner: $owner, name: $name) {
    ref(qualifiedName: $qualified) { target { oid } }
    pullRequest(number: $number) {
      headRefOid baseRefName state isDraft mergeable mergeStateStatus title id changedFiles
      isCrossRepository headRepository { nameWithOwner } author { login }
      mergeQueueEntry { position state enqueuedAt }
    }
    mergeQueue(branch: $branch) {
      entries(first: 100, after: $after) {
        totalCount
        pageInfo { hasNextPage endCursor }
        nodes { position state enqueuedAt pullRequest { number headRefOid } }
      }
    }
  }
}
"""

ENQUEUE_MUTATION = """
mutation($id: ID!, $head: GitObjectID!) {
  enqueuePullRequest(input: {pullRequestId: $id, expectedHeadOid: $head}) {
    mergeQueueEntry { position state }
  }
}
"""


def graphql_data(answer: dict, what: str) -> dict:
    if answer.get("errors"):
        raise Failure(f"{what}: " + "; ".join(e.get("message", "?") for e in answer["errors"]))
    return answer.get("data") or {}


def pull_facts(number: int, repo: str, pull: dict | None) -> dict:
    """The facts about the pull request itself, from QUEUE_QUERY's `pullRequest`."""
    if not pull or not pull.get("headRefOid"):
        raise Failure(f"pull request #{number} was not found")
    head_repo = (pull.get("headRepository") or {}).get("nameWithOwner")  # none when the fork is gone
    return {"pr": number, "repo": repo, "head": pull["headRefOid"], "node_id": pull.get("id"),
            "title": pull.get("title"), "state": str(pull.get("state") or "").lower(),  # open, closed or merged
            "draft": pull.get("isDraft"), "base": pull.get("baseRefName"), "head_repo": head_repo,
            "fork": bool(pull.get("isCrossRepository")) or head_repo != repo,
            "mergeable": {"MERGEABLE": True, "CONFLICTING": False}.get(pull.get("mergeable")),
            "mergeable_state": str(pull.get("mergeStateStatus") or "unknown").lower(),
            "changed_files": pull.get("changedFiles"), "author": (pull.get("author") or {}).get("login")}


# What one snapshot of the pull request keeps on every page of a read, and from one read to the next: the
# facts that pull_facts makes its head, base, state, draft status, mergeability and fork of.
_PULL_SNAPSHOT = ("headRefOid", "baseRefName", "state", "isDraft", "mergeable", "mergeStateStatus", "isCrossRepository")


def _pull_key(pull: dict | None) -> str:
    """The pull request as one snapshot must keep it: see _PULL_SNAPSHOT, and its own queue entry."""
    pull = pull or {}
    return json.dumps([[pull.get(field) for field in _PULL_SNAPSHOT],
                       (pull.get("headRepository") or {}).get("nameWithOwner"), pull.get("mergeQueueEntry")],
                      sort_keys=True)


def get_queue(gh: GitHub, branch: str, number: int) -> dict:
    """The queue in order, this pull request's own entry if any, the branch's tip, and the pull request
    itself (`pull`, see pull_facts), as one snapshot. One page is one answer. A longer queue must read
    the same twice in a row, entry for entry and the pull request's facts (see _PULL_SNAPSHOT) too,
    since pages read apart may mix two states; and each read keeps those facts on every page."""
    previous = None
    for _ in range(5):
        snapshot = _read_queue(gh, branch, number)
        if snapshot and snapshot.pop("pages") == 1:
            return snapshot
        key = snapshot and json.dumps([snapshot["main"], snapshot.get("own"), _pull_key(snapshot.get("pull")),
                                       [(e["number"], e["head"], e.get("position")) for e in snapshot["entries"]]],
                                      sort_keys=True)
        if key and key == previous:
            return snapshot
        previous = key
    raise Failure("the merge queue or the pull request changed while it was read; run preflight again")


def _read_queue(gh: GitHub, branch: str, number: int) -> dict | None:
    """One read of the queue, page by page; None if the pages disagree (the branch's tip, the count, the
    pull request's facts, see _PULL_SNAPSHOT) or the entries are not one queue (positions 1 to n, each
    pull request once)."""
    owner, name = gh.repo.split("/", 1)
    entries, own, after, tip, total, subject, pages = [], None, None, None, None, None, 0
    for _ in range(MAX_QUEUE_PAGES):
        pages += 1
        data = graphql_data(gh.graphql(QUEUE_QUERY, {"owner": owner, "name": name, "branch": branch,
                                                     "qualified": f"refs/heads/{branch}", "number": number,
                                                     "after": after}), "merge queue")
        repository = data.get("repository") or {}
        page_pull = repository.get("pullRequest")  # the pull request itself, as this page has it
        if pages > 1 and _pull_key(page_pull) != _pull_key(subject):
            return None  # the pull request changed between pages
        subject = page_pull if pages == 1 else subject
        own = (page_pull or {}).get("mergeQueueEntry")
        page_tip = ((repository.get("ref") or {}).get("target") or {}).get("oid")
        if tip is not None and page_tip != tip:
            return None  # main moved between pages
        tip = page_tip
        queue = repository.get("mergeQueue")
        if not queue:
            break
        page = queue["entries"]
        if total is not None and page.get("totalCount") != total:
            return None  # the queue changed between pages
        total = page.get("totalCount")
        for node in page["nodes"]:
            pull = node.get("pullRequest") or {}
            entries.append({"number": pull.get("number"), "head": pull.get("headRefOid"),
                            "position": node.get("position"), "state": node.get("state"),
                            "enqueued_at": node.get("enqueuedAt")})
        if not page["pageInfo"]["hasNextPage"]:
            break
        after = page["pageInfo"]["endCursor"]
    else:
        raise Failure(f"the merge queue has more than {MAX_QUEUE_PAGES * 100} entries")
    entries.sort(key=lambda e: e["position"] or 0)
    numbers = [e["number"] for e in entries]
    listed = next((e for e in entries if e["number"] == number), None)
    if (subject or {}).get("baseRefName", branch) == branch and (
            (listed is None) != (own is None) or (own and listed and own.get("position") != listed["position"])):
        return None  # its own entry and the list of its base's queue disagree
    if (total is not None and len(entries) != total) or len(set(numbers)) != len(numbers) \
            or [e["position"] for e in entries] != list(range(1, len(entries) + 1)):
        return None
    return {"entries": entries, "own": own, "main": tip, "pull": subject, "pages": pages}


def get_required(gh: GitHub, branch: str, cache: "Cache | None" = None) -> list[dict]:
    """The checks that the branch's rules require, each with the app that must report it; kept in
    `cache` for RULES_TTL seconds."""
    key = f"rules:{gh.repo}:{branch}"
    cached = cache.get(key) if cache is not None else None
    if cached is not None:
        return cached
    required: list[dict] = []
    for rule in gh.paged(f"/repos/{gh.repo}/rules/branches/{urllib.parse.quote(branch)}"):
        kind = rule.get("type") if isinstance(rule, dict) else None
        if not isinstance(kind, str) or not kind.strip():  # read wrong, a rule would drop out of the required set
            raise Failure(f"main's rules hold a rule that cannot be read: {shown(rule)}")
        if kind != "required_status_checks":
            continue  # a rule of another kind
        parameters = rule.get("parameters")
        checks = parameters.get("required_status_checks") if isinstance(parameters, dict) else None
        if not isinstance(checks, list):
            raise Failure(f"main's rules hold a rule that cannot be read: {shown(rule)}")
        for check in checks:
            requirement = {"context": check.get("context"), "integration_id": check.get("integration_id")} \
                if isinstance(check, dict) else {"context": None, "integration_id": None}
            app = requirement["integration_id"]
            if not isinstance(requirement["context"], str) or not requirement["context"] or not (
                    app is None or type(app) is int and app > 0):
                raise Failure(f"main's rules name a required check that cannot be read: {shown(check)}")
            if requirement not in required:
                required.append(requirement)
    if cache is not None:
        cache.put(key, required, ttl=RULES_TTL)
    return required


def is_bot(login: str) -> bool:
    """Whether `login` is a `[bot]` login: an app's, shared by everything that posts as it (every workflow
    posts as github-actions[bot]), so that its review is no person's."""
    return login.endswith("[bot]")


def commit_writers(commits: list[dict]) -> dict:
    """Who wrote the pull request's `commits`, as /pulls/N/commits lists them: the logins of the GitHub accounts that
    authored, committed or co-authored one (`writers`, sorted), a co-author by the noreply address of their account in a
    Co-authored-by line of its message (CO_AUTHOR); the commits with an author or committer that is no GitHub account,
    or a line naming a co-author (CO_AUTHOR_LINE) in any other form, by another address, by none or malformed, whose
    writers preflight cannot name (`unattributed`); whether GitHub listed as many as it lists, so possibly not all
    (`listed_in_part`); and whether it listed none (`listed_none`), which a pull request never has, so that who wrote
    its commits is unknown, never "nobody"."""
    writers, unattributed = set(), []
    for commit in commits:
        logins = [(commit.get(role) or {}).get("login") for role in ("author", "committer")]
        writers.update(login for login in logins if login)
        message = str((commit.get("commit") or {}).get("message") or "")
        # Every line that names a co-author, whatever ends the lines (str.splitlines): one in another form is no one.
        co_authors = [CO_AUTHOR.fullmatch(line) for line in message.splitlines() if CO_AUTHOR_LINE.match(line)]
        writers.update(match.group(1) for match in co_authors if match)
        if not all(logins) or not all(co_authors):
            unattributed.append(str(commit.get("sha") or "?"))
    return {"writers": sorted(writers), "unattributed": unattributed, "listed_in_part": len(commits) >= LISTED_COMMITS,
            "listed_none": not commits}


def codeowners_rules(text: str) -> list[tuple[re.Pattern, tuple[str, ...]]]:
    """The lines of a CODEOWNERS file, in order, each as (the paths it matches, its owners), owners as written without
    their `@` (a login, an organization's team `org/team`, or an email address). The patterns are GitHub's, which
    follow .gitignore's: a pattern with a slash before its end is anchored at the root, one without matches at any
    depth; a trailing slash names a directory and everything in it; `*` and `?` stay within one path segment, `**`
    crosses them; a pattern whose last segment has no wildcard also matches everything below it (`/apps/github`), and
    one whose last segment has a `*` does not (`docs/*` matches docs/a.md, not docs/b/c.md). A line with a pattern and
    no owners leaves its paths without one. GitHub supports neither `!` nor `[...]`, and preflight refuses the file
    rather than guess (Failure), as it does a line it cannot read."""
    rules = []
    for number, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        fields = stripped.split()
        pattern, owners = fields[0], []
        for field in fields[1:]:
            if field.startswith("#"):
                break
            owners.append(field)
        if pattern.startswith("\\#"):
            pattern = pattern[1:]
        if pattern.startswith("!") or any(c in pattern for c in "[]\\") or "***" in pattern:
            raise Failure(f"CODEOWNERS line {number} uses a pattern preflight does not read: {pattern}")
        if any(not re.fullmatch(r"@[A-Za-z0-9](?:[A-Za-z0-9-]*[A-Za-z0-9])?(?:/[A-Za-z0-9._-]+)?|[^@\s]+@[^@\s]+", o)
               for o in owners):
            raise Failure(f"CODEOWNERS line {number} names an owner preflight does not read")
        directory = pattern.endswith("/")
        body = pattern.strip("/")
        anchored = pattern.startswith("/") or "/" in body
        last = body.rsplit("/", 1)[-1]
        regex = ""
        for index, segment in enumerate(body.split("/")):
            if segment == "**":
                regex += "(?:.*/)?" if index < len(body.split("/")) - 1 else ".*"
                continue
            part = "".join("[^/]*" if c == "*" else "[^/]" if c == "?" else re.escape(c) for c in segment)
            regex += part + ("/" if index < len(body.split("/")) - 1 else "")
        if directory:
            regex += "/.*"
        elif last != "**" and "*" not in last and "?" not in last:
            regex += "(?:/.*)?"
        rules.append((re.compile(("" if anchored else "(?:.*/)?") + regex), tuple(o[1:] if o.startswith("@") else o
                                                                                    for o in owners)))
    return rules


def path_owners(rules: list[tuple[re.Pattern, tuple[str, ...]]], path: str) -> tuple[str, ...] | None:
    """The owners of `path`: those of the last line that matches it, as on GitHub; None when no line matches."""
    found = None
    for pattern, owners in rules:
        if pattern.fullmatch(path):
            found = owners
    return found


def file_at(gh: "GitHub", name: str, main: str) -> str | None:
    """The text of the file `name` at `main`, from GitHub's contents API; None when main has no such file."""
    try:
        answer = gh.get(f"/repos/{gh.repo}/contents/{name}?ref={main}")
    except Failure as error:
        if FILE_ABSENT.match(str(error)):  # absent at main; any other 404 fails the check
            return None
        raise
    if not isinstance(answer, dict) or answer.get("type") != "file" or answer.get("encoding") != "base64":
        raise Failure(f"GitHub's answer for {name} at {short(main)} is not a file's base64 content")
    return base64.b64decode(answer.get("content") or "").decode("utf-8")


def main_codeowners(gh: "GitHub", main: str) -> tuple[str | None, list[tuple[re.Pattern, tuple[str, ...]]], list[str]]:
    """main's CODEOWNERS, the first of CODEOWNERS_FILES that main has (None if none), its rules, and the logins it lists
    as owners anywhere, teams and email addresses aside."""
    for name in CODEOWNERS_FILES:
        text = file_at(gh, name, main)
        if text is not None:
            rules = codeowners_rules(text)
            return name, rules, sorted({o for _, who in rules for o in who if "/" not in o and "@" not in o},
                                       key=str.casefold)
    return None, [], []


def code_owners(gh: "GitHub", number: int, main: str, changed: int | None, codeowners: tuple | None = None) -> dict:
    """The code owners of each path the pull request changes, as main's CODEOWNERS names them (main_codeowners, or
    `codeowners` when read already):
    none for a path that no line covers or whose line names no one. With `file` the CODEOWNERS file read (None if main
    has none), `unowned` the paths without code owners, and `listed_in_part` whether GitHub listed fewer files than the
    pull request changes (`changed`), or as many as it lists, so that some paths may be missing."""
    # `logins`, the owners CODEOWNERS lists anywhere, have write access when GitHub will not say
    # (repository_permissions).
    found, rules, logins = codeowners or main_codeowners(gh, main)
    listed = gh.paged(f"/repos/{gh.repo}/pulls/{number}/files", max_pages=LISTED_FILES // 100)
    paths = sorted({p for f in listed for p in (f.get("filename"), f.get("previous_filename")) if p})
    owners, unowned = {}, []
    for path in paths:
        named = path_owners(rules, path)
        if not named:
            unowned.append(path)
        owners[path] = list(named or ())
    return {"file": found, "owners": owners, "unowned": unowned, "owner_logins": logins,
            "listed_in_part": len(listed) >= LISTED_FILES or (changed is not None and len(listed) < changed)}


def repository_permissions(gh: "GitHub", logins) -> dict[str, str | None]:
    """Each login's permission on the repository, each read once: its role (admin, maintain, write, triage, read, or a
    custom role's name), or, for a custom role, its base permission when that is write or admin; None when GitHub
    refuses to say (a 403 with its push-access refusal, as under a token without push access, or a plain 404), so that
    summarize_reviews falls back to CODEOWNERS and the association. A rate limit's 403, primary or secondary, any
    other 403, any other error, and an answer without a permission fail the check (Failure). A login that is no GitHub
    login is never asked and left out, so that its approval is set aside. In GitHub Actions the job's GITHUB_TOKEN
    (metadata read) is expected to read it: to be confirmed when CI runs again (test_repository_permissions)."""
    found: dict[str, str | None] = {}
    for login in sorted(set(logins), key=str.casefold):
        if not re.fullmatch(r"[A-Za-z0-9](?:[A-Za-z0-9-]*[A-Za-z0-9])?", login):
            continue  # never asked: absent, so that summarize_reviews sets its approval aside (not read)
        try:
            answer = gh.get(f"/repos/{gh.repo}/collaborators/{login}/permission")
        except Failure as error:
            refused = PERMISSION_REFUSED_STATUS.match(str(error))  # the status GitHub answered, never a body's text
            said = (refused.group(2) or "") if refused else ""
            if refused and not RATE_LIMITED.search(said) \
                    and (refused.group(1) == "404" or PUSH_ACCESS_REFUSAL.search(said)):
                found[login] = None
                continue
            raise
        role = answer.get("role_name") if isinstance(answer, dict) else None
        base = answer.get("permission") if isinstance(answer, dict) else None
        if not role and not base:
            raise Failure(f"GitHub's answer about {login}'s permission on the repository names none")
        found[login] = role if role in WRITE_PERMISSIONS else base if base in ("admin", "write") else role or base
    return found


def summarize_reviews(reviews: list[dict], head: str | None = None, author: str | None = None,
                      writers: list[str] | tuple = (), owners: dict | None = None,
                      permissions: dict | None = None, listed: list[str] | tuple = ()) -> dict:
    """The change requests that stand, and the approvals of `head` that count.

    A person's latest review stands: their later approval or dismissal replaces their change request, a
    comment does not. A `[bot]` login's reviews speak for no one in particular (see is_bot): its approvals
    count for nothing, neither as an approval nor against a change request, and each of its change
    requests stands until it is dismissed. An approval counts when it is its reviewer's latest review, of
    `head`, by someone other than `author` with write access to the repository who is a code owner of every changed
    path that CODEOWNERS covers (`owners`, path to its code owners, as code_owners gives them: none for a path it does
    not cover): a code owner with write access, as GitHub counts code owners. When no changed path is covered, write
    access alone suffices. Write access, in order: the login's permission (`permissions`, as repository_permissions
    reads it), which decides when GitHub gave it (one of WRITE_PERMISSIONS, or not); when GitHub refused to say
    (None), a login CODEOWNERS lists as an owner (`listed`); otherwise an owner, member or collaborator by the
    review's association (APPROVER_ASSOCIATIONS). A login whose permission was never asked, or that none of these
    gives write access, is set aside. And, with
    EXCLUDE_COMMIT_WRITERS, who wrote none of its commits (`writers`, as commit_writers gives them). The other
    approvals of `head` by a person other than `author` are set aside, each saying why. `covered` counts the changed
    paths with code owners, and `owners_of_all` names those who own every one of them. Without `owners` (unread), or
    with no changed path, no approval counts."""
    latest_by_user, bot_requests = {}, []
    for review in sorted(reviews, key=lambda r: (r.get("submitted_at") or "", r.get("id") or 0)):
        login = (review.get("user") or {}).get("login") or ""
        state = review.get("state")
        if state not in ("APPROVED", "CHANGES_REQUESTED", "DISMISSED"):
            continue
        entry = {"id": review.get("id"), "state": state, "commit": review.get("commit_id"),
                 "submitted_at": review.get("submitted_at"), "login": login,
                 "association": review.get("author_association")}
        if not is_bot(login):
            latest_by_user[login] = entry
        elif state == "CHANGES_REQUESTED":
            bot_requests.append(entry)
    people = latest_by_user.values()
    wrote = {login.casefold() for login in writers}
    covered = {path: who for path, who in (owners or {}).items() if who}  # paths a CODEOWNERS line names owners for
    every = set.intersection(*({o.casefold() for o in who} for who in covered.values())) if covered else set()
    owners_of_all = sorted({o for who in covered.values() for o in who if o.casefold() in every}, key=str.casefold)
    perms = {login.casefold(): value for login, value in (permissions or {}).items()}
    owners_listed = {login.casefold() for login in listed}
    approvals, set_aside = [], []
    for e in people:
        if e["state"] != "APPROVED" or not head or e["commit"] != head or not e["login"] \
                or e["login"].casefold() == (author or "").casefold():
            continue
        if EXCLUDE_COMMIT_WRITERS and e["login"].casefold() in wrote:  # F2, separable
            set_aside.append(dict(e, why=f"{e['login']} wrote one of its commits"))
        elif not owners:
            set_aside.append(dict(e, why="the changed paths' code owners were not read" if owners is None
                                  else "it lists no changed path"))
        elif e["login"].casefold() not in perms:  # write access, for every approval
            set_aside.append(dict(e, why=f"{e['login']}'s permission on the repository was not read"))
        elif perms[e["login"].casefold()] is not None and perms[e["login"].casefold()] not in WRITE_PERMISSIONS:
            set_aside.append(dict(e, why=f"{e['login']} has no write access to the repository "
                                        f"({perms[e['login'].casefold()]})"))  # GitHub said: no fallback
        elif perms[e["login"].casefold()] is None and e["login"].casefold() not in owners_listed \
                and e["association"] not in APPROVER_ASSOCIATIONS:
            set_aside.append(dict(e, why=f"{e['login']}'s permission on the repository could not be read "
                                        f"({PERMISSION_REFUSED}), and CODEOWNERS does not list {e['login']}, who is "
                                        f"not an owner, member or collaborator ({e['association'] or 'not said'})"))
        elif covered and e["login"].casefold() not in every:
            set_aside.append(dict(e, why=f"{e['login']} is not a code owner of every changed path that CODEOWNERS "
                                        "covers"))
        else:
            value = perms[e["login"].casefold()]
            approvals.append(dict(e, write="permission" if value is not None else
                                  "codeowners" if e["login"].casefold() in owners_listed else "association"))
    return {"change_requests": [e for e in people if e["state"] == "CHANGES_REQUESTED"] + bot_requests,
            "approvals": approvals, "set_aside": set_aside, "covered": len(covered), "owners_of_all": owners_of_all}


DETAILS_URL = re.compile(r"/actions/runs/(\d+)/job/(\d+)")


_YAML_KEY = re.compile(r"""\s*(?:"([^"\\]*)"|'([^']*)'|([A-Za-z0-9_-]+)):(?:\s+(.*?))?\s*$""")


def _yaml_code(line: str) -> str:
    """`line` without a trailing comment: a `#` after a space, outside quotes."""
    quote = None
    for i, char in enumerate(line):
        if quote:
            quote = None if char == quote else quote
        elif char in "'\"":
            quote = char
        elif char == "#" and (i == 0 or line[i - 1].isspace()):
            return line[:i].rstrip()
    return line.rstrip()


def _job_names(text: str) -> list[str]:
    return _read_jobs(text)[0]


def _read_jobs(text: str) -> tuple[list[str], bool]:
    """The check names of the jobs in one workflow file, and whether it understood every job: each
    job's own `name:`, else its id. A job it cannot read in full (a flow mapping, a merge key, a name
    that is an expression, a block scalar or an alias, any property it does not understand) is left
    out, and the file is then not understood, so that its runs stay unknown. Reads only the layout
    GitHub's workflows use: `jobs:` at the left margin, job ids one level in."""
    names: list[str] = []
    in_jobs, job_indent, property_indent, job, name, broken = False, None, None, None, None, False
    understood, saw_jobs = True, False

    def finish() -> None:
        nonlocal understood
        if job is not None and not broken:
            names.append(job if name is None else name)
        elif broken:
            understood = False

    def key_of(found) -> str:
        return found.group(1) if found.group(1) is not None else found.group(2) if found.group(2) is not None \
            else found.group(3)

    for raw in text.splitlines():
        line = _yaml_code(raw)
        if not line.strip():
            continue
        indent = len(line) - len(line.lstrip())
        if indent == 0:
            finish()
            job, name, broken, job_indent, property_indent = None, None, False, None, None
            found = _YAML_KEY.match(line)
            in_jobs = bool(found) and key_of(found) == "jobs" and not found.group(4)
            saw_jobs = saw_jobs or in_jobs or (bool(found) and key_of(found) == "jobs")
            if found and key_of(found) == "jobs" and found.group(4):
                understood = False  # `jobs: {...}`
            continue
        if not in_jobs:
            continue
        if job_indent is None or indent <= job_indent:
            finish()
            found = _YAML_KEY.match(line)
            job_indent, property_indent, name = indent, None, None
            job = key_of(found) if found else None
            broken = not found or bool(found.group(4)) or job is None  # `guard: {...}` or worse
            continue
        if job is None:
            continue
        property_indent = property_indent or indent
        if indent != property_indent:
            continue  # inside a property: steps, with, env, ...
        found = _YAML_KEY.match(line)
        if not found:
            broken = True  # a property it cannot read, `<<: *defaults` among them
        elif key_of(found) == "name":
            value = found.group(4) or ""
            if len(value) > 1 and value[0] == value[-1] and value[0] in "'\"":
                value = value[1:-1]
            elif value[:1] in ("|", ">", "*", "&", "!", "{", "[", "'", '"'):
                value = ""  # a block scalar, an alias, an anchor, a tag, a flow value: not read here
            if value and "${{" not in value:
                name = value
            else:
                broken = True
    finish()
    return names, understood and saw_jobs  # an indented document, say, has no `jobs:` at the left margin


def workflow_jobs(git: "Git", commit: str) -> tuple[dict[str, set[str]], set[str]]:
    """Which workflow files at `commit` define a job of each check name, and the files with a job it
    could not read. A required check is authenticated by its workflow file, since a pull request can
    add a workflow with a job of the same name."""
    paths = [p for p in git.out("ls-tree", "-z", "--name-only", commit, ".github/workflows/").split("\0")
             if p.endswith((".yml", ".yaml"))]
    oids = {path: git.out("rev-parse", f"{commit}:{path}") for path in paths}
    git.prefetch(set(oids.values()))
    texts = git.blobs(set(oids.values()))
    jobs: dict[str, set[str]] = {}
    unreadable = set()
    for path, oid in oids.items():
        names, understood = _read_jobs(texts.get(oid, ""))
        for name in names:
            jobs.setdefault(name, set()).add(path)
        if not understood:
            unreadable.add(path)
    return jobs, unreadable


DATA = ("graph/taxonomy.json", "graph/taxonomy/**/*.json", "graph/references/*.bib", "scripts/mathgraph-map.jsonl",
        "scripts/card-moves.jsonl", "scripts/card-moves.d/*.jsonl", "blueprint/links/*.jsonl",
        "graph/links/*/af_*.json", "NOTICE", "LICENSE")
"""The content that the checks read, by path (`*` within a directory, `**` across any): the topic
taxonomy (its core and a file a placement), the bibliography (a file an entry), the mathgraph map, the card-move
ledger and its fragments, the wiki's links (in blueprint/ before the move, then a file a row in graph/links/), and the
attribution notice and licence. Below graph/links/, graph/taxonomy/ and graph/references/, a file is data only in the
exact shape of its entity's file (DATA_SHAPES). The combined files the graph data cutover retired
(graph/links/*.jsonl, scripts/taxonomy.json) are listed no more, so that a pull request that brings one back counts
as code and fails closed. Proofs and graph changes edit them, and main changes
some of them with almost every merge. The blueprint's area map (atlas.json) and task priorities are settings that scripts
read, not records: code. Documentation (`.md`) and Lean modules
outside scripts/ are content too (see is_data).

Each entry names a layout that holds records, not a directory: a schema, a policy or a checker that
lands beside them, in any format or language, is not data. Every other file counts as code (see
is_check_code), so a new kind of data file needs a maintainer until it is listed here: a list grows by
review, never by guessing.

Preflight never reads data, so data must not decide which other files the checks use: a test, which
every pull request's CI runs (repository integrity runs scripts/check.sh, and with it these tests),
fails if any string in the JSON listed here names a tracked file that is not data."""


# The graph's data files, one an entity, each named by what it holds (scripts/graph/fragments.py, whose names a test
# holds these to): a row's in the folder of its article id's first two hexadecimal digits, a placement's by its module,
# a path of Lean identifiers, and a bibliography entry's by its citation key. Below these folders nothing else is data:
# another file there, a Markdown or a Lean file among them, counts as code and fails closed.
DATA_SHAPES = {"graph/links/": re.compile(r"graph/links/([0-9a-f]{2})/af_\1[0-9a-f]{22}\.json"),
               "graph/taxonomy/": re.compile(r"graph/taxonomy/[A-Za-z0-9_]+(?:/[A-Za-z0-9_]+)+\.json"),
               "graph/references/": re.compile(r"graph/references/[A-Za-z][A-Za-z0-9_-]*\.bib")}


def is_data(path: str) -> bool:
    """Whether `path` is content that the checks check: see DATA, and DATA_SHAPES for the graph's data files. Nothing
    in autoform/, AutoformBot's engine, is: its prompts, templates, reference docs and Lean probes are code."""
    if path.startswith("autoform/"):
        return False
    for folder, shape in DATA_SHAPES.items():
        if path.startswith(folder):
            return shape.fullmatch(path) is not None
    if path.endswith(".lean"):
        return not path.startswith(("scripts/", ".github/"))  # a module CI builds, not a checker
    return path.endswith(".md") or any(_layout(path.split("/"), entry.split("/")) for entry in DATA)


def _layout(parts: list[str], pattern: list[str]) -> bool:
    """Whether a path's components match a DATA entry's: `*` within one, `**` any number of them."""
    if not pattern:
        return not parts
    if pattern[0] == "**":
        return any(_layout(parts[index:], pattern[1:]) for index in range(len(parts) + 1))
    return bool(parts) and fnmatch.fnmatchcase(parts[0], pattern[0]) and _layout(parts[1:], pattern[1:])


def is_check_code(path: str, mode: str | None = None) -> bool:
    """Whether a file is code for the required checks rather than data that they check: everything
    that is not data (see DATA and is_data), and any file of code's kind wherever it is (see
    is_code_kind). Nothing is traced from the workflows: they run scripts and read files in ways that
    text cannot always tell (a fixture opened next to a test, a nested action, a Makefile), so any
    file that is not listed as data counts, whether or not a check uses it. What is unlisted fails
    closed: at worst a hand check or a refresh, never a change to the checks that nobody vouched for.

    The difference is who can vouch for a change. A pull request's runs use its own copy of the code
    that checks it, so a change to that code needs a maintainer. Data is content that the checks check:
    the merge group checks the combination with main and the queue ahead, so a change to it, by the
    pull request, on main or in the queue, is no reason for a hand check. Most pull requests change
    only data (a proof renames its taxonomy key), and main changes it with almost every merge."""
    return is_code_kind(path, mode) or not is_data(path)


def is_code_kind(path: str, mode: str | None = None) -> bool:
    """Whether `path` is code by its kind alone, which no list of data overrules: anything under
    .github/, anything but a regular file (`mode`, when known, other than 100644: an executable, a
    symbolic link, whose target is not data by being listed, a submodule), a script, a dependency
    manifest, a Lean checker under scripts/, a Lake configuration written in Lean (lakefile.lean, read
    in place of lakefile.toml), and git's own configuration (a .gitattributes changes the bytes a
    checkout gives and how files merge)."""
    return (path.startswith(".github/") or mode not in (None, "100644") or bool(re.search(_SCRIPT, path))
            or bool(_MANIFEST.search(path)) or (path.startswith("scripts/") and path.endswith(".lean"))
            or path.rsplit("/", 1)[-1] in (".gitattributes", ".gitmodules", ".gitignore", ".lfsconfig", "lakefile.lean"))


def is_code_change(path: str, modes) -> bool:
    """Whether a change to `path`, with `modes` on its sides (000000 for a side without it), touches
    code: a file that is code on either side, so that a lost or gained executable bit counts."""
    return any(is_check_code(path, mode) for mode in [m for m in modes if m != "000000"] or [None])


_SCRIPT = r"\.(?:py|sh|bash|js|mjs|cjs|ts|rb|pl|lua)$"
_MANIFEST = re.compile(r"(?:^|/)(?:(?:requirements|constraints)[\w.-]*\.(?:txt|in)|pyproject\.toml|setup\.(?:cfg|py)"
                       r"|Pipfile(?:\.lock)?|poetry\.lock|uv\.lock|package(?:-lock)?\.json|yarn\.lock|pnpm-lock\.yaml"
                       r"|Gemfile(?:\.lock)?|go\.(?:mod|sum)|Cargo\.(?:toml|lock))$")


class Provenance:
    """Whose GitHub Actions check runs on the head are: "ours" when the workflow run is a pull_request or
    pull_request_target run that GitHub lists with this pull request and this base, "foreign" when it
    lists only other pull requests or another base, else "unknown". Another pull request with the same
    head can have runs there too. GitHub lists no pull request for a fork's runs: for a fork's pull request
    (`head_repo`, the fork it comes from), a run that lists none is ours when it ran on the pull request's
    `head` from that fork, else unknown. Such a run does not say which base it tested, and a fork's branch
    can back pull requests to different bases: the merge group, which runs every required check against
    main, decides. With `workflows` (see workflow_jobs), a run from another workflow file than the one on
    main that defines the job is foreign, and a job that no workflow on main defines is unknown. At most
    `budget` workflow runs are read."""

    def __init__(self, gh: GitHub, number: int, base_ref: str, budget: int = 20,
                 workflows: dict[str, set[str]] | None = None, unreadable: set[str] | None = None,
                 head: str | None = None, head_repo: str | None = None):
        self.gh, self.number, self.base_ref = gh, number, base_ref
        self.budget, self.runs, self.workflows, self.unreadable = budget, {}, workflows, unreadable or set()
        self.fork_identity = (head, head_repo) if head and head_repo and head_repo != gh.repo else None  # see whose

    def run(self, run_id: int) -> dict | None:
        if run_id not in self.runs:
            if len(self.runs) >= self.budget:
                return None
            try:
                self.runs[run_id] = self.gh.get(f"/repos/{self.gh.repo}/actions/runs/{run_id}")
            except Failure:
                self.runs[run_id] = None
        return self.runs[run_id]

    def whose(self, check: dict) -> str:
        if (check.get("app") or {}).get("id") != ACTIONS_APP_ID:
            return "ours"  # another app: nothing to tie it to a pull request
        found = DETAILS_URL.search(check.get("details_url") or "")
        if found and check.get("id") is not None and int(found.group(2)) != check.get("id"):
            return "foreign"  # an Actions job's check run carries the job's id: this one only points at a job
        run = self.run(int(found.group(1))) if found else None
        if not run:
            return "unknown"
        suite = (check.get("check_suite") or {}).get("id")
        if suite is not None and run.get("check_suite_id") is not None and suite != run.get("check_suite_id"):
            return "foreign"  # not in that run's check suite
        if self.workflows is not None:
            paths = self.workflows.get(check.get("name"))
            if not paths:
                return "unknown"  # no workflow on main defines that job
            path = (run.get("path") or "").split("@", 1)[0]
            if not path:
                return "unknown"  # nothing says which workflow it came from
            if path not in paths:  # a job of the same name in another workflow, which a pull request can add,
                return "unknown" if path in self.unreadable else "foreign"  # unless that file was not read in full
        if run.get("event") not in ("pull_request", "pull_request_target"):
            return "foreign"
        associated = run.get("pull_requests")
        if not associated:  # nothing says which pull request, or which base, it tested; for a fork's pull
            # request, its own head and fork tie a run that lists none, as GitHub lists none for a fork's runs
            ran = (run.get("head_sha"), (run.get("head_repository") or {}).get("full_name"))
            return "ours" if associated == [] and self.fork_identity and ran == self.fork_identity else "unknown"
        mine = [pr for pr in associated if pr.get("number") == self.number]
        if not mine:
            return "foreign"  # it lists only other pull requests
        if len(mine) < len(associated):
            return "unknown"  # another pull request has the same head: which one's run it is, is unknown
        bases = {(pr.get("base") or {}).get("ref") for pr in mine}
        return "ours" if bases == {self.base_ref} else "foreign"

    def ours(self, check: dict) -> bool:
        return self.whose(check) == "ours"

    def latest(self, checks: list[dict]) -> tuple[dict | None, str]:
        """The newest of `checks` that is not foreign, and whose it is; newest first, stopping there."""
        for check in sorted(checks, key=lambda c: c.get("id") or 0, reverse=True):
            whose = self.whose(check)
            if whose != "foreign":
                return check, whose
        return None, "none"


def _status_outcome(status: dict) -> dict:
    """A commit status as a check run's status and conclusion: pending is unfinished, success passes, and anything
    else fails (a status is never skipped or neutral)."""
    state = status.get("state")
    if state == "pending":
        return {"status": "in_progress", "conclusion": None}
    return {"status": "completed", "conclusion": state if state in ("success", "failure", "error") else "unknown"}


def _severity(outcome: dict) -> int:
    """0 for a passing outcome, 1 for an unfinished one, 2 for a failed one."""
    return 1 if outcome["status"] != "completed" else 0 if outcome["conclusion"] in PASSED else 2


def summarize_checks(runs: list[dict], required: list[dict], statuses: list[dict] | None = None,
                     provenance: Provenance | None = None) -> dict:
    """The latest run of each check that main's rules require from the app that must report it, skipping the runs
    of other pull requests (see Provenance), and the failed advisory checks. A latest run that cannot be tied to this
    pull request counts as not passed. A commit status of the check's name names no app: it can hold any check back
    (fail it, or keep it unfinished), but pass, or stand in for a missing run of, only a check that requires none."""
    latest: dict = {}
    for run in runs:
        for key in (run.get("name"), (run.get("name"), (run.get("app") or {}).get("id"))):
            if key not in latest or (run.get("id") or 0) > (latest[key].get("id") or 0):
                latest[key] = run  # check run ids grow with time, also for a run that has not started
    result = []
    for check in required:
        context, app_id = check["context"], check.get("integration_id")
        if context == "guard":  # bump-guard.yml's run alone: no other app's check named guard
            if app_id not in (None, ACTIONS_APP_ID):
                result.append({"name": context, "status": "unknown", "conclusion": None, "url": None,
                               "conflict": f"main's rules pin guard to app {app_id}, not GitHub Actions"})
                continue
            app_id = ACTIONS_APP_ID
        candidates = [r for r in runs if r.get("name") == context and
                      (app_id is None or (r.get("app") or {}).get("id") == app_id)]
        if provenance is None:
            run, whose = max(candidates, key=lambda r: r.get("id") or 0, default=None), "ours"
        else:
            run, whose = provenance.latest(candidates)
        status = next((s for s in statuses or [] if s.get("context") == context), None)
        held = _status_outcome(status) if status else None
        if run:
            entry = {"name": context, "status": run.get("status"), "conclusion": run.get("conclusion"),
                     "url": run.get("html_url") or run.get("details_url")}
            if whose == "unknown":  # its outcome still counts against it; only a pass needs tying
                entry["provenance"] = "unknown"
            else:
                found = DETAILS_URL.search(run.get("details_url") or "")
                entry.update(run=int(found.group(1)) if found else None, started_at=run.get("started_at"),
                             completed_at=run.get("completed_at"))
        elif held and app_id is None:
            entry = {"name": context, **held, "url": status.get("target_url")}
        else:
            entry = {"name": context, "status": None, "conclusion": None, "url": None}
        if held and _severity(held) > _severity(entry):
            entry.update(held, url=status.get("target_url"))
        result.append(entry)
    covered = {c["context"] for c in required}
    advisory_failed = sorted({run["name"] for key, run in latest.items() if isinstance(key, str)
                              and key not in covered and run.get("conclusion") in ("failure", "timed_out")})
    return {"required": result, "advisory_failed": advisory_failed}


# --------------------------------------------------------------------------------------------------
# Git


class Cache:
    """Answers kept between runs, in a file beside the clone. What cannot change stays: a blob's size
    and the merge of two commits, which is how the merges of main and the queue ahead are reused by every
    run until main or the queue moves. Main's rules stay a few minutes (see get_required), and not at
    all when `fresh` is set, as before an enqueue. Runs take turns on the clone, and so on the file."""

    LIMIT = 50000  # entries; the oldest go first

    def __init__(self, path: Path | None = None):
        self.path, self.entries, self.dirty, self.fresh = path, {}, False, False
        if path is not None:
            try:
                data = json.loads(path.read_text())
                if isinstance(data, dict) and data.get("version") == CACHE_VERSION and isinstance(data.get("entries"), dict):
                    self.entries = data["entries"]
            except (OSError, ValueError):
                pass  # none yet, or unreadable: start empty

    def get(self, key: str):
        item = self.entries.get(key)
        if not isinstance(item, list) or len(item) != 2:
            return None
        expires, value = item
        if expires and (self.fresh or time.time() > expires):
            return None
        return value

    def put(self, key: str, value, ttl: float | None = None) -> None:
        self.entries.pop(key, None)
        self.entries[key] = [time.time() + ttl if ttl else 0, value]
        self.dirty = True

    def save(self) -> None:
        if self.path is None or not self.dirty:
            return
        for key in list(self.entries)[:max(0, len(self.entries) - self.LIMIT)]:
            del self.entries[key]
        temporary = self.path.with_name(self.path.name + ".tmp")
        temporary.write_text(json.dumps({"version": CACHE_VERSION, "entries": self.entries}))
        os.replace(temporary, self.path)
        self.dirty = False


CACHE_VERSION = 1


class Git:
    """The bare blobless clone that the conflict and duplicate checks run in."""

    def __init__(self, git_dir: Path, url: str):
        self.dir = git_dir
        self.url = url
        self.read: dict[str, int] = {}  # the size of each file read so far
        self.attr_source: bool | None = None  # whether this git has --attr-source
        self.lazy_guard: bool | None = None  # whether this git has --no-lazy-fetch
        self.attribute_base: tuple[str, dict[str, str]] | None = None  # see attributes
        self.size_oracle = None  # oids -> their sizes, from the remote, before downloading (see prefetch)
        self.admitted: dict[str, int] = {}  # the blobs this run has downloaded, or is about to, and their sizes
        self.cache = Cache()  # in memory unless main() gives it a file
        self.names_key: bytes | None = None  # authenticates the store of main's declaration names (blob_entries)
        self.merges = 0  # the merges asked for, cached ones too: the work that bounds a search
        self.version: str | None = None  # git's own, which a merge's result depends on
        self.config_id: str | None = None  # the clone's configuration, likewise
        # The trees it merges come from pull requests: their .gitattributes may name a merge driver.
        # Git reads no global or system configuration, where such a driver could be defined, and gets
        # no credentials; the repository is public.
        kept = {key: value for key, value in os.environ.items()
                if (not key.startswith("GIT_") or key in ("GIT_SSL_CAINFO", "GIT_SSL_CAPATH", "GIT_PROXY_SSL_CAINFO"))
                and not re.search(r"TOKEN|SECRET|PASSWORD|CREDENTIAL|ASKPASS", key.upper())}
        self.env = dict(kept, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1", GIT_ATTR_NOSYSTEM="1",
                        # nor the user's attributes file, which git reads even without configuration
                        GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="core.attributesFile", GIT_CONFIG_VALUE_0=os.devnull,
                        GIT_TERMINAL_PROMPT="0",
                        GIT_AUTHOR_NAME="preflight", GIT_AUTHOR_EMAIL="preflight@localhost",
                        GIT_AUTHOR_DATE="1000000000 +0000", GIT_COMMITTER_NAME="preflight",
                        GIT_COMMITTER_EMAIL="preflight@localhost", GIT_COMMITTER_DATE="1000000000 +0000")

    def run(self, *args: str, input: str | None = None, check: bool = True) -> subprocess.CompletedProcess:
        process = subprocess.run(["git", "--git-dir", str(self.dir), *args], input=input, text=True,
                                 capture_output=True, env=self.env)
        if check and process.returncode != 0:
            raise Failure(f"git {' '.join(args[:3])}: {process.stderr.strip()[:500]}")
        return process

    def out(self, *args: str, input: str | None = None) -> str:
        return self.run(*args, input=input).stdout.strip()

    @contextlib.contextmanager
    def locked(self):
        """Let one run at a time use the clone, from reading the queue to queueing."""
        try:
            import fcntl
        except ImportError:  # not on Unix: run unlocked
            yield
            return
        self.dir.parent.mkdir(parents=True, exist_ok=True)
        with open(f"{self.dir}.lock", "w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            yield

    def ensure(self) -> None:
        if (self.dir / "HEAD").exists():
            if self.run("config", "--get", "preflight.managed", check=False).stdout.strip() != "true":
                raise Failure(f"{self.dir} exists and was not made by preflight.py; pass another --git-dir")
            if self.run("config", "--get", "remote.origin.url", check=False).stdout.strip() != self.url:
                raise Failure(f"{self.dir} is a clone of another repository; pass another --git-dir")
            if self.out("rev-parse", "--is-shallow-repository") == "true":
                raise Failure(f"{self.dir} is shallow; delete it so that preflight.py clones it again")
            self.check_attributes()
            return
        self.dir.parent.mkdir(parents=True, exist_ok=True)
        process = subprocess.run(["git", "clone", "--quiet", "--bare", "--no-tags", "--filter=blob:none", "--template=",
                                  self.url, str(self.dir)], text=True, capture_output=True, env=self.env)
        if process.returncode != 0:
            raise Failure(f"git clone {self.url}: {process.stderr.strip()[:500]}")
        self.check_attributes()
        self.run("config", "preflight.managed", "true")

    def check_attributes(self) -> None:
        """Refuse a clone whose own info/attributes would change how merges are simulated."""
        attributes = self.dir / "info" / "attributes"
        if attributes.exists() and attributes.read_text(errors="replace").strip():
            raise Failure(f"{attributes} would change how merges are simulated; empty it or pass another --git-dir")

    def fetch(self, refspecs: list[str]) -> None:
        self.run("fetch", "--quiet", "--no-tags", "--force", "--filter=blob:none", "origin", *refspecs)

    def pull_refs(self, numbers: list[int]) -> dict[str, str]:
        """The commit that each of these pull requests' refs/pull/N/head and refs/pull/N/merge names on the remote, by
        ref; a ref the remote lacks is absent."""
        wanted = {f"refs/pull/{n}/{kind}" for n in numbers for kind in ("head", "merge")}
        refs = {}
        for line in self.out("ls-remote", "origin", *sorted(wanted)).splitlines() if wanted else []:
            sha, _, ref = line.partition("\t")
            if ref in wanted:  # a pattern also matches the tail of a longer name
                refs[ref] = sha
        return refs

    def rev_parse(self, ref: str) -> str | None:
        process = self.run("rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}", check=False)
        return process.stdout.strip() or None

    def is_ancestor(self, ancestor: str, descendant: str) -> bool:
        return self.run("merge-base", "--is-ancestor", ancestor, descendant, check=False).returncode == 0

    def merge_base(self, a: str, b: str) -> str | None:
        return self.run("merge-base", a, b, check=False).stdout.strip() or None

    def merge_tree(self, ours: str, theirs: str) -> dict:
        """Merge `theirs` into `ours` as GitHub would, with the .gitattributes of `ours` (a bare clone has
        none of its own), so that `-merge` or `merge=binary` count; no merge driver is configured."""
        self.merges += 1
        if self.attr_source is None:  # --attr-source needs git 2.41
            self.attr_source = self.run("--attr-source=" + EMPTY_TREE, "version", check=False).returncode == 0
        if self.attr_source:
            prefix = [f"--attr-source={ours}"]
        elif any(path.rsplit("/", 1)[-1] == ".gitattributes"
                 for path in self.out("ls-tree", "-r", "-z", "--name-only", ours).split("\0")):
            raise Failure(f"{short(ours)} has .gitattributes, which this git cannot apply to a simulated merge; "
                          "use git 2.41 or later")
        else:
            prefix = []
        if self.version is None:
            self.version = self.out("version")
        if self.config_id is None:  # the configuration git applies here, included files too, may change a merge
            listed = self.run("config", "--list", "-z", check=False).stdout
            self.config_id = hashlib.sha1(listed.encode()).hexdigest()[:12]
        key = f"merge:{self.version}:{self.config_id}:{bool(prefix)}:{ours}:{theirs}"
        known = self.cache.get(key)  # the same two commits merge the same way, run after run
        if isinstance(known, dict) and self.present(known.get("tree") or ZERO_OID):
            return {"clean": known["clean"], "tree": known["tree"], "files": list(known["files"])}
        guard = ["--no-lazy-fetch"] if self.guarded() else []
        # What a merge reads, admitted by size first (see prefetch): the attributes of `ours`, which git would
        # skip unread with only a warning, and the three sides of each file that both sides change.
        attributes = self.attributes(ours)
        sides = set()
        for base in self.run("merge-base", "--all", ours, theirs, check=False).stdout.split():
            ours_changes = {path: (old, new) for old, new, path in self.diff_raw(base, ours, ())}
            for old, new, path in self.diff_raw(base, theirs, ()):
                if path in ours_changes:
                    sides |= {old, new, *ours_changes[path]}
        self.prefetch(attributes)
        unread = [oid for oid in attributes if not self.present(oid)]  # before the sides: their limit is larger
        if unread:
            raise Failure(f"{short(ours)} has a .gitattributes that preflight could not download ({unread[0]})")
        self.prefetch(sides, MAX_MERGE_BLOB_BYTES)  # merged by git alone, never read here
        for _ in range(50):  # anything else a merge reads (renamed files): admitted by size, then merged again
            process = self.run(*guard, *prefix, "merge-tree", "--write-tree", "--name-only",
                               "--no-messages", "-z", ours, theirs, check=False)
            needed = {oid for oid in re.findall(r"\b[0-9a-f]{40}\b", process.stderr) if oid not in (ours, theirs)}
            if process.returncode in (0, 1) or not needed:
                break
            before = set(self.admitted)
            self.prefetch(needed, MAX_MERGE_BLOB_BYTES)
            if not set(self.admitted) - before and self.size_oracle is not None:
                break  # nothing more admitted: fail below
        if process.returncode not in (0, 1):
            raise Failure(f"git merge-tree {short(ours)} {short(theirs)}: {process.stderr.strip()[:500]}")
        fields = [f for f in process.stdout.split("\0") if f]
        result = {"clean": process.returncode == 0, "tree": fields[0], "files": fields[1:]}
        self.cache.put(key, result)
        return dict(result, files=list(result["files"]))

    def commit_tree(self, tree: str, parents: list[str], message: str) -> str:
        args = ["commit-tree", tree, "-m", message]
        for parent in parents:
            args += ["-p", parent]
        return self.out(*args)

    def last_change(self, ref: str, paths: tuple[str, ...]) -> dict | None:
        line = self.out("log", "--first-parent", "-1", "--format=%H%x00%s", ref, "--", *paths)
        if not line:
            return None
        sha, subject = line.split("\0", 1)
        found = re.match(r"Merge pull request #(\d+)", subject)
        return {"commit": sha, "subject": subject, "pr": int(found.group(1)) if found else None}

    def root_oids(self, ref: str, paths: tuple[str, ...]) -> dict[str, str]:
        """The blob of each of `paths` (full paths from the root) at `ref`."""
        oids = {}
        for record in self.out("ls-tree", "-z", ref, "--", *paths).split("\0"):
            if record:
                meta, path = record.split("\t", 1)
                oids[path] = meta.split()[2]
        return oids

    def changed_files(self, a: str, b: str) -> list[str]:
        return [p for p in self.out("diff", "--name-only", "--no-renames", "-z", a, b).split("\0") if p]

    def diff_raw(self, a: str, b: str, pathspec: tuple[str, ...] = LEAN_PATHSPEC) -> list[tuple[str, str, str]]:
        """(old blob, new blob, path) for each changed file; a zero blob is an added or deleted side."""
        fields = self.out("diff", "--raw", "--no-renames", "-z", "--no-abbrev", a, b, "--", *pathspec).split("\0")
        changes = []
        for meta, path in zip(fields[0::2], fields[1::2]):
            parts = meta.split()
            if len(parts) >= 4:
                changes.append((parts[2], parts[3], path))
        return changes

    def guarded(self) -> bool:
        """Whether git commands here run without fetching missing objects on demand (--no-lazy-fetch, git
        2.45). With a size oracle they must: anything else would download unchecked files."""
        if self.lazy_guard is None:
            self.lazy_guard = self.run("--no-lazy-fetch", "version", check=False).returncode == 0
        if not self.lazy_guard and self.size_oracle is not None:
            raise Failure("this git would download files whose size preflight has not checked; use git 2.45 or later")
        return self.lazy_guard

    def changed(self, a: str, b: str) -> dict[str, tuple[str, str]]:
        """Each file that differs between `a` and `b`, with its modes in `a` and `b` (000000 for a side
        that lacks it)."""
        fields = self.out("diff", "--raw", "--no-renames", "-z", "--no-abbrev", a, b).split("\0")
        return {path: (meta.split()[0].lstrip(":"), meta.split()[1]) for meta, path in zip(fields[0::2], fields[1::2])
                if len(meta.split()) >= 4}

    def attributes(self, tree: str) -> set[str]:
        """The .gitattributes blobs of `tree`: the first tree is listed once, later ones by their
        difference from it, not by listing every path of every merge."""
        if self.attribute_base is None:
            self.attribute_base = (tree, {r.split("\t", 1)[1]: r.split("\t", 1)[0].split()[2]
                                          for r in self.out("ls-tree", "-r", "-z", tree).split("\0")
                                          if "\t" in r and r.split("\t", 1)[1].rsplit("/", 1)[-1] == ".gitattributes"})
        base, current = self.attribute_base[0], dict(self.attribute_base[1])
        for _, new, path in self.diff_raw(base, tree, (":(glob)**/.gitattributes",)):
            if new == ZERO_OID:
                current.pop(path, None)
            else:
                current[path] = new
        return set(current.values())

    def present(self, oid: str) -> bool:
        """Whether `oid` is in the clone, without downloading it."""
        return subprocess.run(["git", "--git-dir", str(self.dir), "--no-lazy-fetch" if self.lazy_guard else "--no-pager",
                               "cat-file", "-e", oid], capture_output=True,
                              env=dict(self.env, GIT_NO_LAZY_FETCH="1")).returncode == 0

    def sizes(self, oids: set[str]) -> dict[str, int]:
        """The size of each of `oids` in the clone, downloading nothing: Failure for one it lacks."""
        wanted = sorted(set(oids) - {ZERO_OID})
        if not wanted:
            return {}
        checked = subprocess.run(["git", "--git-dir", str(self.dir), "cat-file",
                                  "--batch-check=%(objectname) %(objectsize)"],
                                 input="\n".join(wanted) + "\n", text=True, capture_output=True,
                                 env=dict(self.env, GIT_NO_LAZY_FETCH="1"))
        sizes = {}
        for line in checked.stdout.splitlines():
            oid, _, size = line.partition(" ")
            if not size.isdigit():  # "<oid> missing"
                raise Failure(f"git cat-file: object {oid} is missing")
            sizes[oid] = int(size)
        if checked.returncode != 0 or sizes.keys() != set(wanted):
            raise Failure(f"git cat-file: {checked.stderr.strip()[:300] or 'objects are missing'}")
        return sizes

    def prefetch(self, oids: set[str], limit: int | None = None, budget: bool = True) -> None:
        """Download the missing blobs in one request instead of one request per blob. A pull request
        chooses these files: with `size_oracle` (the sizes GitHub reports, before anything is downloaded),
        none over `limit` (MAX_BLOB_BYTES, or MAX_MERGE_BLOB_BYTES for what only git merges) is fetched
        and the distinct files of the run may not pass MAX_BLOBS_BYTES. Without `budget`, for main's own
        files (see main_names), which no pull request chooses, nothing is bounded before downloading."""
        limit = MAX_BLOB_BYTES if limit is None else limit
        if not set(oids) - {ZERO_OID}:
            return
        wanted = sorted(set(oids) - {ZERO_OID})
        if self.guarded():  # the wanted objects alone, none fetched to answer
            checked = subprocess.run(["git", "--git-dir", str(self.dir), "cat-file", "--batch-check=%(objectname)"],
                                     input="\n".join(wanted) + "\n", text=True, capture_output=True,
                                     env=dict(self.env, GIT_NO_LAZY_FETCH="1")).stdout
            have = {line.split()[0] for line in checked.splitlines() if line and not line.endswith(" missing")}
        else:  # an older git would fetch each missing object to answer: list what the clone has
            have = set(self.out("cat-file", "--batch-check=%(objectname)", "--batch-all-objects").split())
        missing = [oid for oid in wanted if oid not in have]
        if missing and self.size_oracle is not None and budget:
            sizes = {oid: self.cache.get(f"size:{oid}") for oid in missing}  # a blob's size never changes
            asked = [oid for oid, size in sizes.items() if size is None]
            for oid, size in (self.size_oracle(asked) if asked else {}).items():
                if size is not None:
                    sizes[oid] = size
                    self.cache.put(f"size:{oid}", size)
            # A size GitHub does not report is not downloaded either: what needs it then fails, closed.
            missing = [oid for oid in missing if sizes.get(oid) is not None and sizes[oid] <= limit]
            planned = dict(self.admitted, **{oid: sizes[oid] for oid in missing})
            if sum(planned.values()) > MAX_BLOBS_BYTES:  # over every download of this run, reserved before it
                raise Failure(f"the files to download would add up to {sum(planned.values())} bytes, more than the "
                              f"{MAX_BLOBS_BYTES} that preflight downloads in one run")
            self.admitted = planned
        for start in range(0, len(missing), 5000):
            self.run("-c", "fetch.negotiationAlgorithm=noop", "fetch", "--quiet", "--no-tags",
                     "--no-write-fetch-head", "--recurse-submodules=no", "--filter=blob:none", "--stdin",
                     "origin", input="\n".join(missing[start:start + 5000]) + "\n")

    def blobs(self, oids: set[str], budget: bool = True, raw: bool = False) -> dict[str, str] | dict[str, bytes]:
        """The texts of `oids` (their bytes, with `raw`). A pull request chooses these files, so their sizes are checked
        before they are read: none may exceed MAX_BLOB_BYTES, nor the distinct files that one run reads
        MAX_BLOBS_BYTES. With a size oracle, that holds before anything is downloaded (see prefetch).
        Without `budget`, for main's own files (see main_names), only each file's size is bounded."""
        wanted = sorted(oids - {ZERO_OID})
        if not wanted:
            return {}
        self.prefetch(set(wanted), budget=budget)  # see prefetch; then nothing is fetched on demand below
        quiet = dict(self.env, GIT_NO_LAZY_FETCH="1") if self.guarded() else self.env
        checked = subprocess.run(["git", "--git-dir", str(self.dir), "cat-file", "--batch-check=%(objectname) %(objectsize)"],
                                 input="\n".join(wanted) + "\n", text=True, capture_output=True, env=quiet)
        if checked.returncode != 0:  # an object it may not fetch: refused, closed
            raise Failure(f"git cat-file: an object is missing, or larger than the {MAX_BLOB_BYTES} bytes that "
                          f"preflight reads: {checked.stderr.strip()[:300]}")
        for line in checked.stdout.splitlines():
            oid, _, size = line.partition(" ")
            if not size.isdigit():  # "<oid> missing": never mistake it for an empty file
                raise Failure(f"git cat-file: object {oid} is missing, or larger than the {MAX_BLOB_BYTES} bytes "
                              "that preflight reads")
            if int(size) > MAX_BLOB_BYTES:
                raise Failure(f"object {oid} is {int(size)} bytes, more than the {MAX_BLOB_BYTES} that preflight reads")
            if budget:
                self.read[oid] = int(size)
        if sum(self.read.values()) > MAX_BLOBS_BYTES:  # over the distinct files that this run reads
            raise Failure(f"the files to read add up to {sum(self.read.values())} bytes, more than the "
                          f"{MAX_BLOBS_BYTES} that preflight reads in one run")
        process = subprocess.run(["git", "--git-dir", str(self.dir), "cat-file", "--batch"],
                                 input=("\n".join(wanted) + "\n").encode(), capture_output=True, env=quiet)
        if process.returncode != 0:
            raise Failure(f"git cat-file: {process.stderr.decode(errors='replace')[:500]}")
        data, pos, texts = process.stdout, 0, {}
        while pos < len(data):
            end = data.index(b"\n", pos)
            header = data[pos:end].decode().split()
            pos = end + 1
            if len(header) < 3:  # "<oid> missing": never mistake it for an empty file
                raise Failure(f"git cat-file: object {header[0]} is missing")
            size = int(header[2])
            texts[header[0]] = data[pos:pos + size] if raw else data[pos:pos + size].decode("utf-8", errors="replace")
            pos += size + 1
        return texts


# --------------------------------------------------------------------------------------------------
# Lean declarations

# Lean's opaque tokens, each kept whole so that no `--` or `/-` inside one opens a comment: a guillemet name («-- a
# name», also after a backtick), a block comment's start, a line comment, a raw string's start, a string, and a char
# literal ('"', '\\', '«', ...; a quote after a name character is part of the name, as in h'). A lone `"` or `«`
# that no rule completes is an unterminated literal: strip_comments then fails rather than guess where the code is.
_TOP_LEVEL = re.compile(r'«[^»\n]*»|/-|--[^\n]*|(?<![\w.\'])r#*"|"(?:[^"\\]|\\[\s\S])*"'
                        r"|(?<![\w'!?.₀-₉ₐ-ₜᵢ-ᵪ])'(?:\\(?:u\{[0-9A-Fa-f]+\}|x[0-9A-Fa-f]{2}|.)|[^\\'\n])'|\"|«")
_NESTED = re.compile(r"/-|-/")
_IN_PREFIX = re.compile(r"^(?:(?:(?:open|set_option|omit|include|variable|#guard_msgs|#count_heartbeats)\b.*?\bin|#time)\s+)+")
_WORD = re.compile(r"([A-Za-z_]+)\b\s*")
_MODIFIERS = {"private", "protected", "public", "noncomputable", "partial", "unsafe", "nonrec",
              "scoped", "local", "meta"}
_HELPER_PARENTS = {"theorem", "lemma", "def", "abbrev", "instance", "opaque", "irreducible_def"}
# The names Lean reserves for a definition's equations and induction principles, made when first used,
# perhaps in another module: f.eq_1, f.eq_2, ..., f.eq_def, f.eq_unfold, f.induct, ...
_RESERVED = re.compile(r"\.(?:eq_\d+|eq_def|eq_unfold|induct|induct_unfolding|mutual_induct|fun_cases|fun_cases_unfolding)$")
_NOT_HELPERS = {"termination_by", "decreasing_by", "deriving", "where"}
_LET_REC = re.compile(r"\blet\s+rec\s+")


def _let_recs(text: str) -> list[str | None]:
    """The names of the `let rec` functions in `text`, quote-aware (`«two words»`); None for one it
    cannot read."""
    return [_identifier(_skip_attributes(text[found.end():])[0].lstrip())  # `let rec @[reducible] go`
            for found in _LET_REC.finditer(text)]
_COMMANDS = None  # filled in below, once the command sets exist
_DECLARATIONS = {"theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive",
                 "opaque", "axiom", "irreducible_def", "theorem_wanted", "proof_wanted", "def_wanted", "instance_wanted",
                 "alias"}
# Commands that declare a parser, or a constant, with a name of their own: `(name := x)` names it;
# otherwise Lean makes one up from the syntax, which preflight cannot predict.
_SYNTAX_COMMANDS = {"syntax", "macro", "elab", "notation", "infix", "infixl", "infixr", "prefix", "postfix",
                    "macro_rules", "elab_rules", "declare_syntax_cat"}  # declare_syntax_cat C: Lean.Parser.Category.C
_INITIALIZERS = {"initialize", "builtin_initialize"}
_STRING = re.compile(r'"((?:[^"\\]|\\.)*)"')


_ESCAPE = re.compile(r'\\(?:u([0-9a-fA-F]{4})|x([0-9a-fA-F]{2})|([nrt\\"\'])|\n\s*)')


def _unescape(literal: str) -> str:
    """A Lean string literal's value: `\\u0071` is `q`, `\\n` a line break, `\\` and a line end nothing."""
    plain = {"n": "\n", "r": "\r", "t": "\t", "\\": "\\", '"': '"', "'": "'"}
    return _ESCAPE.sub(lambda m: chr(int(m.group(1) or m.group(2), 16)) if (m.group(1) or m.group(2))
                       else plain[m.group(3)] if m.group(3) else "", literal)


def _parser_name(keyword: str, after: str) -> str | None:
    """The base of the name Lean gives a syntax command without `(name := ...)`, as `mkNameFromParserSyntax`
    does; Lean takes that base, or adds `_1`, `_2`, ... until the name is unused, which preflight
    cannot tell, so declarations() yields `?parser:<base>`:
    the category, then each string literal trimmed, with spaces as `_` and its first letter capitalised,
    and `_` for each category it refers to. Only for simple forms (literals, categories with a
    precedence, `x:cat` binders); None for anything else. `after` keeps the string contents."""
    text = re.sub(r"^\s*:\s*\w+", "", after)  # the command's own precedence, as in infixl:65
    while True:
        stripped = re.sub(r"^\s*\((?:name|priority|kind)\s*:=[^)]*\)", "", text)
        if stripped == text:
            break
        text = stripped
    if keyword == "syntax":
        found = re.fullmatch(r"(.*?)\s:\s*([A-Za-z_][\w.]*)\s*", text)
    elif keyword in ("macro", "elab"):
        found = re.fullmatch(r"(.*?)\s:\s*([A-Za-z_][\w.]*)\s*=>.*", text)
    elif keyword == "notation":
        found = re.fullmatch(r"(.*?)()=>.*", text)
    elif keyword in ("infix", "infixl", "infixr", "prefix", "postfix"):
        literal = re.fullmatch(r'\s*("(?:[^"\\]|\\.)*")\s*=>.*', text)
        if not literal:
            return None
        items = {"prefix": f"{literal.group(1)} x", "postfix": f"x {literal.group(1)}"}.get(keyword,
                                                                                         f"x {literal.group(1)} x")
        found = re.fullmatch(r"(.*)()", items)
    else:
        return None
    if not found:
        return None
    items, category = found.group(1), (found.group(2) or "term").split(".")[-1]
    name, rest = category, items
    while rest.strip():
        rest = rest.lstrip()
        literal = _STRING.match(rest)
        if literal:
            value = " ".join(_unescape(literal.group(1)).split()).replace(" ", "_")
            name += value[:1].upper() + value[1:]
            rest = rest[literal.end():]
            continue
        reference = re.match(r"(?:[A-Za-z_][\w']*:)?[A-Za-z_][\w.]*(?::(?:max|arg|lead|min|\d+))?", rest)
        if not reference:
            return None  # a combinator or a group: not a simple form
        name += "_"
        rest = rest[reference.end():]
    return name
# `<command> in <declaration>` on one line, for any command (`attribute [local instance] x in`,
# `local notation ... in`): what comes after an `in` that a declaration, a modifier or `@[` follows.
_SCOPED_IN = re.compile(r"^.*?\bin\s+(?=@\[|(?:%s)\b)" % "|".join(sorted(_DECLARATIONS | _MODIFIERS)))


_PLAIN = re.compile(r"[^\W\d][\w'!?₀-₉ₐ-ₜᵢ-ᵪ]*\Z")
_KEYWORDS = None  # filled in below, once the keyword sets exist


def _canonical(name: str) -> str:
    """`name` as Lean prints it: `N.«dup»` is `N.dup`, while `«weird name»` and `«def»` keep their
    guillemets, and a keyword written bare (`| exists`, `Formula.exists`) gets them. Dots inside
    guillemets belong to the component."""
    parts, current, depth = [], "", 0
    for char in name:
        depth += (char == "«") - (char == "»")
        if char == "." and depth == 0:
            parts.append(current)
            current = ""
        else:
            current += char
    parts.append(current)
    return ".".join(part[1:-1] if part[:1] == "«" and part[-1:] == "»" and _PLAIN.match(part[1:-1])
                    and part[1:-1] not in _KEYWORDS else f"«{part}»" if part in _KEYWORDS else part for part in parts)


def _component(text: str) -> str:
    """One name component as Lean prints it: `«...»` unless it is a plain identifier."""
    return text if _PLAIN.match(text) and text not in _KEYWORDS else f"«{text}»"


def _suffixed(name: str, suffix: str) -> str:
    """`name` with `suffix` added to its last component, as Lean names `N.«my.e»`'s `_apply` lemma
    `N.«my.e_apply»`."""
    prefix, last = _split_last(name)
    return (f"{prefix}." if prefix else "") + _component(last + suffix)


def _split_last(name: str) -> tuple[str, str]:
    """(prefix, last component without guillemets) of a canonical name."""
    if name.endswith("»") and "«" in name:
        start = name.rindex("«")
        return name[:start].rstrip("."), name[start + 1:-1]
    prefix, _, last = name.rpartition(".")
    return prefix, last


_SELECTOR = re.compile(r"\[\s*((?:«[^»]*»|[^\s.«»\[\]]+)(?:\.(?:«[^»]*»|[^\s.«»\[\]]+))*)\s*\]\s*")
_SCOPE_NAME = re.compile(r"\s*((?:«[^»]*»|[^\s.«»()\[\]{},:]+)(?:\.(?:«[^»]*»|[^\s.«»()\[\]{},:]+))*)")


def _blank(text: str) -> str:
    return re.sub(r"[^\n]", " ", text)


def _interpolated_end(text: str, start: int) -> int:
    """The end of the interpolated string (s!"...", m!"...", f!"...") whose quote is at `start`: each `{...}` term in it
    is code, whose own strings, char literals, guillemet names and braces are skipped whole, so that a `"` inside a
    term (s!"a {f "x"} b", s!"q{'"'}q") does not end the string. Fails on an unterminated string or term."""
    pos, depth = start + 1, 0
    while pos < len(text):
        char = text[pos]
        if depth == 0:
            if char == "\\":
                pos += 2
                continue
            if char == '"':
                return pos + 1
            depth += char == "{"
            pos += 1
            continue
        found = _TOP_LEVEL.match(text, pos)
        if found and found.group() not in ('"', "«", "/-") and not found.group().startswith("--"):
            token = found.group()
            if token.startswith('"') and text[pos - 1:pos] == "!":
                pos = _interpolated_end(text, pos)
            elif token.startswith("r"):
                closing = '"' + token[1:-1]
                end = text.find(closing, found.end())
                if end < 0:
                    raise Failure(f"an unterminated raw string at line {text.count(chr(10), 0, pos) + 1}: the file cannot be read reliably")
                pos = end + len(closing)
            else:
                pos = found.end()
            continue
        if found and found.group() in ('"', "«"):
            raise Failure(f"an unterminated literal at line {text.count(chr(10), 0, pos) + 1}: the file cannot be read reliably")
        depth += (char == "{") - (char == "}")
        pos += 1
    raise Failure(f"an unterminated interpolated string at line {text.count(chr(10), 0, start) + 1}: the file cannot be read reliably")


def strip_comments(text: str, keep_strings: bool = False) -> str:
    """Blank out comments (nested block comments included) and, unless `keep_strings`, the contents of
    strings, keeping every line where it was. Guillemet names, strings (raw and interpolated ones included) and
    char literals are opaque: a comment marker inside one is text. Anything unterminated (a string, a raw string,
    an interpolated string or its term, a guillemet name, a block comment) fails the check (Failure), since where
    the code resumes cannot be known."""
    out, pos = [], 0
    while pos < len(text):
        found = _TOP_LEVEL.search(text, pos)
        if not found:
            out.append(text[pos:])
            break
        out.append(text[pos:found.start()])
        token = found.group()
        line = text.count("\n", 0, found.start()) + 1
        if token.startswith("--"):
            out.append(" " * len(token))
            pos = found.end()
        elif token.startswith('"') and text[found.start() - 1:found.start()] == "!" \
                and re.match(r"[\w'!?.₀-₉ₐ-ₜᵢ-ᵪ]", text[found.start() - 2:found.start() - 1] or " "):
            end = _interpolated_end(text, found.start())  # s!"...{term}...": a quote inside a term ends nothing
            token = text[found.start():end]
            out.append(token if keep_strings else '"' + _blank(token[1:-1]) + '"')
            pos = end
        elif token in ('"', "«"):
            kind = "string" if token == '"' else "guillemet name"
            raise Failure(f"an unterminated {kind} at line {line}: the file cannot be read reliably")
        elif token.startswith('"'):
            out.append(token if keep_strings else '"' + _blank(token[1:-1]) + '"')
            pos = found.end()
        elif token.startswith("r"):  # a raw string r"..." or r#"..."#, which no escape ends
            closing = '"' + token[1:-1]
            end = text.find(closing, found.end())
            if end < 0:
                raise Failure(f"an unterminated raw string at line {line}: the file cannot be read reliably")
            content = text[found.end():end]
            out.append(token + (content if keep_strings else _blank(content)) + text[end:end + len(closing)])
            pos = end + len(closing)
        elif token != "/-":
            out.append(token)  # a char literal, kept whole
            pos = found.end()
        else:
            depth, end = 1, found.end()
            while depth:
                nested = _NESTED.search(text, end)
                if not nested:
                    raise Failure(f"an unterminated block comment at line {line}: the file cannot be read reliably")
                depth += 1 if nested.group() == "/-" else -1
                end = nested.end()
            out.append(_blank(text[found.start():end]))
            pos = end
    return "".join(out)


def _skip_attributes(line: str, depth: int = 0) -> tuple[str, int]:
    """Drop the attributes `@[...]` that start `line`, and the rest of one that an earlier line opened
    (`depth` brackets still open). Returns what follows and the brackets left open."""
    rest = line
    while True:
        if depth == 0:
            rest = rest.lstrip()
            if not rest.startswith("@["):
                return rest, 0
            depth, rest = 1, rest[2:]
        for index, char in enumerate(rest):
            depth += char == "["
            depth -= char == "]"
            if depth == 0:
                rest = rest[index + 1:]
                break
        else:
            return "", depth


def _identifier(text: str) -> str | None:
    out, index = [], 0
    while index < len(text):
        char = text[index]
        if char == "«":
            end = text.find("»", index)
            if end < 0:
                return None
            out.append(text[index:end + 1])
            index = end + 1
        elif char.isspace() or char in ":([{⦃⟨|,;)=" or text.startswith(".{", index):
            break
        else:
            out.append(char)
            index += 1
    name = "".join(out).rstrip(".")
    if not name or not (name[0].isalpha() or name[0] in "_«"):
        return None
    return name


def _declared_names(keyword: str, rest: str) -> list[str]:
    """The names a declaration introduces: one, or each named direction of `alias ⟨mp, mpr⟩ := …`."""
    rest = rest.lstrip()
    if keyword == "alias" and rest.startswith("⟨"):
        inner = rest[1:rest.find("⟩")] if "⟩" in rest else rest[1:]
        return [name for name in (_identifier(part.strip()) for part in inner.split(",")) if name and name != "_"]
    name = _declared_name(keyword, rest)
    return [name] if name else []


def _declared_name(keyword: str, rest: str) -> str | None:
    rest = rest.lstrip()
    if keyword == "instance":
        if rest.startswith("(priority"):
            depth = 0
            for index, char in enumerate(rest):
                depth += char == "("
                depth -= char == ")"
                if depth == 0:
                    rest = rest[index + 1:].lstrip()
                    break
        if not rest or rest[0] in ":([{⦃⟨" or rest.startswith("where"):
            return None  # an anonymous instance gets a generated name
    return _identifier(rest)


_NOTATION = {"ℕ": "Nat", "ℤ": "Int", "ℚ": "Rat", "ℝ": "Real", "ℂ": "Complex"}
_UNPREDICTABLE = ("simps", "mk_iff", "to_dual", "to_app")
_SUFFIXES = {"reassoc": "_assoc", "elementwise": "_apply"}  # the lemma that each attribute adds


_CLOSING = {"(": ")", "{": "}", "[": "]", "⦃": "⦄"}


def _instance_type(rest: str) -> str | None:
    """The type after an anonymous instance's binders and top-level colon, if this text has it."""
    text = rest.lstrip()
    while text and text[0] in _CLOSING:
        opening, depth = text[0], 0
        for index, char in enumerate(text):
            depth += (char == opening) - (char == _CLOSING[opening])
            if depth == 0:
                text = text[index + 1:].lstrip()
                break
        else:
            return None
    return text[1:] if text.startswith(":") else None


def _generated(keyword: str, names: list[str], rest: str, attributes: str, qualify) -> list[str]:
    """Names that Lean or Mathlib generate for a declaration, as far as preflight can tell.

    `@[to_additive foo]` adds `foo`, `@[reassoc]` adds `_assoc` and `@[elementwise]` `_apply` to the
    name, `@[ext]` on a structure adds `.ext` and `.ext_iff`, and an anonymous instance gets a name made
    of the class and the types, approximated here. It also yields
    `?inst:<namespace>:<class>` for an anonymous instance, which matches another anonymous instance of
    the class in the namespace, and `?gen:<attribute>:<name>` for names it cannot predict."""
    out = []
    additive = re.search(r"\bto_additive\b((?:\s*\([^)]*\))*)\s*([^\s\]\"(),]*)", attributes)
    if additive and additive.group(2) != "existing":
        explicit = _identifier(additive.group(2)) if additive.group(2) else None
        out += [qualify(explicit)] if explicit else [f"?gen:to_additive:{n}" for n in names or ["instance"]]
        if explicit:  # `@[to_additive (attr := reassoc, simps) addFoo]`: the additive copy has them too
            for attribute, suffix in _SUFFIXES.items():
                if re.search(rf"\b{attribute}\b", attributes):
                    out.append(_suffixed(qualify(explicit), suffix))
            for attribute in _UNPREDICTABLE:
                if re.search(rf"\b{attribute}\b", attributes):
                    out.append(f"?gen:{attribute}:{qualify(explicit)}")
    for attribute in _UNPREDICTABLE:
        if re.search(rf"\b{attribute}\b", attributes):
            out += [f"?gen:{attribute}:{n}" for n in names or ["instance"]]
    for attribute, suffix in _SUFFIXES.items():
        if re.search(rf"\b{attribute}\b", attributes):
            out += [_suffixed(n, suffix) for n in names]
    if keyword in ("structure", "class") and re.search(r"\bext\b", attributes):
        out += [suffix for n in names for suffix in (f"{n}.ext", f"{n}.ext_iff")]
    if keyword == "instance" and not names:
        kind = _instance_type(rest) or ""
        cut = [found.start() for found in (re.search(r":=|\|", _masked(kind)), _WHERE.search(kind)) if found]
        kind = kind[:min(cut)] if cut else kind
        tokens = re.findall(r"[A-Za-z_ℕℤℚℝℂ][\w.'ℕℤℚℝℂ]*", kind)
        heads = [_NOTATION.get(t, t).rstrip(".").split(".")[-1] for t in tokens if t[0].isupper() or t in _NOTATION]
        if heads:
            out.append(qualify("inst" + "".join(h[0].upper() + h[1:] for h in heads)))
        namespace = qualify("x")[:-1].rstrip(".")
        out.append(f"?inst:{namespace}:{heads[0] if heads else '*'}")
    return out


_CONSTRUCTOR = re.compile(r"([^\s:()\[\]{}|]+)\s*::")
_TERM_KEYWORDS = {"fun", "λ", "let", "have", "show", "if", "then", "else", "match", "with", "do", "by", "at", "from",
                  "forall", "exists", "Type", "Sort", "Prop"}
_KEYWORDS = _TERM_KEYWORDS | _DECLARATIONS | _MODIFIERS | {"namespace", "section", "end", "where", "in", "open",
                                                           "variable", "universe", "deriving", "mutual", "import"}
# Commands that declare nothing, beside those it reads; any other command at the left margin (a macro, a
# `run_cmd`, `register_grind_attr`, ...) may expand to declarations, so it makes the check incomplete.
_HARMLESS = {"add_decl_doc", "assert_not_exists", "assert_not_imported", "compile_inductive", "suppress_compilation",
             "unseal", "seal", "library_note", "initialize_simps_projections",
             # nor are these, which go on a definition or a proof at the left margin
             "termination_by", "decreasing_by", "where", "with"}
# `#` commands that declare nothing; any other at command level may be a macro that does.
_HARMLESS_HASH = {"#print", "#check", "#eval", "#reduce", "#exit", "#lint", "#guard_msgs", "#guard", "#guard_expr",
                  "#help", "#synth", "#find", "#where", "#align", "#align_import", "#noalign", "#adaptation_note",
                  "#simp", "#norm_num", "#conv", "#whnf", "#version", "#min_imports",
                  "#import_path", "#find_home", "#explode", "#widget", "#html", "#sample", "#long_names", "#leansearch",
                  "#loogle", "#check_failure", "#discr_tree_key", "#discr_tree_simp_key", "#unfold?", "#push_neg",
                  "#instances", "#kernel_reduce", "#show_unused", "#help_tactic", "#test"}
_OPEN_END = re.compile(r"(?::|\bby|=>|↦|←|→|↔|,|[(\[{⟨=+\-*/∧∨<>≤≥≠∘•·∈∉⊆⊂×^%|$]|"
                       r"\b(?:with|then|else|do|from|at|fun|λ|have|show|calc|in|if|match|let))\s*$")
_CONTINUATION = re.compile(r"\s*[=:,)\]}|+*/<>≤≥≠∘•·∈∉⊆⊂∧∨→↔×^%-]")  # a bare word may be a command too
_AGAIN = re.compile(r"(?<![\w.'@\[])(?:(" + "|".join(sorted(_DECLARATIONS | {"namespace", "section"}, key=len, reverse=True))
                    + r")\s+[^\s:=]|(end)(?=\s|$))")
_COMMANDS = _DECLARATIONS | _INITIALIZERS | _SYNTAX_COMMANDS | {
    "namespace", "section", "end", "mutual", "deriving", "example", "open", "variable", "universe", "attribute",
    "set_option", "omit", "include", "export", "import", "module", "noncomputable", "elab_rules", "macro_rules"}
_KW_START, _KW_END = r"(?<![\w'.!?₀-₉])", r"(?![\w'!?₀-₉])"  # around a keyword: not inside a longer name


class _Keyword:
    """A keyword as Lean reads it: not part of a longer name (`where'`, `deriving₁`), nor inside `«...»`.
    A match's positions are those of the text searched."""

    def __init__(self, word: str):
        self.pattern = re.compile(_KW_START + word + _KW_END)

    def search(self, text: str, pos: int = 0):
        return self.pattern.search(_masked(text), pos)

    def match(self, text: str):
        return self.pattern.match(_masked(text))


_WHERE = _Keyword("where")
_DERIVING = _Keyword("deriving")
_EXTENDS = _Keyword("extends")


def _skip_binders(text: str) -> str | None:
    """`text` after the balanced binder groups that start it, or None if one does not close."""
    text = text.lstrip()
    while text and text[0] in _CLOSING:
        opening, depth = text[0], 0
        for index, char in enumerate(text):
            depth += (char == opening) - (char == _CLOSING[opening])
            if depth == 0:
                text = text[index + 1:].lstrip()
                break
        else:
            return None
    return text


def _field_names(line: str) -> list[str] | None:
    """The fields that a structure's field line declares (`x y : T`, `f (n : Nat) : T`, `(x : T)`,
    `protected x : T`), a private one as `?local:x` (it clashes only in its file), or None if the line is
    not a field."""
    text = line.strip()
    visibility = re.match(r"(private|protected)\s+", text)
    if visibility:
        text = text[visibility.end():]
    if text[:1] in _CLOSING:  # binder style: (x y : T)
        inner = text[1:]
        names = inner.split(":", 1)[0].split() if ":" in inner else []
    else:
        names, rest = [], text
        while True:
            word = re.match(r"([^\s:()\[\]{}⦃⦄]+)\s*", rest)
            if not word or not _identifier(word.group(1)):
                break
            names.append(word.group(1))
            rest = rest[word.end():]
        after = _skip_binders(rest) if names else ""
        binders = rest.lstrip()[:1] in _CLOSING
        # A field's binders, or its type, may go on over the next lines.
        if not names or not (after is None or (binders and not after) or
                             (after.startswith(":") and not after.startswith(":="))):
            return None
    if not names or not all(_identifier(name) and name not in _TERM_KEYWORDS for name in names):
        return None
    if _another_field(text):  # `x : Nat y : Bool`: more than it reads
        return None
    return [f"?local:{name}" for name in names] if visibility and visibility.group(1) == "private" else names


def _another_field(text: str) -> bool:
    """Whether a field line goes on to another field after its first group's type: a second binder
    group, or a second colon outside brackets and binders (`∀ x : T, ...`, `fun x : T => ...`). A default
    value (`:= ...`) ends the reading: it may be any term."""
    depth, groups, colons, binder = 0, 0, 0, False
    bracketed = text.lstrip()[:1] in "([{⦃"
    for index, char in enumerate(text):
        if bracketed and depth == 0 and groups and not char.isspace():
            return True  # `(a : Nat) x : Nat`, `(a : Nat) (b : Nat)`: a second field after the first group
        if char in "([{⦃⟨":
            groups += depth == 0
            depth += 1
        elif char in ")]}⦄⟩":
            depth -= 1
        elif depth == 0:
            if text.startswith(":=", index):
                break
            if char == ":" and not text.startswith("::", index) and text[index - 1:index] != ":":
                colons += not binder
            elif char in ",↦" or text.startswith("=>", index):
                binder = False
            elif _BINDER.match(text, index):
                binder = True
    return colons > 1


_BINDER = re.compile(r"[∀∃λΠΣ∑∏⨆⨅⋃⋂∫]|\b(?:fun|forall|exists)\b")


def _parents(rest: str) -> list[str]:
    """The projections to the structures that `extends` names: `toParent`, or the name a clause gives it
    (`extends part : Parent`)."""
    extends = _EXTENDS.search(rest)
    if not extends:
        return []
    ends = [found.start() for found in (_WHERE.search(rest, extends.end()), re.compile(":=").search(_masked(rest), extends.end()))
            if found]
    projections: list[str | None] = []  # None: a parent whose projection's name it cannot tell
    parts, depth, start = [], 0, 0
    text = rest[extends.end():min(ends) if ends else len(rest)]
    for index, char in enumerate(text):  # the clauses, split at top-level commas
        depth += char in "([{⟨" and 1 or (-1 if char in ")]}⟩" else 0)
        if char == "," and depth == 0:
            parts.append(text[start:index])
            start = index + 1
    parts.append(text[start:])
    for part in (p.strip() for p in parts):
        label = _identifier(part)
        if label and re.match(r"\s*:(?!=)", part[len(label):]):
            projections.append(_canonical(label))  # `part : Parent`: its own name
            continue
        while part.startswith("(") and part.endswith(")"):
            part = part[1:-1].strip()
        head = _identifier(part.lstrip("@"))
        last_part = head.split(".")[-1] if head else ""
        if not head or "«" in head or not last_part[:1].isupper():  # a term (`id Parent`), or a name it cannot spell
            projections.append(None)
        else:
            projections.append("to" + last_part)  # if the name is no alias for another structure: see `?toproj:`
    return projections


# Declarations that Lean adds for every inductive type (structures and classes included), and for
# each of its constructors. A few apply only to some types; reporting them for all is conservative.
_AUXILIARY = ("rec", "recOn", "casesOn", "noConfusionType", "noConfusion", "below", "brecOn", "ctorIdx",
              "ctorIdx._impl")  # the last two as Lean v4.36 makes them (see scripts/checks/check_axioms.lean)
_CONSTRUCTOR_AUXILIARY = ("inj", "injEq", "sizeOf_spec")


def _top_items(text: str) -> list[str]:
    """The items of a comma-separated list, cut only at top-level commas: not inside `«...»`, `@[...]` or
    brackets."""
    cuts, depth = [-1], 0
    for index, char in enumerate(_masked(text)):
        depth += (char in "([{⟨") - (char in ")]}⟩")
        if char == "," and depth == 0:
            cuts.append(index)
    cuts.append(len(text))
    return [text[a + 1:b] for a, b in zip(cuts, cuts[1:])]


_ANNOTATIONS = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*")  # `deriving @[expose] C`


def _awaiting_class(classes: str) -> bool:
    """Whether a `deriving` list still waits for a class on a later line: it is empty, ends with a comma,
    or its last item is only an annotation (`deriving BEq, @[expose]`)."""
    return not _ANNOTATIONS.sub("", _top_items(classes)[-1]).strip()


def _parts(name: str) -> list[str]:
    """The components of a name, quoted ones whole: `A.«b.c»` gives A and «b.c»."""
    return re.findall(r"«[^»]*»|[^.«»]+", name) or [name]


def _masked(text: str) -> str:
    """`text` with what lies inside each `«...»` blanked, keeping every position: so that a search for a
    keyword or a separator skips quoted names (`«deriving»`, `«blue|green»`)."""
    return re.sub(r"«[^»]*»", lambda quoted: "«" + " " * (len(quoted.group(0)) - 2) + "»", text)


_ALTERNATIVE = re.compile(r"\|\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected)\s+)?")  # `| @[simp] protected `


def _deriving(text: str) -> tuple[int, str] | None:
    """Where a `deriving` clause starts in `text`, and what follows the keyword; quoted names aside, and a
    constructor named `deriving` (`| deriving : T`: Lean takes any identifier there, keywords too)."""
    masked = _masked(text)
    for found in _DERIVING.pattern.finditer(masked):
        if not re.search(_ALTERNATIVE.pattern + r"$", masked[:found.start()]):
            return found.start(), text[found.end():]
    return None


def _open_alternative(text: str) -> str | None:
    """The last alternative of `text` when it names no constructor yet (`| a |`, or `|` alone): the
    constructor is on the next line."""
    masked = _masked(text)
    bar = masked.rfind("|")
    return text[bar:] if bar >= 0 and _ALTERNATIVE.fullmatch(masked[bar:].rstrip()) else None


def _constructors(text: str) -> list[str]:
    """The constructors that `| name ...` alternatives in `text` declare (`| @[simp] a`, `| protected a`)."""
    found = []
    cuts = [index for index, char in enumerate(_masked(text)) if char == "|"]  # not a bar inside «...»
    for part in (text[a + 1:b] for a, b in zip(cuts, cuts[1:] + [len(text)])):
        part = re.sub(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected)\s+)?", "", part)
        word = _identifier(part)  # up to its binders or its type: `blue: Shade`, `«blue moon» : Shade`
        if word:
            found.append(word)  # `| deriving`: _canonical writes it `«deriving»`; `| a.b` stays a.b
    return found


def declarations(text: str) -> list[tuple[str, int]]:
    """(qualified name, line) of each public named declaration, read line by line.

    A heuristic, not a parser. It follows `namespace`, `section`, `mutual` and `end`, and puts the
    enclosing namespaces before a name (`_root_.` drops them). `alias ⟨mp, mpr⟩` declares both names.
    In a file that starts with `module`, a declaration is private unless it is `public` or in a
    `public section` (or a `public namespace` or `mutual`). Modifiers alone on a line apply to the next one, and attributes may span lines.
    Generated names come from `_generated`, and from the indented lines under a structure, class or
    inductive: its fields, its constructor (`mk` unless it names one), the `toParent` projection of
    each structure it extends, and its constructors, with the declarations that Lean adds for every
    inductive type and constructor (`_AUXILIARY`). A structure's header runs to `where`; a line
    indented more than its first field continues the field above. A field line that it cannot read
    yields `?gen:structure:<name>`. Each `?gen:` marker ends with `#` and a fingerprint of its
    attributes and its declaration's text. `initialize x : T` declares x, and a syntax command declares
    its `(name := x)`, or else yields `?gen:syntax:...`. A declaration may follow scoped commands on its line
    (`open X in`, `attribute [local instance] y in`); otherwise it misses declarations whose keyword
    does not start a line.

    Known limitation: the instances that `deriving` generates (`deriving Repr` after a type or a
    definition, `deriving instance Repr for T`) are not read, so the duplicate check does not compare
    them. Lean names them from the elaborated terms, with indices when a name is taken and a project
    suffix for foreign types, which a line reader cannot follow; a clash there is rare, and the merge
    group's build reports it. The clause itself is skipped: what follows `deriving` in a type's lines
    are its classes, not fields or constructors."""
    found, stack = [], []
    lines = strip_comments(text).split("\n")
    literal = strip_comments(text, keep_strings=True).split("\n")  # Lean names parsers after their literals
    module = next((line.split()[0] for line in lines if line.strip()), "") == "module"
    depth, carried, pending, attributes = 0, set(), None, ""
    marker_attributes: dict[tuple[str, int], str] = {}  # the attributes above each `?gen:` marker
    body: dict | None = None  # the structure, class or inductive whose indented lines come next
    previous_code, expects_command, last = [""] * (len(lines) + 2), [False] * (len(lines) + 2), ""
    for index, text_line in enumerate(lines, 1):  # once per file, not once per line
        previous_code[index] = last
        expects_command[index] = bool(re.match(r"(?:open|set_option|attribute|#[\w!?]+|variable|include|omit|universe)\b", last)
                                      and re.search(r"\bin\s*$", last))  # `open Nat in` ends: a command follows
        if text_line.strip():
            last = text_line

    def left_open(number: int) -> bool:  # the line before goes on into this one
        return bool(_OPEN_END.search(previous_code[number])) and not expects_command[number]

    def open_clause(classes: str, number: int) -> None:
        """A `deriving` clause attached to the type in `body`: the instances it generates are not read
        (see declarations), and the rest of the type's lines are its classes."""
        body["deriving_line"] = number

    def constructor(type_name: str, name: str, number: int) -> None:
        found.append((f"{type_name}.{name}", number))
        found.extend((f"{type_name}.{name}.{aux}", number) for aux in _CONSTRUCTOR_AUXILIARY)

    def close() -> None:
        nonlocal body
        if body and body["kind"] == "structure":
            if body["header"] is not None:  # no `where`: no fields, but the parents count
                end_header(body["header"], body["line"])
            if not body["constructor"]:
                if body.get("local"):
                    found.append((f"?local:{body['name']}.mk", body["line"]))
                else:
                    constructor(body["name"], "mk", body["line"])
        body = None

    def end_header(header: str, number: int) -> None:
        local = "?local:" if body.get("local") else ""
        parents = _parents(header)
        if any(re.match(r"to[A-Z]", p or "") for p in parents):  # a parent may be an alias: `toParent` for `Alias`
            found.append((f"?toproj:{body['name']}", number))
        for projection in parents:
            if projection is None:
                found.append((f"?gen:structure:{body['name']}", number))
                continue
            if not local:
                found.append((f"{body['name']}.{projection}", number))
            found.append((f"?local:{body['name']}.{projection}", number))  # its label: no field may take it
        body["header"] = None

    def read_field(text: str, number: int, indent: int) -> None:
        if body["field_indent"] is None or indent < body["field_indent"]:
            body["field_indent"] = indent
        elif indent > body["field_indent"]:
            return  # it continues the field above
        text = text.strip()
        if not text:
            return
        named = _CONSTRUCTOR.match(text)
        if named and _identifier(named.group(1)):
            body["constructor"] = True
            if body.get("local"):
                found.append((f"?local:{body['name']}.{named.group(1)}", number))
            else:
                constructor(body["name"], named.group(1), number)
            text = text[named.end():].strip()
            if not text:
                return
        names = _field_names(text)
        if names is None:
            found.append((f"?gen:structure:{body['name']}", number))
        else:  # a private field, or any field of a module-local structure, clashes only in its file
            for name in names:
                label = name[len("?local:"):] if name.startswith("?local:") else name
                if not name.startswith("?local:") and not body.get("local"):
                    found.append((f"{body['name']}.{label}", number))  # its public projection
                found.append((f"?local:{body['name']}.{label}", number))  # its label: one per structure, any visibility

    def read_body(line: str, number: int) -> None:
        stripped = line.strip()
        if not stripped:
            return
        if body.get("deriving_line") is not None:  # `deriving` comes last: what follows are its classes
            return
        if body.get("bar"):  # `|` alone at the end of the line above: this line names its constructor
            stripped, body["bar"] = f"{body['bar']} {stripped}", None
        deriving = _deriving(stripped)
        if deriving and (body["header"] is None or body["kind"] == "inductive" or stripped.startswith("deriving")):
            open_clause(deriving[1], number)
            stripped = stripped[:deriving[0]].strip()
            if not stripped:
                return
        if body["kind"] == "inductive":
            where = _WHERE.match(stripped)  # `where | a | b` on a line of its own
            stripped = stripped[where.end():].lstrip() if where else stripped
            if stripped.startswith("|"):
                body["ctors"] = body.get("ctors", 0) + 1
                for c in _constructors(stripped):
                    if body.get("local"):
                        found.append((f"?local:{body['name']}.{c}", number))
                    else:
                        constructor(body["name"], c, number)
                body["bar"] = _open_alternative(stripped)
            return
        if body["header"] is not None:  # binders and `extends` until `where`
            where = _WHERE.search(stripped)
            if not where:
                body["header"] += " " + stripped
                return
            end_header(body["header"] + " " + stripped[:where.start()], number)
            stripped = stripped[where.end():]
            if not stripped.strip():
                return
        read_field(stripped, number, len(line) - len(line.lstrip()))

    def default() -> bool:
        return stack[-1][2] if stack else not module

    def name_command(keyword: str, modifiers: set, after: str, number: int) -> None:
        """The names that an initializer or a syntax command declares."""
        if keyword in ("macro_rules", "elab_rules") or (keyword in ("macro", "elab") and re.search(r":\s*command\b", after)):
            # What a command macro or elaborator declares appears where it is used, in files that need not
            # change: a change to one (its fingerprint) is a hand check.
            prefix = ".".join(n for kind, n, _ in stack if kind == "namespace" and n)
            found.append((f"?gen:command:{prefix + '.' if prefix else ''}{keyword}", number))
        if keyword == "declare_syntax_cat":  # public, in Lean.Parser.Category, whatever the scope
            category = _SCOPE_NAME.match(after)  # quote-aware: `«two words»`
            found.append((f"Lean.Parser.Category.{category.group(1)}" if category else
                          "?gen:syntax:Lean.Parser.Category.declare_syntax_cat", number))
            return
        if keyword in _SYNTAX_COMMANDS:  # Lean exports a syntax declaration unless it is local
            if "private" in modifiers or "local" in modifiers:
                return
        elif "private" in modifiers or not ("public" in modifiers or default()):
            return
        prefix = ".".join(n for kind, n, _ in stack if kind == "namespace" and n)
        name = None
        if keyword in _INITIALIZERS:
            head = _SCOPE_NAME.match(after)  # `initialize x : T`, x quote-aware
            if head and after[head.end():].lstrip().startswith(":"):
                name = head.group(1)
        else:
            explicit = re.search(r"\(\s*name\s*:=", after)
            if explicit:  # `(name := x)`, x quote-aware; one it cannot read is not guessed at
                inner = _SCOPE_NAME.match(after, explicit.end())
                if not inner or not after[inner.end():].lstrip().startswith(")"):
                    found.append((f"?gen:syntax:{prefix + '.' if prefix else ''}{keyword}", number))
                    return
                name = inner.group(1)
        if name:
            qualified = name[len("_root_."):] if name.startswith("_root_.") else f"{prefix}.{name}" if prefix else name
            found.append((qualified, number))
        elif keyword in _SYNTAX_COMMANDS and keyword not in ("macro_rules", "elab_rules") \
                and "local" not in modifiers:  # a name made up from the syntax
            line = literal[number - 1]
            command = re.search(rf"\b{keyword}\b", line)
            generated = _parser_name(keyword, line[command.end():]) if command else None
            if generated:  # Lean takes the base, or base_1, base_2, ... if it is taken: which one is not known
                component = _component(generated)  # one component, whatever its characters
                found.append((f"?parser:{f'{prefix}.{component}' if prefix else component}", number))
            else:
                found.append((f"?gen:syntax:{prefix + '.' if prefix else ''}{keyword}", number))

    def record(keyword: str, modifiers: set, rest: str, number: int, attributes: str) -> None:
        nonlocal body
        if re.search(r"\b(?:command_elab|macro)\b", attributes or ""):  # `@[command_elab k] def`: as an elaborator
            prefix = ".".join(n for kind, n, _ in stack if kind == "namespace" and n)
            marker = f"?gen:command:{prefix + '.' if prefix else ''}command_elab"
            found.append((marker, number))
            marker_attributes[(marker, number)] = " ".join(attributes.split())  # which syntax it serves counts
        if keyword == "attribute":  # an attribute list that went on over several lines
            attribute_command(rest, number)
            return
        if keyword == "open":  # a rename list that went on over several lines
            number_now[0] = number
            open_namespaces(rest)
            return
        if keyword == "namespace":  # a header whose name came on a later line
            scope = _SCOPE_NAME.match(rest)
            if scope:
                visible = True if "public" in modifiers else False if "private" in modifiers else default()
                stack.extend(("namespace", part, visible) for part in _parts(_canonical(scope.group(1))))
            return
        if keyword in _INITIALIZERS | _SYNTAX_COMMANDS:
            name_command(keyword, modifiers, rest, number)
            return
        prefix = ".".join(n for kind, n, _ in stack if kind == "namespace" and n)
        local = "private" in modifiers or not ("public" in modifiers or default())
        if keyword == "deriving":  # `deriving instance C for T`: the instances it generates are not read (see declarations)
            return
        if local or keyword.endswith("_wanted"):
            # Module-local (Batteries makes every `*_wanted` placeholder private): two such names clash only
            # in one file, so they are kept apart from the public names, as `?local:`.
            local_names = []
            for n in _declared_names(keyword, re.sub(r"^\s*inductive\b", "", rest)):
                n = n[len("_root_."):] if n.startswith("_root_.") else f"{prefix}.{n}" if prefix else n
                found.append((f"?local:{n}", number))
                local_names.append(n)
            inductive = keyword == "inductive" or (keyword == "class" and re.match(r"\s*inductive\b", rest))
            if keyword in ("structure", "class", "inductive") and local_names:
                declared = lines[number - 1]  # its members are module-local too: read them as such
                indent = len(declared) - len(declared.lstrip())
                deriving = _deriving(rest)
                head = rest[:deriving[0]] if deriving else rest
                where = _WHERE.search(head)
                body = {"kind": "inductive" if inductive else "structure", "name": local_names[0], "line": number,
                        "constructor": False, "indent": indent, "header": None if where or inductive else head,
                        "field_indent": None, "local": True}
                if inductive:
                    for c in _constructors(head):
                        found.append((f"?local:{local_names[0]}.{c}", number))
                    if not deriving:
                        body["bar"] = _open_alternative(head)  # `private inductive T | a |`: the next line names one
                elif where:
                    end_header(head[:where.start()], number)  # its parents' projections, as module-local names
                    if head[where.end():].strip():
                        read_field(head[where.end():], number, indent + 1)
                if deriving:  # `private inductive T | a | b deriving DecidableEq`: on its own line
                    open_clause(deriving[1], number)
            return
        inductive_class = keyword == "class" and bool(re.match(r"inductive" + _KW_END, rest))
        if inductive_class:
            rest = rest[len("inductive"):]

        def qualify(name: str) -> str:
            return name[len("_root_."):] if name.startswith("_root_.") else f"{prefix}.{name}" if prefix else name

        names = [qualify(name) for name in _declared_names(keyword, rest)]
        generated = _generated(keyword, names, rest, attributes, qualify)
        found.extend((name, number) for name in names + generated)
        if keyword in ("def", "abbrev", "instance") and names and not names[0].startswith("?") \
                and not any(n.startswith("?inst:") for n in generated):
            found.append((f"?eqns:{names[0]}", number))  # the equation and induction names Lean reserves for it
        nonlocal helper
        where = _WHERE.search(rest)
        if keyword in _HELPER_PARENTS and names and not names[0].startswith("?") \
                and not any(n.startswith("?inst:") for n in generated) \
                and not (where and ":=" not in rest[:where.start()]):  # `where` after a signature: fields
            # Its `where` helpers and `let rec` functions are declarations under its name.
            helper = {"name": names[0], "assigned": ":=" in rest or bool(re.search(r"(^|\s)\|", rest)),
                      "where": None, "indent": None, "outer": None, "last": None}
            for rec in _let_recs(rest):  # on its own line too
                found.extend([(f"{names[0]}.{rec}", number), (f"?eqns:{names[0]}.{rec}", number)] if rec
                             else [(f"?gen:helper:{names[0]}", number)])
            if where:  # `def f := go where` (`where` after its body): the helpers start here
                declared = lines[number - 1]
                helper["where"] = len(declared) - len(declared.lstrip())
                if rest[where.end():].strip():
                    add_helper(rest[where.end():].strip(), number)
        for name in generated:
            if name.startswith("?gen:"):
                marker_attributes[(name, number)] = " ".join(attributes.split())
        if names and keyword in ("structure", "class", "inductive"):
            found.extend((f"{names[0]}.{aux}", number) for aux in _AUXILIARY)
            if re.search(r"\bto_additive\b", attributes):  # its copy's members cannot be predicted
                found.append((f"?gen:to_additive:{names[0]}", number))
                marker_attributes[(f"?gen:to_additive:{names[0]}", number)] = " ".join(attributes.split())
            inductive = keyword == "inductive" or inductive_class
            declared = lines[number - 1]
            indent = len(declared) - len(declared.lstrip())
            body = {"kind": "inductive" if inductive else "structure", "name": names[0], "line": number,
                    "constructor": False, "indent": indent, "header": rest, "field_indent": None}
            if inductive:
                deriving = _deriving(rest)
                for c in _constructors(rest[:deriving[0]] if deriving else rest):
                    constructor(names[0], c, number)
                if deriving:
                    open_clause(deriving[1], number)
                else:
                    body["bar"] = _open_alternative(rest)  # `inductive T | a |`: the next line names one
            else:
                where = _WHERE.search(rest)
                if where:
                    end_header(rest[:where.start()], number)
                    if rest[where.end():].strip():  # fields on the declaration's line
                        read_field(rest[where.end():], number, indent + 1)

    def unfinished(keyword: str, text: str) -> bool:
        """A keyword that ends its line, a paired alias whose names go on over the next lines, or a
        `deriving` command whose classes or targets do."""
        text = text.strip()
        if keyword == "attribute":
            return not text or _open_list(text)
        if keyword == "open":
            return bool(re.search(r"(?:\brenaming|,|→|->)$", text))
        if keyword == "namespace":
            return not text  # its name may be on the next line
        if keyword in _INITIALIZERS:
            return not text  # `initialize` alone on its line: its name comes next
        if keyword in _SYNTAX_COMMANDS:
            return False
        if keyword == "deriving":
            if _awaiting_class(text):  # `deriving BEq, @[expose]`: its last class follows
                return True
            command = re.match(r"(?:noncomputable\s+)?instance" + _KW_END, text)
            return bool(command) and not re.search(_KW_START + "for" + _KW_END + r"\s*\S", _masked(text))
        return not text or (keyword == "alias" and text.startswith("⟨") and "⟩" not in text)

    restore = None  # the scopes as they were before a `scoped[NS]` command
    command_level = True  # whether an indented line here can only be a command, not the last one's continuation
    command_indent = 0  # the indentation of the last command: a line at or left of it is not its continuation
    opened: list[str] = []  # every namespace the file opens, wherever: where `attribute` may find its targets
    renamed: dict[str, list[str]] = {}  # `open N renaming a → b`: what b may stand for
    number_now = [0]  # the line being read, for markers made while reading an `open`
    attribute_open = None  # the attributes of an `attribute` command whose targets may go on over the next lines

    def chain_of() -> list[str]:
        """The enclosing namespaces, innermost first and the root last: `namespace A.B` gives A.B, A, ''."""
        prefix = ".".join(n for kind, n, _ in stack if kind == "namespace" and n)
        parts = re.findall(r"«[^»]*»|[^.«»]+", prefix)
        return [".".join(parts[:i]) for i in range(len(parts), -1, -1)]

    def open_namespaces(text: str) -> None:
        """`open Inner` inside `namespace Outer` may open Outer.Inner or Inner: every reading counts.
        `open N renaming a → b` makes `b` stand for N.a."""
        space = _identifier(text.strip())
        after_space = text.strip()[len(space):] if space else ""

        def under(name: str) -> list[str]:  # `_root_.N` is N wherever it is opened
            return [_canonical(name[len("_root_."):])] if name.startswith("_root_.") else \
                [_canonical(f"{c}.{name}" if c else name) for c in chain_of()]
        if space and re.match(r"\s+renaming\b", after_space):
            rest = re.sub(r"^\s+renaming\s*", "", after_space)
            while rest.strip():
                original = _identifier(rest.strip())
                rest = rest.strip()[len(original):] if original else rest
                arrow = re.match(r"\s*(?:→|->)\s*", rest)
                local = _identifier(rest[arrow.end():]) if arrow and original else None
                if not local:  # a rename it cannot read: an attribute on it cannot be resolved
                    found.append((f"?gen:open:{chain_of()[0] or 'root'}.{space}", number_now[0]))
                    return
                renamed.setdefault(_canonical(local), []).extend(under(f"{space}.{original}"))
                rest = re.sub(r"^\s*,?", "", rest[arrow.end() + len(local):])
            text = space
        rest = text
        while rest.strip():  # quote-aware: `open «Two Words» Other`
            rest = rest.strip()
            if rest[:1] in "()":
                rest = rest[1:]
                continue
            name = _identifier(rest)
            if not name:
                rest = rest.split(None, 1)[1] if len(rest.split(None, 1)) > 1 else ""
                continue
            rest = rest[len(name):]
            if name not in ("scoped", "hiding", "renaming", "in"):
                opened.extend(under(name))

    def attribute_targets(attrs: str, targets: str, number: int) -> None:
        """The names `attrs` generate for each target in `targets`. A relative target resolves in the
        innermost enclosing namespace that has it, an opened one, or the root, which preflight cannot
        tell apart: with more than one candidate, the names are only possible ones (`?maybe:`)."""
        prefix = chain_of()[0]

        def qualify(name: str) -> str:
            return name[len("_root_."):] if name.startswith("_root_.") else f"{prefix}.{name}" if prefix else name
        rest = targets.strip()
        while rest:
            target = _identifier(rest)
            if not target:  # a token it cannot read as a name: it may still be a target
                found.append((f"?gen:attribute:{prefix + '.' if prefix else ''}{rest.split()[0]}", number))
                return
            rest = rest[len(target):].lstrip()
            aliases = [original + _canonical(target)[len(local):] for local, originals in renamed.items()
                       if _canonical(target) == local or _canonical(target).startswith(local + ".")
                       for original in originals]
            candidates = [target[len("_root_."):]] if target.startswith("_root_.") else \
                list(dict.fromkeys([f"{c}.{target}" if c else target for c in chain_of() + opened] + aliases))
            declared = {_canonical(n) for n, _ in found if not n.startswith("?")}
            if candidates and _canonical(candidates[0]) in declared:  # the nearest one exists: Lean takes it
                candidates = candidates[:1]
            generated = dict.fromkeys(name for candidate in candidates
                                      for name in _generated("structure", [candidate], "", attrs, qualify))
            found.extend((name if len(candidates) == 1 or name.startswith("?") else f"?maybe:{name}", number)
                         for name in generated)

    def attribute_command(after: str, number: int) -> bool:
        """`attribute [reassoc] foo bar`: True if its targets may go on over the next lines."""
        listed = _attribute_list(after)
        if not listed:
            return False
        nonlocal attribute_open
        wrapper = re.search(r"\bin\s*$", listed[1])  # `attribute [local instance] f in`: a command follows
        attribute_targets(listed[0], listed[1][:wrapper.start()] if wrapper else listed[1], number)
        attribute_open = None if wrapper else listed[0]
        return not wrapper
    helper = None  # the declaration whose `where` helpers and `let rec` functions the next lines may declare

    def add_helper(text: str, number: int) -> None:
        """A helper declared by `text`, a line of a `where` block, with its own `let rec` functions; a
        `where` after its body opens a block of its own helpers."""
        nonlocal helper
        if text.startswith("|") or re.match(r"(?:termination_by|decreasing_by|deriving|where)" + _KW_END, text):
            return  # an alternative, or no helper
        name = _identifier(text)  # quote-aware: `«two words»`
        if not name:
            found.append((f"?gen:helper:{helper['name']}", number))  # a helper it cannot read
            return
        found.append((f"{helper['name']}.{name}", number))
        found.append((f"?eqns:{helper['name']}.{name}", number))  # a helper is a definition
        helper["last"] = name
        for rec in _let_recs(text):
            owner = f"{helper['name']}.{name}"
            found.extend([(f"{owner}.{rec}", number), (f"?eqns:{owner}.{rec}", number)] if rec
                         else [(f"?gen:helper:{owner}", number)])
        tail = _WHERE.search(text)
        if tail and ":=" in text[:tail.start()]:  # `g := h where`: g's helpers follow
            nest(len(lines[number - 1]) - len(lines[number - 1].lstrip()), text[tail.end():].strip(), number)

    def nest(indent: int, rest_of_line: str, number: int) -> None:
        """Open the `where` block of the last helper."""
        nonlocal helper
        helper = {"name": f"{helper['name']}.{helper['last']}", "assigned": True, "where": indent, "indent": None,
                  "outer": helper, "last": None}
        if rest_of_line:
            add_helper(rest_of_line, number)
    for number, line in enumerate(lines, 1):
        number_now[0] = number
        if restore is not None and not pending and not carried:  # `scoped[NS]` alone on a line holds for the next command
            stack[:], restore = restore, None
        if body is not None and not pending:
            indent = len(line) - len(line.lstrip())
            if not line.strip() or indent > body["indent"] or \
                    (body["kind"] == "inductive" and line.lstrip().startswith("|") and indent >= body["indent"]) or \
                    (_WHERE.match(line.strip()) and indent == body["indent"]  # `structure S (α : Type)` then `where`
                     and (body["header"] is not None or (body["kind"] == "inductive" and not body.get("ctors")))):
                read_body(line, number)
                continue
            close()
        rest, depth = _skip_attributes(line, depth)
        attributes += " " + line[:len(line) - len(rest)]
        if not rest.strip():
            continue
        if pending and pending[0] == "deriving" and not line[:1].isspace():
            keyword, modifiers, at, text, held = pending
            record(keyword, modifiers, text, at, held)  # a new command starts: the clause ends with what it has
            pending = None
        if pending:  # the declaration's names start on, or go on over, this line
            keyword, modifiers, at, text, held = pending
            text = f"{text} {rest}"
            pending = (keyword, modifiers, at, text, held) if unfinished(keyword, text) else None
            if not pending:
                record(keyword, modifiers, text, at, held)
            continue
        if attribute_open is not None:  # an `attribute` command's targets may go on over deeper lines
            if line[:1].isspace() and len(line) - len(line.lstrip()) > command_indent and \
                    not (_WORD.match(rest) and _WORD.match(rest).group(1) in _COMMANDS):
                attribute_targets(attribute_open, rest, number)
                continue
            attribute_open = None
        if helper is not None:  # the lines after a definition: its helpers
            indent, text = len(line) - len(line.lstrip()), rest.strip()
            while helper is not None and helper["where"] is not None and indent <= helper["where"]:
                helper = helper["outer"]  # that block has ended: back to the one around it, if any
        if helper is not None and helper["where"] is not None:  # inside a `where` block
            helper["indent"] = helper["indent"] or indent
            if _WHERE.match(text):  # the last helper's own helpers
                if helper["last"]:
                    nest(indent, text[len("where"):].strip(), number)
            elif indent == helper["indent"]:
                add_helper(text, number)
            elif helper["last"]:  # inside a helper's body
                for rec in _let_recs(text):
                    owner = f"{helper['name']}.{helper['last']}"
                    found.extend([(f"{owner}.{rec}", number), (f"?eqns:{owner}.{rec}", number)] if rec
                                 else [(f"?gen:helper:{owner}", number)])
            continue
        if helper is not None:
            if _WHERE.match(text):
                if helper["assigned"]:  # after its body: helper declarations follow
                    helper["where"] = indent
                    if text[len("where"):].strip():
                        add_helper(text[len("where"):].strip(), number)
                    continue
                helper = None  # after its signature: a structure instance's fields
                continue
            else:
                helper["assigned"] = helper["assigned"] or ":=" in text or text.startswith("|")
                for rec in _let_recs(text):
                    found.extend([(f"{helper['name']}.{rec}", number), (f"?eqns:{helper['name']}.{rec}", number)] if rec
                                 else [(f"?gen:helper:{helper['name']}", number)])
        wrapper = _IN_PREFIX.match(rest)
        if wrapper:  # `open MyNs in attribute [reassoc] probe`: MyNs is open for that command
            for opening in re.finditer(r"\bopen\s+(.*?)\s+in\b", wrapper.group(0)):
                open_namespaces(opening.group(1))
        rest = _IN_PREFIX.sub("", rest)
        probe = rest  # the first word after any modifiers: `local notation ... in` is no declaration
        while (word := _WORD.match(probe)) and word.group(1) in _MODIFIERS:
            probe = _skip_attributes(probe[word.end():])[0]
        first = _WORD.match(probe)
        if first and first.group(1) not in _DECLARATIONS | {"namespace", "section", "end", "mutual", "deriving"}:
            scoped = _SCOPED_IN.sub("", rest, count=1)
            if scoped != rest:  # a declaration after a scoped command on this line
                rest, depth = _skip_attributes(scoped, depth)
                attributes += " " + scoped[:len(scoped) - len(rest)]
        modifiers, carried = carried, set()
        while True:
            word = _WORD.match(rest)
            if not word or word.group(1) not in _MODIFIERS:
                break
            modifiers = modifiers | {word.group(1)}
            tail = rest[word.end():]
            selector = _SELECTOR.match(tail) if word.group(1) == "scoped" and not word.group(0).endswith(" ") else None
            if selector:  # `scoped[NS] command`: the command is in namespace NS, as Mathlib's weak namespace puts it
                restore = stack[:]
                stack[:] = [e for e in stack if e[0] != "namespace"] + [("namespace", _canonical(selector.group(1)), True)]
                tail = tail[selector.end():]
            rest, depth = _skip_attributes(tail, depth)
            attributes += " " + tail[:len(tail) - len(rest)]
        word = _WORD.match(rest)
        if word and re.match(r"[\w!?«]", rest[word.end(1):word.end(1) + 1]):
            word = None  # `emit2 dup`, `EmitDef! dup`: not a word it knows, read below as a command it does not
        if not word:
            if not rest.strip():
                carried = modifiers
            indent = len(line) - len(line.lstrip())
            token = re.match(r"(«[^»]*»|[^\W\d][\w.'!?]*)", rest)  # a letter of any script: `λemit`, `Σcmd`
            if not token and expects_command[number] and rest.strip() and not rest.startswith("#"):
                token = re.match(r"(\S+)", rest)  # `open Nat in` then `§ dup`: whatever comes is a command
            if token and not rest.startswith("#") and body is None \
                    and (not line[:1].isspace() or command_level or indent <= command_indent or expects_command[number]) \
                    and not _CONTINUATION.match(rest[token.end():]) \
                    and not left_open(number):
                prefix = ".".join(n for kind, n, _ in stack if kind == "namespace" and n)
                name = re.sub(r"[^\w.]", "", token.group(1)) or "command"
                found.append((f"?gen:command:{prefix + '.' if prefix else ''}{name}", number))  # it may declare anything
                helper, command_level, command_indent = None, False, indent
                continue
            hashed = re.match(r"#[A-Za-z_][\w.!?]*", rest)  # `#emit_def dup`: a command macro may start so
            indent = len(line) - len(line.lstrip())
            if hashed and hashed.group(0) not in _HARMLESS_HASH and body is None \
                    and (not line[:1].isspace() or command_level or indent <= command_indent):
                prefix = ".".join(n for kind, n, _ in stack if kind == "namespace" and n)
                found.append((f"?gen:command:{prefix + '.' if prefix else ''}{hashed.group(0)[1:]}", number))  # `#` aside
                helper, command_level, command_indent = None, False, indent
            continue
        held, attributes = attributes, ""  # the attributes belong to this command
        keyword, after = word.group(1), rest[word.end():]
        indent = len(line) - len(line.lstrip())
        boundary = not line[:1].isspace() or command_level or indent <= command_indent or expects_command[number]
        if keyword in _COMMANDS:
            if boundary:  # deeper in a proof, `module` or `open` is a tactic: the command goes on
                helper = None  # another command: the definition's lines have ended
                command_level = keyword in ("namespace", "section", "end")  # the others may go on over indented lines
                command_indent = indent
        elif boundary and body is None \
                and keyword not in _HARMLESS | _MODIFIERS | _TERM_KEYWORDS \
                and not _CONTINUATION.match(after) \
                and not left_open(number):
            # (a line after one left open, `theorem t : True :=` then `trivial`, continues it)
            # attributes, modifiers and `... in` stripped: `@[attr] public my_macro dup`, indented or not
            prefix = ".".join(n for kind, n, _ in stack if kind == "namespace" and n)
            found.append((f"?gen:command:{prefix + '.' if prefix else ''}{keyword}", number))  # it may declare anything
            helper, command_level, command_indent = None, False, indent  # it is not read, whatever it is
        scope = _SCOPE_NAME.match(after)  # the whole name: `namespace «A B»`; `namespace «N»` is N, as `end N` says
        argument = _canonical(scope.group(1)) if scope else None
        visible = True if "public" in modifiers else False if "private" in modifiers else default()
        if keyword == "namespace":
            if argument:  # `namespace A.B` opens A, then B: `end B` closes B alone
                stack.extend(("namespace", part, visible) for part in _parts(argument))
            else:
                pending = (keyword, modifiers, number, after, held)
        elif keyword == "section":
            stack.append(("section", argument, visible))
        elif keyword == "mutual":
            stack.append(("mutual", None, visible))
        elif keyword == "attribute":
            if _open_list(after) or not after.strip():  # the attribute list goes on over the next lines
                pending = (keyword, modifiers, number, after, held)
            else:
                attribute_command(after, number)
        elif keyword == "open":
            number_now[0] = number
            if unfinished(keyword, after):  # `open N renaming` with its list on the next lines
                pending = (keyword, modifiers, number, after, held)
            else:
                open_namespaces(after)
        elif keyword in _INITIALIZERS | _SYNTAX_COMMANDS:
            if unfinished(keyword, after):
                pending = (keyword, modifiers, number, after, held)
            else:
                name_command(keyword, modifiers, after, number)
        elif keyword == "deriving":
            if unfinished(keyword, after):
                pending = (keyword, modifiers, number, after, held)
            else:
                record(keyword, modifiers, after, number, held)
        elif keyword == "end":
            if argument is None:
                if stack:
                    stack.pop()
            else:
                parts = _parts(argument)
                if len(stack) >= len(parts) and [frame[1] for frame in stack[-len(parts):]] == parts:
                    del stack[-len(parts):]  # `end A.B` closes B, then A
                else:
                    for index in range(len(stack) - 1, -1, -1):
                        if stack[index][1] == argument:
                            del stack[index:]
                            break
        elif keyword in _DECLARATIONS:
            if unfinished(keyword, after):
                pending = (keyword, modifiers, number, after, held)
            else:
                record(keyword, modifiers, after, number, held)
        own = re.sub(r"^\s*(?:noncomputable\s+)?(?:instance|inductive)" + _KW_END, "", after) if keyword in ("deriving", "class") \
            else after
        own = re.sub(r"\[[^\[\]]*\]", " ", own)  # attribute lists: `attribute [local instance 5] f`
        again = _AGAIN.search(own) if keyword in _COMMANDS else None  # `deriving instance`, `class inductive` aside
        if again:  # another command on the same line: not read, so the check is incomplete
            prefix = ".".join(n for kind, n, _ in stack if kind == "namespace" and n)
            found.append((f"?gen:line:{prefix + '.' if prefix else ''}{again.group(1) or again.group(2)}", number))
    close()
    if pending and pending[0] == "attribute":  # still open at the end: its targets cannot be read
        found.append((f"?gen:attribute:{'.'.join(n for kind, n, _ in stack if kind == 'namespace' and n) or 'file'}",
                      pending[2]))
    # A marker for names it cannot predict carries a fingerprint of its attributes and its declaration's
    # text, comments and spacing aside, so that an edit to either (say, to the projections `@[simps]`
    # lists) reads as a new marker.
    def fingerprint(name: str, line: int) -> str:
        """Over its attributes and its own lines: its first line, then the lines indented deeper."""
        indent = len(lines[line - 1]) - len(lines[line - 1].lstrip())
        end = line
        while end < len(lines) and (not lines[end].strip() or len(lines[end]) - len(lines[end].lstrip()) > indent
                                    or (lines[end].lstrip().startswith("|")
                                        and len(lines[end]) - len(lines[end].lstrip()) == indent)):  # `| alt` of a rule
            end += 1
        text = marker_attributes.get((name, line), "") + "\n" + " ".join(" ".join(literal[line - 1:end]).split())
        return hashlib.sha1(text.encode()).hexdigest()[:12]

    return [(f"{name}#{fingerprint(name, line)}" if name.startswith("?gen:") else
             f"?local:{_canonical(name[len('?local:'):])}" if name.startswith("?local:") else
             f"?maybe:{_canonical(name[len('?maybe:'):])}" if name.startswith("?maybe:") else
             f"?eqns:{_canonical(name[len('?eqns:'):])}" if name.startswith("?eqns:") else
             f"?toproj:{_canonical(name[len('?toproj:'):])}" if name.startswith("?toproj:") else
             name if name.startswith("?") else _canonical(name), line) for name, line in found]


def placed_declarations(changes: list[tuple[str, str, str]], texts: dict[str, str],
                        parsed: dict | None = None) -> dict[str, list[tuple[str, int]]]:
    """Where the new side of each change declares a name more often than its old side did: a name
    added there, or moved there from another file. Every copy of such a name in that file is listed."""
    placed: dict[str, list[tuple[str, int]]] = {}
    if len(changes) > MAX_FILES_READ:
        raise Failure(f"{len(changes)} files to read, more than the {MAX_FILES_READ} that preflight reads")
    parsed = {} if parsed is None else parsed  # one parse per blob, however many paths have it

    def of(oid: str) -> list[tuple[str, int]]:
        if oid not in parsed:
            parsed[oid] = declarations(texts[oid])
        return parsed[oid]
    for old_oid, new_oid, path in changes:
        if new_oid == ZERO_OID:
            continue
        before = collections.Counter(name for name, _ in of(old_oid)) if old_oid != ZERO_OID \
            else collections.Counter()
        found = of(new_oid)
        after = collections.Counter(name for name, _ in found)
        for name, line in found:
            if after[name] > before[name]:
                placed.setdefault(name, []).append((path, line))
    return placed


# --------------------------------------------------------------------------------------------------
# Gathering facts


def is_library_lean(path: str) -> bool:
    parts = path.split("/")
    return path.endswith(".lean") and parts[:1] == ["library"] and len(parts) > 2 and parts[1] in LIBRARIES


def head_changes(git: Git, main: str, heads: list[str], lean: bool = True) -> dict[str, list[tuple[str, str, str]]]:
    """Each head's changes since its merge base with main. First it downloads, in one request, the
    blobs that the merges and (with `lean`) the duplicate check read. Those are the libraries' Lean
    files, and every file that two heads change, or that one head and main change since the oldest
    merge base."""
    changes = {sha: git.diff_raw(git.merge_base(main, sha) or main, sha, ()) for sha in dict.fromkeys(heads)}
    touched: dict[str, int] = {}
    for diff in changes.values():
        for _, _, path in diff:
            touched[path] = touched.get(path, 0) + 1
    oldest = git.out("merge-base", "--octopus", main, *changes) if changes else main
    on_main = set(git.changed_files(oldest, main)) if oldest else set()
    shared = {path for path, count in touched.items() if count > 1 or path in on_main}
    oids = {oid for diff in changes.values() for old, new, path in diff
            if path in shared or (lean and is_library_lean(path)) for oid in (old, new)}
    if shared:
        oids.update(git.root_oids(main, tuple(sorted(shared))).values())
    git.prefetch(oids)
    return changes


def _chain(git: Git, main: str, entries: list[dict], leave: frozenset = frozenset()) -> dict:
    """Merge the queued heads onto main in order, as the queue builds its merge groups, without the
    entries numbered in `leave`. An entry that conflicts with the merge of those ahead is left out."""
    tip, merged, skipped, tips, flags = main, [], [], [], []
    for entry in entries:
        if entry["number"] in leave:
            continue
        record = {"number": entry["number"], "position": entry["position"]}
        attempt = git.merge_tree(tip, entry["head"])
        if not attempt["clean"]:
            flags.append(dict(record, clean=False, files=attempt["files"]))
            skipped.append((record, entry))
            continue
        tip = git.commit_tree(attempt["tree"], [tip, entry["head"]], f"Merge pull request #{entry['number']}")
        flags.append(dict(record, clean=True))
        merged.append(f"#{entry['number']}")
        tips.append((record, tip))
    return {"tip": tip, "merged": merged, "skipped": skipped, "tips": tips, "entries": flags}


def _admit(git: Git, main: str, entries: list[dict], entry: dict, limit: int = 3):
    """The entries ahead whose leaving keeps `entry` queued, and the queue without them; "removed"
    when the queue removes it whatever leaves; None when this search cannot tell.

    If `entry` merges with main, its blockers are found one at a time: each is the entry after which
    `entry`, which merged with main and the entries before it, no longer merges.

    If it conflicts with main, only an entry ahead that changes the conflicted files once merged
    onto main (renames included) or changes a .gitattributes, or that shares history with it that main
    does not have (any of their best merge bases is outside main), can let it merge. With none, it is removed. Otherwise, for each such entry that alone lets it merge, the
    other entries that make it conflict again on top of that one are its blockers; the queue without
    them must then keep it. Fixes that need two entries together are not searched: None.

    Only the entries up to `entry` are merged: those behind it cannot change whether it merges."""
    ahead = [e for e in entries if e["position"] < entry["position"]]
    entries = ahead + [entry]
    with_main = git.merge_tree(main, entry["head"])
    if not with_main["clean"]:
        conflicted, fixers = set(with_main["files"]), []
        for e in ahead:
            merged = git.merge_tree(main, e["head"])
            bases = git.run("merge-base", "--all", e["head"], entry["head"], check=False).stdout.split()
            paths = {path for _, _, path in git.diff_raw(main, merged["tree"], ())} if merged["clean"] else set()
            if not merged["clean"] or conflicted & paths or any(p.rsplit("/", 1)[-1] == ".gitattributes" for p in paths) \
                    or not bases or any(not git.is_ancestor(base, main) for base in bases):
                fixers.append(e)  # it may change how the entry merges (attributes too), or cannot be read
        if not fixers:
            return "removed"
        for fixer in fixers[:limit]:
            if not git.merge_tree(_chain(git, main, [fixer])["tip"], entry["head"])["clean"]:
                continue  # it does not let it merge on its own
            leave = frozenset(e["number"] for e in ahead if e is not fixer and not git.merge_tree(
                _chain(git, main, sorted([fixer, e], key=lambda x: x["position"]))["tip"], entry["head"])["clean"])
            chain = _chain(git, main, entries, leave)
            if len(leave) <= limit and f"#{entry['number']}" in chain["merged"]:
                return leave, chain
        return None
    leave: frozenset = frozenset()
    for _ in range(limit + 1):
        chain = _chain(git, main, entries, leave)
        if f"#{entry['number']}" in chain["merged"]:
            return leave, chain
        merged_before, blocker = True, None
        for ahead_entry, tip in chain["tips"]:
            if ahead_entry["position"] > entry["position"]:
                break
            clean = git.merge_tree(tip, entry["head"])["clean"]
            if merged_before and not clean:
                blocker = ahead_entry["number"]
                break
            merged_before = clean
        if blocker is None:
            return None
        leave = leave | {blocker}
    return None


def blocker_unions(sets: list[frozenset], limit: int) -> list[frozenset] | None:
    """Every distinct union of one or more of the distinct `sets`, each where it first appears in
    itertools.combinations by size; None when there are more than `limit`. The unions are built one
    set at a time from those so far, so a union that several combinations give counts once, and the
    work stays within len(sets) * (limit + 1) unions however many combinations there are."""
    first: dict[frozenset, tuple[int, ...]] = {}  # each union, and the first combination that gives it
    for index, added in enumerate(sets):
        made = [(added, (index,))] + [(union | added, combination + (index,)) for union, combination in first.items()]
        for union, combination in made:
            if union not in first or (len(combination), combination) < (len(first[union]), first[union]):
                first[union] = combination
        if len(first) > limit:
            return None
    return sorted(first, key=lambda union: (len(first[union]), first[union]))


def simulate(git: Git, main: str, entries: list[dict], head: str) -> dict:
    """Merge main, every queued head in order, then `head`, as the queue builds merge groups.

    An entry that conflicts with the entries ahead of it is left out, as the queue removes it. But it
    stays if the entries it conflicts with (its blockers, found one at a time by `_admit`) leave
    first, and the entries behind it then merge on top of it. So `head` is also merged onto the queue
    without each distinct union of the left-out entries' blocker sets. A left-out entry that no
    explored queue keeps cannot be checked, nor can any when the blocker searches would take more
    than MAX_ADMISSION_MERGES merges or the unions number more than MAX_ALTERNATIVES (the searches
    stop as soon as they do): the count of left-out entries is then `unexplored`, and
    `unexplored_why` says which bound."""
    result = {"main": git.merge_tree(main, head), "entries": [], "candidate": None}
    queue = _chain(git, main, entries)
    result["entries"], result["tip"] = queue["entries"], queue["tip"]
    if not result["main"]["clean"]:
        return result
    merged = git.merge_tree(queue["tip"], head)
    candidate = dict(merged, conflicts_with=None, uncertain=[], alternatives={}, partial=None, unexplored=0)
    if not merged["clean"]:
        # Find the first entry it conflicts with, and keep the merge onto the entries ahead of that one.
        before = {"base": main, "tree": result["main"]["tree"], "entries": []}
        for record, partial in queue["tips"]:
            attempt = git.merge_tree(partial, head)
            if not attempt["clean"]:
                candidate["conflicts_with"] = dict(record, files=attempt["files"])
                break
            before = {"base": partial, "tree": attempt["tree"], "entries": before["entries"] + [f"#{record['number']}"]}
        candidate["partial"] = before
    result["candidate"] = candidate
    blockers: dict[int, frozenset] = {}
    leaves: list[frozenset] = []  # the unions of the blocker sets so far: any of them may leave first
    searched = git.merges
    for record, entry in queue["skipped"]:
        if git.merges - searched >= MAX_ADMISSION_MERGES:
            candidate["unexplored"] = len(queue["skipped"])
            candidate["unexplored_why"] = ("searching for the entries they conflict with reached the "
                                           f"{MAX_ADMISSION_MERGES} merges that preflight makes for it")
            return result
        admitted = _admit(git, main, entries, entry)
        if admitted == "removed":
            continue  # it merges with no run of main and the entries ahead: the queue removes it
        if admitted is None:  # no queue that keeps it was found: it cannot be checked
            candidate["uncertain"].append(dict(record, kept=[record["number"]], without=[], files=[],
                                               unadmitted=True))
        else:
            blockers[entry["number"]] = admitted[0]
            unions = blocker_unions(list(dict.fromkeys(blockers.values())), MAX_ALTERNATIVES)
            if unions is None:  # more blocker sets only add unions: the rest need no search
                candidate["unexplored"] = len(queue["skipped"])
                candidate["unexplored_why"] = (f"the entries they conflict with may leave in more than the "
                                               f"{MAX_ALTERNATIVES} combinations that preflight explores")
                return result
            leaves = unions
    positions = {e["number"]: e["position"] for e in entries}
    for leave in leaves:
        alternative = _chain(git, main, entries, leave)
        kept = [n for n, needed in blockers.items() if needed <= leave and f"#{n}" in alternative["merged"]]
        if not kept:
            continue  # without them, no left-out entry stays
        attempt = git.merge_tree(alternative["tip"], head)
        without = sorted(leave)
        if attempt["clean"]:
            label = "without " + " and ".join(f"#{n}" for n in without)
            candidate["alternatives"][label] = {"base": alternative["tip"], "tree": attempt["tree"],
                                                "entries": alternative["merged"]}
        else:
            candidate["uncertain"].append({"number": kept[0], "position": positions[kept[0]], "kept": kept,
                                           "without": without, "files": attempt["files"]})
    return result


NAME_BATCH_BYTES = 64 << 20  # the texts of main's files that one read holds at most (see blob_entries)


def names_store_key(token: str) -> bytes:
    """The key that authenticates the store of main's declaration names (see blob_entries), derived from the
    GitHub token that preflight runs with, which the store's directory does not hold."""
    return hmac.new(token.encode(), b"atlas-lean-preflight declaration names", "sha256").digest()


def blob_entries(git: Git, oids: set[str]) -> dict[str, list[tuple[str, int]]]:
    """What declarations() reads in each blob of `oids`, which are main's own files or their history, never files
    a pull request chooses: they are downloaded and read without the run's budget (see blobs), each up to
    MAX_BLOB_BYTES, and read NAME_BATCH_BYTES at a time. A store beside the clone keeps each blob's entries, so a
    run parses only blobs it has not read before. A stored entry counts only when it verifies: it carries an
    HMAC, under `git.names_key` (names_store_key), of this reader (this script, this Python and its Unicode
    data), its blob and its entries. Anything else is read again from the blob. Without a key no store is read
    or written. Each run keeps in the store the blobs it asked for alone."""
    reader = hashlib.sha256(Path(__file__).read_bytes() + f"\0{sys.version}\0{unicodedata.unidata_version}".encode())
    reader, key, store = reader.hexdigest(), git.names_key, Path(f"{git.dir}.names.json")

    def tag(oid: str, found) -> str:
        message = json.dumps([reader, oid, found], ensure_ascii=False, separators=(",", ":")).encode()
        return hmac.new(key, message, "sha256").hexdigest()
    stored = {}
    if key:
        try:
            saved = json.loads(store.read_text())
            stored = saved.get("blobs") if isinstance(saved, dict) and saved.get("reader") == reader else {}
        except (OSError, ValueError):
            pass  # none yet, or unreadable: read every blob
        stored = stored if isinstance(stored, dict) else {}
    wanted = set(oids) - {ZERO_OID}

    def verified(oid: str, item) -> bool:
        """Whether `item` is the entry this reader stored for `oid` under the key: anything else is a miss."""
        try:
            return (isinstance(item, list) and len(item) == 2 and isinstance(item[0], list)
                    and all(isinstance(e, list) and len(e) == 2 and isinstance(e[0], str) and type(e[1]) is int
                            for e in item[0])
                    and isinstance(item[1], str) and re.fullmatch(r"[0-9a-f]{64}", item[1]) is not None
                    and hmac.compare_digest(item[1], tag(oid, item[0])))
        except ValueError:  # a name it cannot encode (UnicodeEncodeError)
            return False
    known = {oid: stored[oid][0] for oid in wanted if verified(oid, stored.get(oid))}
    missing = sorted(wanted - known.keys())
    if len(missing) > 1000:
        print(f"preflight: reading the declarations of {len(missing)} of main's files; later runs read only the files "
              "that change", file=sys.stderr)
    git.prefetch(set(missing), budget=False)
    sizes, batches, size = git.sizes(set(missing)), [[]], 0
    for oid in missing:  # a batch at a time, never more than NAME_BATCH_BYTES of text at once
        if batches[-1] and size + sizes[oid] > NAME_BATCH_BYTES:
            batches.append([])
            size = 0
        batches[-1].append(oid)
        size += sizes[oid]
    for batch in batches:
        for oid, text in git.blobs(set(batch), budget=False).items():
            known[oid] = [[name, line] for name, line in declarations(text)]
    if key and (missing or len(stored) != len(known)):
        temporary = None
        try:  # through a file it creates here, under a fresh name, never one that a link points to
            handle, temporary = tempfile.mkstemp(prefix=f"{store.name}.", suffix=".tmp", dir=store.parent)
            with os.fdopen(handle, "w") as out:
                json.dump({"reader": reader, "blobs": {oid: [found, tag(oid, found)] for oid, found in known.items()}},
                          out)
            os.replace(temporary, store)
        except OSError:  # a store it cannot write only costs the next run time
            if temporary:
                with contextlib.suppress(OSError):
                    os.unlink(temporary)
    return {oid: [(name, line) for name, line in found] for oid, found in known.items()}


def main_names(git: Git, main: str, since: str) -> tuple[dict[str, list[tuple[str, int]]], dict]:
    """Main's declaration-name index: what declarations() reads in each library Lean file at `main`, every one of
    them, however many, by path (blob_entries); and what main added since `since`, the pull request's merge base
    with it, by name, as placed_declarations has it: every file main changed since then, however many. Failure
    when a file cannot be read, or when a library path is a symbolic link or a submodule, whose declarations the
    index would miss: the duplicate check then fails, closed."""
    files = {}
    roots = [f"library/{library}" for library in LIBRARIES]
    for record in git.out("ls-tree", "-r", "-z", main, "--", *roots).split("\0"):
        meta, _, path = record.partition("\t")
        if not path:
            continue
        mode, kind, oid = meta.split()[:3]
        if kind != "blob" or mode not in ("100644", "100755"):
            raise Failure(f"main's {path} is {'a submodule' if kind == 'commit' else 'a symbolic link'}, whose "
                          "declarations preflight does not read")
        if is_library_lean(path):
            files[path] = oid
    changes = git.diff_raw(since, main)  # a file main deleted since then adds nothing, so it is not read
    read = blob_entries(git, set(files.values()) | {old for old, new, _ in changes if new != ZERO_OID})
    added: dict[str, list[tuple[str, int]]] = {}
    for old, new, path in changes:
        if new != ZERO_OID:
            before = collections.Counter(name for name, _ in read.get(old, ()))
            counts = collections.Counter(name for name, _ in read[new])
            for name, line in read[new]:
                if counts[name] > before[name]:
                    added.setdefault(name, []).append((path, line))
    return {path: read[oid] for path, oid in files.items()}, added


def find_duplicates(git: Git, main: str, since: str, merges: list[dict], entries: list[dict],
                    changes: dict[str, list[tuple[str, str, str]]]) -> dict:
    """Names that merging this pull request adds to, or moves into, a library Lean file, and that the
    merged tree declares twice: in any other library file of main, as main's declaration-name index has
    it (main_names), in a file that a queued pull request changes, or twice in one file (private names
    too, which main's copy of that file may hold). Generated names that cannot be predicted are compared
    with what the queue and main since `since`, its merge base with main, add, as the merge keeps it.

    Each of `merges` is a merge of this pull request (`after`) onto main and some queued entries
    (`before`). Reading the merged tree takes care of what the merge itself does to the other side's
    files, such as a rename or a changed namespace. With no merge to read, as when it conflicts with
    main, or no index of main, the result is `unavailable` (why): not a merge that adds no declaration."""
    parsed: dict[str, list[tuple[str, int]]] = {}  # one parse per blob for the whole scan
    if not merges:  # no merged tree to read (it conflicts with main): nothing was checked, so nothing passes
        return {"names": None, "places": False, "found": [], "unpredictable": [],
                "unavailable": "there is no merged tree to read"}
    if not any(is_library_lean(path) for merge in merges for _, _, path in git.diff_raw(merge["before"], merge["after"])):
        return {"names": 0, "found": [], "unpredictable": []}  # it places no declaration
    try:
        on_files, main_added = main_names(git, main, since)
    except Failure as error:
        return {"names": None, "places": False, "found": [], "unpredictable": [],
                "unavailable": f"main's declaration-name index could not be read ({error})"}
    index: dict[str, list[tuple[str, int]]] = {}  # main's public names, where it declares them
    for path, declared in on_files.items():
        for name, line in declared:
            if not name.startswith("?"):
                index.setdefault(name, []).append((path, line))

    def parse(texts: dict[str, str], oid: str) -> list[tuple[str, int]]:
        if oid not in parsed:
            parsed[oid] = declarations(texts[oid])
        return parsed[oid]
    entry_paths = {f"#{e['number']}": {path for _, _, path in changes[e["head"]]} for e in entries}
    positions = {f"#{e['number']}": e["position"] for e in entries}
    found, names, unpredictable, places = [], None, set(), False
    # What each queued entry's own diff adds, by name: who to blame for a copy.
    own = {f"#{e['number']}": [c for c in changes[e["head"]] if is_library_lean(c[2])] for e in entries}
    own_oids = {oid for diff in own.values() for old, new, _ in diff for oid in (old, new)}
    git.prefetch(own_oids)
    own_texts = git.blobs(own_oids) if own_oids - {ZERO_OID} else {}
    entry_placed = {label: placed_declarations(diff, own_texts, parsed) for label, diff in own.items()}
    main_reserved: dict[str, list[str]] = {}  # main's names that look like those Lean reserves for a definition
    for name in index:
        if _RESERVED.search(name):
            main_reserved.setdefault(_RESERVED.sub("", name), []).append(name)
    for merge in merges:
        mine = git.diff_raw(merge["before"], merge["after"])
        theirs = git.diff_raw(main, merge["before"])  # the queue's; main's own names are in its index
        final = {path: new for _, new, path in theirs}
        final.update({path: new for _, new, path in mine})
        oids = {oid for old, new, _ in mine + theirs for oid in (old, new)}
        git.prefetch(oids)
        texts = git.blobs(oids)
        placed = placed_declarations(mine, texts, parsed)
        names = (names or set()) | {name for name in placed if not name.startswith("?")}  # by any merge
        places = places or bool(placed)  # generated names too
        for name in placed:
            if name.startswith("?gen:"):
                _, attribute, declaration = name.split("#", 1)[0].split(":", 2)
                namespace, command = _split_last(declaration)
                unpredictable.add(f"a field of {declaration} that it cannot read" if attribute == "structure" else
                                  f"a {command} with no (name := ...) in {namespace or 'the root namespace'}"
                                  if attribute == "syntax" else f"@[{attribute}] on {declaration}")

        def on_main(name: str) -> list[tuple[str, int]]:
            """Main's copies of `name` in the files that neither the queue nor this merge changes."""
            return [place for place in index.get(name, ()) if place[0] not in final]

        def source_of(path: str, name: str | None = None) -> str | None:
            """Who put the copy of `name` in `path` there: the queued entry whose own diff adds it there,
            else main if main declares it there, else the entries that changed the file."""
            adders = [label for label in merge["entries"]
                      if name and any(p == path for p, _ in entry_placed[label].get(name, []))]
            if adders:
                return adders[0]
            if name and any(n == name for n, _ in on_files.get(path, ())):  # main's copy of that file, private too
                return "main"
            touching = [label for label in merge["entries"] if path in entry_paths[label]]
            return " or ".join(touching) if touching else None

        where: dict[str, list[tuple[str, int]]] = {}
        for path, oid in final.items():
            if oid != ZERO_OID:
                for name, line in parse(texts, oid):
                    if not name.startswith("?") or name.startswith("?local:"):
                        where.setdefault(name, []).append((path, line))
        pairs = [(name, [place for place in places if place[0] == path]) for name, places in placed.items()
                 if name.startswith("?local:") for path in dict.fromkeys(p for p, _ in places)]  # each file apart
        pairs += [(name, places) for name, places in placed.items() if not name.startswith("?local:")]
        for name, ours in pairs:
            copies = where.get(name, [])
            if name.startswith("?local:"):  # module-local: only a second copy in the same file clashes
                copies = [c for c in copies if c[0] == ours[0][0]]
            elif name.startswith("?"):
                continue
            else:
                copies = copies + on_main(name)
            if len(copies) < 2:
                continue
            path, line = ours[0]
            own_files = {p for p, _ in ours}
            others = [(c, source_of(c[0], name)) for c in copies if c != (path, line)]
            # A copy in a file that only this pull request changed is its own; its build fails on that.
            others = [(c, source) for c, source in others if source or c[0] not in own_files]
            if name.startswith("?local:"):  # in one file: only a copy someone else put there
                others = [(c, source) for c, source in others if source]
            if not others:
                continue
            (other_path, other_line), source = others[0]
            record = {"name": name[len("?local:"):] if name.startswith("?local:") else name, "path": path, "line": line,
                      "source": source or "the queue",
                      "other_path": other_path, "other_line": other_line}
            if source in positions:
                record["position"] = positions[source]
            if source == "main":
                change = git.last_change(f"{since}..{main}", (other_path,))
                record["main_pr"] = change and change["pr"]
            if not any((f["name"], f["path"], f["line"]) == (record["name"], record["path"], record["line"]) for f in found):
                found.append(record)  # once, though a public field also counts as a label
        # An anonymous instance's generated name is only approximated, so two new anonymous instances of
        # one class in one namespace count as a possible collision.
        added = placed_declarations(theirs, texts, parsed)  # by the queue
        before_merge = {path: old for old, _, path in mine}  # the other side's copy of each file this merge changes

        def survives(name: str, path: str) -> bool:
            """Whether main's `name` in `path` is still there after this merge, beyond the copies this pull
            request adds itself: the copies in the merged file, less the number this merge adds there (not
            the length of `placed`, which lists every copy of a name whose count grows)."""
            if path not in final:
                return True

            def count(oid: str) -> int:
                return 0 if oid == ZERO_OID else sum(1 for n, _ in parse(texts, oid) if n == name)
            return min(count(final[path]), count(before_merge.get(path, final[path]))) > 0
        for name, copies in main_added.items():  # by main since the merge base, as this merge keeps it
            for path, line in copies:
                if survives(name, path) and (path, line) not in added.get(name, []):
                    added.setdefault(name, []).append((path, line))
        # A definition's reserved equation names and a structure's parent projections: those of all of main.
        kept = {name for path, declared in on_files.items() for name, _ in declared
                if name.startswith(("?eqns:", "?toproj:")) and survives(name, path)}
        # A parser named after its syntax is the base or the base with a numeric suffix: a name of that
        # shape on the other side, or another such parser, may be the same declaration.
        def parser_like(base: str, name: str) -> bool:
            """Whether `name` is `base` or `base_<digits>`, in the same namespace."""
            (base_prefix, base_last), (prefix, last) = _split_last(base), _split_last(name)
            return prefix == base_prefix and (last == base_last or bool(re.fullmatch(re.escape(base_last) + r"_\d+", last)))

        def overlap(a: str, b: str) -> bool:  # two parsers' possible names meet
            return parser_like(a, b) or parser_like(b, a)

        theirs_names = {name for name in where} | {n for n in added if not n.startswith("?")}
        for key in placed:
            if key.startswith("?parser:"):
                base = key[len("?parser:"):]
                near = sorted({n for n in theirs_names if parser_like(base, n)}
                              | {n for n in index if parser_like(base, n) and on_main(n)}) + \
                    [f"another parser named after its syntax ({n[len('?parser:'):]})" for n in added
                     if n.startswith("?parser:") and overlap(base, n[len("?parser:"):])]
                if near:
                    unpredictable.add(f"the parser that a syntax command adds, named {base} or {base}_n, next to {near[0]}")
        # A name that an `attribute` command may generate, its target's namespace aside: a match is
        # possible, not certain.
        # A definition's reserved equation names (`f.eq_1`, ...) may exist wherever it is used: an explicit
        # declaration of one is a possible clash.
        # A parent projection's name when the parent is an alias: `S.toX` for any X, on either side.
        def projection_like(name: str) -> str | None:  # the structure whose projection `name` could be
            plain = name[len("?local:"):] if name.startswith("?local:") else name
            owner, last_part = _split_last(plain)
            return owner if re.fullmatch(r"to[^\W\d_][\w']*", last_part or "") and not name.startswith("?toproj") else None

        def independent(name: str) -> bool:  # placed on the other side, not only by this pull request
            return name in added or bool(on_main(name)) or any(source_of(path, name) for path, _ in where.get(name, []))
        toproj_added = {n[len("?toproj:"):] for n in set(added) | kept if n.startswith("?toproj:")}
        toproj_placed = {n[len("?toproj:"):] for n in placed if n.startswith("?toproj:")}
        for name in placed:
            if (name[:1] != "?" or name.startswith("?local:")) and projection_like(name) in toproj_added:
                unpredictable.add(f"{name}, which a parent projection of {projection_like(name)} may be named (its parent "
                                  "may be an alias)")
        for name in theirs_names | (set(index) if toproj_placed else set()):
            if projection_like(name) in toproj_placed and independent(name):
                unpredictable.add(f"{name}, which a parent projection of {projection_like(name)} may be named (its parent "
                                  "may be an alias)")
        eqns_added = {n[len("?eqns:"):] for n in set(added) | kept if n.startswith("?eqns:")}
        theirs_reserved: dict[str, list[str]] = {}  # owner -> its reserved-looking names on the other side
        for n in theirs_names | {n for listed in main_reserved.values() for n in listed if on_main(n)}:
            if _RESERVED.search(n):
                theirs_reserved.setdefault(_RESERVED.sub("", n), []).append(n)
        for name in placed:
            if not name.startswith("?") and _RESERVED.search(name) and _RESERVED.sub("", name) in eqns_added:
                unpredictable.add(f"{name}, a name Lean reserves for the definition {_RESERVED.sub('', name)}")
            elif name.startswith("?eqns:") and name[len("?eqns:"):] in theirs_reserved:
                definition = name[len("?eqns:"):]
                unpredictable.add(f"{sorted(theirs_reserved[definition])[0]}, a name Lean reserves for the definition "
                                  f"{definition}")
        parsers_added = [n[len("?parser:"):] for n in added if n.startswith("?parser:")]
        parsers_placed = [n[len("?parser:"):] for n in placed if n.startswith("?parser:")]
        for key in placed:
            name = key[len("?maybe:"):]
            if key.startswith("?maybe:") and (name in theirs_names or on_main(name) or key in added
                                              or any(parser_like(base, name) for base in parsers_added)):
                unpredictable.add(f"{name}, which an attribute command may generate, if its target resolves there")
        for marker, copies in added.items():
            if marker.startswith("?maybe:") and any(parser_like(base, marker[len("?maybe:"):]) for base in parsers_placed):
                unpredictable.add(f"{marker[len('?maybe:'):]}, which an attribute command may generate, next to a parser "
                                  "named after its syntax")
            if marker.startswith("?maybe:") and marker in placed:  # possible on both sides: both may exist
                where_from = source_of(copies[0][0], marker) or "the queue"
                unpredictable.add(f"{marker[len('?maybe:'):]}, which both this pull request and {where_from} may "
                                  "generate")
            if marker.startswith("?maybe:") and marker[len("?maybe:"):] in placed:
                where_from = source_of(copies[0][0], marker) or "the queue"
                unpredictable.add(f"{marker[len('?maybe:'):]}, which an attribute command on {where_from} may "
                                  "generate, if its target resolves there")
        for marker, copies in added.items():
            if marker.startswith("?parser:"):
                base = marker[len("?parser:"):]
                near = sorted(n for n in placed if not n.startswith("?") and parser_like(base, n))
                if near:
                    where_from = source_of(copies[0][0], marker) or "the queue"
                    unpredictable.add(f"the parser that a syntax command on {where_from} adds, named {base} or "
                                      f"{base}_n, next to {near[0]}")
        # Names that the other side's attributes generate, unpredictably, may be those this one adds.
        for marker, copies in added.items():
            if not marker.startswith("?gen:"):
                continue
            _, attribute, declaration = marker.split("#", 1)[0].split(":", 2)
            if attribute == "syntax":  # a parser name made up from its syntax may be any name in that namespace
                namespace, command = _split_last(declaration)
                near = sorted(n for n in placed if (not n.startswith("?") and _split_last(n)[0] == namespace)
                              or (n.startswith("?parser:") and _split_last(n[len("?parser:"):])[0] == namespace))
                if near:
                    where = source_of(copies[0][0], marker) or "the queue"
                    unpredictable.add(f"a {command} with no (name := ...) in {namespace or 'the root namespace'} "
                                      f"({where}), next to {near[0]}")
                continue
            namespace = declaration if attribute == "structure" else _split_last(declaration)[0]
            if attribute == "structure":  # a field label of the same structure, in a file with the marker, any visibility
                matched = False
                for marker_path in dict.fromkeys(path for path, _ in copies):
                    labels = sorted(n[len("?local:"):] for n, places in placed.items() if n.startswith("?local:")
                                    and _split_last(n[len("?local:"):])[0] == namespace
                                    and any(path == marker_path for path, _ in places))
                    if labels:
                        where = source_of(marker_path, marker) or "the queue"
                        unpredictable.add(f"a field of {declaration} that it cannot read ({where}), next to {labels[0]}")
                        matched = True
                if matched:
                    continue
            near = sorted(n for n in placed if (not n.startswith("?") or attribute in ("line", "command")
                                                and n.startswith(("?parser:", "?maybe:"))) and (
                True if attribute in ("line", "command") else  # a command it did not read: any name
                _split_last(n)[0] == namespace
                and (attribute != "simps" or _split_last(n)[1].startswith(_split_last(declaration)[1] + "_"))))
            if near:
                where = source_of(copies[0][0], marker) or "the queue"
                what = f"a field of {declaration} that it cannot read" if attribute == "structure" \
                    else f"@[{attribute}] on {declaration}"
                unpredictable.add(f"{what} ({where}), next to {near[0]}")
        for key, ours in placed.items():
            if not key.startswith("?inst:"):
                continue
            namespace, kind = key[len("?inst:"):].rsplit(":", 1)
            for other, copies in added.items():
                if not other.startswith("?inst:"):
                    continue
                other_namespace, other_kind = other[len("?inst:"):].rsplit(":", 1)
                if other_namespace != namespace or (kind != other_kind and "*" not in (kind, other_kind)):
                    continue
                (path, line), (other_path, other_line) = ours[0], copies[0]
                source = source_of(other_path, other) or "the queue"
                record = {"name": f"an anonymous {'' if kind == '*' else kind + ' '}instance in "
                                  f"{namespace or 'the root namespace'}",
                          "instance": True, "path": path, "line": line, "source": source,
                          "other_path": other_path, "other_line": other_line}
                if source in positions:
                    record["position"] = positions[source]
                if not any((f["path"], f["other_path"]) == (path, other_path) for f in found):
                    found.append(record)
    # A name declared twice brings its generated members along: report the name alone.
    reported = {(f["name"], f["path"], f["other_path"]) for f in found}
    found = [f for f in found if not any((f["name"][:i], f["path"], f["other_path"]) in reported
                                         for i in range(len(f["name"])) if f["name"][i] == ".")]
    return {"names": len(names or ()), "places": places, "found": found, "unpredictable": sorted(unpredictable)}


def gather(gh: GitHub, git: Git, number: int, now: dt.datetime | None = None,
           only: frozenset | None = None, task: int | None = None) -> dict:
    """Everything the verdict depends on, read from GitHub and computed in the clone. With `only` (some of
    CHECKS), what those checks need and no more: the reviews for reviews, and nothing else when it is the
    only one; the check runs, main's rules and workflows for checks and workflows; the queue's merges for
    conflicts, duplicates and workflows, and the head's own changes for imports. With `task`, the merge task the
    pull request lands under (merge_task)."""
    def wanted(*names: str) -> bool:
        return only is None or any(name in only for name in names)
    queue = get_queue(gh, "main", number)  # the pull request comes in the same request (see QUEUE_QUERY)
    for wait in (2, 4, 8):
        pull = queue.get("pull") or {}
        if pull.get("state") != "OPEN" or pull.get("mergeable") != "UNKNOWN":
            break
        time.sleep(wait)  # GitHub computes mergeability after the first read
        queue = get_queue(gh, "main", number)
    facts = pull_facts(number, gh.repo, queue.pop("pull", None))
    facts["only"] = sorted(only) if only is not None else None
    if facts["state"] != "open" or facts["base"] != "main":
        return facts
    head = facts["head"]
    facts["queue"] = queue
    if facts["queue"]["own"] or only == frozenset():  # `--only state`: nothing more to read
        return facts
    if not queue.get("main"):  # every check below reads that queue against that main: one snapshot
        raise Failure("GitHub's answer about the merge queue does not say which commit main is")
    codeowners = main_codeowners(gh, queue["main"]) if wanted("reviews") or task is not None else None
    if task is not None:
        facts["merge_task"] = merge_task(gh, task, queue["main"], now or dt.datetime.now(dt.timezone.utc),
                                         {login.casefold() for login in codeowners[2]})
    reads_runs = wanted("checks", "workflows")
    runs = gh.paged(f"/repos/{gh.repo}/commits/{head}/check-runs", "check_runs") if reads_runs else []
    if wanted("reviews"):
        reviews = gh.paged(f"/repos/{gh.repo}/pulls/{number}/reviews")
        written = commit_writers(gh.paged(f"/repos/{gh.repo}/pulls/{number}/commits"))
        owned = code_owners(gh, number, queue["main"], facts.get("changed_files"), codeowners)
        approvers = {(r.get("user") or {}).get("login") or "" for r in reviews
                     if r.get("state") == "APPROVED" and r.get("commit_id") == head}
        permissions = repository_permissions(gh, [login for login in approvers if login and not is_bot(login)
                                                  and login.casefold() != (facts.get("author") or "").casefold()])
        facts["reviews"] = summarize_reviews(reviews, head, facts.get("author"), written["writers"],
                                             owned["owners"], permissions, owned["owner_logins"]) | written | {
            "code_owners": owned["owners"], "codeowners_file": owned["file"], "unowned": owned["unowned"],
            "files_listed_in_part": owned["listed_in_part"], "permissions": permissions,
            "codeowner_logins": owned["owner_logins"]}
    if only is not None and not only - {"reviews"}:  # `--only reviews`: no clone, nothing more to read
        return facts
    required = get_required(gh, facts["base"], git.cache) if reads_runs else []  # what main's rules feed
    # Every commit status on the head: one named as a required check can hold that check back (summarize_checks)
    statuses = gh.paged(f"/repos/{gh.repo}/commits/{head}/status", "statuses") if wanted("checks") else None
    git.ensure()
    git.size_oracle = lambda oids: blob_sizes(gh, oids)
    git.fetch([f"+refs/heads/{facts['base']}:refs/preflight/main"])
    main = queue["main"]  # main as the queue was read against it: one snapshot
    if not git.rev_parse(main):
        git.fetch([main])  # main has moved on since: the queue's main, not a later one
    main = git.rev_parse(main)  # the one main that the checks, the simulation and enqueue use
    if not main:
        raise Failure("main, as the merge queue was read against it, cannot be fetched")
    provenance = None
    if reads_runs:
        workflows, unreadable = workflow_jobs(git, main)
        provenance = Provenance(gh, number, facts["base"], workflows=workflows, unreadable=unreadable,
                                head=head, head_repo=facts["head_repo"])
        facts["check_workflows"] = sorted({path for context in [c["context"] for c in required]
                                           for path in workflows.get(context, ())} | unreadable)
        facts["checks"] = summarize_checks(runs, required, statuses, provenance)
    if wanted("conflicts", "duplicates", "workflows", "imports"):
        compute(git, facts, number, head, main, only)
    return facts


def _attribute_list(text: str) -> tuple[str, str] | None:
    """An `attribute` command's `[...]` list and the text after it, brackets inside `«...»` aside; None
    while the list is still open (or there is none)."""
    start = text.find("[")
    if start < 0 or text[:start].strip():
        return None
    depth, quoted = 0, False
    for index in range(start, len(text)):
        char = text[index]
        if char in "«»":
            quoted = char == "«"
        elif not quoted and char == "[":
            depth += 1
        elif not quoted and char == "]":
            depth -= 1
            if depth == 0:
                return text[start + 1:index], text[index + 1:]
    return None


def _open_list(text: str) -> bool:
    """Whether an `attribute` command's `[...]` list is still open."""
    return "[" in text and _attribute_list(text) is None


def blob_sizes(gh: GitHub, oids: list[str]) -> dict[str, int | None]:
    """The size of each blob, as GitHub reports it without sending it (None if it says nothing)."""
    owner, name = gh.repo.split("/", 1)
    sizes: dict[str, int | None] = {}
    for start in range(0, len(oids), 100):
        batch = oids[start:start + 100]
        fields = " ".join(f'b{i}: object(oid: "{oid}") {{ ... on Blob {{ byteSize }} }}' for i, oid in enumerate(batch))
        data = graphql_data(gh.graphql(f'query {{ repository(owner: "{owner}", name: "{name}") {{ {fields} }} }}', {}),
                            "blob sizes")
        repository = data.get("repository") or {}
        sizes.update({oid: (repository.get(f"b{i}") or {}).get("byteSize") for i, oid in enumerate(batch)})
    return sizes


SELF = "scripts/landing/preflight.py"
AREAS_SCRIPT = "scripts/landing/merge_areas.py"
POLICY_SCRIPT = "scripts/checks/import_policy.py"


def copy_differs(git: Git, main: str) -> bool | None:
    """Whether this file, or a script it loads (merge_areas.py, import_policy.py), differs from main's copy; None if
    main has no copy of one."""
    differs = False
    for name, path in ((SELF, Path(__file__)), (AREAS_SCRIPT, Path(merge_areas.__file__)),
                       (POLICY_SCRIPT, Path(import_policy.__file__))):
        found = git.run("rev-parse", "--verify", "--quiet", f"{main}:{name}", check=False)
        on_main = found.stdout.strip()
        if found.returncode or not on_main:
            return None
        differs = differs or git.out("hash-object", "--", str(path.resolve())) != on_main
    return differs


def fetch_heads(git: Git, heads: dict[int, str]) -> list[str]:
    """Fetch the head commit of each pull request in `heads` (number: the commit GitHub reports), and say why for each
    one that cannot be read. By refs/pull/N/head, which ls-remote lists first, so that no fetch asks for a ref GitHub
    lacks; else by the commit itself, which must then be the second parent of refs/pull/N/merge when that ref exists.
    A ref that vanishes between the listing and the fetch is listed again, and a head that moved after GitHub was read
    is fetched by its commit too."""
    def by_ref() -> tuple[dict[str, str], list[int]]:
        refs = git.pull_refs(list(heads))
        return refs, [n for n in heads if f"refs/pull/{n}/head" in refs]

    refs, listed = by_ref()
    for attempt in (1, 2):
        try:
            if listed:
                git.fetch([f"+refs/pull/{n}/head:refs/preflight/pr/{n}" for n in listed])
            break
        except Failure:  # a ref it listed can vanish before the fetch: list again (after two failures, only to check)
            refs, listed = by_ref()
            if attempt == 2:
                listed = []

    def fetched(oid: str) -> str | None:
        """None once `oid` is in the clone, else why it is not."""
        if not git.present(oid):
            try:
                git.fetch([oid])
            except Failure as error:
                return " ".join(str(error).split())[:300]
        return None

    unread = []
    for n, sha in heads.items():
        if f"refs/pull/{n}/head" not in refs:
            print(f"preflight: GitHub has no refs/pull/{n}/head; fetching that head by its commit", file=sys.stderr)
        merge = None if n in listed else refs.get(f"refs/pull/{n}/merge")
        if why := fetched(sha):
            unread.append(f"#{n}: its head {short(sha)} could not be fetched by its commit ({why})")
        elif git.rev_parse(sha) != sha:  # in the clone now: no lazy fetch
            unread.append(f"#{n}: its head {short(sha)} is not a commit")
        elif merge and (why := fetched(merge)):
            unread.append(f"#{n}: refs/pull/{n}/merge ({short(merge)}), which its head fetched by its commit must "
                          f"match, could not be fetched ({why})")
        elif merge and (second := git.rev_parse(f"{merge}^2")) != sha:
            unread.append(f"#{n}: its head {short(sha)}, fetched by its commit, is not the second parent of "
                          f"refs/pull/{n}/merge ({short(second)})")
    return unread


def compute(git: Git, facts: dict, number: int, head: str, main: str, only: frozenset | None = None) -> None:
    """Add the facts computed in the clone against `main`, as fetched once: what the head changes and, as `only` (see
    gather) asks, its imports, then the queue simulation, what landing it changes, the code behind the checks and
    duplicates."""
    def wanted(*names: str) -> bool:
        return only is None or any(name in only for name in names)
    imports_only = only == frozenset({"imports"})  # the head's own changes are all that check reads: no queue, no merge
    entries = [] if imports_only else [e for e in facts["queue"]["entries"] if e["number"] != number and e["head"]]
    facts["main"] = main
    unread = fetch_heads(git, {number: head, **{e["number"]: e["head"] for e in entries}})
    if unread:  # nothing below can read a head that the clone lacks: evaluate fails the run on them
        facts["unread_heads"] = unread
        return
    facts["copy_differs"] = copy_differs(git, main)
    facts["contains_queued"] = [e["number"] for e in entries if git.is_ancestor(e["head"], head)]
    changes = head_changes(git, main, [head] + [e["head"] for e in entries], lean=wanted("duplicates"))
    facts["files"] = [path for _, _, path in changes[head]]
    if wanted("imports"):
        facts["imports"] = import_violations(git, main, head, changes[head])
    if imports_only:
        return
    simulation = simulate(git, main, entries, head)
    facts["simulation"] = simulation
    # What landing it changes, in every merge the queue may make of it: onto main, the queue ahead, and each queue it
    # may form instead (a rename there can carry its edit elsewhere).
    landings = merges_to_read(simulation, main) + ([{"before": main, "after": simulation["main"]["tree"]}]
                                                   if simulation["main"]["clean"] else [])
    facts["merge_files"] = sorted({path for merge in landings for path in git.changed(merge["before"], merge["after"])})
    if wanted("workflows"):
        code_changes(git, facts, head, main, simulation)
    if wanted("duplicates"):
        facts["duplicates"] = find_duplicates(git, main, git.merge_base(main, head) or main,
                                              merges_to_read(simulation, main), entries, changes)


def import_violations(git: Git, main: str, head: str, changes: list[tuple[str, str, str]]) -> dict:
    """The imports that main's import policy (import_policy, with main's mayImport table) refuses in each Lean file of
    the audited libraries that the head adds or changes, as the head has it, and the files it cannot read (not UTF-8),
    or that are not regular files, there; or why it could not check them."""
    listed = git.out("ls-tree", "-z", main, "--", import_policy.POLICY_PATH).split("\0")
    entry = next((record.split("\t", 1)[0].split() for record in listed
                  if record.endswith("\t" + import_policy.POLICY_PATH)), None)
    if entry is None or entry[0] not in import_policy.FILE_MODES:
        return {"files": 0, "found": [], "unavailable": f"main has no {import_policy.POLICY_PATH} that is a regular file"}
    try:
        policy = import_policy.parse_policy(import_policy.decoded(git.blobs({entry[2]}, budget=False, raw=True)[entry[2]],
                                                                  import_policy.POLICY_PATH))
    except import_policy.Unreadable as error:
        return {"files": 0, "found": [], "unavailable": str(error)}
    modes = git.changed(git.merge_base(main, head) or main, head)
    held = [(new, path) for _, new, path in changes if new != ZERO_OID and policy.holds(path)]
    regular = {path for _, path in held if modes.get(path, ("", ""))[1] in import_policy.FILE_MODES}
    files = [(new, path) for new, path in held if path.endswith(".lean") or path not in regular]
    texts = git.blobs({new for new, path in files if path in regular}, raw=True)
    found = []
    for new, path in files:
        try:
            if path not in regular:
                raise import_policy.Unreadable(import_policy.NOT_A_FILE)
            found += [f"{path}:{line}: {message}" for line, message in
                      policy.violations(path, import_policy.decoded(texts[new], "the file"))]
        except import_policy.Unreadable as error:
            found.append(f"{path}: {error}")
    return {"files": len(files), "found": found}


def code_changes(git: Git, facts: dict, head: str, main: str, simulation: dict) -> None:
    """Whether the candidate changes any file that is not data (see is_check_code), in its own diff or in its
    merge into main."""
    merged = simulation["main"]["tree"]  # the candidate merged into main: what its merge would change
    own = git.changed(git.merge_base(main, head) or main, head)  # its own diff, even what main has since made too
    touched: dict[str, set[str]] = {}  # every file, with every mode it has in either view
    for view in (git.changed(main, merged), own):
        for path, modes in view.items():
            touched.setdefault(path, set()).update(modes)
    changed = sorted(path for path, modes in touched.items() if is_code_change(path, modes))
    required = set(facts.get("check_workflows") or [])
    facts["changed_workflows"] = [path for path in changed if path in required]  # its runs used its own copy
    facts["changed_dependencies"] = [path for path in changed if path not in required]
    facts["changes_self"] = SELF in touched


def merges_to_read(simulation: dict, main: str) -> list[dict]:
    """The merges of the candidate that the duplicate check reads: onto the whole queue (or, when it
    conflicts with an entry, onto the entries ahead of that one), and onto main and each entry that the
    queue may keep despite a conflict. An empty list when it conflicts with main: there is no merge to read."""
    candidate = simulation["candidate"] or {}
    clean = [f"#{e['number']}" for e in simulation["entries"] if e["clean"]]
    if candidate.get("clean"):
        merges = [{"before": simulation["tip"], "after": candidate["tree"], "entries": clean}]
    elif candidate.get("partial"):  # it conflicts with an entry: read the merge onto the entries ahead of it
        partial = candidate["partial"]
        merges = [{"before": partial["base"], "after": partial["tree"], "entries": partial["entries"]}]
    else:
        return []
    for alternative in candidate.get("alternatives", {}).values():
        merges.append({"before": alternative["base"], "after": alternative["tree"], "entries": alternative["entries"]})
    return merges


# --------------------------------------------------------------------------------------------------
# Merge tasks


MERGE_LAPSE = dt.timedelta(hours=24)  # a merge task holds its areas this long after it was opened, at most
MERGE_SEARCH = 100  # the merge tasks one author's search lists, on one page: more saturates it, which fails closed
CLOSURES_QUERY = """query($owner: String!, $name: String!, $number: Int!) { repository(owner: $owner, name: $name) {
  pullRequest(number: $number) { timelineItems(first: 1, itemTypes: [CLOSED_EVENT, REOPENED_EVENT]) {
    nodes { __typename } pageInfo { hasNextPage } } } } }"""
SEARCHABLE_LOGIN = re.compile(r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,37}[A-Za-z0-9])?")


def load_script(name: str, path: str):
    """The script at `path`, from this checkout's root: run from main's, as this file is (copy_differs checks it)."""
    spec = importlib.util.spec_from_file_location(name, Path(__file__).resolve().parents[2] / path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


merge_areas = load_script("merge_areas", AREAS_SCRIPT)
import_policy = load_script("import_policy", POLICY_SCRIPT)


def merge_search(gh: GitHub, owners: set[str], since: dt.datetime) -> tuple[set[int], bool]:
    """The open pull requests that each of `owners` opened from a `merge` branch since `since`: one search per
    login, all in one GraphQL request, so that nobody else's pull requests can fill a search. With whether every
    search answered in full, MERGE_SEARCH results at most (else it is saturated)."""
    logins = sorted(login for login in owners if SEARCHABLE_LOGIN.fullmatch(login))
    if not logins:
        return set(), True
    variables = {f"q{i}": f"repo:{gh.repo} is:pr is:open head:merge author:{login} created:>={iso(since)}"
                 for i, login in enumerate(logins)}
    query = ("query(" + ", ".join(f"$q{i}: String!" for i in range(len(logins))) + ") { "
             + " ".join(f"s{i}: search(query: $q{i}, type: ISSUE, first: {MERGE_SEARCH}) "
                        "{ issueCount nodes { ... on PullRequest { number } } }" for i in range(len(logins))) + " }")
    data = graphql_data(gh.graphql(query, variables), "the search for merge tasks")
    found, complete = set(), True
    for i in range(len(logins)):
        answer = data.get(f"s{i}") or {}
        numbers = {node.get("number") for node in answer.get("nodes") or [] if isinstance(node, dict)} - {None}
        complete = complete and isinstance(answer.get("issueCount"), int) and answer["issueCount"] == len(numbers) \
            <= MERGE_SEARCH
        found |= {number for number in numbers if type(number) is int}
    return found, complete


def merge_task(gh: GitHub, task: int, main: str, now: dt.datetime, owners: set[str]) -> dict:
    """What --merge-task checks, read live (docs/infra/merging.md#merge-tasks): the merge task's state, author (and
    whether they have write access), opening time, whether it was ever closed, and its areas, those its head branch
    names (merge_areas.task_areas, with main's .github/merge-areas.json); whose token runs preflight; and the live
    merge tasks opened before it that name one of its areas. merge_search lists the candidates by the authors main's
    CODEOWNERS names (`owners`, in lower case; `indexed` when it lists this one), and reads of each confirm it: open,
    opened less than MERGE_LAPSE ago from a branch naming one of its areas, by one of `owners` with write access, and
    never closed (read last, for such a candidate alone). The earliest opened holds an area, then the lowest
    number."""
    text = file_at(gh, merge_areas.FILE, main)
    if text is None:
        raise Failure(f"main {short(main)} has no {merge_areas.FILE}")
    try:
        entries = merge_areas.load(text)
    except ValueError as error:
        raise Failure(f"{merge_areas.FILE} on main is not a list of merge areas: {error}") from None

    def read(number: int) -> dict:
        pull = gh.get(f"/repos/{gh.repo}/pulls/{number}")
        branch, opened = (pull.get("head") or {}).get("ref"), parse_time(pull.get("created_at"))
        return {"number": number, "state": str(pull.get("state") or "").lower(),
                "author": (pull.get("user") or {}).get("login") or "", "created": iso(opened) if opened else None,
                "branch": branch, "areas": merge_areas.task_areas(branch, entries) or []}

    def reopened(number: int) -> bool:
        """Whether it was ever closed, from its filtered closing and reopening events; read only for a pull request
        that could hold an area, and failing closed."""
        owner, name = gh.repo.split("/")
        repository = graphql_data(gh.graphql(CLOSURES_QUERY, {"owner": owner, "name": name, "number": number}),
                                  f"#{number}'s timeline").get("repository")
        pull = repository.get("pullRequest") if isinstance(repository, dict) else None
        items = pull.get("timelineItems") if isinstance(pull, dict) else None
        nodes = items.get("nodes") if isinstance(items, dict) else None
        page = items.get("pageInfo") if isinstance(items, dict) else None
        # GitHub's totalCount can include events outside itemTypes, so inspect the filtered nodes instead.
        if not isinstance(nodes, list) or len(nodes) > 1 or not isinstance(page, dict) \
                or type(page.get("hasNextPage")) is not bool \
                or any(not isinstance(node, dict) or node.get("__typename") not in ("ClosedEvent", "ReopenedEvent")
                       for node in nodes) or (not nodes and page["hasNextPage"]):
            raise Failure(f"#{number}'s timeline cannot tell whether it was ever closed")
        return bool(nodes)

    writers: dict[str, bool] = {}

    def can_write(login: str) -> bool:
        """Whether GitHub confirms that `login` has write access (write, maintain or admin); Failure when it will not
        say, for a merge task's holder is never taken on trust."""
        if login not in writers:
            permission = repository_permissions(gh, [login]).get(login, "absent")
            if permission is None or permission == "absent":
                raise Failure(f"GitHub does not say whether {login}, who may hold a merge task, has write access")
            writers[login] = permission in WRITE_PERMISSIONS
        return writers[login]

    def could_block(found: dict) -> bool:
        opened = parse_time(found["created"])
        return found["state"] == "open" and found["author"].casefold() in owners and opened is not None \
            and now - opened < MERGE_LAPSE and bool(set(found["areas"]) & set(own["areas"])) \
            and (found["created"], found["number"]) < (own["created"] or "", task) and can_write(found["author"])
    own = read(task)
    own["reopened"] = reopened(task)
    own["writes"] = bool(own["author"]) and can_write(own["author"])
    listed, complete = merge_search(gh, owners, now - MERGE_LAPSE)
    earlier = [{"number": o["number"], "author": o["author"], "areas": [a for a in o["areas"] if a in own["areas"]]}
               for o in map(read, sorted(listed - {task})) if could_block(o) and not reopened(o["number"])]
    return dict(own, caller=(gh.get("/user") or {}).get("login"), onboarded=own["author"].casefold() in owners,
                indexed=task in listed, earlier=earlier, entries=entries, search_complete=complete)


def task_problem(task: dict, now: dt.datetime) -> tuple[str, str] | None:
    """Why the merge task does not hold its areas now, and what to do; None when it holds them."""
    name, opened = f"#{task['number']}", parse_time(task["created"])
    if task["state"] != "open":
        return f"the merge task {name} is {task['state']}", "open a new merge task (atlas-merge-task skill)"
    if task["reopened"]:
        return (f"the merge task {name} was closed once: closing ends a merge task for good, even reopened",
                "open a new merge task (atlas-merge-task skill)")
    if task["author"].casefold() != (task["caller"] or "").casefold():
        return (f"the merge task {name} is {task['author']}'s, and preflight runs with {task['caller']}'s token",
                "land pull requests only under a merge task you opened")
    if not task["onboarded"] or not task["writes"]:
        return (f"{task['author']}, who opened {name}, is not named in CODEOWNERS with write access to the repository",
                "only an author CODEOWNERS names, with write access, runs a merge task")
    if opened is None or now - opened >= MERGE_LAPSE:
        return (f"the merge task {name} has lapsed: a merge task holds its areas for 24 hours",
                "open a new merge task to go on (atlas-merge-task skill)")
    if not task["areas"]:
        return (f"the head branch of {name}, {task['branch']}, names no merge areas "
                "(merge/<area>[+<area>...]/<suffix>)", "open the merge task from such a branch")
    if not task["search_complete"]:
        return (f"GitHub's search for merge tasks is saturated or incomplete: an author has more than {MERGE_SEARCH} "
                "open pull requests from merge branches opened in 24 hours, or GitHub cut the answer short",
                "close the merge tasks no longer needed, then run preflight again")
    if not task["indexed"]:
        return f"GitHub's search does not list {name} yet", "retry in a minute"
    if task["earlier"]:
        first = task["earlier"][0]
        return (f"#{first['number']}, a merge task {first['author']} opened earlier, holds "
                f"{', '.join(first['areas'])}, so {name} holds nothing yet",
                f"wait until #{first['number']} closes, merges or lapses (next_task.py --merge shows the holders)")
    return None


# --------------------------------------------------------------------------------------------------
# The verdict


def evaluate(facts: dict, now: dt.datetime, max_files: int = DEFAULT_MAX_FILES) -> dict:
    """READY or NOT READY, with one entry per check, the warnings, and the next thing to do. With
    `facts["only"]` (see gather), for the state and those checks alone: a partial verdict, which --enqueue
    refuses."""
    checks: list[dict] = []
    warnings: list[str] = []
    only = facts.get("only")
    fork_gone = facts.get("fork") and not facts.get("head_repo")  # nothing ties its runs to it (see Provenance)

    def wanted(name: str) -> bool:
        return only is None or name in only

    def check(name: str, ok: bool, detail: str, next_step: str | None = None, items: list | None = None,
              provenance_only: bool = False, hand_check: bool | str = False):
        checks.append({"name": name, "ok": ok, "detail": detail, "items": items or [],
                       "next": None if ok else next_step, "provenance_only": provenance_only and not ok,
                       "hand_check": hand_check if not ok else False})

    def verdict() -> dict:
        if fork_gone:  # never READY, never queued by preflight: see the atlas-merge-task skill
            check("fork", False, "a fork's pull request whose fork is gone: GitHub lists no pull request for a "
                  "fork's runs, and nothing else ties them to this one, so preflight cannot vouch for its checks "
                  "and does not queue it", hand_check=True)
        ready = all(c["ok"] for c in checks)
        failing = [c for c in checks if not c["ok"]]
        if failing and only is not None:  # a partial verdict never says to queue, not even by hand
            first = next((c["next"] for c in failing if c["next"] and not c.get("provenance_only")), None) \
                or next((c["next"] for c in failing if c["next"]), None)
            next_step = (f"{first}; then " if first else "") + "run preflight without --only before queueing it"
        elif any(c["name"] == "push only" for c in failing):  # never the queue, whatever else fails
            next_step = next(c["next"] for c in failing if c["name"] == "push only")
        elif failing and all(c.get("hand_check") or (fork_gone and c.get("provenance_only")) for c in failing):
            what = (["its required checks, on its page"] if fork_gone else []) + \
                   [c["hand_check"] for c in failing if isinstance(c.get("hand_check"), str)]
            next_step = (f"only hand checks remain: skip it, and list it on the merge task's pull request for the "
                         f"core maintainers, who check {'; '.join(what)} (see the atlas-merge-task skill)")
        else:
            next_step = next((c["next"] for c in failing if c["next"] and not c.get("provenance_only")), None) \
                or next((c["next"] for c in failing if c["next"]), None)
        if ready and only is not None:
            next_step = "the checks asked for pass; run preflight without --only before queueing it"
        elif ready:
            under = f"--merge-task {(facts.get('merge_task') or {}).get('number') or '<merge task>'}"
            if facts.get("copy_differs") is False:  # this copy is main's: name it, wherever the caller is
                next_step = (f"queue it: python3 -I {shlex.quote(str(Path(__file__).resolve()))} {facts['pr']} "
                             f"{under} --enqueue")
            else:
                next_step = (f"queue it with main's copy of preflight, from a clean checkout of main: python3 -I "
                             f"<main-checkout>/{SELF} {facts['pr']} {under} --enqueue (see the atlas-merge-task skill)")
            if warnings:
                next_step += ", when the queue is short (see the warnings)"
        return {"pr": facts["pr"], "head": facts["head"], "verdict": "READY" if ready else "NOT READY",
                "ready": ready, "only": only, "checks": checks, "warnings": warnings, "next": next_step,
                "facts": facts}

    # 1. State
    if facts["state"] != "open":
        check("state", False, f"the pull request is {facts['state']}", "nothing to do")
        return verdict()
    if facts["base"] != "main":
        check("state", False, f"it targets {facts['base']}, not main; preflight checks only pull requests that "
              "target main, so it cannot check a stack, whose top head is what the queue builds",
              "land the pull requests below it first, then retarget it to main and run preflight again")
        return verdict()
    own = facts["queue"].get("own")
    if own:
        check("state", False, f"it is already in the merge queue, at position {own.get('position')} "
              f"({own.get('state')})", "nothing to do; do not push to it, which removes it from the queue")
        return verdict()
    simulation, head = facts.get("simulation") or {}, facts["head"]
    if facts["draft"]:
        check("state", False, "it is a draft", "mark it ready for review when it is done")
    elif facts["mergeable"] is False:
        check("state", False, f"GitHub finds a conflict with main ({facts['mergeable_state']})",
              "merge main into the branch, resolve the conflicts, push, wait for CI, and ask for an approval of the new head")
    elif facts["mergeable"] is None:
        local = "" if not simulation else \
            f" (a local merge with main is {'clean' if simulation['main']['clean'] else 'in conflict'})"
        check("state", False, f"GitHub has not computed whether it is mergeable yet{local}",
              "run preflight again in a few minutes")
    else:
        check("state", True, "open, ready for review, mergeable")

    files = facts.get("files") or []
    # 2. Reviews
    reviews = facts.get("reviews")
    if not wanted("reviews"):
        pass
    elif reviews is None:  # unread reviews never pass
        check("reviews", False, "its reviews were not read", "run preflight again")
    elif reviews["change_requests"]:
        check("reviews", False, "changes requested by " + ", ".join(
            f"{r['login']} (on {short(r['commit'])})" for r in reviews["change_requests"]),
            "address the requested changes, then ask the reviewer to review again")
    elif reviews.get("files_listed_in_part"):
        check("reviews", False, f"GitHub lists only the first {LISTED_FILES} of its changed files, so preflight cannot "
              "tell every changed path's code owners", "split the pull request, or check its approvals by hand",
              hand_check=f"that a code owner with write access of every changed path that CODEOWNERS covers (or, if "
              f"it covers none, someone with write access) approved {short(head)} ({APPROVAL_RULES})")
    elif not reviews.get("approvals"):
        aside = "".join(f"; {a['why']}" for a in reviews.get("set_aside") or [])
        wrote = " and the writers of its commits" if EXCLUDE_COMMIT_WRITERS else ""
        who = reviews.get("owners_of_all") or []
        if reviews.get("covered"):
            check("reviews", False, "no approval of the exact head by a code owner with write access of every "
                  f"changed path that CODEOWNERS covers, other than its author{wrote}{aside}",
                  f"ask {' or '.join(who)} to review {short(head)}" if who else
                  "no one owns every changed path that CODEOWNERS covers: split the pull request so that one code "
                  "owner owns each part")
        else:
            check("reviews", False, "no approval of the exact head by someone with write access to the repository "
                  f"(no changed path has a code owner), other than its author{wrote}{aside}",
                  f"ask someone with write access ({APPROVAL_RULES}) to review {short(head)}")
    elif REQUIRE_ATTRIBUTED_COMMITS and (  # F3, separable
            reviews.get("unattributed") or reviews.get("listed_in_part") or reviews.get("listed_none")):
        approvers = ", ".join(sorted({a["login"] for a in reviews["approvals"]}))
        unknown = ", ".join([short(sha) for sha in reviews.get("unattributed") or []] + (
            [f"the commits after the first {LISTED_COMMITS}, which GitHub does not list"]
            if reviews.get("listed_in_part") else []) + (
            ["its commits, of which GitHub lists none"] if reviews.get("listed_none") else []))
        check("reviews", False, f"{approvers} approved {short(head)}, but preflight cannot tell who wrote {unknown}",
              f"check that {approvers} wrote none of {unknown}",
              hand_check=f"that {approvers}, who approved {short(head)}, wrote none of {unknown}")
    else:
        approvers = ", ".join(sorted({a["login"] for a in reviews["approvals"]}))
        wrote = " and none of them wrote its commits" if EXCLUDE_COMMIT_WRITERS else ""
        whose = ("each has write access and is a code owner of every changed path that CODEOWNERS covers"
                 if reviews.get("covered") else
                 "no changed path has a code owner, and each has write access to the repository")
        check("reviews", True, f"{approvers} approved {short(head)}, and no reviewer's latest review requests "
              f"changes; {whose}{wrote} ({APPROVAL_RULES})")

    # 3. Every check main's rules require, by its latest run at the head (a skipped or neutral run passes, see PASSED):
    # guard, which must be among them, and must have passed in a workflow run of this pull request
    required = (facts.get("checks") or {}).get("required") or []
    guard = next((c for c in required if c["name"] == "guard"), None)
    failed = [c for c in required if c["status"] == "completed" and c["conclusion"] not in PASSED]
    unknown = [c for c in required if c.get("provenance") == "unknown" or c["status"] == "unknown"]
    pending = [c for c in required if c["status"] not in ("completed", "unknown")]
    untied = (None if fork_gone else  # the fork check says what to do
              "re-run those checks on this pull request (or merge main, push, wait for CI, and ask for an approval "
              "of the new head), then "
              "run preflight again")
    if not wanted("checks"):
        pass
    elif guard is None or guard.get("conflict"):  # a missing or conflicting rule is no missing run
        check("required checks", False, (guard or {}).get("conflict") or "main's rules require no `guard` check, so "
              "nothing vouches for this pull request at its head", "have a maintainer restore `guard`, run by GitHub "
              "Actions, among main's required checks")
    elif failed or unknown:
        details, fix = [], None
        if pending:
            details.append(f"not finished on {short(head)}: " + ", ".join(
                c["name"] + ("" if c["status"] else " (not reported)") for c in pending))
            fix = "wait for the required checks; advisory checks such as Blueprint Pages need no waiting"
        if failed:
            details.append(f"failed on {short(head)}: " + ", ".join(f"{c['name']} ({c['conclusion']})" for c in failed))
            fix = "read the failing step, fix it, push, wait for CI, and ask for an approval of the new head"
            if all(c["conclusion"] in ("cancelled", "stale", "startup_failure") for c in failed):
                fix = "re-run the cancelled workflow; if it fails again, " + fix
            details.insert(0, details.pop())  # the known failure first
        if unknown:
            details.append(f"the latest run of {', '.join(c['name'] for c in unknown)} on {short(head)} cannot be "
                           "tied to this pull request")
            fix = fix or untied
        check("required checks", False, "; ".join(details), fix, provenance_only=not failed and not pending)
    elif pending:
        check("required checks", False, f"not finished on {short(head)}: " + ", ".join(
            c["name"] + ("" if c["status"] else " (not reported)") for c in pending),
            "wait for the required checks; advisory checks such as Blueprint Pages need no waiting")
    elif not guard.get("run"):  # a commit status, say: no workflow run of this pull request to tie it to
        check("required checks", False, f"guard's success on {short(head)} names no workflow run of this pull "
              "request", untied)
    else:
        passed_names = [c["name"] for c in required if c["conclusion"] != "skipped"]
        skipped_names = [c["name"] for c in required if c["conclusion"] == "skipped"]
        said = [f"{', '.join(names)} {how}" for names, how in ((passed_names, "passed"), (skipped_names, "skipped"))
                if names]
        check("required checks", True, "; ".join(said) + "; the merge group runs every required check")
    for name in (facts.get("checks") or {}).get("advisory_failed") or [] if wanted("checks") else []:
        warnings.append(f"the advisory check `{name}` failed on this head")

    # The heads the clone reads (fetch_heads): one it could not fetch, or that refs/pull/N/merge contradicts, leaves
    # every check below unread, so the run fails on it, closed.
    if facts.get("unread_heads"):
        check("heads", False, "preflight could not read the head commit of a pull request that the checks below merge",
              "run preflight again in a few minutes, as GitHub may still be writing the pull refs; if it persists, "
              "ask a maintainer to look at the pull requests listed", facts["unread_heads"][:10])
        return verdict()

    # 5. Conflicts
    merged = [e for e in simulation.get("entries") or [] if e["clean"]]
    for entry in simulation.get("entries") or [] if wanted("conflicts") else []:
        if not entry["clean"]:
            warnings.append(f"queued #{entry['number']} conflicts with the entries ahead of it "
                            f"({', '.join(entry['files'][:3])}); the queue will remove it")
    candidate = simulation.get("candidate") or {}
    if not wanted("conflicts"):
        pass
    elif facts.get("contains_queued"):
        numbers = " and ".join(f"#{n}" for n in facts["contains_queued"])
        check("conflicts", False, f"it contains the commits of {numbers}, which the queue holds, so the queue would "
              "remove it (invalid merge commit)", f"wait for {numbers} to land, then merge main into the branch, "
              "push, wait for CI, and ask for an approval of the new head")
    elif not simulation["main"]["clean"]:
        check("conflicts", False, "conflicts with main", "merge main into the branch, resolve the conflicts, "
              "push, wait for CI, and ask for an approval of the new head", simulation["main"]["files"][:10])
    elif not candidate["clean"] and candidate["conflicts_with"]:
        other = candidate["conflicts_with"]
        check("conflicts", False, f"merges cleanly with main but conflicts with #{other['number']}, queued at "
              f"position {other['position']}", f"wait for #{other['number']} to land, then merge main, "
              "resolve the conflicts, push, wait for CI, and ask for an approval of the new head", other["files"][:10])
    elif not candidate["clean"]:
        check("conflicts", False, "conflicts with the queued pull requests taken together",
              "wait for the queue to drain, then merge main, resolve the conflicts, and push",
              candidate["files"][:10])
    elif candidate.get("unexplored"):
        check("conflicts", False, f"{candidate['unexplored']} queued pull requests conflict with entries ahead of "
              "them, and " + (candidate.get("unexplored_why") or "preflight did not explore every queue that keeps them"),
              "wait until the queue has removed them, then run preflight again")
    elif candidate.get("uncertain") and candidate["uncertain"][0].get("unadmitted"):
        other = candidate["uncertain"][0]
        check("conflicts", False, f"#{other['number']}, queued at position {other['position']} and left out now for "
              "a conflict, stays queued if the entries it conflicts with leave first; preflight found no such "
              "queue to test this pull request against", f"wait until #{other['number']} has left the queue or "
              "landed, then run preflight again")
    elif candidate.get("uncertain"):
        other = candidate["uncertain"][0]
        kept = " and ".join(f"#{n}" for n in other["kept"])
        without = " and ".join(f"#{n}" for n in other["without"])
        check("conflicts", False, f"merges cleanly with the queue as it stands, but not with the queue without "
              f"{without}, which keeps {kept} queued (left out now for a conflict)",
              f"wait until {kept} has left the queue or landed, then run preflight again", other["files"][:10])
    else:
        skipped = len(simulation["entries"]) - len(merged)
        check("conflicts", True, f"merges cleanly with main and the {len(merged)} queued pull requests ahead"
              + (f" that merge with each other ({skipped} conflict and will be removed)" if skipped else ""))

    # 6. Duplicate declarations
    # What it did not read is no pass: a check that wanted duplicates and has no result is unavailable too.
    duplicates = facts.get("duplicates") or {"found": [], "names": None, "unavailable": "preflight has no result"}
    unavailable = duplicates.get("unavailable")
    items, step = [], None
    for d in duplicates["found"]:
        if d["source"] == "main":
            where = "main" + (f" (last changed by #{d['main_pr']})" if d.get("main_pr") else "")
        elif "position" in d:
            where = f"{d['source']}, queued at position {d['position']},"
        else:
            where = d["source"]
        if d.get("instance"):
            items.append(f"{d['name']} ({d['path']}:{d['line']}) may get the same generated name as one that "
                         f"{where} adds in {d['other_path']}:{d['other_line']}")
            step = step or ("give the instance an explicit name (`instance instName : ...`), push, wait for CI, "
                            "and ask for an approval of the new head")
        else:
            items.append(f"{d['name']} ({d['path']}:{d['line']}) is also declared on {where} in "
                         f"{d['other_path']}:{d['other_line']}")
            step = step or ("import main's declaration instead of declaring the name again, or rename it, push, "
                            "wait for CI, and ask for an approval of the new head" if d["source"] == "main" else
                            f"wait for {d['source']} to land, then merge main, import its declaration instead of "
                            "declaring the name again, push, wait for CI, and ask for an approval of the new head")
    if unavailable:
        conflicting = not (simulation.get("main") or {}).get("clean", True)
        items.append(f"not checked: {unavailable}" + (", since it conflicts with main" if conflicting else ""))
        step = step or ("merge main, resolve the conflicts, push, wait for CI, and ask for an approval of the new head" if conflicting
                        else "run preflight again")
    # Conflicting with a queued entry, it read only the merge onto the entries ahead of that one: what that entry
    # and the entries behind it add was not compared, and they meet it if that entry leaves first.
    partial = bool(candidate) and not candidate.get("clean") and not unavailable
    if partial:
        other = candidate.get("conflicts_with")
        items.append(f"not compared with #{other['number']} and the entries queued behind it, since it conflicts "
                     f"with #{other['number']} (see conflicts)" if other else
                     "not compared with the whole queue, which it conflicts with (see conflicts)")
        step = step or (f"wait for #{other['number']} to land, then merge main, resolve the conflicts, push, "
                        "wait for CI, and ask for an approval of the new head" if other else
                        "wait for the queue to drain, then merge main, resolve the conflicts, and push")
    if candidate.get("unexplored") or (candidate.get("uncertain") and candidate["uncertain"][0].get("unadmitted")):
        items.append("not compared with every queue the merge group may have: some queued pull requests left "
                     "out for a conflict stay if the entries they conflict with leave first (see conflicts)")
        step = step or "wait until the queue has removed them, then run preflight again"
    if duplicates.get("unpredictable"):
        listed = ", ".join(duplicates["unpredictable"][:3]) + (" and more" if len(duplicates["unpredictable"]) > 3 else "")
        items.append(f"not checked: names that Lean generates for {listed}")
        step = step or "check by hand that neither the queued pull requests nor main declare those generated names"
    if not wanted("duplicates"):
        pass
    elif items:
        hand = (f"that neither the queued pull requests nor main declare the names Lean generates for {listed}"
                if duplicates.get("unpredictable") and not duplicates["found"] and not unavailable and not partial
                else False)  # the one problem left is a hand check
        detail = (f"could not check: {unavailable}" if unavailable else
                  f"{len(duplicates['found'])} of the declarations it adds or moves are also added elsewhere"
                  + ("; the check is incomplete" if duplicates.get("unpredictable") or partial else ""))
        check("duplicates", False, detail, step, items, hand_check=hand)
    else:
        check("duplicates", True, f"none of the {duplicates['names']} names it adds or moves is added elsewhere"
              if duplicates["names"] else "it adds or moves no declarations")

    # Imports, against main's import policy, which the build's compiled audit applies to every module
    imports = facts.get("imports") or {"files": 0, "found": [], "unavailable": "preflight has no result"}
    policy = import_policy.POLICY_PATH
    if not wanted("imports"):
        pass
    elif imports.get("unavailable"):
        check("imports", False, f"could not check: {imports['unavailable']}", f"check its imports by hand against main's "
              f"{policy}", hand_check=f"that the Lean files it adds or changes import only what main's {policy} allows")
    elif imports["found"]:
        check("imports", False, f"{len(imports['found'])} finding(s) in the Lean files it adds or changes: imports that "
              f"main's import policy (mayImport in {policy}) refuses, or files that cannot be read",
              "remove those imports, or move each file to a library that may import them, push, wait for CI, and ask "
              "for an approval of the new head", imports["found"][:10])
    else:
        check("imports", True, f"the {imports['files']} Lean file(s) of the libraries that it adds or changes import "
              "only what main's import policy allows" if imports["files"] else
              "it adds or changes no Lean file of the libraries")

    # The workflows behind the required checks: a pull request's runs use its own copy of them.
    supplying = facts["changed_workflows"] if "changed_workflows" in facts else \
        [f for f in files if f in (facts.get("check_workflows") or [])]
    supplying = supplying + (facts.get("changed_dependencies") or [])
    if not wanted("workflows"):
        supplying = []
    if supplying:
        listed = ", ".join(supplying[:3]) + (f" and {len(supplying) - 3} more" if len(supplying) > 3 else "")
        check("workflows", False, f"it changes {listed}, which is not data (see DATA in {SELF}): the required "
              "checks may run or read it, and its runs on this pull request use its own copy, so they cannot "
              "vouch for it", "have a maintainer review the change", hand_check=f"the change to {listed}")
    if facts.get("changes_self") and wanted("workflows"):
        check("preflight", False, f"it changes {SELF}: once merged, preflight runs that code with a maintainer's "
              "token", "have a maintainer review the change", hand_check=f"the change to {SELF}")

    # The merge task it lands under (--merge-task): it holds every area of every path that landing it changes, its own
    # and its merges' (a rename on main or ahead in the queue can carry an edit elsewhere).
    task = facts.get("merge_task")
    if task is not None:
        held = ", ".join(task["areas"]) or "no area"
        landed = sorted(set(files) | set(facts.get("merge_files") or []))
        outside = [f"{path} ({merge_areas.area_of(path, task['entries'])})" for path in landed
                   if merge_areas.area_of(path, task["entries"]) not in task["areas"]]
        problem = task_problem(task, now) or ((f"landing it changes paths outside {held}, the areas of the merge "
                                               f"task #{task['number']}",
                                               "land it under a merge task that holds their areas too")
                                              if outside else None)
        check("merge task", problem is None, problem[0] if problem else
              f"the merge task #{task['number']} holds {held}, and every path that landing it changes lies in them",
              problem[1] if problem else None, outside[:10])

    # Only an onboarded contributor's pull request lands (docs/infra/merging.md, How PRs merge): one main's CODEOWNERS
    # names.
    logins = {login.casefold() for login in (facts.get("reviews") or {}).get("codeowner_logins") or ()}
    if wanted("reviews") and "reviews" in facts and (facts.get("author") or "").casefold() not in logins:
        check("author", False, f"its author, {facts.get('author')}, is not named in main's CODEOWNERS: only an "
              "onboarded contributor's pull request lands", "skip it: a maintainer onboards its author first")

    # A change to .github/, by its own diff or by any merge the queue may make of it, lands by the maintainers' push
    # alone (docs/infra/merging.md, Changes to .github/): never through the queue, not even after hand checks.
    pushed = sorted({path for path in set(files) | set(facts.get("merge_files") or []) if path.startswith(".github/")})
    if pushed:
        check("push only", False, f"it changes {', '.join(pushed[:3])}{' and more' if len(pushed) > 3 else ''}: a "
              "change to .github/ lands only by the maintainers' push, never through GitHub's merge queue",
              "have the maintainers land it by their push (docs/infra/merging.md#changes-to-github)", pushed[:10])

    # Warnings
    queue_length = len(facts["queue"]["entries"])  # the cheap warnings come with any subset
    risky = []
    hubs = [f for f in files if f in HUB_MODULES]
    if hubs:
        risky.append(f"it changes {', '.join(hubs)}, which about 1,900 modules import")
    heavy = sorted({f for f in files for prefix in HEAVY_MODULES if f.startswith(prefix)})
    if heavy:
        risky.append(f"it changes {', '.join(heavy[:4])}{' and more' if len(heavy) > 4 else ''}, "
                     "which take minutes to build")
    count = facts.get("changed_files") or len(files)
    if count > max_files:
        risky.append(f"it changes {count} files, more than {max_files}, so it is likelier to conflict")
    if any(f in PIN_FILES for f in files):
        risky.append("it changes the Lean or dependency pins: follow docs/infra/version-bumps.md")
    for item in risky:
        warnings.append(f"{item}; queue it when the queue is short (it has {queue_length} "
                        "entries now), so that few builds restart behind it if it fails")
    if facts.get("copy_differs"):
        warnings.append(f"this copy of {SELF}, {AREAS_SCRIPT} or {POLICY_SCRIPT} differs from main's: run main's copy, "
                        "from a clean checkout of main (see the atlas-merge-task skill); --enqueue will not queue from "
                        "this one")
    return verdict()


def enqueue(gh: GitHub, result: dict, clock=None) -> dict:
    """Queue a READY pull request, pinned to its head, unless main, the queue, the pull request or its reviews
    changed since they were read, or its merge task no longer holds its areas: read again last, and judged at the
    time `clock` gives (now by default) right before the request."""
    clock = clock or (lambda: dt.datetime.now(dt.timezone.utc))
    if not result["ready"]:
        return {"ok": False, "error": "not queued: the verdict is NOT READY"}
    if result.get("only") is not None:
        return {"ok": False, "error": "not queued: the verdict covers only some checks (--only)"}
    facts = result["facts"]
    if facts.get("copy_differs") is not False:
        why = "differs from main's" if facts.get("copy_differs") else "could not be checked against main's"
        return {"ok": False, "error": f"not queued: this copy of {SELF}, {AREAS_SCRIPT} or {POLICY_SCRIPT} {why}; run "
                                      "main's copy, from a clean checkout of main (see the atlas-merge-task skill)"}
    if not facts.get("merge_task"):
        return {"ok": False, "error": "not queued: no merge task was checked (--merge-task PR)"}
    checked = [(e["number"], e["head"]) for e in facts["queue"]["entries"] if e["number"] != facts["pr"]]
    queue = get_queue(gh, facts["base"], facts["pr"])
    now = [(e["number"], e["head"]) for e in queue["entries"] if e["number"] != facts["pr"]]
    why = ("it is queued already" if queue["own"] else
           f"main moved from {short(facts['main'])} to {short(queue['main'])}" if queue["main"] != facts["main"] else
           "the queue changed" if now != checked else None)
    if not why:
        pr = gh.get(f"/repos/{gh.repo}/pulls/{facts['pr']}")
        # Its head is checked below to be READY's, so its commits, and who wrote them, are those READY read.
        # Main and the head are checked to be READY's, so the changed paths and their code owners are those READY read.
        reviews = summarize_reviews(gh.paged(f"/repos/{gh.repo}/pulls/{facts['pr']}/reviews"), facts["head"],
                                    facts.get("author"), facts["reviews"].get("writers") or (),
                                    facts["reviews"].get("code_owners"), facts["reviews"].get("permissions"),
                                    facts["reviews"].get("codeowner_logins") or ())
        counted = {a["id"] for a in facts["reviews"]["approvals"]}  # what READY found: approvals, no change request
        if pr["head"]["sha"] != facts["head"] or pr.get("state") != "open" or pr.get("draft") \
                or (pr.get("base") or {}).get("ref") != facts["base"] \
                or (pr["head"].get("repo") or {}).get("full_name") != facts.get("head_repo"):  # what tied its runs
            why = "the pull request changed"
        elif reviews["change_requests"] != facts["reviews"]["change_requests"] \
                or not counted & {a["id"] for a in reviews["approvals"]}:
            why = "its reviews changed"
    if why:
        return {"ok": False, "error": f"not queued: {why} during the check; run preflight again"}
    # The merge task last, right before the request: it must still hold its areas, as checked.
    task = facts["merge_task"]
    owners = {login.casefold() for login in facts["reviews"].get("codeowner_logins") or ()}
    fresh = merge_task(gh, task["number"], facts["main"], clock(), owners)
    problem = task_problem(fresh, clock())  # a fresh clock after the reads, right before the request
    if problem or fresh["areas"] != task["areas"]:
        why = problem[0] if problem else "its areas changed"
        return {"ok": False, "error": f"not queued: the merge task no longer holds its areas ({why}); run preflight "
                                      "again"}
    try:
        data = graphql_data(gh.graphql(ENQUEUE_MUTATION, {"id": facts["node_id"], "head": facts["head"]},
                                       attempts=1), "enqueuePullRequest")
        entry = (data.get("enqueuePullRequest") or {}).get("mergeQueueEntry")
        if entry and entry.get("position"):
            return {"ok": True, "position": entry["position"], "state": entry.get("state")}
        problem = "the request returned no queue entry"
    except (Failure, ValueError, OSError, http.client.HTTPException) as error:
        problem = str(error) or type(error).__name__
    # The outcome is unknown: read the entry back, and never send the request a second time.
    queue = get_queue(gh, facts["base"], facts["pr"])
    mine = next((e for e in queue["entries"] if e["number"] == facts["pr"]), None)
    if queue["own"] and mine and mine["head"] == facts["head"]:
        return {"ok": True, "position": queue["own"].get("position"), "state": queue["own"].get("state"),
                "note": f"queued with head {short(facts['head'])}, although {problem}"}
    return {"ok": False, "error": f"{problem}; it is not queued with head {short(facts['head'])}"}


def render(result: dict) -> str:
    """The verdict as text. Every value is passed through `shown`: file names and messages come from the
    pull requests and GitHub, and must not be able to forge a line or steer the terminal."""
    only = f" (only {', '.join(['state'] + list(result['only']))})" if result.get("only") is not None else ""
    lines = [f"#{result['pr']} {shown(short(result['head']))}: {result['verdict']}{only}"]
    for c in result["checks"]:
        lines.append(f"  {'ok  ' if c['ok'] else 'FAIL'}  {c['name']}: {shown(c['detail'])}")
        lines.extend(f"          - {shown(item)}" for item in c["items"])
        if c["next"]:
            lines.append(f"          -> {shown(c['next'])}")
    lines.extend(f"  warn  {shown(warning)}" for warning in result["warnings"])
    if result.get("next"):
        lines.append(f"Next: {shown(result['next'])}")
    queued = result.get("enqueue")
    if queued and queued["ok"]:
        lines.append(f"Queued at position {shown(queued['position'])} ({shown(queued['state'])})"
                     + (f"; {shown(queued['note'])}" if queued.get("note") else ""))
    elif queued:
        lines.append(f"Enqueue: {shown(queued['error'])}")
    if result.get("api_calls") is not None:
        lines.append(f"GitHub requests: {result['api_calls']} ({result.get('graphql_calls', 0)} GraphQL)")
    return "\n".join(lines)


def default_git_dir() -> Path:
    cache = os.environ.get("XDG_CACHE_HOME") or str(Path.home() / ".cache")
    return Path(cache) / "atlas-lean-preflight" / "repo.git"


def main(argv: list[str] | None = None, now: dt.datetime | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("pr", type=int, help="pull request number")
    parser.add_argument("--json", action="store_true", help="print the verdict and the facts as JSON")
    parser.add_argument("--enqueue", action="store_true", help="queue the pull request if it is READY")
    parser.add_argument("--max-files", type=int, default=DEFAULT_MAX_FILES,
                        help="changed files above which to warn (default %(default)s)")
    parser.add_argument("--git-dir", type=Path, default=None,
                        help="the clone to work in (default $XDG_CACHE_HOME/atlas-lean-preflight/repo.git)")
    parser.add_argument("--merge-task", type=int, metavar="PR",
                        help="the merge task you hold, whose areas must hold every path the pull request changes; "
                        "--enqueue needs it (docs/infra/merging.md#merge-tasks)")
    parser.add_argument("--only", default=None, metavar="CHECKS",
                        help="check only these, comma-separated (" + ", ".join(CHECKS) + "), and the state; the "
                        "verdict covers them alone, and --enqueue is refused")
    args = parser.parse_args(argv)
    only = None
    if args.only is not None:
        only = frozenset(name.strip() for name in args.only.split(",") if name.strip())
        unknown = sorted(only - set(CHECKS) - {"state"})
        if unknown or not only:
            parser.error(f"--only takes some of {', '.join(CHECKS)}" + (f", not {', '.join(unknown)}" if unknown else ""))
        only = only - {"state"}
        if args.enqueue:
            parser.error("--enqueue needs every check: run it without --only")
        if args.merge_task is not None:
            parser.error("--merge-task needs every check: run it without --only")
    if args.max_files <= 0:
        parser.error("--max-files must be positive")
    if args.enqueue and args.merge_task is None:
        parser.error("--enqueue needs --merge-task PR, the merge task you hold (docs/infra/merging.md#merge-tasks)")
    token = read_token()
    if not token:
        print("preflight: no GitHub token; set GH_TOKEN or log in with `gh auth login`", file=sys.stderr)
        return 2
    gh = GitHub(token)
    git = Git(args.git_dir or default_git_dir(), f"https://github.com/{REPO}.git")
    git.names_key = names_store_key(token)
    try:
        with git.locked():
            git.cache = Cache(Path(f"{git.dir}.cache.json"))
            git.cache.fresh = args.enqueue  # what changes is read again before queueing
            try:
                facts = gather(gh, git, args.pr, now, only, args.merge_task)
                result = evaluate(facts, now or dt.datetime.now(dt.timezone.utc), args.max_files)
                if args.enqueue:
                    result["enqueue"] = enqueue(gh, result, (lambda: now) if now else None)
            finally:
                try:
                    git.cache.save()
                except OSError:
                    pass  # a cache it cannot write only costs the next run time
    except (Failure, OSError, ValueError, subprocess.SubprocessError, http.client.HTTPException) as error:
        print(f"preflight: {shown(error or type(error).__name__)}", file=sys.stderr)
        return 2
    result["api_calls"], result["graphql_calls"] = gh.calls, gh.graphql_calls
    print(json.dumps(result, indent=1) if args.json else render(result))
    if not result["ready"]:
        return 1
    return 0 if not args.enqueue or result["enqueue"]["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
