#!/usr/bin/env python3
"""A fast check of what a pull request changes in the wiki: its pages, its annotation rows, its move-ledger fragments
and the Lean declarations its pages credit, in seconds rather than the hours of the site's build.

    python3 scripts/graph/check_pages.py --base REV [--head REV] [--files PATH...] [--report FILE]

It checks only what the change from REV to HEAD (or --head) touches, as `git diff -M --name-status` lists it, and,
like graph_batch.math_issues, reports only what the change introduces: what the base already had is left out. It
reads both commits from Git's objects alone, as data, and never checks one out or runs anything of it, so a trusted
checkout of main can check a pull request's merge commit. It
never fetches a missing object either: it refuses a partial clone (`--filter=blob:none`) before reading anything, and
exits 2, as it needs a clone that has the blobs of both commits; it runs git with lazy fetching off besides.
--files keeps only the changed paths it lists, by their path from the repository's root, and the findings about them;
`--files -` reads the list from standard input, one path a line.

Errors are what the site's build fails on or publishes broken, on what the change touches:

- a changed page that Autoform's check of what the site may publish refuses (sync_wiki.published), which the site
  shows as typed, with no link or heading; a changed page that is a symbolic link or in a folder that is one;
- a math delimiter that does not pair (graph_batch.math_issues); a math span that opens or closes on a space is a
  warning, as the site shows it as typed though its check lets it pass;
- a link on a changed page, as the site renders it (sync_wiki.rendered of sync_wiki.published), to a file the head
  does not have, through a symbolic link, or to a fragment the target page does not have: its headings' ids as
  rendered and its explicit ids, and on a folder page the boxes of its statements and the old anchors the move
  ledger keeps there. A fragment with `=` is the explorer's state, and a link to a statement Autoform boxes on its
  folder's page takes that box's anchor whatever fragment it wrote, as render rewrites it; a link that leaves the
  wiki keeps only its text on the site, as render publishes it;
- a page the head keeps that links to a page the change deletes or moves, or to a heading anchor it removes
  (found with `git grep -F` over the head, then resolved as above);
- annotation rows (graph/links/, each in a file of its own named by its article id, <id[3:5]>/<id>.json; a commit
  before the cutover holds them in combined files, one a subject, and is read in that layout, a row that only moves
  from the one to the other being no change): a file there that is neither `_defaults.json` nor a row's, a combined
  file beside the rows' own among them; a `_defaults.json` that Autoform cannot use or that sets `kind` or `status`;
  a row that is no JSON object, or, among the rows the change adds, no strict JSON (a key given twice, NaN or
  Infinity); a row that carries `kind` or `status`, which only lean-facts writes; an id missing, malformed, on two
  rows or not its file's name; a page with no row or with two, or whose id changes; a row of a page that is gone, or
  about no one page; two rows crediting one declaration, or one crediting a declaration another holds back; an
  article id of the base that the head lacks, unless a row the change adds to the move ledger retires it, an emptied
  folder's page among them when no ledger row leaves an address below the folder (when one does, a warning: the site
  may keep a route);
- the move ledger: card_moves.check against the base, as `check the graph` runs it; each chain of moves against the
  head's tree and rows, as cards.check_moves checks it in the site's ledger step; and the reconciliation of every
  change of address or id since the base with the rows the change adds, as cards.reconcile does it in
  `check the cards`, which reads the checkout's files where this check reads the head's tree (see reconcile below);
- a Lean declaration the change removes or renames that a row of the head still credits, holds back (`held`) or
  lists among its `duplicates`, the last two of which no required check catches and stop every graph-sync batch;
- a changed path with a `..`, `.` or empty part, or an absolute one, which a crafted tree may hold and no checkout
  writes: the check reads nothing of it.

Warnings: a page or folder the change adds that its folder page does not list (a part of a folder split into parts is
listed by the heading that links it, as the sync writes one); a folder the change adds whose name is
longer than the 48 characters of a title's slug or holds a character that is not ASCII, or that is its title's slug
but for generate_wiki.slugify's cut at 48 characters or the letters that are not ASCII, which slugify drops, so that
the tools would name the topic otherwise (slugify is mirrored, not imported: nothing of folder layout is); a card the
change touches whose folder breaks the card rules that need no build (docs/graph/cards.md: 1 to 24 statement pages and no
subfolder, its main statement one of them and first under `## Statements`, which lists each once, and no dependency
section); a `_defaults.json` that differs from this checkout's; a changed page over 250 KB, or with a paragraph longer
than 20,000 characters or with more than 3,000 links, which it does not read, nor such a page that may link to what
the change removes; and, for each declaration a row of the base credits whose statement (a theorem's type; any other
declaration's whole text, value, fields or constructors included, but for the proofs in it, a def's or an abbrev's
value built by a tactic block aside, and names compared up to their namespaces; an alias's, what it names) or, when the
row feeds its page from it (`from: docstring`) at the base or the head, docstring the change edits in a Lean file of
MathlibExt, CSLibExt, PhyslibExt, Domains or WantedExt, its page when the change leaves the page as it was ("linked page
not updated": check that the page still states what the declaration states, and if not fix it as
docs/contributing/working.md's "Say how a pull request touches the graph" says). Only those Lean files are read, at both
commits, with Autoform's source index of a folder holding just them; a removed name, or the target of an alias, is
looked for in the head's other Lean files before it counts as removed or as unknown.

It prints the first 100 findings, errors first, then the time it took and what it checked; --report FILE writes them
all, up to 1,000 of each kind, as JSON (schema `atlas-check-pages/v1`). It exits 1 when it finds an error, 0
otherwise, and 2 when it cannot run, as on a revision Git cannot read or a step that fails; every path and text it
prints or reports has its control characters and bytes that are not UTF-8 escaped.

It reads the rows with this checkout's tools and the site's Markdown with the extensions this checkout's
scripts/graph/site_markdown.yml lists, as the graph-sync check does. Run it with a Python that has Autoform installed
from autoform/ and those Markdown extensions (autoform's locked environment has them).
"""

from __future__ import annotations

import argparse
import bisect
import functools
import json
import os
import posixpath
import re
import subprocess
import sys
import tempfile
import time
import unicodedata
from collections import Counter
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import quote, unquote, urlsplit

if __package__:
    from . import card_moves, fragments
    from . import generate_wiki as wiki
    from . import graph_batch as batch
    from . import graph_folder
    from . import sync_wiki as sync
else:
    import card_moves
    import fragments
    import generate_wiki as wiki
    import graph_batch as batch
    import graph_folder
    import sync_wiki as sync

# The names this check takes from the wiki's tools; test_check_pages checks that each is still there, so that a change
# to them fails the tests rather than this check.
IMPORTED = {
    "sync_wiki": ("renderer", "published", "rendered", "merged", "subject_of", "split_frontmatter", "listed_links",
                  "blocks", "PART_HEADING", "masked_item", "ITEM_LABEL", "held_name", "LINKS", "template_of",
                  "page_owner", "CreditError"),
    "graph_batch": ("math_findings",),
    "generate_wiki": ("ROOT", "VAULT", "docstring_before", "module_parts", "safe_math_markdown", "source_folder"),
    "card_moves": ("FROZEN", "FRAGMENTS", "MOVES", "read_revision", "base_at", "check", "live_folders"),
    "fragments": ("link_id", "link_path", "is_legacy_link_file", "to_legacy", "legacy_text", "strict_loads",
                  "read_taxonomy", "Revision", "Worktree", "LayoutError"),
    "graph_folder": ("ROADMAP", "at", "laid_out", "rebase"),
    "autoform_cli.lean": ("index_project",),
    "autoform_cli.ui.publishable": ("publishable_article",),
}
# What it mirrors rather than imports, each held to its original by a test: generate_wiki.slugify (folder names, which
# the check may not import), generate_wiki.DISPLAY_MATH, sync_wiki.KINDS and cards.reconcile (see reconcile).

ROOT = wiki.ROOT
# The wiki's folder, graph/ or blueprint/ (graph_folder), and its parts, from the repository's root: the head's, which
# the check names every path by (use_folder); this checkout's until a check starts.
VAULT = f"{wiki.VAULT.name}/"
ROADMAP = f"{VAULT}{graph_folder.ROADMAP}/"
LINKS = f"{VAULT}links/"
DEFAULTS = LINKS + "_defaults.json"


def use_folder(name: str) -> None:
    """Name every path of the wiki in the folder *name*, graph or blueprint: the head's (Check)."""
    global VAULT, ROADMAP, LINKS, DEFAULTS
    VAULT = f"{name}/"
    ROADMAP = f"{VAULT}{graph_folder.ROADMAP}/"
    LINKS = f"{VAULT}links/"
    DEFAULTS = LINKS + "_defaults.json"

SCHEMA = "atlas-check-pages/v1"
# The libraries the explorer shows (docs/graph/rules.md): the Lean files whose declarations pages credit.
LIBRARIES = ("MathlibExt", "CSLibExt", "PhyslibExt", "Domains", "WantedExt")
REGULAR = ("100644", "100755")
SYMLINK = "120000"
SHOWN = 100
KEPT = 1000
# A page larger than this is not read: rendering one costs time in its size, and no page of the wiki comes near it
# (the largest on main had 86 KB).
PAGE_LIMIT = 250_000
# Nor is a page with a paragraph (or a list item, a heading, a table row: a run of inline text) longer than
# RUN_LIMIT characters or holding more than LINK_LIMIT links: Markdown parses a run's links and math in time that
# grows with the square of their number, so that 30,000 characters of words, `$x$` and links take some 18 s to
# publish, render and read for math. On main the longest run had 12,356 characters, and the most links in one 1,216.
RUN_LIMIT = 20_000
LINK_LIMIT = 3_000
# What starts a run of its own at the start of a line: a list item, a heading, a table row, a quotation.
RUN_START = re.compile(r"[ \t]*(?:[-*+][ \t]|\d+[.)][ \t]|#|\||>)")
# What a message quotes of a link, a line or a docstring, at most.
QUOTED = 200
ARTICLE_ID = re.compile(r"af_[0-9a-f]{24}")
OWN = "org.atlas-wiki"
# The kinds a page with no Lean link may record (sync_wiki.KINDS); such a page is boxed on its folder's page.
KINDS = frozenset({"theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive", "opaque"})
# generate_wiki.slugify's cut, and Autoform's `overfull-container` limit on a card's statements (docs/graph/cards.md).
SLUG_LIMIT = 48
CARD_LIMIT = 24
CARD_FORBIDDEN = ("depends on", "proof depends on", "informally uses")
PART = re.compile(r"part-\d+")
# generate_wiki.DISPLAY_MATH: a display formula on lines of its own in a docstring, which the generator sets apart as a
# Markdown block of its own when it writes the docstring's page (test_check_pages holds the two to one pattern).
DISPLAY_MATH = re.compile(r"\s*^[ \t]*(\$\$(?:\\.|(?!\$\$)[^\\])+?\$\$)[ \t]*$\s*", re.M | re.S)


def quoted(text: str, limit: int = QUOTED) -> str:
    """*text* as a message quotes it: repr, cut to *limit* characters."""
    shown = repr(text)
    return shown if len(shown) <= limit else shown[:limit - 1] + "…"


def crowded(text: str) -> bool:
    """Whether a run of inline text of *text* (RUN_START, split also at blank lines) is longer than RUN_LIMIT
    characters or holds more than LINK_LIMIT links, as `](` and `][` count them."""
    if len(text) <= RUN_LIMIT and text.count("](") + text.count("][") <= LINK_LIMIT:
        return False
    run: list[str] = []
    for line in [*text.split("\n"), ""]:
        if not line.strip() or RUN_START.match(line):
            joined = "\n".join(run)
            if len(joined) > RUN_LIMIT or joined.count("](") + joined.count("][") > LINK_LIMIT:
                return True
            run = [line] if line.strip() else []
        else:
            run.append(line)
    return False


def clipped(text: str, limit: int = QUOTED) -> str:
    """*text*, a path say, cut to *limit* characters."""
    return text if len(text) <= limit else text[:limit - 1] + "…"


def shown(text: str) -> str:
    """*text* as the check prints and reports it: bytes that are not UTF-8 (lone surrogates) and control characters,
    a line feed or an escape say, written as escapes, so that no file name or row can end a line, start a workflow
    command or fail the print."""
    text = text.encode("utf-8", "backslashreplace").decode("utf-8")
    return re.sub(r"[\x00-\x1f\x7f-\x9f\u2028\u2029]",
                  lambda match: match.group().encode("unicode_escape").decode("ascii"), text)


def slugify(text: str, limit: int = SLUG_LIMIT) -> str:
    """generate_wiki.slugify, which names a topic's folder after its title: lower case, every run of other characters
    than ASCII letters and digits one hyphen (so a letter such as `é` is dropped), cut at 48 characters."""
    slug = re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")
    return slug[:limit].rstrip("-") or "untitled"


# Git -----------------------------------------------------------------------------------------------------------------


# What the check says when the clone lacks an object it reads. It never fetches one: it refuses a partial clone
# (`--filter=blob:none`) before reading anything (Git.refuse_partial), whatever git's version, and runs git with lazy
# fetching off besides (GIT_NO_LAZY_FETCH, and `--no-lazy-fetch` where git has it, as scripts/landing/preflight.py
# does; both from git 2.44).
MISSING = "needs a clone that has the blobs of both commits (not a partial clone): "
NO_LAZY_FETCH = {"GIT_NO_LAZY_FETCH": "1"}
# What git says of an object the clone lacks, when a command fails.
LACKING = re.compile(r"missing|promisor|could not fetch|unable to read|lazy fetch", re.IGNORECASE)
# What git says of an object it could not read even when the command succeeds, as `git grep` does: its result is
# then partial.
UNREADABLE = re.compile(r"unable to read|could not read|missing (?:blob|tree|object)|promisor", re.IGNORECASE)


@functools.lru_cache(maxsize=1)
def lazy_guard() -> tuple[str, ...]:
    """`--no-lazy-fetch` when this git has it (2.44 and later), else nothing."""
    probe = subprocess.run(["git", "--no-lazy-fetch", "version"], capture_output=True)
    return ("--no-lazy-fetch",) if probe.returncode == 0 else ()


class GitError(RuntimeError):
    """A git command that failed: the check cannot run."""


# The bytes of paths that one git command takes on its command line. Linux limits a command's arguments and
# environment together to 2 MiB (ARG_MAX): a change of tens of thousands of files, such as a move of the libraries,
# is read in several commands of at most this many bytes of paths each.
PATH_BYTES = 100_000


def batched(paths: tuple[str, ...]) -> list[tuple[str, ...]]:
    """*paths* in their order, in runs of at most PATH_BYTES bytes (a longer path alone); one empty run when there are
    none, so that a command without paths still runs, once. Paths that take several runs must be plain: a pathspec
    with magic (a leading ":") may be an exclusion, which git applies to all of a command's pathspecs, not to its own
    run, so such paths are refused (GitError) rather than read wrong; in one run they go to git as they are."""
    runs, run, size = [], [], 0
    for path in paths:
        length = len(os.fsencode(path)) + 1
        if run and size + length > PATH_BYTES:
            runs.append(tuple(run))
            run, size = [], 0
        run.append(path)
        size += length
    runs.append(tuple(run))
    if len(runs) > 1 and any(path.startswith(":") for path in paths):
        raise GitError(f"{len(paths)} paths take {len(runs)} git commands, and some have pathspec magic (a leading "
                       "\":\"), which one command alone reads right")
    return runs


class Git:
    """The repository this checkout is, read with git: commits, trees and blobs as data, each blob read once."""

    def __init__(self, root: Path) -> None:
        self.root = root
        self._blobs: dict[str, bytes] = {}
        self.guard = lazy_guard()
        self.refuse_partial()

    def run(self, *arguments: str, data: bytes | None = None, ok: tuple[int, ...] = (0,)) -> bytes:
        # Never fetch a missing object: in a partial clone git would fetch each blob over the network, one at a time.
        result = subprocess.run(["git", *self.guard, "-C", str(self.root), *arguments], input=data,
                                capture_output=True, env=dict(os.environ, **NO_LAZY_FETCH))
        message = result.stderr.decode("utf-8", "replace").strip()
        if result.returncode not in ok:
            if LACKING.search(message):
                raise GitError(MISSING + f"git {' '.join(arguments[:2])}: {message[:300]}")
            raise GitError(f"git {' '.join(arguments[:2])} failed: {message[:400]}")
        if UNREADABLE.search(message):
            # Accepted, but on part of what it read: `git grep` says so of a blob it lacks and goes on.
            raise GitError(MISSING + f"git {' '.join(arguments[:2])}: {message[:300]}")
        return result.stdout

    def refuse_partial(self) -> None:
        """Refuse a partial clone before reading anything: a git older than 2.44 ignores GIT_NO_LAZY_FETCH and would
        fetch every blob it lacks, one at a time."""
        result = subprocess.run(["git", "-C", str(self.root), "config", "--get-regexp",
                                 r"^(extensions\.partialclone|remote\..*\.promisor)$"], capture_output=True)
        for line in result.stdout.decode("utf-8", "replace").splitlines():
            key, _, value = line.partition(" ")
            value = value.strip().lower()
            if (value and key.lower() == "extensions.partialclone") or value in ("true", "yes", "on", "1"):
                raise GitError(MISSING + f"this clone is a partial one ({key} is set)")

    def commit(self, revision: str) -> str:
        found = self.run("rev-parse", "--verify", "--quiet", "--end-of-options", f"{revision}^{{commit}}", ok=(0, 1))
        sha = found.decode().strip()
        if not re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", sha):
            raise GitError(f"{revision!r} is no commit Git can read here")
        return sha

    def tree(self, commit: str, *paths: str) -> dict[str, tuple[str, str, str]]:
        """Each entry below *paths* in *commit*: its mode, type and object, by path from the repository's root, in
        git's order (by path, bytewise) however many commands the paths take (batched)."""
        runs = batched(paths)
        records = [record for run in runs
                   for record in self.run("ls-tree", "-r", "-z", "--full-tree", commit, "--", *run).split(b"\0")
                   if record]
        if len(runs) > 1:
            records.sort(key=lambda record: record.partition(b"\t")[2])
        found = {}
        for record in records:
            meta, _, raw = record.partition(b"\t")
            mode, kind, oid = meta.decode("ascii").split(" ")
            found[os.fsdecode(raw)] = (mode, kind, oid)
        return found

    def sizes(self, oids) -> dict[str, int]:
        """The size of each object, read with one git process."""
        wanted = list(dict.fromkeys(oids))
        if not wanted:
            return {}
        output = self.run("cat-file", "--batch-check=%(objectname) %(objectsize)",
                          data="".join(f"{oid}\n" for oid in wanted).encode()).decode().split("\n")
        found = {}
        for line in output:
            fields = line.split(" ")
            if len(fields) == 2 and fields[1].isdigit():
                found[fields[0]] = int(fields[1])
            elif len(fields) == 2 and fields[1] == "missing":
                raise GitError(MISSING + f"the object {fields[0]} is missing")
        return found

    def blobs(self, oids) -> dict[str, bytes]:
        """The bytes of each blob, read with one git process; cached by object."""
        wanted = [oid for oid in dict.fromkeys(oids) if oid not in self._blobs]
        if wanted:
            output, at = self.run("cat-file", "--batch", data="".join(f"{oid}\n" for oid in wanted).encode()), 0
            for oid in wanted:
                end = output.index(b"\n", at)
                header = output[at:end].split(b" ")
                at = end + 1
                if len(header) == 2 and header[1] == b"missing":
                    raise GitError(MISSING + f"the blob {oid} is missing")
                if len(header) != 3 or header[1] != b"blob":
                    self._blobs[oid] = b""
                    continue
                size = int(header[2])
                self._blobs[oid] = output[at:at + size]
                at += size + 1
        return {oid: self._blobs[oid] for oid in oids}

    def changes(self, base: str, head: str) -> list[tuple[str, str | None, str | None]]:
        """What `git diff --name-status` lists from *base* to *head*: each status letter, with the old and the new
        path (None where it has none). Renames are found among the roadmap's files alone, with no limit, as the card
        check's job finds them (`git -c diff.renameLimit=0 diff --name-status -M BASE HEAD -- graph/roadmap`);
        elsewhere a rename is a deletion and an addition. *base* is read in the head's folder (Check: its tree as
        graph_folder.laid_out gives it), so the move from blueprint/ to graph/ is no change."""
        roadmap = ROADMAP.rstrip("/")
        return [*self._changes("-c", "diff.renameLimit=0", "diff", "-M", base, head, "--", roadmap),
                *self._changes("diff", "--no-renames", base, head, "--", ".", f":(exclude){roadmap}")]

    def _changes(self, *arguments: str) -> list[tuple[str, str | None, str | None]]:
        command = [*arguments]
        at = command.index("diff") + 1
        command[at:at] = ["--no-ext-diff", "--no-textconv", "--name-status", "-z"]
        fields = self.run(*command).split(b"\0")
        found, at = [], 0
        while at < len(fields) and fields[at]:
            status = fields[at].decode()
            letter = status[:1]
            if letter in "RC":
                old, new = os.fsdecode(fields[at + 1]), os.fsdecode(fields[at + 2])
                at += 3
            else:
                path = os.fsdecode(fields[at + 1])
                old, new = (None, path) if letter == "A" else (path, None) if letter == "D" else (path, path)
                at += 2
            found.append((letter, old, new))
        return found

    def grep(self, commit: str, patterns: list[str], *paths: str) -> set[str]:
        """The files under *paths* at *commit* that hold any of *patterns*, as fixed strings, however many commands
        the paths take (batched)."""
        patterns = [pattern for pattern in dict.fromkeys(patterns) if pattern and "\n" not in pattern]
        if not patterns:
            return set()
        with tempfile.NamedTemporaryFile("w", encoding="utf-8", suffix=".txt") as listed:
            listed.write("\n".join(patterns) + "\n")
            listed.flush()
            output = b"".join(self.run("grep", "-l", "-z", "-I", "-F", "--no-color", "-f", listed.name, commit, "--",
                                       *run, ok=(0, 1)) for run in batched(paths))
        prefix = f"{commit}:"
        return {name.removeprefix(prefix) for name in (os.fsdecode(raw) for raw in output.split(b"\0")) if name}


# One side of the change ----------------------------------------------------------------------------------------------


# A Lean link's or a held marker's declaration, as a row writes it.
DECLARATION = re.compile(r'"declaration"\s*:\s*"((?:[^"\\]|\\.)*)"')
# The start of a row as the sync writes it: a subject of one end naming one page, then the row's id; a fragment's uri
# leaves its folder with one `../` more (fragments.to_fragment). A row that starts so is read as about that page, with
# that id, whatever follows; the rows a change adds are also read in full, as strict JSON (Row.strict_problem), so one
# that repeats a key there is an error.
PLAIN_ROW = re.compile(r'\{"subject": \[\{"type": "generic", "uri": "\.\./(\.\./)?roadmap/([^"\\%?#:]+\.md)"\}\], '
                       r'"id": "(af_[0-9a-f]{24})"[,}]')


class Row:
    """A row of a links file: where it is, its text, and the JSON object it holds (None when it holds none), read
    when first asked for. A legacy file's row is one of its lines; a fragment's (*fragment*) is the file's text but for
    its last line feed, and its object is read in the legacy form (fragments.to_legacy), its references relative to
    graph/links/ as a line's are, so that a row reads alike in both layouts (a fragment whose references do not all
    leave its folder is read as it is, as fragments.read_links reads it)."""

    __slots__ = ("file", "line", "text", "fragment", "_data", "plain")

    def __init__(self, file: str, line: int, text: str, fragment: bool = False) -> None:
        self.file, self.line, self.text, self.fragment = file, line, text, fragment
        self._data = ...
        match = PLAIN_ROW.match(text)
        page = match.group(2) if match and bool(match.group(1)) == fragment else None
        self.plain = (ROADMAP + page, match.group(3)) if page and "/." not in page and not page.startswith(".") \
            and "//" not in page else None

    def read_data(self) -> dict | None:
        if self._data is ...:
            value = None
            if not re.search("[\udc80-\udcff]", self.text):
                try:
                    value = json.loads(self.text)
                    if self.fragment and isinstance(value, dict):
                        value = fragments.to_legacy(value)
                except (ValueError, RecursionError):
                    pass
            self._data = value if isinstance(value, dict) else None
        return self._data

    def canonical(self) -> str | None:
        """The row's canonical line in the legacy form (fragments.legacy_text), the same in both layouts; None for a
        row that is no strict JSON object or whose references cannot be read in the legacy form."""
        try:
            value = fragments.strict_loads(self.text)
            if not isinstance(value, dict):
                return None
            return fragments.legacy_text(fragments.to_legacy(value) if self.fragment else value)
        except (ValueError, RecursionError):
            return None

    def strict_problem(self) -> str | None:
        """Why the row is no strict JSON, as fragments.strict_loads reads it: a key given twice in an object, which
        Autoform's reader leaves out, or NaN or Infinity; None when it is strict."""
        try:
            fragments.strict_loads(self.text)
        except RecursionError:
            return "it nests too deep to read"
        except ValueError as error:
            return str(error)
        return None

    data = property(read_data)
    # The row's JSON object, or {} for a row that holds none: a row indexed by how it starts (PLAIN_ROW) may hold
    # broken JSON, which check_rows reports.
    fields = property(lambda self: self.data or {})
    where = property(lambda self: self.file if self.fragment else f"{self.file}:{self.line}")

    def moved(self, file: str) -> Row:
        row = Row.__new__(Row)
        row.file, row.line, row.text, row.fragment, row._data, row.plain = (file, self.line, self.text, self.fragment,
                                                                            self._data, self.plain)
        return row


def parse_links(path: str, data: bytes, fragment: bool = False) -> list[Row]:
    """A links file's rows: a fragment's one, or a legacy file's lines, split as Autoform splits them
    (sync_wiki.read_rows): at a line feed, a carriage return or both. A line that is no UTF-8, no JSON or no object
    holds no row, as fragments.read_links reads it."""
    text = data.decode("utf-8", "surrogateescape")
    if fragment:
        return [Row(path, 1, text.removesuffix("\n"), fragment=True)]
    return [Row(path, number, line) for number, line in enumerate(re.split(r"\r\n|\r|\n", text), 1) if line.strip()]


def unpaired(added: list[Row], removed: list[Row], key) -> tuple[list[Row], list[Row]]:
    """*added* and *removed* without the rows paired off, one for one, with a row of the other of the same *key* (a
    key of None pairs with none)."""
    added_keys, removed_keys = [key(row) for row in added], [key(row) for row in removed]

    def left(rows: list[Row], keys: list, others: list) -> list[Row]:
        count, found = Counter(other for other in others if other is not None), []
        for row, value in zip(rows, keys):
            if value is not None and count[value]:
                count[value] -= 1
            else:
                found.append(row)
        return found

    return left(added, added_keys, removed_keys), left(removed, removed_keys, added_keys)


class Side:
    """One commit, as the check reads it: its tree under the wiki's folder (VAULT) and the ledger's, its links' rows
    and pages. Its tree is read from *tree*, the commit in the head's folder (graph_folder.laid_out), when given."""

    def __init__(self, git: Git, commit: str, name: str, parsed: dict[tuple[str, bool], list[Row]],
                 tree: str | None = None) -> None:
        self.git, self.commit, self.name = git, commit, name
        self.entries = git.tree(tree or commit, VAULT.rstrip("/"), card_moves.FROZEN, card_moves.FRAGMENTS)
        self.dirs = {posixpath.dirname(path) for path in self.entries}
        for folder in list(self.dirs):
            while folder and folder not in ("", "."):
                folder = posixpath.dirname(folder)
                self.dirs.add(folder)
        self.symlinks = {path for path, entry in self.entries.items() if entry[0] == SYMLINK}
        self._parsed = parsed
        self._rows: list[Row] | None = None
        self._page_of: dict[int, str | None] = {}
        self.by_page: dict[str, list[Row]] = {}
        self.by_id: dict[str, list[Row]] = {}
        self._sorted: list[str] | None = None
        self._template: object = ...

    # The tree.
    def mode(self, path: str) -> str | None:
        entry = self.entries.get(path)
        return entry[0] if entry else None

    def is_file(self, path: str) -> bool:
        """A regular file, reached through no symbolic link (no tree entry above it is one)."""
        entry = self.entries.get(path)
        return entry is not None and entry[0] in REGULAR and entry[1] == "blob" and not self.through_link(path)

    def through_link(self, path: str) -> bool:
        # Most trees have no symbolic link: then no path is reached through one, which a quarter of a million rows'
        # files would otherwise each walk their folders to find.
        if not self.symlinks:
            return False
        parent = posixpath.dirname(path)
        while parent:
            if parent in self.symlinks:
                return True
            parent = posixpath.dirname(parent)
        return False

    def is_dir(self, path: str) -> bool:
        return path in self.dirs and path not in self.entries

    def data(self, path: str) -> bytes | None:
        if not self.is_file(path):
            return None
        return self.git.blobs([self.entries[path][2]])[self.entries[path][2]]

    def text(self, path: str) -> str | None:
        data = self.data(path)
        return None if data is None else data.decode("utf-8", "replace")

    def read(self, paths) -> None:
        """Read the blobs of *paths* in one go, so that text() finds them."""
        self.git.blobs([self.entries[path][2] for path in paths if self.is_file(path)])

    def under(self, folder: str) -> list[str]:
        """Every path of the tree below *folder*."""
        if self._sorted is None:
            self._sorted = sorted(self.entries)
        prefix = folder.rstrip("/") + "/"
        start = bisect.bisect_left(self._sorted, prefix)
        found = []
        for path in self._sorted[start:]:
            if not path.startswith(prefix):
                break
            found.append(path)
        return found

    def pages_in(self, folder: str) -> list[str]:
        """The statement pages right in *folder* (no folder page), as Autoform reads them: regular `*.md` files, not
        hidden."""
        return [path for path in self.under(folder) if "/" not in path[len(folder) + 1:] and is_page(path)
                and not path.endswith("/README.md") and self.is_file(path)]

    # The rows.
    def read_template(self):
        """The template the links folder's `_defaults.json` gives its rows (sync_wiki.template_of): {} with none,
        None when Autoform cannot use it."""
        if self._template is ...:
            mode = self.mode(DEFAULTS)
            if mode is None:
                self._template = {}
            elif not self.is_file(DEFAULTS):
                self._template = None
            else:
                self._template = sync.template_of(self.data(DEFAULTS))
        return self._template

    template = property(read_template)

    @functools.cached_property
    def link_files(self) -> dict[str, bool]:
        """The regular files of the links folder that hold rows, by path in name order, each with whether it is a
        fragment, one row's file named by its id (fragments.link_id), rather than a combined file of the legacy layout
        (fragments.is_legacy_link_file). A commit holds the one or the other; one that holds both is read whole, so
        that the check says what is wrong with it."""
        folder, found = VAULT.rstrip("/"), {}
        for path in self.under(LINKS):
            fragment = fragments.link_id(path, folder) is not None
            if (fragment or fragments.is_legacy_link_file(path, folder)) and self.is_file(path):
                found[path] = fragment
        return found

    def read_rows(self) -> list[Row]:
        """The rows of the links files (link_files), by file in name order, then by line, with the pages and ids they
        name; the files' blobs are read in one go."""
        if self._rows is None:
            keys = {path: (self.entries[path][2], fragment) for path, fragment in self.link_files.items()}
            data = self.git.blobs([oid for oid, fragment in keys.values() if (oid, fragment) not in self._parsed])
            self._rows = []
            for path, (oid, fragment) in keys.items():
                if (oid, fragment) not in self._parsed:
                    self._parsed[oid, fragment] = parse_links(path, data[oid], fragment)
                rows = self._parsed[oid, fragment]
                # A file of the same bytes at another path keeps its rows, named by this path.
                self._rows += rows if not rows or rows[0].file == path else [row.moved(path) for row in rows]
            plain = self.plain_template()
            for row in self._rows:
                if plain and row.plain is not None:
                    page, article = row.plain
                else:
                    if row.data is None:
                        continue
                    page = self.page_of(row)
                    article = row.fields.get("id")
                if page is not None:
                    self.by_page.setdefault(page, []).append(row)
                if isinstance(article, str):
                    self.by_id.setdefault(article, []).append(row)
        return self._rows

    rows = property(read_rows)

    def plain_template(self) -> bool:
        """Whether the links folder's template leaves a row's subject as written, so that a plain row's start says
        its page (PLAIN_ROW)."""
        return isinstance(self.template, dict) and "subject" not in self.template

    def page_of(self, row: Row) -> str | None:
        """The page a row is about, by path from the repository's root, as Autoform's reader finds it
        (sync_wiki.subject_of over the row merged with the folder's template), or None."""
        if row.plain is not None and self.plain_template():
            return row.plain[0]
        key = id(row)
        if key not in self._page_of:
            self._page_of[key] = self._page(row.data)
        return self._page_of[key]

    def _page(self, data: dict | None) -> str | None:
        if not isinstance(data, dict):
            return None
        template = self.template
        subjects = data.get("subject")
        # The plain case, a subject of one end naming one page by a relative path, read without the reader: the reader
        # gives the same page for it, and reading 200,000 rows through it takes seconds.
        if isinstance(template, dict) and "subject" not in template and isinstance(subjects, list) \
                and len(subjects) == 1 and isinstance(subjects[0], dict) and "location" not in subjects[0]:
            uri = subjects[0].get("uri")
            if isinstance(uri, str) and uri and not re.search(r"[?#%\\:]", uri) and not uri.startswith("/"):
                path = posixpath.normpath(posixpath.join(LINKS.rstrip("/"), uri))
                return path if path.startswith(ROADMAP) and path.endswith(".md") else None
        page, _why = self.why(data)
        return page

    def why(self, data: dict) -> tuple[str | None, str | None]:
        """The page a row is about, or None and why Autoform leaves it out (sync_wiki.subject_of)."""
        page, why = sync.subject_of(sync.merged(data, self.template))
        if page is None:
            return None, why
        # subject_of names the page in the checkout whose links folder it reads from (sync_wiki.LINKS), in that
        # checkout's folder: named here in the head's.
        return graph_folder.rebase(Path(os.path.relpath(page, Path(sync.LINKS).parent.parent)).as_posix(),
                                   VAULT.rstrip("/")), None

    def row_of(self, page: str) -> Row | None:
        """The row cards.by_page takes for a page: its last one."""
        self.rows
        found = self.by_page.get(page)
        return found[-1] if found else None


def is_page(path: str) -> bool:
    """A roadmap page as Autoform reads it: a `.md` file below the roadmap (ROADMAP), in no hidden folder."""
    if not path.startswith(ROADMAP) or not path.endswith(".md"):
        return False
    return not any(part.startswith(".") for part in path[len(ROADMAP):].split("/"))


def address(page: str) -> str:
    """Autoform's node id of a roadmap page (cards.node_id): its path below roadmap/ without `.md`, a folder page's
    its folder's."""
    relative = page[len(ROADMAP):]
    if relative == "README.md":
        return "roadmap"
    if relative.endswith("/README.md"):
        return relative[:-len("/README.md")]
    return relative[:-len(".md")]


def page_at(kind: str, where: str) -> str:
    return f"{ROADMAP}{where}/README.md" if kind == "folder" else f"{ROADMAP}{where}.md"


def credit(data: dict | None) -> tuple[str, str | None]:
    """Whom a row credits (sync_wiki.page_owner): `atlas` or `mathlib` with the declaration, `none`, or `error` with
    why the credit cannot be read one way."""
    if not isinstance(data, dict):
        return "none", None
    try:
        owner, name, _module = sync.page_owner(data)
    except sync.CreditError as error:
        return "error", str(error)
    except (TypeError, AttributeError, ValueError, KeyError):
        return "none", None
    return owner, name


def own_extension(data: dict | None) -> dict:
    extensions = data.get("extensions") if isinstance(data, dict) else None
    own = extensions.get(OWN) if isinstance(extensions, dict) else None
    return own if isinstance(own, dict) else {}


def unescaped(text: str) -> str:
    """A JSON string's *text*, between its quotes, unescaped; as it is when it holds an escape JSON lacks, which the
    row's own reading then reports."""
    if "\\" not in text:
        return text
    try:
        return json.loads(f'"{text}"')
    except ValueError:
        return text


def held(data: dict | None) -> str | None:
    try:
        return sync.held_name(data) if isinstance(data, dict) else None
    except (TypeError, AttributeError):
        return None


def boxed(data: dict | None) -> bool:
    """Whether render boxes a statement with this row on its folder's page (Autoform publishes a statement with a
    declaration kind there): its row credits a declaration, holds one back, names one as an earlier sync wrote it,
    or records a kind."""
    if not isinstance(data, dict):
        return False
    own = own_extension(data)
    return (credit(data)[0] != "none" or held(data) is not None or ("module" in own and "name" in own)
            or own.get("kind") in KINDS)


def card_record(page: str, data: dict | None) -> dict | None:
    if not page.endswith("/README.md"):
        return None
    own = own_extension(data)
    return own.get("card") if isinstance(own.get("card"), dict) else None


def cards_of(side: Side) -> dict[str, Row]:
    """The card folders of *side*, by folder page: a live folder page whose row carries a card record."""
    return {page: rows[-1] for page, rows in side.by_page.items() if page.endswith("/README.md")
            and '"card"' in rows[-1].text and card_record(page, rows[-1].data) and side.is_file(page)}


# The site's view of a page -------------------------------------------------------------------------------------------


class IdParser(HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=True)
        self.ids: set[str] = set()

    def handle_starttag(self, tag, attrs) -> None:
        for name, value in attrs:
            if name == "id" and value:
                self.ids.add(value)

    handle_startendtag = handle_starttag


_IDS: dict[str, frozenset[str]] = {}


def text_ids(text: str) -> frozenset[str]:
    """The ids of the elements the site shows for a page's text: its headings' as the site's Markdown gives them, and
    the explicit ones; none for a page Autoform publishes as typed."""
    if text not in _IDS:
        shown = sync.published(text)
        if shown is None:
            _IDS[text] = frozenset()
        else:
            md = sync.renderer()
            md.reset()
            parser = IdParser()
            parser.feed(md.convert(shown))
            parser.close()
            _IDS[text] = frozenset(parser.ids)
    return _IDS[text]


def hrefs(text: str) -> tuple[str, ...]:
    """The links of a page as the site renders it: sync_wiki.rendered over what Autoform publishes of it."""
    shown = sync.published(text)
    return () if shown is None else tuple(dict.fromkeys(sync.rendered(shown)[0]))


# Where Markdown can give a page a link: an inline link's destination, bare or in angle brackets, and a link reference
# definition's. Every href the site renders comes from one of these (raw HTML makes Autoform publish the page as
# typed), so a page whose written destinations all resolve needs no rendering.
INLINE_DESTINATION = re.compile(r"\]\(\s*(<[^<>\n]*>|[^\s()<>]*(?:\([^\s()]*\)[^\s()<>]*)*)")
DEFINITION = re.compile(r"(?m)^ {0,3}\[[^\]\n]+\]:\s*(<[^<>\n]*>|\S+)")


def written_destinations(text: str) -> list[str] | None:
    """The destinations of the links *text* writes, as written; None when one of them may render otherwise (an escape
    or a character reference), so that only the site's rendering can tell."""
    found = []
    for match in (*INLINE_DESTINATION.finditer(text), *DEFINITION.finditer(text)):
        destination = match.group(1)
        if destination.startswith("<") and destination.endswith(">"):
            destination = destination[1:-1]
        if "\\" in destination or "&" in destination:
            return None
        found.append(destination)
    return found


def publish_reasons(text: str) -> str:
    """Why Autoform's check of what the site may publish refuses a page, as it says it."""
    try:
        from autoform_cli.ui.publishable import publishable_article

        errors = publishable_article(text)[1]
    except Exception:  # noqa: BLE001 - only the reason's wording is at stake
        return ""
    return "; ".join(str(error) for error in errors[:2])[:QUOTED]


class Link:
    """A link of a page, resolved as the site resolves it: the file it names and its fragment, or None for a link the
    site does not check here (another site, or one render keeps only the text of), and what is wrong with it."""

    def __init__(self, href: str) -> None:
        self.href, self.target, self.fragment, self.problem = href, None, "", None


# Findings ------------------------------------------------------------------------------------------------------------


class Finding:
    """What the check found: its level (`error` or `warning`), the check, the path it is about, what it says, and the
    pages it concerns, which --files keeps it for."""

    def __init__(self, level: str, check: str, path: str, message: str, pages: tuple[str, ...] = ()) -> None:
        self.level, self.check, self.pages = level, check, pages
        self.path, self.message = shown(path), shown(message)

    def __repr__(self) -> str:
        return f"Finding({self.line()!r})"

    def line(self) -> str:
        return f"{self.level}: {self.path}: {self.message} [{self.check}]"

    def record(self) -> dict:
        return {"check": self.check, "path": self.path, "message": self.message}


class Scope:
    """The changes the check reads, each as (status letter, old path, new path), by what they change."""

    def __init__(self) -> None:
        self.pages: list[tuple[str, str | None, str | None]] = []
        self.links: list[tuple[str, str | None, str | None]] = []
        self.ledger: list[tuple[str, str | None, str | None]] = []
        self.unsafe: list[tuple[str, str | None, str | None]] = []
        self.lean: list[tuple[str, str | None, str | None]] = []
        self.other: list[tuple[str, str | None, str | None]] = []


def in_libraries(path: str | None) -> bool:
    parts = wiki.module_parts(path) if path and path.endswith(".lean") else ()
    return len(parts) > 1 and parts[0] in LIBRARIES


def safe(path: str) -> bool:
    """Whether *path*, as Git's tree names it, is one a checkout writes: relative, with no `..`, `.` or empty part.
    A crafted tree may hold another, which Git refuses to check out; the check reads nothing of it."""
    return not path.startswith("/") and "\0" not in path and all(part not in ("", ".", "..")
                                                                  for part in path.split("/"))


def scope_of(changes, files: set[str] | None) -> Scope:
    scope = Scope()
    for change in changes:
        _letter, old, new = change
        paths = [path for path in (old, new) if path]
        if not all(safe(path) for path in paths):
            scope.unsafe.append(change)
            continue
        # --files names pages and Lean files; the links files and the ledger stay, and their findings are kept for
        # the pages listed (Check.add).
        if files is not None and old not in files and new not in files and not any(
                path.startswith(LINKS) or path == card_moves.FROZEN or path.startswith(card_moves.FRAGMENTS + "/")
                for path in paths):
            continue
        if any(path.startswith(ROADMAP) for path in paths):
            scope.pages.append(change)
        elif any(path.startswith(LINKS) for path in paths):
            scope.links.append(change)
        elif any(path == card_moves.FROZEN or path.startswith(card_moves.FRAGMENTS + "/") for path in paths):
            scope.ledger.append(change)
        elif any(in_libraries(path) for path in paths):
            scope.lean.append(change)
        else:
            scope.other.append(change)
    return scope


def checkout_defaults() -> bytes | None:
    """The bytes of this checkout's `_defaults.json` (sync_wiki.LINKS), which the credits are read with, read as
    fragments.Worktree reads a file, from the root one folder at a time and through no symbolic link; None when there
    is none or it is no regular file, a symbolic link in its place or on the way to it included."""
    links = Path(sync.LINKS)
    tree, path = fragments.Worktree(links.parent.parent), f"{links.parent.name}/links/_defaults.json"
    try:
        return tree.read([path])[path]
    except (fragments.LayoutError, FileNotFoundError, NotADirectoryError):
        return None


# The check -----------------------------------------------------------------------------------------------------------


class Check:
    def __init__(self, git: Git, base: str, head: str, files: set[str] | None) -> None:
        # The head's folder names every path, graph/ or blueprint/ (graph_folder); the base is read in it, its tree
        # with its own folder renamed when it is the other, so that the move between the two is no change.
        # Each commit has one roadmap, and the head's is the checkout's: neither, both, an empty one, or a checkout
        # in the other layout than the head (scripts of one layout laid over data of the other) stops the check,
        # never reads as "0 pages" (graph_folder).
        folder = graph_folder.at(head, run=git.run)
        graph_folder.at(base, run=git.run)
        own = graph_folder.checkout(wiki.ROOT)
        if own != folder:
            raise graph_folder.FolderError(f"the checkout {wiki.ROOT} has its wiki in {own}/ and the head {head} in "
                                           f"{folder}/: the code and the data it reads are in different layouts")
        use_folder(folder)
        tree = graph_folder.laid_out(base, folder, run=git.run)
        self.git = git
        self.files = None if files is None else {graph_folder.rebase(path, folder) for path in files}
        parsed: dict[tuple[str, bool], list[Row]] = {}
        self.base = Side(git, base, "the base", parsed, tree)
        self.head = Side(git, head, "the head", parsed)
        self.changes = git.changes(tree, head)
        self.scope = scope_of(self.changes, self.files)
        self.findings: list[Finding] = []
        self.counted = {"pages": 0, "rows": 0, "modules": 0, "ledger_rows": 0}
        self.preexisting = 0
        self._ledger = None
        self._fresh_retired: set[str] | None = None
        self._changed: tuple[list[Row], list[Row]] | None = None
        # The roadmap's pages the change adds or edits (by their path at the head) and those it removes (at the base).
        self.changed_pages: dict[str, str | None] = {}
        self.removed_pages: dict[str, str | None] = {}
        for letter, old, new in self.scope.pages:
            if new and is_page(new) and self.head.mode(new) is not None:
                self.changed_pages[new] = old if old and is_page(old) and self.base.is_file(old) else None
            if old and is_page(old) and not self.head.is_file(old):
                self.removed_pages[old] = new if new and is_page(new) else None
        # The pages the checks of a page's text read: those no larger than PAGE_LIMIT, each with its base's page when
        # that is no larger either.
        self.sizes: dict[str, int] = {}
        self.sizes.update(git.sizes([side.entries[path][2] for side, path in (
            *((self.head, page) for page in self.changed_pages),
            *((self.base, old) for old in self.changed_pages.values() if old)) if side.mode(path) is not None]))
        self.readable = {page: (old if not self.too_large(self.base, old) else None)
                         for page, old in self.changed_pages.items() if not self.too_large(self.head, page)}

    def add(self, level: str, check: str, path: str, message: str, pages=()) -> None:
        pages = tuple(pages) or ((path,) if path.startswith(VAULT) else ())
        if self.files is not None and pages and not set(pages) & self.files:
            return
        self.findings.append(Finding(level, check, path, message, pages))

    def error(self, check: str, path: str, message: str, pages=()) -> None:
        self.add("error", check, path, message, pages)

    def warning(self, check: str, path: str, message: str, pages=()) -> None:
        self.add("warning", check, path, message, pages)

    # (a) What the site may publish.
    def too_large(self, side: Side, page: str | None) -> bool:
        """Whether *page* is larger than the check reads (PAGE_LIMIT), from Git's size of its blob."""
        if not page or side.mode(page) is None:
            return False
        oid = side.entries[page][2]
        if oid not in self.sizes:
            self.sizes.update(self.git.sizes([oid]))
        return self.sizes.get(oid, 0) > PAGE_LIMIT

    def check_published(self) -> None:
        for page in sorted(set(self.changed_pages) - set(self.readable)):
            self.warning("pages", page, f"is larger than the {PAGE_LIMIT:,} bytes the check reads: its publication, "
                         "math and links are not checked here; the site's build checks them")
        self.head.read(self.readable)
        self.base.read(old for old in self.readable.values() if old)
        for page in sorted(self.readable):
            if crowded(self.head.text(page) or ""):
                self.warning("pages", page, f"has a paragraph longer than {RUN_LIMIT:,} characters or with more than "
                             f"{LINK_LIMIT:,} links, more than the check renders: its publication, math and links are "
                             "not checked here; the site's build checks them")
                del self.readable[page]
        for page, old in list(self.readable.items()):
            if old and crowded(self.base.text(old) or ""):
                self.readable[page] = None
        for page, old in sorted(self.readable.items()):
            if self.head.mode(page) == SYMLINK or self.head.through_link(page):
                self.error("pages", page, "is a symbolic link, or in a folder that is one: Autoform's loader refuses a "
                           "roadmap with one, and every reader refuses to follow it")
                continue
            text = self.head.text(page)
            if text is None:
                continue
            self.counted["pages"] += 1
            if sync.published(text) is not None:
                continue
            before = self.base.text(old) if old else None
            if before is not None and sync.published(before) is None:
                self.preexisting += 1
                continue
            reasons = publish_reasons(text)
            self.error("publish", page, "Autoform's check of what the site may publish refuses it, so the site shows "
                       "it as typed, with no link or heading" + (f": {reasons}" if reasons else ""))

    # (b) Math delimiters.
    def check_math(self) -> None:
        """graph_batch.math_issues, over the pages the check reads: what graph_batch.math_findings finds on each page
        the change adds or edits, but what the page had at the base already; a page whose row credits a declaration
        names it, as its docstring is the page's text."""
        for page, old in sorted(self.readable.items()):
            text = self.head.text(page)
            if text is None or "$" not in text:
                continue
            before = self.base.text(old) if old else None
            found = batch.math_findings(text)
            had = batch.math_findings(before) if before is not None and "$" in before else ([], [])
            row = self.head.row_of(page)
            owner, name = credit(row.data if row else None)
            where = f" (the page of {name}, whose docstring is its text)" if owner == "atlas" and name else ""
            for items, earlier, level in zip(found, had, ("error", "warning")):
                left = Counter(earlier)
                for item in items:
                    if left[item]:
                        left[item] -= 1
                        self.preexisting += 1
                        continue
                    if level == "error":
                        self.error("math", page, f"a math delimiter does not pair, which fails the site's check{where}:"
                                   f" “{item}”")
                    else:
                        self.warning("math", page, f"a math span opens or closes on a space, so the site shows it as "
                                     f"typed{where}: “{item}”")

    # (c) Links on the pages the change adds or edits.
    def resolve(self, side: Side, page: str, href: str) -> Link:
        link = Link(href)
        try:
            split = urlsplit(href)
        except ValueError:
            return link
        if split.scheme or split.netloc or href.startswith("//"):
            return link
        path, link.fragment = split.path, unquote(split.fragment)
        if path.startswith("/"):
            return link
        if not path:
            link.target = page
        else:
            written = posixpath.normpath(posixpath.join(posixpath.dirname(page), unquote(path)))
            # Render keeps only the text of a link that leaves the wiki or names a hidden file (its capture leaves
            # those out); a hidden source note is reached in the repository instead.
            if not written.startswith(VAULT):
                return link
            if any(part.startswith(".") for part in written[len(VAULT):].split("/")):
                return link
            if side.mode(written) == SYMLINK or side.through_link(written):
                link.target = written
                link.problem = f"links {quoted(href)} to {clipped(written)}, through a symbolic link"
                return link
            if side.is_file(written) and not path.endswith("/"):
                link.target = written
            elif side.is_dir(written):
                if not side.is_file(f"{written}/README.md"):
                    link.target = written
                    link.problem = f"links {quoted(href)} to the folder {clipped(written)}, which has no folder page"
                    return link
                link.target = f"{written}/README.md"
            else:
                link.target = written
                link.problem = f"links {quoted(href)} to {clipped(written)}, which {side.name} does not have"
                return link
        # A fragment is checked on a roadmap page; the other pages of the wiki (its home page, the coverage page, the
        # source notes) are published otherwise than as articles, and left to the site's check.
        if link.fragment and "=" not in link.fragment and is_page(link.target):
            ids = self.target_ids(side, link.target)
            if ids is not None and link.fragment not in ids:
                link.problem = (f"links {quoted(href)}, but {link.target} has no element with the id "
                                f"{quoted(link.fragment)}"
                                " on the site")
        return link

    def target_ids(self, side: Side, target: str) -> frozenset[str] | None:
        """The ids a link's fragment may name on the page of *target* as the site publishes it, or None when the
        fragment does not matter: render links a boxed statement at its box, whatever fragment was written."""
        if is_page(target) and not target.endswith("/README.md") and boxed(side.row_of(target).data
                                                                            if side.row_of(target) else None):
            return None
        text = side.text(target)
        if text is None:
            return frozenset()
        ids = set(text_ids(text))
        if is_page(target) and target.endswith("/README.md"):
            folder = posixpath.dirname(target)
            # The boxes of the folder's statements (render's _anchor: the file's name), and the old anchors the card
            # hook keeps for statements that left it.
            ids.update(posixpath.basename(child)[:-3] for child in side.pages_in(folder))
            ids.update(self.left_anchors(side).get(folder[len(ROADMAP) - 1:].lstrip("/") or "roadmap", ()))
        return frozenset(ids)

    _left: dict[str, dict[str, set[str]]] = {}

    def left_anchors(self, side: Side) -> dict[str, set[str]]:
        """By folder address, the anchors of the statements the move ledger moves or retires out of it, which
        the site keeps on its page."""
        if side.commit not in self._left:
            found: dict[str, set[str]] = {}
            try:
                files, _ = card_moves.read_revision(side.commit, self.git.root)
            except (FileNotFoundError, OSError, subprocess.CalledProcessError, UnicodeError):
                files = []
            for _path, data in files:
                for line in data.decode("utf-8", "replace").splitlines():
                    try:
                        row = json.loads(line) if line.strip() else None
                    except ValueError:
                        continue
                    if isinstance(row, dict) and isinstance(row.get("page"), str):
                        folder, _, name = row["page"].rpartition("/")
                        found.setdefault(folder or "roadmap", set()).add(name)
            self._left[side.commit] = found
        return self._left[side.commit]

    def problems(self, side: Side, page: str, text: str) -> list[Link]:
        """The links of *page* that the site would publish broken: none when every destination it writes resolves,
        else those of the links the site renders."""
        written = written_destinations(text)
        if written is not None and not any(self.resolve(side, page, href).problem for href in dict.fromkeys(written)):
            return []
        return [link for href in hrefs(text) if (link := self.resolve(side, page, href)).problem]

    def check_links(self) -> None:
        for page, old in sorted(self.readable.items()):
            text = self.head.text(page)
            if text is None:
                continue
            found = self.problems(self.head, page, text)
            if not found:
                continue
            before = self.base.text(old) if old else None
            had = {link.href for link in self.problems(self.base, old, before)} if before is not None else set()
            for link in found:
                if link.href in had:
                    self.preexisting += 1
                    continue
                moved = f" (the page moved from {old})" if old and old != page else ""
                self.error("links", page, link.problem + moved)

    # (d) Links into what the change removes.
    def check_inbound(self) -> None:
        removed = {old: new for old, new in self.removed_pages.items()}
        anchors: dict[str, set[str]] = {}
        for page, old in self.readable.items():
            if old != page:
                continue
            before, after = self.base.text(page), self.head.text(page)
            if before is None or after is None or before == after:
                continue
            gone = text_ids(before) - text_ids(after)
            if gone:
                anchors[page] = set(gone)
        if not removed and not anchors:
            return
        patterns, folders = [], []
        for old in removed:
            name = posixpath.basename(old)
            if name == "README.md":
                folder = posixpath.dirname(old)
                folders.append(folder)
                name = posixpath.basename(folder) + "/"
            patterns += [name, quote(name)]
        for gone in anchors.values():
            patterns += [f"#{anchor}" for anchor in gone] + [f"#{quote(anchor)}" for anchor in gone]
        candidates = self.git.grep(self.head.commit, patterns, VAULT.rstrip("/"))
        for folder in folders:
            candidates.update(self.head.under(folder))
        candidates = sorted(path for path in candidates if path.endswith(".md") and path not in self.changed_pages
                            and self.head.is_file(path))
        self.sizes.update(self.git.sizes([self.head.entries[path][2] for path in candidates
                                          if self.head.entries[path][2] not in self.sizes]))
        for page in [path for path in candidates if self.too_large(self.head, path)]:
            self.warning("inbound", page, f"is larger than the {PAGE_LIMIT:,} bytes the check reads, so its links into "
                         "what the change removes are not checked here; the site's build checks them")
        candidates = [path for path in candidates if not self.too_large(self.head, path)]
        self.head.read(candidates)
        for page in candidates:
            text = self.head.text(page)
            if text is None:
                continue
            if crowded(text):
                self.warning("inbound", page, f"has a paragraph longer than {RUN_LIMIT:,} characters or with more "
                             f"than {LINK_LIMIT:,} links, more than the check renders, so its links into what the "
                             "change removes are not checked here; the site's build checks them")
                continue
            written = written_destinations(text)
            if written is not None and not any(
                    (link := self.resolve(self.head, page, href)).target in removed and link.problem
                    or link.target in anchors and link.fragment in anchors[link.target] and link.problem
                    for href in dict.fromkeys(written)):
                continue
            for href in hrefs(text):
                link = self.resolve(self.head, page, href)
                if link.target in removed and link.problem:
                    new = removed[link.target]
                    listed = posixpath.dirname(link.target) == posixpath.dirname(page) and \
                        page.endswith("/README.md")
                    what = (f"moves to {new}" if new else "deletes") + (": its folder page still lists it"
                                                                        if listed else "")
                    self.error("inbound", page, f"links {quoted(href)} to {link.target}, which the change {what}",
                               pages=(page, link.target))
                elif link.target in anchors and link.fragment in anchors[link.target] and link.problem:
                    self.error("inbound", page, f"links {quoted(href)} to the anchor {quoted(link.fragment)} of "
                               f"{link.target}, "
                               "which the change removes", pages=(page, link.target))

    # (e) Annotation rows.
    def changed_rows(self) -> tuple[list[Row], list[Row]]:
        """The rows the change adds (at the head) and removes (at the base) in the links files it changes, once; a row
        that only moves within or between them, or from one layout to the other, is neither: the rows are paired by
        their text in one layout, then the rest by their canonical line in the legacy form (Row.canonical)."""
        if self._changed is None:
            added_files = {new for _l, _o, new in self.scope.links if new in self.head.link_files}
            removed_files = {old for _l, old, _n in self.scope.links if old in self.base.link_files}
            added = [row for row in self.head.rows if row.file in added_files]
            removed = [row for row in self.base.rows if row.file in removed_files]
            for key in (lambda row: (row.fragment, row.text), Row.canonical):
                added, removed = unpaired(added, removed, key)
            self._changed = added, removed
        return self._changed

    def fresh_retired(self) -> set[str]:
        """The ids a row of a new fragment of the move ledger retires, as a card or as a statement."""
        if self._fresh_retired is None:
            ledger = self.ledger()
            found = set()
            if ledger is not None:
                for row in ledger.rows:
                    if (ledger.fresh is None or row.path in ledger.fresh) and row.kind in ("card", "statement"):
                        found.add(row.article)
            self._fresh_retired = found
        return self._fresh_retired

    def check_rows(self) -> None:
        folder = VAULT.rstrip("/")
        # A head that holds no fragment comes before the cutover: its rows are in the combined files.
        legacy = not any(self.head.link_files.values())
        for _letter, _old, new in self.scope.links:
            if new and new.startswith(LINKS):
                if self.head.mode(new) == SYMLINK or self.head.through_link(new):
                    self.error("rows", new, "is a symbolic link: the sync and Autoform's reader refuse one")
                elif new == DEFAULTS:
                    template = self.head.template
                    if template is None:
                        self.error("rows", new, f"Autoform cannot use it, so it reads no row of {LINKS}")
                    else:
                        for key in ("kind", "status"):
                            if key in template:
                                self.error("rows", new, f"sets `{key}`, which lean-facts derives for each page from "
                                           "the Lean; remove it")
                        if checkout_defaults() != self.head.data(new):
                            self.warning("rows", new, "differs from this checkout's, whose defaults the credits are "
                                         "read with")
                elif fragments.is_legacy_link_file(new, folder):
                    if not legacy:
                        self.error("rows", new, "is a combined file of the legacy layout, which the cutover retired: "
                                   f"each row is the file {LINKS}<id[3:5]>/<id>.json, named by its article id "
                                   "(`python3 scripts/graph/fragments.py convert` replays a branch made before the "
                                   "cutover)")
                elif fragments.link_id(new, folder) is None:
                    self.error("rows", new, f"is no row's file: {LINKS} holds _defaults.json and each row as the file "
                               "<id[3:5]>/<id>.json, named by its article id (`python3 scripts/graph/fragments.py new "
                               "links PAGE` writes one)")
        added, removed = self.changed_rows()
        self.counted["rows"] += len(added) + len(removed)
        unreadable = [row for row in added if row.data is None]
        changed_files = {old for _l, old, _n in self.scope.links if old} if unreadable else set()
        base_bad = Counter(row.text for row in self.base.rows if row.file in changed_files and row.data is None)
        for row in unreadable:
            if base_bad[row.text]:
                base_bad[row.text] -= 1
                continue
            self.error("rows", row.where, ("holds" if row.fragment else "is a line that is") + " no JSON object: "
                       + quoted(row.text.strip()))
        for row in added:
            if row.data is not None and (problem := row.strict_problem()) is not None:
                self.error("rows", row.where, f"is no strict JSON: {problem}; the sync refuses it, and Autoform's "
                           "reader leaves a row with a key given twice out", (page,) if (page := self.head.page_of(row))
                           else ())
        ids_before = {key: len(rows) for key, rows in self.base.by_id.items()} if added else {}
        for row in added:
            data = row.data
            if data is None:
                continue
            page = self.head.page_of(row)
            pages = (page,) if page else ()
            if {"kind", "status"} & data.keys():
                self.error("rows", row.where, "carries `kind` or `status`, which lean-facts writes at build time; "
                           "a committed row never does", pages)
            article = data.get("id")
            if article is None:
                self.error("rows", row.where, "has no id: a row's file is named by its id, which "
                           "`python3 scripts/graph/fragments.py new links PAGE` gives a new row", pages)
            elif not isinstance(article, str) or not ARTICLE_ID.fullmatch(article):
                self.error("rows", row.where, f"has the id {article!r}, which is no article id (af_ and 24 hex "
                           "digits)", pages)
            elif len(self.head.by_id.get(article, ())) > 1 and ids_before.get(article, 0) < len(
                    self.head.by_id[article]):
                others = ", ".join(other.where for other in self.head.by_id[article] if other is not row)
                self.error("rows", row.where, f"has the id {article}, which {others} has too: an id names one "
                           "article", pages)
            elif row.fragment and article != fragments.link_id(row.file, folder):
                self.error("rows", row.where, f"has the id {article}: a row's file is named by its id, "
                           f"{fragments.link_path(article, folder)}", pages)
            if page is None:
                _, why = self.head.why(data)
                self.error("rows", row.where, f"is about no one page, so Autoform leaves it out: {why}")
            elif not self.head.is_file(page):
                self.error("rows", row.where, f"names {page}, which the head does not have", pages)
        # Each page the change adds, moves or names in a row it adds or removes has one row.
        pages = {page for page, old in self.changed_pages.items() if old != page}
        pages.update(page for row in added if (page := self.head.page_of(row)))
        pages.update(page for row in removed if (page := self.base.page_of(row)))
        for page in sorted(pages):
            if not self.head.is_file(page) or not is_page(page):
                continue
            count = len(self.head.by_page.get(page, ()))
            if count == 1 or count == len(self.base.by_page.get(page, ())) and self.base.is_file(page):
                continue
            if count == 0:
                self.error("rows", page, f"has no row in {LINKS}: lean-facts fails on a page without one")
            else:
                listed = ", ".join(row.where for row in self.head.by_page[page])
                self.error("rows", page, f"has {count} rows ({listed}): each page has one annotation")
        # A page the change removes takes its row with it, or the row moves with it.
        for old, new in sorted(self.removed_pages.items()):
            for row in self.head.by_page.get(old, ()):
                what = f"moves to {new}" if new else "deletes"
                self.error("rows", row.where, f"still names {old}, which the change {what}: a row moves with its "
                           "page, keeping its id", pages=(old,))
        # An article keeps its id: one of the base that the head lacks is retired by a row the change adds to the
        # ledger; a page that stays keeps its id.
        retired = self.fresh_retired() if removed else set()
        for row in removed:
            article = row.data.get("id") if row.data else None
            if not isinstance(article, str) or article in self.head.by_id or article in retired:
                continue
            page = self.base.page_of(row)
            if page and self.head.is_file(page) and (now := self.head.row_of(page)) is not None \
                    and isinstance(now.fields.get("id"), str):
                self.error("rows", now.where, f"gives {page} the id {now.fields['id']}, which was {article}: an "
                           "article keeps its id, or a new fragment of the move ledger retires it", pages=(page,))
                continue
            if page and page.endswith("/README.md") and not card_record(page, row.data) \
                    and not self.head.is_file(page) and not self.holds_pages(posixpath.dirname(page)) \
                    and self.rows_below(address(page)):
                self.warning("rows", row.where, f"the folder page {page} goes with its id {article} and no ledger "
                             "row: the card check accepts it only if the site keeps a route for the emptied folder",
                             pages=(page,))
                continue
            self.error("rows", row.where, f"the article {article} ({page or 'no page'}) is gone from the head, and no "
                       "row the change adds to the move ledger retires it", pages=(page,) if page else ())
        self.check_credits(added)

    def rows_below(self, where: str) -> bool:
        """Whether a row of the move ledger, published or new, leaves an address below the address *where*."""
        ledger = self.ledger()
        return ledger is not None and any(row.left.startswith(f"{where}/") for row in ledger.rows)

    def holds_pages(self, folder: str) -> bool:
        return any(is_page(path) and not path.endswith("/README.md") and self.head.is_file(path)
                   for path in self.head.under(folder))

    def credited_by(self, side: Side, names: set[str]) -> dict[str, list[tuple[Row, str]]]:
        """By declaration, among *names*, the rows of *side* that credit it (`credit`), hold it back (`held`) or list
        it among their duplicates (`duplicate`, sync_wiki.listed_duplicates)."""
        found: dict[str, list[tuple[Row, str]]] = {}
        if not names:
            return found
        for row in side.rows:
            # A Lean link and a held marker name their declaration as `"declaration": "<name>"`; a duplicates list
            # names its declarations in the row's text too.
            listed = '"duplicates"' in row.text
            if "declaration" not in row.text and not listed:
                continue
            named = {unescaped(text) for text in DECLARATION.findall(row.text)}
            if not listed and not named & names or row.data is None:
                continue
            owner, name = credit(row.data)
            if owner in ("atlas", "mathlib") and name in names:
                found.setdefault(name, []).append((row, "credit"))
            if (marker := held(row.data)) in names:
                found.setdefault(marker, []).append((row, "held"))
            duplicates = own_extension(row.data).get("duplicates") if listed else None
            for entry in sorted({entry for entry in duplicates if isinstance(entry, str)} & names) \
                    if isinstance(duplicates, list) else ():
                found.setdefault(entry, []).append((row, "duplicate"))
        return found

    def check_credits(self, added: list[Row]) -> None:
        names = set()
        for row in added:
            owner, name = credit(row.data)
            if owner in ("atlas", "mathlib") and name:
                names.add(name)
            if marker := held(row.data):
                names.add(marker)
        if not names:
            return
        now, before = self.credited_by(self.head, names), self.credited_by(self.base, names)
        mine = {id(row) for row in added}
        for name in sorted(names):
            rows = [(row, how) for row, how in now.get(name, []) if self.head.page_of(row)]
            credits = [row for row, how in rows if how == "credit"]
            holds = [row for row, how in rows if how == "held"]
            old = before.get(name, [])
            old_credits = sum(1 for _row, how in old if how == "credit")
            old_holds = sum(1 for _row, how in old if how == "held")
            if len(credits) > 1 and len(credits) > old_credits and any(id(row) in mine for row in credits):
                where = ", ".join(f"{self.head.page_of(row)} ({row.where})" for row in credits)
                self.error("rows", credits[-1].where, f"{len(credits)} rows credit {name}: {where}; two pages for one "
                           "declaration split its node, and lean-facts stops", tuple(self.head.page_of(row)
                                                                                    for row in credits))
            if credits and holds and (len(holds) > old_holds or len(credits) > old_credits) and \
                    any(id(row) in mine for row in credits + holds):
                self.error("rows", holds[-1].where, f"holds back {name}, which {credits[0].where} credits: the build "
                           "refuses a held declaration that another row credits",
                           tuple(self.head.page_of(row) for row in credits + holds))

    # (f) The move ledger.
    def ledger(self):
        """card_moves.check of the head's ledger against the base's, once: (errors, ledger), or None without one."""
        if self._ledger is None:
            try:
                files, problems = card_moves.read_revision(self.head.commit, self.git.root)
            except FileNotFoundError:
                self._ledger = ([f"{card_moves.FROZEN}: missing at the head"], None) \
                    if self.base.is_file(card_moves.FROZEN) else ([], None)
                return self._ledger[1]
            base, base_problems = card_moves.base_at(self.base.commit, self.git.root)
            live = card_moves.live_folders(self.git.root, self.head.commit)
            found, ledger = card_moves.check(files, base, live)
            self._ledger = (problems + base_problems + found, ledger, files)
        return self._ledger[1]

    def check_ledger(self) -> None:
        touched = bool(self.scope.ledger or self.removed_pages or self.scope.links
                       or any(old != page for page, old in self.changed_pages.items()))
        if not touched:
            return
        ledger = self.ledger()
        errors = self._ledger[0]
        if errors and self.base.is_file(card_moves.FROZEN):
            try:
                files, problems = card_moves.read_revision(self.base.commit, self.git.root)
                had = set(problems + card_moves.check(files, None, card_moves.live_folders(
                    self.git.root, self.base.commit))[0])
            except (FileNotFoundError, OSError, subprocess.CalledProcessError, UnicodeError):
                had = set()
            for message in errors:
                if message in had:
                    self.preexisting += 1
                else:
                    self.error("ledger", ledger_path(message), message, addressed(message))
        elif errors:
            for message in errors:
                self.error("ledger", ledger_path(message), message, addressed(message))
        if ledger is None:
            return
        fresh = [row for row in ledger.rows if ledger.fresh is None or row.path in ledger.fresh]
        self.counted["ledger_rows"] += len(fresh)
        chains = self.chain_problems(ledger, fresh)
        for message in chains:
            self.error("ledger", ledger_path(message), message, addressed(message))
        for level, message in reconcile(self, ledger, fresh):
            self.add(level, "cards", ledger_path(message), message, addressed(message))

    def article_index(self, side: Side) -> dict[str, str]:
        """By article id, the page cards.check_moves finds it at (`by_id`): the last row of each page, by page, then
        the last page of each id."""
        key = f"ids-{side.commit}"
        if key not in self.__dict__:
            found = {}
            side.rows
            for page, rows in side.by_page.items():
                # A plain row's id as its start says it (PLAIN_ROW), as read_rows indexes it: reading every row in
                # full, each fragment's in the legacy form, takes seconds.
                last = rows[-1]
                article = last.plain[1] if last.plain else last.fields.get("id")
                if isinstance(article, str):
                    found[article] = page
            self.__dict__[key] = found
        return self.__dict__[key]

    def chain_problems(self, ledger, fresh) -> list[str]:
        """cards.check_moves' checks of each chain of moves against the tree, over the head's tree and rows, for the
        chains a row the change adds is in, and of each retirement a row the change adds records."""
        head = self.head
        by_id = self.article_index(head)
        ids_at = {}

        def id_at(where: str) -> str | None:
            if where not in ids_at:
                found = None
                for page in (f"{ROADMAP}{where}.md", f"{ROADMAP}{where}/README.md"):
                    row = head.row_of(page) if head.is_file(page) else None
                    if row is not None:
                        found = row.fields.get("id")
                ids_at[where] = found
            return ids_at[where]

        head.rows
        cards = cards_of(head)
        card_ids = {row.fields.get("id") for row in cards.values()}
        errors: list[str] = []
        moved_by = {(row.kind, row.left): row.where for row in ledger.rows if row.kind in ("page", "folder")}
        wanted = {(row.kind, row.left) for row in fresh if row.kind in ("page", "folder")}
        wanted_ids = {row.article for row in fresh}
        for kind, chain in ledger.chains.items():
            for old in sorted(chain):
                if (kind, old) not in wanted and chain[old][1] not in wanted_ids:
                    continue
                here, other = page_at(kind, old), page_at("page" if kind == "folder" else "folder", old)
                if head.is_file(here):
                    errors.append(f"{moved_by.get((kind, old), card_moves.MOVES)}: the {kind} {old} moved but is "
                                  "still there")
                elif head.is_file(other) and id_at(old) != chain[old][1]:
                    errors.append(f"{moved_by.get((kind, old), card_moves.MOVES)}: {old} moved as a {kind}, and "
                                  f"another article's {'page' if kind == 'folder' else 'folder'} now holds the address")
                seen, (at, article) = {old}, chain[old]
                while at in chain:
                    if at in seen:
                        break
                    seen.add(at)
                    at, article = chain[at]
                else:
                    page = by_id.get(article)
                    live = address(page) if page and head.is_file(page) else None
                    if kind == "page" and not (article in ledger.statements and page is None):
                        if live is None or page.endswith("/README.md") or live != at:
                            errors.append(f"{card_moves.MOVES}: {old} ends at {at}, but {article} is "
                                          f"{live or 'no statement page'}")
                    if kind == "folder" and not (article in ledger.retired and page is None):
                        if live is None or not page.endswith("/README.md") or live != at:
                            errors.append(f"{card_moves.MOVES}: the folder {old} ends at {at}, but {article} is "
                                          f"{live or 'no folder page'}")
        for card_id, (replacement, folder) in sorted(ledger.retired.items()):
            if card_id not in wanted_ids:
                continue
            page = by_id.get(card_id)
            # A folder may stay a plain folder with its id once its card is retired; no card and no statement page
            # carries a retired id.
            if page is not None and head.is_file(page) and (not page.endswith("/README.md") or page in cards):
                errors.append(f"{card_moves.MOVES}: the retired card {card_id} is still the id of {address(page)}")
            occupant = id_at(folder)
            at, seen = replacement, {card_id}
            while at in ledger.retired and at not in seen:
                seen.add(at)
                at = ledger.retired[at][0]
            if at not in card_ids:
                if at not in ledger.statements and at not in ledger.living.get("page", set()):
                    errors.append(f"{card_moves.MOVES}: the retired card {card_id} is replaced by {at}, which is no "
                                  "card")
                at = None
            if occupant is None and (head.is_file(page_at("folder", folder)) or head.is_file(page_at("page", folder))):
                errors.append(f"{card_moves.MOVES}: the retired card {card_id}'s address {folder} is held by an "
                              "article with no id")
            elif occupant is not None and occupant not in (card_id, at):
                errors.append(f"{card_moves.MOVES}: the retired card {card_id}'s address {folder} is held by another "
                              "article")
        for statement, (replacement, last) in sorted(ledger.statements.items()):
            if statement not in wanted_ids:
                continue
            page = by_id.get(statement)
            if page is not None and head.is_file(page):
                errors.append(f"{card_moves.MOVES}: the retired statement {statement} is still the id of "
                              f"{address(page)}")
            at, seen = replacement, {statement}
            while (at in ledger.statements or at in ledger.retired) and at not in seen:
                seen.add(at)
                at = (ledger.statements if at in ledger.statements else ledger.retired)[at][0]
            target = by_id.get(at)
            if target is None or not head.is_file(target):
                errors.append(f"{card_moves.MOVES}: the retired statement {statement} is replaced by {at}, which is "
                              "no live page or folder")
            occupant = id_at(last)
            final = at if target is not None and head.is_file(target) else None
            if occupant is None and (head.is_file(page_at("page", last)) or head.is_file(page_at("folder", last))):
                errors.append(f"{card_moves.MOVES}: the retired statement {statement}'s address {last} is held by an "
                              "article with no id")
            elif occupant is not None and occupant != final:
                errors.append(f"{card_moves.MOVES}: the retired statement {statement}'s address {last} is held by "
                              "another article")
        return errors

    # Lean.
    def check_lean(self) -> None:
        files = [(old, new) for _letter, old, new in self.scope.lean]
        if not files:
            return
        from autoform_cli.lean import index_project

        def index(commit: str, paths: list[str]) -> tuple[dict, dict[str, list[str]]]:
            """The declarations of the Lean files *paths* at *commit*, each by name as (path, line, private, keyword,
            target): an alias's *target* is the declaration it names, as (path, line, keyword, name), when the index
            can tell which (SourceIndex.reached), else None; and the lines of each file."""
            entries = self.git.tree(commit, *paths) if paths else {}
            wanted = {path: entry[2] for path, entry in entries.items() if entry[0] in REGULAR and entry[1] == "blob"}
            data = self.git.blobs(list(wanted.values()))
            lines = {}
            with tempfile.TemporaryDirectory(prefix="atlas-check-pages-") as folder:
                root = Path(folder).resolve()
                for path, oid in wanted.items():
                    # Git's own paths, but a tree may still hold a `..` or an absolute one: never written outside.
                    parts = path.split("/")
                    if path.startswith("/") or any(part in ("", ".", "..") for part in parts) or "\0" in path:
                        continue
                    copy = root / path
                    if not copy.resolve().is_relative_to(root):
                        continue
                    copy.parent.mkdir(parents=True, exist_ok=True)
                    copy.write_bytes(data[oid])
                    lines[path] = data[oid].decode("utf-8", "replace").splitlines()
                source = index_project(root) if wanted else None
                found = source.declarations if source is not None else {}

                def where(declaration) -> str:
                    return (Path(os.path.relpath(declaration.path, root)).as_posix() if declaration.path.is_absolute()
                            else declaration.path.as_posix())

                declared = {}
                for name, declaration in found.items():
                    target = None
                    if getattr(declaration, "alias", None) is not None:
                        reached = alias_target(source, declaration)
                        target = (where(reached), reached.line, reached.keyword, reached.name) if reached else None
                    declared[name] = (where(declaration), declaration.line, declaration.private, declaration.keyword,
                                      target)
            return declared, lines

        before, before_lines = index(self.base.commit, [old for old, _ in files if old])
        after, after_lines = index(self.head.commit, [new for _, new in files if new])
        self.counted["modules"] += len({path for pair in files for path in pair if path})
        removed, edited = [], []
        # An alias the change's files hold whose target they do not: the head's files that name its target are read
        # with them, once, so that the index can follow it.
        unresolved = {name for name, entry in after.items() if entry[3] == "alias" and entry[4] is None
                      and name in before}
        if unresolved:
            heads = [new for _, new in files if new]
            words = sorted({word.rsplit(".", 1)[-1] for name in unresolved
                            for word in re.findall(r":=\s*([\w.'«»]+)", "\n".join(
                                after_lines[after[name][0]][after[name][1] - 1:after[name][1] + 2]))})
            others = sorted(path for path in self.git.grep(self.head.commit, words,
                                                           *(wiki.source_folder(library) for library in LIBRARIES))
                            if in_libraries(path) and path not in heads) if words else []
            if others:
                wider, wider_lines = index(self.head.commit, heads + others)
                for name in unresolved:
                    if name in wider and wider[name][4] is not None:
                        after[name] = wider[name]
                        after_lines.update({path: wider_lines[path] for path in (wider[name][0], wider[name][4][0])})
        for name, (new_path, new_line, private, _keyword, _target) in sorted(after.items()):
            # The page the next graph-sync batch writes from a docstring the change adds or edits fails the site's
            # check, or shows math as typed, as that batch's make warns or stops (docs/graph/maintaining.md, Graph-sync
            # batches): said here, at the Lean pull request that writes it.
            text = docstring(after_lines[new_path], new_line)
            if private or not text or "$" not in text:
                continue
            old = docstring(before_lines[before[name][0]], before[name][1]) if name in before else None
            if old == text:
                continue
            had = batch.math_findings(page_body(old)) if old and "$" in old else ([], [])
            for found, earlier, what in zip(batch.math_findings(page_body(text)), had, (
                    "has a math delimiter that does not pair, so the next graph-sync batch cannot write its page",
                    "has a math span that opens or closes on a space, which the page the next graph-sync batch writes "
                    "from it shows as typed")):
                left = Counter(earlier)
                for item in found:
                    if left[item]:
                        left[item] -= 1
                        continue
                    self.warning("lean", f"{new_path}:{new_line}", f"the docstring of {name} {what}: “{item}”; write "
                                 "`$G$ =`, not `$G = $`, and a `$` that is no delimiter in code")
        for name, (path, line, _private, keyword, _target) in sorted(before.items()):
            if name not in after:
                removed.append(name)
                continue
            new_path, new_line, _, new_keyword, target = after[name]
            new_name = name
            if new_keyword == "alias":
                if target is None:
                    # An alias the index cannot follow: what it now states cannot be told here.
                    continue
                # An alias states what it names: a declaration moved, its old name kept as an alias.
                new_path, new_line, new_keyword, new_name = target
                if new_path not in after_lines:
                    continue
            whole = not proposition(keyword, new_keyword)
            data = keyword in DATA or new_keyword in DATA
            old_statement = statement(before_lines[path], line, name, whole, data)
            new_statement = statement(after_lines[new_path], new_line, new_name, whole, data)
            old_doc, new_doc = docstring(before_lines[path], line), docstring(after_lines[new_path], new_line)
            what = [part for part, changed in (("statement", not same_statement(old_statement, new_statement)),
                                               ("docstring", old_doc != new_doc)) if changed]
            if what:
                edited.append((name, what, f"{new_path}:{new_line}"))
        names = set(removed) | {name for name, _, _ in edited}
        if not names:
            return
        credited = self.credited_by(self.base, names)
        for name in list(removed):
            if name in credited:
                continue
            removed.remove(name)
        if removed:
            # A name the change's files no longer declare may be declared in another file of the head. All the files that
            # hold its word are read together, the change's own too: private copies in several of them declare nothing.
            short = {name.rsplit(".", 1)[-1].strip("«»") for name in removed}
            holding = sorted(path for path in self.git.grep(self.head.commit, sorted(short),
                                                            *(wiki.source_folder(library) for library in LIBRARIES))
                             if in_libraries(path))
            if holding:
                declared, _ = index(self.head.commit, holding)
                removed = [name for name in removed if name not in declared]
        now = self.credited_by(self.head, set(removed))
        for name in removed:
            path = before[name][0]
            for row, how in now.get(name, []):
                page = self.head.page_of(row)
                if how == "credit":
                    self.error("lean", row.where, f"credits {name}, which the change removes or renames ({path}): "
                               "relink the row to its successor, keeping its id", pages=(page,) if page else ())
                else:
                    what = "holds back" if how == "held" else "lists as a duplicate"
                    entry = "held marker" if how == "held" else "duplicates entry"
                    self.error("lean", row.where, f"{what} {name}, which the change removes or renames ({path}): "
                               f"update or remove the {entry} in the same pull request; one that names a declaration "
                               "the Lean lacks stops every graph-sync batch", pages=(page,) if page else ())
        fed_at_head = {self.head.page_of(r)
                       for rows in self.credited_by(self.head, {n for n, w, _ in edited if w == ["docstring"]}).values()
                       for r, how in rows if how == "credit" and own_extension(r.data).get("from") == "docstring"}
        for name, what, where in edited:
            for row, how in credited.get(name, []):
                page = self.base.page_of(row)
                if how != "credit" or not page:
                    continue
                if page in self.changed_pages or page in self.removed_pages:
                    continue
                if what == ["docstring"] and own_extension(row.data).get("from") != "docstring" \
                        and page not in fed_at_head:
                    # A page linked by hand, at the base and the head, does not render its declaration's docstring:
                    # an edit of the docstring alone cannot leave the page stating something else.
                    continue
                self.warning("lean", page, f"linked page not updated: it credits {name}, whose "
                             f"{' and '.join(what)} the change edits ({where}); check that the page still states "
                             "what the declaration states; if not, fix it as docs/contributing/working.md's "
                             "\"Say how a pull request touches the graph\" says", pages=(page,))

    # Warnings about folders and cards.
    def placed_folders(self) -> set[str]:
        """The folder names the head's taxonomy gives its placements (their `folder`), read in either layout
        (fragments.read_taxonomy); none when it has no taxonomy, or one that cannot be read."""
        try:
            taxonomy = fragments.read_taxonomy(fragments.Revision(self.head.commit, self.git.root), VAULT.rstrip("/"))
        except (ValueError, RecursionError):
            return set()
        placements = taxonomy.get("placements") if isinstance(taxonomy, dict) else None
        return {value["folder"] for value in placements.values() if isinstance(value, dict)
                and isinstance(value.get("folder"), str)} if isinstance(placements, dict) else set()

    def check_folders(self) -> None:
        listed_cache: dict[str, set[str]] = {}

        def listed(readme: str) -> set[str]:
            if readme not in listed_cache:
                text = self.head.text(readme)
                if text is None:
                    listed_cache[readme] = set()
                else:
                    with tempfile.TemporaryDirectory(prefix="atlas-check-pages-") as folder:
                        copy = Path(folder) / "README.md"
                        copy.write_text(text, encoding="utf-8")
                        listed_cache[readme] = {unquote(link) for link in sync.listed_links(copy)}
                    # A folder split into parts lists each part by the heading that links it, "## [Part N of M]
                    # (part-NN/README.md)", as the sync writes it (sync_wiki.PART_HEADING; none in code or a comment).
                    listed_cache[readme] |= {heading.group(2) for block in sync.blocks(text)
                                             if (heading := sync.PART_HEADING.match(block))}
            return listed_cache[readme]

        placed = None
        for page, old in sorted(self.changed_pages.items()):
            if old == page or not self.head.is_file(page) or page == ROADMAP + "README.md":
                continue
            folder = posixpath.dirname(page)
            if page.endswith("/README.md"):
                if self.base.is_dir(folder) and self.base.is_file(page):
                    continue
                parent = posixpath.dirname(folder)
                item, name = posixpath.basename(folder) + "/README.md", posixpath.basename(folder)
                readme = f"{parent}/README.md"
                title = page_title(self.head.text(page) or "")
                if not PART.fullmatch(name):
                    if placed is None:
                        placed = self.placed_folders()
                    named = name in placed
                    if not name.isascii():
                        self.warning("folders", page, f"its folder's name {name!r} holds characters that are not "
                                     "ASCII, which no slug the tools write does")
                    if len(name) > SLUG_LIMIT and not named:
                        self.warning("folders", page, f"its folder's name has {len(name)} characters, more than the "
                                     f"{SLUG_LIMIT} of a title's slug, and no placement names it")
                    # A folder named as its title's slug would be but for slugify's cut or the letters it drops,
                    # which the tools name otherwise; a name chosen apart from the title is an editor's.
                    if title and not named and name != slugify(title):
                        folded = unicodedata.normalize("NFKD", title).encode("ascii", "ignore").decode()
                        uncut = {slugify(title, limit=10**6): "the cut at 48 characters"}
                        if not title.isascii():
                            uncut[slugify(folded)] = uncut[slugify(folded, limit=10**6)] = \
                                "the letters that are not ASCII, which it drops"
                        if name in uncut:
                            self.warning("folders", page, f"its folder {name!r} is its title's slug but for "
                                         f"{uncut[name]}: generate_wiki.slugify names the topic {slugify(title)!r}; "
                                         "rename the folder, or name it with a placement's \"folder\"")
            else:
                item, readme = posixpath.basename(page), f"{folder}/README.md"
            if not self.head.is_file(readme):
                self.warning("listing", page, f"its folder has no folder page {readme}, so the site cannot reach it")
            elif item not in listed(readme):
                self.warning("listing", page, f"{readme} does not list it, so the site leaves it out of its chapter "
                             "(a statement shows only under \"Other statements\")", pages=(page, readme))
        self.check_cards()

    def check_cards(self) -> None:
        """The card rules that need no build (docs/graph/cards.md), on each card the change touches; a warning the base's
        version of the card already raised is left out, as every check leaves out what the base had."""
        folders = set()
        for path in [*self.changed_pages, *self.removed_pages]:
            # The folder of each changed page, and each folder above it: a card is touched by a folder put in it.
            folder = posixpath.dirname(path)
            while folder.startswith(ROADMAP) and folder not in folders:
                folders.add(folder)
                folder = posixpath.dirname(folder)
        for row in self.changed_rows()[0] if self.scope.links else ():
            if (page := self.head.page_of(row)) and page.endswith("/README.md"):
                folders.add(posixpath.dirname(page))
        for folder in sorted(folders):
            found = card_warnings(self.head, folder)
            if not found:
                continue
            left = Counter(card_warnings(self.base, folder))
            for message in found:
                if left[message]:
                    left[message] -= 1
                    self.preexisting += 1
                    continue
                self.warning("cards", f"{folder}/README.md", message)

    def check_paths(self) -> None:
        for _letter, old, new in self.scope.unsafe:
            for path in sorted({path for path in (old, new) if path and not safe(path)}):
                self.error("paths", path, "has a `..`, `.` or empty part, or is absolute: no checkout writes it, and "
                           "the check reads nothing of it")

    def run(self) -> None:
        self.check_paths()
        steps = [self.check_published, self.check_math, self.check_links, self.check_inbound]
        if self.scope.links or self.removed_pages or self.scope.ledger or any(
                old != page for page, old in self.changed_pages.items()):
            steps.append(self.check_rows)
        steps += [self.check_ledger, self.check_lean, self.check_folders]
        for step in steps:
            try:
                step()
            except GitError:
                raise
            except Exception as error:  # noqa: BLE001 - said, and the check exits 2: a failed step proves nothing
                self.error("internal", VAULT, f"{step.__name__} could not run: {type(error).__name__}: "
                           f"{quoted(str(error))}")


def addressed(message: str) -> tuple[str, ...]:
    """The pages a message of the ledger's checks names by address (a path below roadmap/ without `.md`), as page
    and folder page, for --files to keep it by."""
    found = []
    for word in re.findall(r"[^\s,;:()'\"]+", message):
        if "/" in word and not word.startswith(("scripts/", "card-moves")) and ".." not in word.split("/"):
            word = word.rstrip(".")
            found += [page_at("page", word), page_at("folder", word)]
    return tuple(found)


def ledger_path(message: str) -> str:
    """The ledger file a message of the ledger's checks names first."""
    match = re.match(r"(scripts/card-moves\.d/[^:]+|card-moves\.jsonl)", message)
    if not match:
        return card_moves.FROZEN
    return card_moves.FROZEN if match.group(1) == card_moves.MOVES else match.group(1)


def page_title(text: str) -> str | None:
    """A page's first level-1 heading outside its front matter and code fences."""
    _fields, body = sync.split_frontmatter(text)
    fenced = False
    for line in body.splitlines():
        if re.match(r" {0,3}(```|~~~)", line):
            fenced = not fenced
        elif not fenced and (match := re.match(r"# +(.+?)\s*#*\s*$", line)):
            return match.group(1)
    return None


def page_body(docstring_text: str) -> str:
    """The body of the page the generator writes from a docstring, as far as math goes (generate_wiki's targets): its
    display formulas set apart as blocks of their own, a line that would open a heading escaped, and the text made
    safe for the site's Markdown (generate_wiki.safe_math_markdown)."""
    body = "\n".join("\\" + row if row.lstrip().startswith("#") else row
                     for row in DISPLAY_MATH.sub(r"\n\n\1\n\n", docstring_text).strip().splitlines())
    return wiki.safe_math_markdown(body)


def docstring(lines: list[str], line: int) -> str | None:
    """The docstring of the declaration on *line* (from 1) of a Lean file (generate_wiki.docstring_before)."""
    return wiki.docstring_before(lines, line - 1) if 0 < line <= len(lines) else None


# The keywords of a declaration whose value is a proof, which states nothing: its statement is its type.
PROOFS = frozenset({"theorem", "lemma", "theorem_wanted", "lemma_wanted"})
# A line at column 0 that starts a new command, which ends the declaration above it: an attribute, a docstring, a
# `#` command, or a command's keyword or modifier. Any other line at column 0, a constructor's `|` arm, a `where` of
# helpers, `termination_by`, `decreasing_by` or `deriving` say, belongs to the declaration, as do blank lines.
COMMAND = re.compile(
    r"(?:@\[|/--|/-!|#[A-Za-z_]|deriving\s+instance\b|"
    r"(?:private|protected|public|noncomputable|partial|unsafe|nonrec|scoped|local|theorem|lemma|def|abbrev|instance"
    r"|structure|class|inductive|coinductive|opaque|axiom|example|alias|mutual|end|namespace|section|open|export"
    r"|import|module|meta|variable|universe|set_option|omit|include|attribute|unseal|seal|macro|macro_rules|syntax"
    r"|notation\d?|infix|infixl|infixr|prefix|postfix|elab|elab_rules|declare_syntax_cat|initialize|builtin_initialize"
    r"|add_decl_doc|initialize_simps_projections|register_[A-Za-z_]+|simproc|dsimproc|irreducible_def|library_note"
    r"|assert_not_exists|suppress_compilation|run_cmd|run_elab|run_meta|unif_hint|grind_pattern|[A-Za-z]+_wanted)"
    r"(?![\w'!?])|compile_inductive%)")
# A proof inside a declaration's text: a tactic block, and the termination proof of a recursive definition.
PROOF = re.compile(r"(?<![\w'!?.])(?:by|decreasing_by|termination_by)(?![\w'!?])")
# Where a definition's value ends, outside brackets: its helpers, or its termination proof.
VALUE_END = re.compile(r"(?<![\w'!?.])(?:where|termination_by|decreasing_by)(?![\w'!?])")
# A field of a structure instance in braces, starting a line: `name :=`.
FIELD = re.compile(r"[ \t]*[\w.'«»]+[ \t]*:=")
# The keywords of a declaration whose value is data, which a tactic may build: their values are compared, tactics
# and all, but for the proofs in brackets and fields in them.
DATA = frozenset({"def", "abbrev"})
OPENING, CLOSING = "([{⟨⦃⟦", ")]}⟩⦄⟧"
# A token of a declaration's text, for a comparison up to namespace qualification: a name, dots and all, or one
# other character.
TOKEN = re.compile(r"«[^»]*»(?:\.[\w'!?«»]+)*|[^\W\d][\w'!?.]*|\S")
# How many lines of a declaration the check reads, at most.
DECLARATION_LINES = 3000


def proposition(keyword: str, new_keyword: str) -> bool:
    """Whether a declaration of *keyword* at the base and *new_keyword* at the head states its type alone: a theorem's
    value is its proof, and a wanted declaration that the change gives a value had none to compare (a `def_wanted`
    made a `def` states the type it was wanted with). Any other declaration (a def, an abbrev, an instance, an
    opaque, a structure, a class, an inductive) states its value, fields or constructors too, but for the proofs in
    them (without_proofs)."""
    return keyword in PROOFS or new_keyword in PROOFS or (keyword.endswith("_wanted") and keyword != new_keyword)


def declaration_rows(lines: list[str], line: int) -> list[str]:
    """The lines of the declaration on *line* (from 1) of a Lean file, comments dropped: from its line to the next line
    at column 0 that starts a command (COMMAND), outside a comment, blank lines, `|` arms and `where` blocks at column
    0 included; at most DECLARATION_LINES."""
    rows, depth = [], 0
    for number in range(line - 1, min(len(lines), line - 1 + DECLARATION_LINES)):
        row = lines[number]
        if number >= line and depth == 0 and row[:1] not in ("", " ", "\t") and COMMAND.match(row):
            break
        kept, at = [], 0
        while at < len(row):
            if depth == 0 and row.startswith("--", at):
                break
            if row.startswith("/-", at):
                depth, at = depth + 1, at + 2
                continue
            if depth and row.startswith("-/", at):
                depth, at = depth - 1, at + 2
                continue
            if depth == 0:
                kept.append(row[at])
            at += 1
        rows.append("".join(kept))
    return rows


def proof_end(text: str, start: int, enclosed: bool, indent: int, braced: bool = False) -> int:
    """Where a proof starting at *start* in a declaration's *text* ends: at the bracket that closes the one it sits in,
    at a `,` in that bracket (*enclosed*: it sits in one), at the next line, outside the brackets the proof opens,
    that is no more indented than the line it starts on (*indent*), blank lines aside, or, in a structure instance's
    braces (*braced*), at a line that starts the next field (`name :=`), however indented."""
    depth, at = 0, start
    while at < len(text):
        char = text[at]
        if char in OPENING:
            depth += 1
        elif char in CLOSING:
            if depth == 0:
                return at
            depth -= 1
        elif char == "," and depth == 0 and enclosed:
            return at
        elif char == "\n" and depth == 0:
            following = text.find("\n", at + 1)
            row = text[at + 1:following if following >= 0 else len(text)]
            if row.strip() and (len(row) - len(row.lstrip()) <= indent or braced and FIELD.match(row)):
                return at
        at += 1
    return at


def value_span(text: str) -> tuple[int, int] | None:
    """Where the value of the definition whose *text* follows its name lies: from its `:=`, or its first `|` arm at
    the start of a line, outside brackets, to its `where` or termination proof outside them; None when no value
    comes before a `where`, as when fields give it."""
    depth, at, begin = 0, 0, None
    while at < len(text):
        char = text[at]
        if char in OPENING:
            depth += 1
        elif char in CLOSING:
            depth = max(0, depth - 1)
        elif depth == 0 and begin is None:
            if text.startswith(":=", at):
                begin = at + 2
            elif char == "|" and not text[text.rfind("\n", 0, at) + 1:at].strip():
                begin = at
            elif VALUE_END.match(text, at):
                return None
        elif depth == 0 and VALUE_END.match(text, at):
            return begin, at
        at += 1
    return (begin, len(text)) if begin is not None else None


def without_proofs(text: str, data: bool = False) -> str:
    """A declaration's *text* with each proof in it (PROOF: a `by` block, `decreasing_by`, `termination_by`) replaced
    by `by _`, so that a new proof of a field or of a term is no restatement (proof_end). For a definition of *data*
    (DATA), a `by` outside brackets in its value (value_span) builds the value and is kept: `def n : ℕ := by exact 3`
    states 3; the proofs in its brackets and fields are not."""
    span = value_span(text) if data else None
    out, at, opened = [], 0, []
    while at < len(text):
        char = text[at]
        if char in OPENING:
            opened.append(char)
        elif char in CLOSING:
            if opened:
                opened.pop()
        elif (found := PROOF.match(text, at)) is not None and not (
                span and span[0] <= at < span[1] and not opened and found.group() == "by"):
            line_start = text.rfind("\n", 0, at) + 1
            row = text[line_start:at]
            indent = len(row) - len(row.lstrip())
            out.append(" by _ ")
            at = proof_end(text, found.end(), bool(opened), indent, bool(opened) and opened[-1] == "{")
            continue
        out.append(char)
        at += 1
    return "".join(out)


def card_warnings(side: Side, folder: str) -> list[str]:
    """What the card rules that need no build (docs/graph/cards.md) say of the card *folder* at *side*: nothing when it is
    no card there (its folder page's row carries no card record)."""
    readme = f"{folder}/README.md"
    row = side.row_of(readme) if side.is_file(readme) else None
    record = card_record(readme, row.data if row else None)
    if record is None:
        return []
    found = []
    pages = side.pages_in(folder)
    if not 1 <= len(pages) <= CARD_LIMIT:
        found.append(f"the card holds {len(pages)} statement pages; a card holds 1 to {CARD_LIMIT}")
    # Each item a message names on its own, so that a warning the base already gave hides no new one (check_cards).
    inner = sorted({path[len(folder) + 1:].split("/", 1)[0] for path in side.under(folder)
                    if is_page(path) and "/" in path[len(folder) + 1:]})
    for name in inner:
        found.append(f"the card holds the folder {folder}/{name}; a card holds only statement pages")
    ids = {side.row_of(page).fields.get("id"): page for page in pages if side.row_of(page)}
    main = record.get("main_article_id")
    if main not in ids:
        found.append(f"the card's main statement {quoted(main) if isinstance(main, str) else repr(main)} is no page "
                     "of its folder")
    text = side.text(readme) or ""
    sections = re.split(r"(?m)^## +", text)
    statements = next((section for section in sections[1:] if section.split("\n", 1)[0].strip().casefold()
                       == "statements"), None)
    if statements is None:
        found.append("the card has no `## Statements` section listing its pages")
    else:
        # Each item read as the sync reads one (masked_item, ITEM_LABEL), so that a bracket in a code span or a formula
        # of its label, which the site reads before the link, an escaped one, or a matched pair ends no link's text.
        linked = [posixpath.normpath(posixpath.join(folder, unquote(line[match.start(1):match.end(1)])))
                  for line in statements.split("\n")
                  if (match := re.match(rf"- \[{sync.ITEM_LABEL}\]\(([^()\s#]+\.md)\)", sync.masked_item(line)))]
        counts = Counter(linked)
        for page in sorted(set(pages) - set(counts)):
            found.append(f"the card's `## Statements` does not list {posixpath.basename(page)}")
        for page, count in sorted(counts.items()):
            if count > 1:
                found.append(f"the card's `## Statements` lists {posixpath.basename(page)} {count} times")
            if page not in pages:
                found.append(f"the card's `## Statements` lists {quoted(posixpath.relpath(page, folder))}, which is "
                             "no statement page of the card")
        if set(counts) == set(pages) and main in ids and linked and linked[0] != ids[main]:
            found.append("the card's `## Statements` does not start with its main statement")
    for section in sections[1:]:
        if section.split("\n", 1)[0].strip().casefold() in CARD_FORBIDDEN:
            found.append(f"the card has a `## {section.split(chr(10), 1)[0].strip()}` section, which a card never "
                         "carries")
    return found


def statement(lines: list[str], line: int, name: str = "", whole: bool = False, data: bool = False) -> str:
    """What the declaration on *line* (from 1) of a Lean file states, for a comparison (declaration_rows): its text
    after its *name*, comments dropped and spaces collapsed, whatever its keyword and modifiers, up to its value
    (`:=`), its `where` or its first constructor, or, when *whole*, its whole text, value, fields and constructors
    included, but for the proofs in it (without_proofs)."""
    if not 0 < line <= len(lines):
        return ""
    text = "\n".join(declaration_rows(lines, line))
    short = name.rsplit(".", 1)[-1].strip("«»")
    # The name as the declaration writes it, with or without some of its namespaces (`theorem Foo.bar`).
    if short and (found := re.search(rf"(?<![\w.'«])(?:«?[\w']+»?\.)*«?{re.escape(short)}»?(?![\w'»])", text)):
        text = text[found.end():]
    if whole:
        text = without_proofs(text, data)
    else:
        text = text[:min((match.start() for match in (re.search(r":=", text), re.search(r"\bwhere\b", text),
                                                       re.search(r"\n\s*\|", text)) if match), default=len(text))]
    return " ".join(text.split())


def alias_target(source, declaration):
    """The declaration an alias names, through any chain, or None: SourceIndex.reached, which knows it when the
    target is above the alias in its file, else the first of the alias's candidate names that the index declares
    once, as Lean takes the first it can see, here assuming the file that declares it is imported. What Lean does
    not see there does not count: a declaration below the alias, and a private or wanted one of another file."""
    for _ in range(20):
        if declaration.alias is None:
            return declaration
        reached = source.reached(declaration)
        if reached is not None:
            return reached
        for candidate in declaration.alias.candidates:
            found = [item for item in source.occurrences(candidate)
                     if (item.line < declaration.line if item.path == declaration.path
                         else not (item.private or item.keyword.endswith("_wanted")))]
            if len(found) > 1:
                return None
            if found:
                declaration = found[0]
                break
        else:
            return None
    return None


def same_statement(one: str, two: str) -> bool:
    """Whether two statements (statement) are one: equal token for token, but where one names `X.c` (or `_root_.c`)
    and the other `c`, X a namespace (named), as when a change spells a name it already used with its namespace,
    and where one gives a proof as an argument, `(by _)` once without_proofs has dropped it, and the other another
    argument, a name or a bracket, with any projections (`(h.mp p.2).2`), as when a change writes a tactic proof as
    a term."""
    if one == two:
        return True
    first, second = TOKEN.findall(one), TOKEN.findall(two)

    def proof(tokens: list[str], at: int) -> bool:
        return tokens[at:at + 4] == ["(", "by", "_", ")"]

    def argument(tokens: list[str], at: int) -> int | None:
        """Where the argument starting at *at* ends: a name, or a bracket, then any projections."""
        if at >= len(tokens):
            return None
        if tokens[at] in OPENING:
            depth = 0
            for end in range(at, len(tokens)):
                depth += tokens[end] in OPENING
                depth -= tokens[end] in CLOSING
                if depth == 0:
                    at = end + 1
                    break
            else:
                return None
        elif re.match(r"[^\W\d]|«", tokens[at]):
            at += 1
        else:
            return None
        while at + 1 < len(tokens) and tokens[at] == "." and re.match(r"\w", tokens[at + 1]):
            at += 2
        return at

    def named(left: str, right: str) -> bool:
        """Whether two names are one up to namespaces: equal, or one the other with namespaces before it, `_root_`
        or names that start with a capital letter, as namespaces do (`y.x` is a projection of `y`, not `x`)."""
        if left == right:
            return True
        longer, shorter = (left, right) if len(left) > len(right) else (right, left)
        if not longer.endswith("." + shorter):
            return False
        prefix = longer[:-len(shorter) - 1].split(".")
        return all(part == "_root_" or part.lstrip("«")[:1].isupper() for part in prefix)

    at, other = 0, 0
    while at < len(first) and other < len(second):
        if proof(first, at) and not proof(second, other) and (end := argument(second, other)) is not None:
            at, other = at + 4, end
        elif proof(second, other) and not proof(first, at) and (end := argument(first, at)) is not None:
            at, other = end, other + 4
        elif named(first[at], second[other]):
            at, other = at + 1, other + 1
        else:
            return False
    return at == len(first) and other == len(second)


def reconcile(check: Check, ledger, fresh) -> list[tuple[str, str]]:
    """cards.reconcile, mirrored over the base's and the head's Git trees and rows rather than the checkout's files:
    every change of address or identity since the base against the rows the change adds to the move ledger. An
    article of the base is found at the head by its `id`; one without an `id` by its address; else by its declaration
    when exactly one page credits it on each side; else by Git's rename of its file. The rows added are replayed in
    order over the base's addresses; afterwards every article stands where the rows leave it and keeps its `id`, or is
    a statement or card the rows retire, an address that changed hands is held by a retired card's or statement's
    final replacement, every card of the base that is no card any more is retired, and a new article takes an id no
    article ever had. Only the articles the change can touch are compared: those of the pages it adds, removes or
    moves, of the rows it changes, of the addresses and ids its ledger rows name, and of every page crediting a
    declaration one of those credits; every other article is the same on both sides. Where cards.reconcile asks the
    site hook whether a route keeps an emptied folder's old address, this check warns instead."""
    base, head = check.base, check.head
    statements, retired = ledger.statements, ledger.retired
    messages: list[tuple[str, str]] = []

    def error(text: str) -> None:
        messages.append(("error", text))

    class Article:
        """An article as cards.articles reads one: its kind, address, id, declaration and whether it is a card."""

        def __init__(self, kind: str, where: str, article_id: str | None, name: str | None, card: bool) -> None:
            self.kind, self.address, self.id, self.name, self.card = kind, where, article_id, name, card

    cache: dict[tuple[str, str], Article | None] = {}

    def article(side: Side, page: str) -> Article | None:
        key = (side.commit, page)
        if key not in cache:
            row = side.row_of(page)
            found = None
            if row is not None and (side is base or side.is_file(page)):
                kind = "folder" if page.endswith("/README.md") else "page"
                article_id = row.fields.get("id")
                found = Article(kind, address(page), article_id if isinstance(article_id, str) else None,
                                credit(row.data)[1] if kind == "page" and credit(row.data)[0] in ("atlas", "mathlib")
                                else None, card_record(page, row.data) is not None)
            cache[key] = found
        return cache[key]

    # The pages whose articles the change can touch.
    added, removed_rows = check.changed_rows()
    touched = set(check.changed_pages) | set(check.removed_pages)
    touched.update(page for row in added if (page := head.page_of(row)))
    touched.update(page for row in removed_rows if (page := base.page_of(row)))
    for row in fresh:
        for where in row.addresses:
            touched.update((page_at("page", where), page_at("folder", where)))
    base_ids, head_ids = check.article_index(base), check.article_index(head)
    for row in fresh:
        for article_id in (row.article, row.fields.get("replaced_by")):
            touched.update(page for page in (base_ids.get(article_id), head_ids.get(article_id)) if page)
    for page in list(touched):
        for side, ids in ((base, head_ids), (head, base_ids)):
            found = article(side, page)
            if found and found.id and (other := ids.get(found.id)):
                touched.add(other)
    names = {found.name for page in touched for side in (base, head) if (found := article(side, page)) and found.name}
    for side in (base, head):
        for rows in check.credited_by(side, names).values():
            touched.update(page for row, how in rows if how == "credit" and (page := side.page_of(row)))
    touched = {page for page in touched if is_page(page)}
    old_articles = [found for page in sorted(touched) if (found := article(base, page))]
    new_articles = [found for page in sorted(touched) if (found := article(head, page))]
    new_by_id = {found.id: found for found in new_articles if found.id}
    new_at = {(found.kind, found.address): found for found in new_articles}

    def head_article(kind: str, where: str) -> Article | None:
        return new_at.get((kind, where)) or article(head, page_at(kind, where))

    for found in new_articles:
        if found.kind == "page" and head.is_file(page_at("folder", found.address)):
            error(f"{card_moves.MOVES}: {found.address} is both a page and a folder; an address has one article")

    def unique(found: list[Article]) -> dict[str, Article]:
        counts = Counter(item.name for item in found if item.name)
        return {item.name: item for item in found if item.name and counts[item.name] == 1}

    old_names, new_names = unique(old_articles), unique(new_articles)
    match: dict[int, Article] = {}
    claimed: dict[int, Article] = {}

    def claim(old: Article, new: Article, how: str) -> None:
        if id(new) in claimed and claimed[id(new)] is not old:
            error(f"{card_moves.MOVES}: {claimed[id(new)].address} and {old.address} both became {new.address} "
                  f"({how}); two articles stay two")
        elif id(old) in match and match[id(old)] is not new:
            error(f"{card_moves.MOVES}: {old.address} became both {match[id(old)].address} and {new.address} ({how})")
        else:
            match[id(old)], claimed[id(new)] = new, old

    for old in old_articles:
        if old.id and old.id in new_by_id:
            new = new_by_id[old.id]
            if new.kind != old.kind:
                error(f"{card_moves.MOVES}: {old.id} was the {old.kind} {old.address} and is now the {new.kind} "
                      f"{new.address}")
            else:
                claim(old, new, "its id")
    for old in old_articles:
        new = new_at.get((old.kind, old.address))
        if old.id is None and id(old) not in match and new is not None and id(new) not in claimed:
            claim(old, new, "its address")
    for old in old_articles:
        if old.name in old_names and old.name in new_names:
            new = new_names[old.name]
            if old.id and new.id and old.id != new.id:
                error(f"{card_moves.MOVES}: {old.address} credited {old.name} as {old.id}; {new.address} credits it as "
                      f"{new.id}; an article keeps its id")
            elif match.get(id(old)) is not new:
                claim(old, new, f"its declaration {old.name}")
    renamed = {old[len(ROADMAP):]: new[len(ROADMAP):] for letter, old, new in check.scope.pages
               if letter == "R" and old and new}
    for old in old_articles:
        if id(old) in match or (old.id and old.id in new_by_id) or (old.name in old_names and old.name in new_names):
            continue
        if old.kind == "page" and old.id in statements:
            continue
        target = renamed.get(f"{old.address}.md" if old.kind == "page" else f"{old.address}/README.md")
        if target is not None:
            path = ROADMAP + target
            new = new_at.get(("folder" if path.endswith("/README.md") else "page", address(path)))
            if new is not None and id(new) not in claimed:
                claim(old, new, "Git's rename")

    where = {id(old): (old.kind, old.address) for old in old_articles}
    owner = {(old.kind, old.address): old for old in old_articles}
    assigned: dict[int, str] = {}
    published_rows = []
    try:
        base_files, _ = card_moves.read_revision(base.commit, check.git.root)
    except (FileNotFoundError, OSError, subprocess.CalledProcessError, UnicodeError):
        base_files = []
    for _path, data in base_files:
        for line in data.decode("utf-8", "replace").splitlines():
            try:
                value = json.loads(line) if line.strip() else None
            except ValueError:
                continue
            if isinstance(value, dict):
                published_rows.append(value)
    used = set(base_ids) | {old.id for old in old_articles if old.id} | set(retired) | set(statements) | {
        row["article_id"] for row in published_rows if "article_id" in row}
    retiring: set[int] = set()
    by_base_id = {old.id: old for old in old_articles if old.id}
    for entry in fresh:
        row, at, more = entry.fields, entry.where, ledger.hint(entry)
        if entry.kind in ("page", "folder"):
            kind = entry.kind
            old_address, new_address, article_id = row[kind], row["to"], row["article_id"]
            moving = owner.get((kind, old_address))
            if moving is None:
                error(f"{at}: no {kind} is at {old_address} when this row moves it{more}")
                continue
            current = moving.id or assigned.get(id(moving))
            if current is None:
                if article_id in used:
                    error(f"{at}: {old_address} had no id, and {article_id} is another article's{more}")
                    continue
                assigned[id(moving)] = article_id
                used.add(article_id)
            elif current != article_id:
                error(f"{at}: {old_address} is {current}, not {article_id}{more}")
                continue
            del owner[(kind, old_address)]
            if ("page", new_address) in owner or ("folder", new_address) in owner:
                error(f"{at}: {new_address} already holds another article{more}")
            owner[(kind, new_address)] = moving
            where[id(moving)] = (kind, new_address)
        elif entry.kind == "card":
            card = by_base_id.get(row["card"])
            if card is None or not card.card:
                error(f"{at}: {row['card']} was no card at the base commit{more}")
                continue
            if where[id(card)] != ("folder", row["folder"]):
                error(f"{at}: the card {row['card']} is at {where[id(card)][1]}, not {row['folder']}{more}")
            retiring.add(id(card))
            if owner.get(("folder", row["folder"])) is card:
                del owner[("folder", row["folder"])]
        else:
            statement_article = by_base_id.get(row["statement"])
            if statement_article is None or statement_article.kind != "page":
                error(f"{at}: {row['statement']} was no statement page at the base commit{more}")
                continue
            if where[id(statement_article)] != ("page", row["page"]):
                error(f"{at}: the statement {row['statement']} is at {where[id(statement_article)][1]}, not "
                      f"{row['page']}{more}")
            retiring.add(id(statement_article))
            if owner.get(("page", row["page"])) is statement_article:
                del owner[("page", row["page"])]

    def final(article_id: str | None) -> str | None:
        """The live article a retired card's or statement's replacements end at (cards.check_moves' replacement and
        successor)."""
        seen, at = {article_id}, article_id
        while at in retired or at in statements:
            at = (retired if at in retired else statements)[at][0]
            if at in seen:
                return None
            seen.add(at)
        return at if at != article_id else None

    def emptied(where: str) -> bool:
        return not any(is_page(path) and not path.endswith("/README.md") and head.is_file(path)
                       for path in head.under(ROADMAP + where))

    rows_all = ledger.rows

    def removed(old: Article) -> str | None:
        place, known = old.address, old.id or "no id"
        generic = (f"{card_moves.MOVES}: {place} ({known}) is gone, and no row moves it; an article keeps its address "
                   "or moves with its row")
        if old.kind != "folder" or old.card or head.mode(page_at("folder", place)) is not None:
            return generic
        occupant = head_article("page", place) or head_article("folder", place)
        if occupant is not None or head.mode(page_at("page", place)) is not None:
            if occupant is not None and occupant.id is not None and occupant.id in (old.id, final(old.id)):
                return generic
            holder = ("an article with no id" if occupant is None or occupant.id is None
                      else f"another article's {occupant.kind}")
            return (f"{card_moves.MOVES}: {place} ({known}) is gone, and no row moves it; {holder} now holds its "
                    "address, which changes hands only by a retirement, to its final replacement")
        if not emptied(place):
            return generic
        below = [row for row in rows_all if row.left.startswith(f"{place}/")]
        if not below:
            # cards.reconcile: with no row below it, its old address leads nowhere, whatever route the site hook keeps.
            return (f"{card_moves.MOVES}: {place} ({known}) is emptied and its folder page is gone, but no row leaves "
                    "an address below it and none moves or retires it, so its old address would lead nowhere: add the "
                    "row of the statement that moved out of it, or keep its folder page")
        # cards.reconcile then asks the site hook for the route it keeps, which needs the built site: said, not judged.
        messages.append(("warning", f"{card_moves.MOVES}: {place} ({known}) is emptied and its folder page is gone; "
                         f"{below[-1].where} leaves an address below it: the card check accepts it only if the site "
                         "keeps a route for its old address"))
        return None

    for old in old_articles:
        new = match.get(id(old))
        moved_to = where[id(old)]
        expected = old.id or assigned.get(id(old))
        gone = (old.card and old.id in retired) or (old.kind == "page" and old.id in statements)
        if new is not None:
            if moved_to != (new.kind, new.address):
                if moved_to == (old.kind, old.address):
                    error(f"{card_moves.MOVES}: {old.address} is now {new.address}, and no row leads there")
                else:
                    error(f"{card_moves.MOVES}: {old.address} is now {new.address}, but its rows lead to {moved_to[1]}")
            if expected is not None and new.id != expected:
                error(f"{card_moves.MOVES}: {new.address} was {expected} and is now {new.id}; an article keeps its id")
            elif expected is None and new.id is not None and new.id in used:
                error(f"{card_moves.MOVES}: {new.address} took {new.id}, which another article had")
        elif moved_to == (old.kind, old.address) and not gone:
            if (problem := removed(old)) is not None:
                error(problem)
        elif moved_to != (old.kind, old.address) and not gone:
            landed = head_article(*moved_to)
            if landed is None:
                error(f"{card_moves.MOVES}: the rows move {old.address} to {moved_to[1]}, where nothing is")
            elif id(landed) in claimed:
                error(f"{card_moves.MOVES}: the rows move {old.address} to {moved_to[1]}, which is "
                      f"{claimed[id(landed)].address}'s; two articles stay two")
            else:
                claimed[id(landed)] = old
                if expected is not None and landed.id != expected:
                    error(f"{card_moves.MOVES}: {landed.address} should be {expected}, and is {landed.id}")
    for old in old_articles:
        here = head_article(old.kind, old.address)
        if old.id and here is not None and here.id != old.id and claimed.get(id(here)) is not old:
            if not (here.id is not None and final(old.id) == here.id):
                error(f"{card_moves.MOVES}: {old.address} was {old.id} and now holds {here.id}; only a retired card's "
                      "or statement's final replacement takes its address")
    live_cards = {found.id for page in cards_of(head) if (found := article(head, page))}
    for old in old_articles:
        if old.card and old.id not in live_cards and old.id not in retired:
            error(f"{card_moves.MOVES}: the card {old.id} at {old.address} is no card any more, and no row retires it")
    for new in new_articles:
        if new.id and id(new) not in claimed and new.id in used:
            error(f"{card_moves.MOVES}: {new.address} takes {new.id}, which another article had")
    return messages


# The command ---------------------------------------------------------------------------------------------------------


def repository_paths(values: list[str]) -> set[str]:
    """--files as paths from the repository's root: relative, normalized, inside it."""
    if values == ["-"]:
        values = [line.strip() for line in sys.stdin.read().splitlines() if line.strip()]
    found = set()
    for value in values:
        path = posixpath.normpath(value.replace(os.sep, "/"))
        if value.startswith("/") or path == ".." or path.startswith("../") or path in ("", ".") or "\0" in value:
            raise ValueError(f"--files {quoted(value)}: give a path inside the repository, from its root")
        found.add(path)
    return found


def summary(check: Check, elapsed: float) -> str:
    counted = check.counted
    return (f"{elapsed:.1f} s: {counted['pages']} pages, {counted['rows']} rows, {counted['ledger_rows']} ledger rows "
            f"and {counted['modules']} Lean modules checked between {check.base.commit[:12]} and "
            f"{check.head.commit[:12]}; {sum(f.level == 'error' for f in check.findings)} errors, "
            f"{sum(f.level == 'warning' for f in check.findings)} warnings"
            + (f", {check.preexisting} findings the base had already left out" if check.preexisting else ""))


def main(argv: list[str] | None = None) -> int:
    # The card ledger's readers run git themselves: they too never fetch a missing object (Git.run).
    previous = {key: os.environ.get(key) for key in NO_LAZY_FETCH}
    os.environ.update(NO_LAZY_FETCH)
    try:
        return checked(argv)
    finally:
        for key, value in previous.items():
            if value is None:
                os.environ.pop(key, None)
            else:
                os.environ[key] = value


def checked(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--base", required=True, help="the commit the change starts from")
    parser.add_argument("--head", default="HEAD", help="the commit to check (HEAD by default)")
    parser.add_argument("--files", nargs="+", metavar="PATH", help="only these changed paths, from the repository's "
                        "root (`-` reads them from standard input)")
    parser.add_argument("--report", type=Path, help="also write the findings as JSON")
    options = parser.parse_args(argv)
    # A path or a row may hold what the terminal's encoding cannot (Finding escapes it; this is the last guard).
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(errors="backslashreplace")
    started = time.monotonic()
    try:
        files = repository_paths(options.files) if options.files else None
    except ValueError as error:
        parser.error(str(error))
    try:
        git = Git(ROOT)
        check = Check(git, git.commit(options.base), git.commit(options.head), files)
        check.run()
    except Exception as error:  # noqa: BLE001 - exit 2, the check cannot give an answer: never 1, which means findings
        print(f"error: the check cannot run: {type(error).__name__}: {shown(quoted(str(error), 400))}", file=sys.stderr)
        return 2
    elapsed = time.monotonic() - started
    order = sorted(check.findings, key=lambda finding: finding.level != "error")
    for finding in order[:SHOWN]:
        print(finding.line())
    if len(order) > SHOWN:
        print(f"... and {len(order) - SHOWN} more findings (--report keeps up to {KEPT} of each kind)")
    print(summary(check, elapsed))
    if options.report:
        errors = [finding.record() for finding in order if finding.level == "error"]
        warnings = [finding.record() for finding in order if finding.level == "warning"]
        report = {"schema": SCHEMA, "base": check.base.commit, "head": check.head.commit,
                  "files": sorted(files) if files is not None else None, "elapsed_seconds": round(elapsed, 3),
                  "checked": check.counted, "preexisting": check.preexisting,
                  "error_count": len(errors), "warning_count": len(warnings),
                  "errors": errors[:KEPT], "warnings": warnings[:KEPT]}
        options.report.write_text(json.dumps(report, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    if any(finding.check == "internal" for finding in check.findings):
        return 2
    return 1 if any(finding.level == "error" for finding in check.findings) else 0


if __name__ == "__main__":
    raise SystemExit(main())
