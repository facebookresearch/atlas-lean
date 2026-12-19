#!/usr/bin/env python3
"""An author's precheck of a pull request, for the problems reviews most often send back, before anyone reviews it.
It only warns: it never fails, and it is no required check.

    python3 scripts/graph/precheck.py --base REV [--head REV] [--body FILE] [--report FILE]

--base is required, as for check_pages.py: give the commit the branch started from on main, from a branch

    python3 scripts/graph/precheck.py --base "$(git merge-base origin/main HEAD)"

(a local `main` that has not moved since would count everything merged into main meanwhile as the change's). It reads
what the change from REV to HEAD (or --head) adds or changes, from Git's objects alone, as check_pages.py does: it
checks nothing out, runs nothing of either commit and fetches nothing. When the head does not contain the base, it reads
the head as merged into the base (`git merge-tree`). Every git command whose output it parses runs with `--no-color`
(and a diff with `--no-ext-diff` and `--no-textconv`), so a colour setting in the user's configuration changes nothing.
The one commit it makes, the merge that the batch's planner reads (below), goes to a temporary object directory that is
removed when it ends, so the repository is left as it was. It reads no file outside the repository.

Each warning comes with the rule it stands for, read when the check runs from the doc that states it, in this
script's own checkout (RULES: a doc, a heading's anchor and a phrase of the sentence), so that a warning says what the
docs say rather than a restatement that could drift from them; a rule the docs no longer hold is printed as missing,
and test_precheck checks that every rule is still in the docs.

The checks:

- `linked-page-sections`: a page that the change links to a declaration, of the project or of Mathlib, by its links
  row (one that now credits a declaration its row, by page or by article id, did not credit at the base) or, with
  --body, through its `Graph:` line as the graph-sync batch would link it (graph_batch.link_plan), and that still has
  a `## Depends on` or `## Proof depends on`, or an `## Expansion`, which names the prerequisites a good expansion
  links on a node still to expand (docs/graph/maintaining.md) and is never flagged on a page that stays planned.
- `page-docstring-code`: code spans, and words that look like Lean names (unsure), in the statement of a docstring
  that the change adds or edits and that the sync turns into a page. Which docstrings those are, the batch's own
  tools say (graph_batch.keyed_targets, page_keys and link_plan): every documented declaration that no row stands
  for, or whose row takes its page from the docstring (`from: docstring`), except the one a `Graph:` line links to a
  planned page. Those the batch withholds for a planned page it leaves for an editor count too: they become pages once
  the editor links the page.
- `credit`: such a docstring with no `Source:` or `Sources:` paragraph; and (unsure) a credit that seems to give no
  title, in such a docstring or in the Sources section of a page the change edits, and a sentence that reads like a
  derivation in the statement of such a docstring or of a page the change edits, or what the change writes in the
  proof section (`## Proof sketch` and the like) of a page it links; a planned page keeps its proof sketch, as the
  blueprint format has it. A credit that says the result is derived here is never flagged, nor is a sentence about
  the source, nor anything under a planned page's `## Expansion`.
- `wanted-contents`: a public `def`, `abbrev`, `structure`, `theorem` or `lemma` that the change adds to a module of
  WantedExt, other than a predicate (a `Prop`- or `Set`-valued definition) that a wanted statement of the module
  names, or that such a predicate names, which only spells out the target. Wanted statements themselves are not
  judged: a corrected target that the source does not prove is a wanted statement like any other when its
  docstring says so.

Without --body, it reads no `Graph:` line: no planned page is linked by the batch, and a docstring that a `Graph:` line
would link to a planned page is checked as one that becomes a page. --body FILE gives the pull request's description,
of which only `Graph:` and `Place:` lines count, as the batch reads them once rendered (graph_batch.graph_claims; the
rendering is Python-Markdown's with line breaks kept, as GitHub shows a description).

It prints the findings by check, each check's rules first, then a summary; --report FILE also writes them as JSON
(schema `atlas-precheck/v1`). It exits 0 whatever it finds, and 2 only when it cannot run: a usage error or a revision
Git cannot read. Run it with a Python that has Autoform installed from autoform/, as check_pages.py.
"""

from __future__ import annotations

import argparse
import contextlib
import json
import os
import re
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass, field
from pathlib import Path

if __package__:
    from . import generate_wiki as wiki
    from . import graph_batch as batch
    from . import sync_wiki as sync
else:
    import generate_wiki as wiki
    import graph_batch as batch
    import sync_wiki as sync

SCHEMA = "atlas-precheck/v1"
# The checkout whose docs the rules are read from: this script's, so that the rules and the checks that quote them are
# one revision's.
DOCS_ROOT = Path(__file__).resolve().parents[2]
# The number the merge that the planner reads gives the pull request: none that GitHub gives.
NUMBER = 0
MERGE_SUBJECT = f"Merge pull request #{NUMBER} from precheck/head"


@dataclass(frozen=True)
class Rule:
    """A rule as a doc states it: the doc, by its path from the repository's root, the anchor of the heading of its
    section, as GitHub makes it, and a phrase of the sentence that states it, which that section holds."""
    doc: str
    anchor: str
    phrase: str

    def where(self) -> str:
        return f"{self.doc}#{self.anchor}"


# Where the WantedExt library's modules are: under library/, where lakefile.toml's srcDir keeps the libraries
# (generate_wiki.source_folder).
WANTED_FOLDER = "library/WantedExt/"

RULES = {
    "drops-sections": Rule("docs/graph/rules.md", "writing-pages", "it then drops those sections"),
    "tools-own": Rule("docs/graph/rules.md", "what-the-tools-own",
                      "`## Depends on` and `## Proof depends on` on a linked page"),
    "expansion": Rule("docs/graph/maintaining.md", "pages-imported-from-mathgraph",
                      "its `## Expansion` names the prerequisites a good expansion"),
    "notation": Rule("docs/graph/rules.md", "writing-pages", "for a mathematician who reads no Lean"),
    "docstring-pages": Rule("docs/graph/rules.md", "writing-pages",
                            "A docstring that the sync turns into a page follows the same rule"),
    "docstring-credit": Rule("docs/contributing/working.md", "say-how-a-pull-request-touches-the-graph",
                             "and its source's credit"),
    "source-paragraph": Rule("docs/contributing/code-style.md", "citing-papers-and-books",
                             "Start a separate `Source:` paragraph"),
    "citation": Rule(".agents/skills/atlas-quoting-sources/SKILL.md", "copy-text-only-under-a-permissive-license",
                     "authors, title, venue, year and an exact locator"),
    "derivation": Rule("docs/graph/rules.md", "writing-pages",
                       "derivation or a counterexample, goes in the issue or PR description"),
    "derived-here": Rule("docs/contributing/graph-in-pull-requests.md", "changed-declarations",
                         "\"derived here\" for a clause the Lean proves"),
    "wanted-role": Rule("docs/contributing/reviewing.md", "library-roles",
                        "A pull request leaves nothing it proves in `WantedExt`"),
    "wanted-reuse": Rule(f"{WANTED_FOLDER}README.md", "wantedext", "Reuse the proved models' definitions"),
}

# Each check, in the order it prints, with its title and the rules it quotes.
CHECKS = {
    "linked-page-sections": ("Dependency lists on a page the change links", ("drops-sections", "tools-own",
                                                                              "expansion")),
    "page-docstring-code": ("Code in docstrings that become pages", ("notation",)),
    "credit": ("Credits in docstrings that become pages and on pages", ("docstring-credit", "source-paragraph",
                                                                        "derived-here", "citation", "derivation",
                                                                        "docstring-pages")),
    "wanted-contents": ("What a WantedExt module adds", ("wanted-role", "wanted-reuse")),
}

LEAN_NAME = re.compile(r"(?<![\w.$\\])(?:"
                       r"[A-Z][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+"  # Finset.card, Cslib.CTL.Satisfies
                       r"|(?:Is|Has)[A-Z][A-Za-z0-9_']*"  # IsFoo, HasBar
                       r"|[a-z][a-z0-9]*[A-Z][A-Za-z0-9]*(?:_[A-Za-z0-9]+)*"  # treeLTS, turnVisible_of_visibleDepth
                       r"|[a-z][a-z0-9]+(?:_[a-z0-9]+)*_(?:of|iff|eq|le|lt|mk|def)(?:_[a-z0-9]+)*"  # card_le_of_subset
                       r")(?![\w.]*\()(?![\w'])")
# What reads like a derivation in a statement: each a reason the warning gives, unsure.
DERIVATION = re.compile(r"(?i)\b(?:the proof(?! of (?:theorem|lemma|proposition|corollary)\b)|proof:|proof sketch"
                        r"|proved by|is proved|we (?:prove|show|use|apply|obtain)"
                        r"|by induction|it follows|follows (?:from|by)|therefore|it suffices"
                        r"|(?:computes|witnesses|shows|proves) (?:it|this)(?=\s*(?:[.;,)]|$)))")
# A credit that names a work's title: italics, unless a volume number follows them as it follows a journal's name,
# quotation marks, or a bibliography key, whose entry names it.
TITLED = re.compile(r"\*[^*\s][^*]*\*(?!\s+\d)|(?<![A-Za-z0-9])_[^_\s][^_]*_(?![A-Za-z0-9])(?!\s+\d)|[\"“”‘’«»]"
                    r"|\]\[[A-Za-z]")
# Words of Lean's shapes that are ordinary words of a credit or of mathematics.
NOT_LEAN = frozenset({"arXiv", "eLife", "mRNA", "tRNA", "pH", "iff", "mathbb", "mathrm", "operatorname"})
# A credit that needs no title: one to this project's own derivation, a library's declaration, a dataset's record,
# a curated reference known by its name, or a sequence of an encyclopedia.
UNTITLED_KINDS = re.compile(r"(?i)derived here|\b(?:mathlib|batteries|cslib|physlib|lean core|stacks project|oeis"
                            r"|dataset|record|formal conjectures|erdosproblems|erdős problems?)\b|\bA\d{6}\b")
SOURCES_HEADINGS = {"sources", "source"}
# Sections of a page that hold a proof, which a page leaves to the pull request's description.
PROOF_HEADINGS = {"proof", "proof sketch", "proof idea", "proof outline", "sketch of proof", "derivation"}
DEPENDENCY_HEADINGS = {"depends on", "proof depends on"}
WANTED_PUBLIC = {"def", "abbrev", "structure", "theorem", "lemma"}


@dataclass
class Finding:
    """A warning: its check, the path it is about, what it says, and whether it comes from a heuristic (unsure)."""
    check: str
    path: str
    message: str
    unsure: bool = False

    def line(self) -> str:
        return f"warning{' (unsure)' if self.unsure else ''}: {self.path}: {self.message} [{self.check}]"

    def record(self) -> dict:
        return {"check": self.check, "path": self.path, "message": self.message, "unsure": self.unsure}


@dataclass
class Result:
    base: str
    head: str
    merged: str
    findings: list[Finding] = field(default_factory=list)
    counted: dict[str, int] = field(default_factory=dict)
    notes: list[str] = field(default_factory=list)


# The docs ------------------------------------------------------------------------------------------------------------


def anchor(heading: str) -> str:
    """The anchor GitHub gives a Markdown heading: lower case, its punctuation dropped but hyphens and underscores,
    spaces as hyphens."""
    text = re.sub(r"`|\*\*|\[([^\]]*)\]\([^)]*\)", r"\1", heading.strip().lower())
    return re.sub(r"[^\w\- ]", "", text).replace(" ", "-")


def section_text(text: str, wanted: str) -> str | None:
    """The text of the section of the Markdown *text* whose heading has the anchor *wanted*, up to the next heading
    of its level or above, outside fenced code; None when no heading has it."""
    lines, fence, start, level = text.splitlines(), None, None, 0
    for number, line in enumerate(lines):
        if opened := re.match(r"\s*(```+|~~~+)", line):
            fence = None if fence and opened.group(1)[0] == fence[0] else (fence or opened.group(1))
            continue
        heading = None if fence else re.match(r"(#{1,6})\s+(.*?)\s*#*\s*$", line)
        if heading is None:
            continue
        if start is not None and len(heading.group(1)) <= level:
            return "\n".join(lines[start:number])
        if start is None and anchor(heading.group(2)) == wanted:
            start, level = number + 1, len(heading.group(1))
    return "\n".join(lines[start:]) if start is not None else None


def sentence(text: str, phrase: str) -> str | None:
    """The sentence of *text* (a doc's section) that holds *phrase*, its lines joined and its list markers dropped:
    from the end of the sentence before it, or of its list item or paragraph, to the end of its own."""
    blocks = re.split(r"\n\s*\n|\n(?=\s*(?:[-*+]|\d+\.)\s)", text)
    for block in blocks:
        joined = " ".join(re.sub(r"^\s*(?:[-*+]|\d+\.)\s+", "", line).strip() for line in block.splitlines())
        at = joined.find(phrase)
        if at < 0:
            continue
        ends = [m.end() for m in re.finditer(r"[.!?](?:\*\*)?\s+(?=[A-Z\"`*(])", joined[:at])]
        start = ends[-1] if ends else 0
        after = re.search(r"[.!?](?:\*\*)?(?=\s+[A-Z\"`*(]|\s*$)", joined[at + len(phrase):])
        stop = at + len(phrase) + after.end() if after else len(joined)
        return joined[start:stop].strip()
    return None


def rule_text(rule: Rule, root: Path = DOCS_ROOT) -> str | None:
    """The sentence that states *rule* in its doc in the checkout at *root* (this script's own, by default), or None
    when the doc, its section or the phrase is gone."""
    try:
        text = (root / rule.doc).read_text(encoding="utf-8")
    except OSError:
        return None
    section = section_text(text, rule.anchor)
    return sentence(section, rule.phrase) if section is not None else None


# Git ---------------------------------------------------------------------------------------------------------------


@contextlib.contextmanager
def scratch_objects():
    """Every object git writes meanwhile goes to a temporary object directory, removed at the end, which reads the
    repository's objects as alternates: what the check writes never reaches the repository."""
    common = batch.git("rev-parse", "--path-format=absolute", "--git-common-dir").decode().strip()
    objects = os.environ.get("GIT_OBJECT_DIRECTORY") or str(Path(common) / "objects")
    keys = ("GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES")
    saved = {key: os.environ.get(key) for key in keys}
    with tempfile.TemporaryDirectory(prefix="atlas-precheck-objects-") as folder:
        os.environ["GIT_OBJECT_DIRECTORY"] = folder
        os.environ["GIT_ALTERNATE_OBJECT_DIRECTORIES"] = os.pathsep.join(
            [objects] + ([saved["GIT_ALTERNATE_OBJECT_DIRECTORIES"]] if saved["GIT_ALTERNATE_OBJECT_DIRECTORIES"]
                         else []))
        try:
            yield
        finally:
            for key, value in saved.items():
                if value is None:
                    os.environ.pop(key, None)
                else:
                    os.environ[key] = value


def merged_commit(base: str, head: str) -> str:
    """The merge of *head* into *base* that the merge queue would make, as the batch's planner finds merged pull
    requests (graph_batch.merged_pull_requests): first parent *base*, second *head*. Its tree is *head*'s when
    *head* contains *base*, else what `git merge-tree` writes, which a conflict stops."""
    if batch.is_ancestor(base, head):
        tree = batch.git("rev-parse", f"{head}^{{tree}}").decode().strip()
    else:
        try:
            tree = batch.git("merge-tree", "--write-tree", "--no-messages", base, head).decode().split("\n", 1)[0]
        except sync.GitError as error:
            raise sync.GitError(f"{head} does not merge cleanly into {base}: merge main first ({error})") from None
    return batch.local_commit(tree, [base, head], MERGE_SUBJECT)


def changed_paths(base: str, merged: str) -> list[str]:
    """The files that differ between *base* and *merged*, both read in the checkout's folder (as
    graph_batch.changed_between reads them, with no colour whatever the configuration says)."""
    out = batch.git("diff", "--name-only", "--no-renames", "--no-color", "--no-ext-diff", "--no-textconv", "-z",
                    batch.seen(base), batch.seen(merged), "--")
    return sorted(os.fsdecode(path) for path in out.split(b"\0") if path)


def added_lines(base: str, merged: str, path: str) -> set[int]:
    """The (1-based) lines of *path* at *merged* that the change adds or rewrites."""
    out = batch.git("diff", "-U0", "--no-renames", "--no-color", "--no-ext-diff", "--no-textconv", batch.seen(base),
                    batch.seen(merged), "--", path).decode("utf-8", "replace")
    lines: set[int] = set()
    for hunk in re.finditer(r"^@@ -\S+ \+(\d+)(?:,(\d+))? @@", out, re.M):
        start, count = int(hunk.group(1)), int(hunk.group(2) or 1)
        lines.update(range(start, start + count))
    return lines


def text_at(commit: str, path: str) -> str | None:
    data = batch.blob(commit, path)
    return None if data is None else data.decode("utf-8", "replace")


def files_index(commit: str, paths: set[str]):
    """Autoform's index of the Lean files *paths* of *commit* alone, as check_pages reads a change's Lean."""
    from autoform_cli.lean import index_project

    with tempfile.TemporaryDirectory(prefix="atlas-precheck-") as folder:
        root = Path(folder).resolve()
        sync.extract_tree(batch.seen(commit), root, lambda path: path in paths)
        return index_project(root, exclude_roots=sync.EXCLUDED)


def links_rows(commit: str, path: str) -> list[dict]:
    text = text_at(commit, path) or ""
    rows = []
    for line in text.splitlines():
        with contextlib.suppress(ValueError):
            if isinstance(row := json.loads(line), dict):
                rows.append(row)
    return rows


def credited(row: dict) -> str | None:
    """The declaration a row credits, of this project or of Mathlib (sync_wiki.page_owner), or None."""
    try:
        return sync.page_owner(row)[1]
    except (sync.CreditError, ValueError, TypeError, AttributeError, KeyError):
        return None


def page_of(row: dict) -> str | None:
    try:
        return sync.page_name(row)
    except (ValueError, TypeError, AttributeError, KeyError):
        return None


def standing_rows(head: str, index) -> tuple[set[str], set[str]]:
    """Of the declarations of *index* (the change's Lean files), those that the rows of *head*'s wiki stand for, as
    graph_batch.page_keys reads them (sync_wiki.held_markers, duplicate_markers): those a row links, holds back or
    lists as a duplicate; and of them, those whose row takes its page from the docstring (`from: docstring`). It reads
    only the rows that name one of them, which `git grep` finds, rather than all of the wiki's rows: a row that names
    none stands for none."""
    names = sorted(index.declarations) if index is not None else []
    if not names:
        return set(), set()
    links = batch.links_folder()
    with tempfile.TemporaryDirectory(prefix="atlas-precheck-links-") as folder:
        root = Path(folder).resolve()
        patterns = root / "names.txt"
        patterns.write_text("".join(f"{name}\n" for name in names), encoding="utf-8")
        result = subprocess.run(["git", "-C", str(wiki.ROOT), "grep", "--no-color", "-z", "-F", "-f",
                                 str(patterns), batch.seen(head), "--", f"{links}/*.jsonl"],
                                capture_output=True, check=False)
        if result.returncode not in (0, 1):
            raise sync.GitError(result.stderr.decode("utf-8", "replace").strip() or "git grep failed")
        found: dict[str, list[str]] = {}
        for record in result.stdout.decode("utf-8", "replace").split("\n"):
            if "\0" in record:
                where, line = record.split("\0", 1)
                found.setdefault(where.split(":", 1)[1], []).append(line)
        (root / links).mkdir(parents=True)
        defaults = batch.blob(head, f"{links}/_defaults.json")
        if defaults is not None:
            (root / links / "_defaults.json").write_bytes(defaults)
        for path, lines in found.items():
            (root / path).write_text("".join(f"{line}\n" for line in lines), encoding="utf-8")
        with sync.relocated(vault=root / batch.vault()):
            rows, named, held, _ = sync.held_markers(sync.readable_rows(sync.read_annotations()), index)
            twins = sync.duplicate_markers(rows)[0]
    fed = set()
    for key, row in rows:
        own = row.get("extensions", {}).get(sync.OWN) if isinstance(row.get("extensions"), dict) else None
        if key and isinstance(own, dict) and own.get("from") == "docstring":
            fed.add(key)
    return set(named) | set(held) | set(twins), fed


@contextlib.contextmanager
def scoped_page_keys():
    """While the batch's planner runs, graph_batch.page_keys reads only the rows that name a declaration of the index
    it is given (standing_rows), which gives it the same answer for those declarations, the only ones the planner
    asks about for one merge, in seconds rather than minutes."""
    original = batch.page_keys
    batch.page_keys = lambda head, index: standing_rows(head, index)[0]
    try:
        yield
    finally:
        batch.page_keys = original


# The plan: what becomes a page -----------------------------------------------------------------------------------


@dataclass
class Plan:
    """What the batch would do with the change: the docstrings it adds or edits that become pages, by declaration,
    each with its target (generate_wiki.Target); the pages linked, by path from the roadmap, each with how; and the
    declarations a `Graph:` line links."""
    pages: dict[str, object] = field(default_factory=dict)
    linked_pages: dict[str, str] = field(default_factory=dict)
    linked_declarations: set[str] = field(default_factory=set)
    withheld: set[str] = field(default_factory=set)


def taxonomy_at(commit: str) -> dict:
    return json.loads(text_at(commit, batch.TAXONOMY_PATH) or "{}")


def rendered_body(text: str) -> str:
    """A description as GitHub shows it, near enough for its `Graph:` and `Place:` lines: Markdown with every line
    break kept."""
    import markdown

    return markdown.markdown(text, extensions=["nl2br"])


def plan_of(base: str, merged: str, changed: list[str], body: str | None, result: Result) -> Plan:
    plan = Plan()
    lean = {path for path in changed if batch.library_module(path)}
    bodies = {NUMBER: batch.body(body, rendered=rendered_body(body))} if body is not None else {}
    indexes = (files_index(base, lean), files_index(merged, lean)) if lean else None
    taxonomy = taxonomy_at(merged)
    if body is not None and lean:
        placements = batch.placement_plan(base, merged, bodies, indexes)
        text = batch.edit_placements(text_at(merged, batch.TAXONOMY_PATH) or "{}", *placements.edits())
        taxonomy = json.loads(text)
        result.notes += [f"placement: {note}" for note in placements.notes]
    if body is not None:
        with scoped_page_keys():
            links = batch.link_plan(base, merged, bodies, taxonomy, indexes)
        result.notes += [f"graph line: {note}" for note in links.notes]
        for link in links.links:
            plan.linked_pages[link.page] = f"the `Graph:` line links it to `{link.declaration}`"
            plan.linked_declarations.add(link.declaration)
        plan.withheld = set(links.withheld)
        result.notes += [f"graph line: {page} is left for an editor: {why}" for _, page, why, _ in links.left]
    # Pages the change's own rows link: a page whose row credits a declaration that its row at the base, by article id
    # and by page, did not.
    for path in changed:
        if not (path.startswith(batch.links_folder() + "/") and path.endswith(".jsonl")):
            continue
        old = links_rows(base, path)
        by_id = {row.get("id"): credited(row) for row in old if row.get("id")}
        by_page = {page_of(row): credited(row) for row in old}
        for row in links_rows(merged, path):
            name, page = credited(row), page_of(row)
            if name and page and (by_id.get(row.get("id")) != name or by_page.get(page) != name):
                plan.linked_pages.setdefault(page, f"its row now credits `{name}`")
    if not lean:
        return plan
    after = batch.keyed_targets(merged, lean, taxonomy)
    before = batch.keyed_targets(base, lean, taxonomy_at(base) or taxonomy)

    def text(target) -> tuple:
        return target.description, tuple(target.citations), tuple(target.remarks)

    edited = {key: target for key, (target, _) in after.items()
              if key not in before or text(before[key][0]) != text(target)}
    taken, fed = standing_rows(merged, indexes[1]) if edited else (set(), set())
    for key, target in edited.items():
        if key in plan.linked_declarations or (key in taken and key not in fed):
            continue
        plan.pages[key] = target
    result.counted["docstrings"] = len(edited)
    result.counted["page_docstrings"] = len(plan.pages)
    return plan


# The checks --------------------------------------------------------------------------------------------------------


def prose_parts(text: str) -> list[str]:
    """The prose of Markdown *text*, outside code and math (generate_wiki.markdown_spans)."""
    return [part for kind, part in wiki.markdown_spans(text) if kind == "prose"]


def code_in(text: str) -> list[str]:
    """The code spans of Markdown *text* (generate_wiki.markdown_spans), each as written."""
    return [part for kind, part in wiki.markdown_spans(text) if kind == "literal" and part.startswith("`")]


def lean_names_in(text: str, declared: set[str] = frozenset()) -> list[str]:
    """The words of the prose of *text* that look like Lean names (LEAN_NAME), or that are short names of *declared*,
    each once."""
    found: dict[str, None] = {}
    for part in prose_parts(re.sub(r"\]\([^)]*\)", "]", text)):
        for match in LEAN_NAME.finditer(part):
            if match.group(0) not in NOT_LEAN:
                found[match.group(0)] = None
        for word in re.findall(r"(?<![\w.])[A-Za-z_][\w']*(?![\w'])", part):
            if word in declared and re.search(r"[a-z][A-Z]|_", word):
                found[word] = None
    return list(found)


def shown(items: list[str], limit: int = 6) -> str:
    listed = ", ".join(" ".join(item.split()) for item in items[:limit])
    return listed + (f" and {len(items) - limit} more" if len(items) > limit else "")


def sentences(text: str) -> list[str]:
    joined = " ".join(text.split())
    return [part for part in re.split(r"(?<=[.!?])\s+(?=[A-Z$*(\\])", joined) if part]


def derivation_hits(text: str) -> list[str]:
    """The sentences of *text*, outside code and math, that read like a derivation (DERIVATION); never one that says
    something is derived here."""
    hits = []
    plain = " ".join(prose_parts(text))
    for part in sentences(plain):
        # A credit clause, and what a statement says of its source (a correction, what the source does not prove),
        # are no derivation.
        if re.search(r"(?i)derived here|\bthe source\b|\bsource's\b", part):
            continue
        if match := DERIVATION.search(part):
            hits.append(f"\"{match.group(0)}\" in \"{shorten(part)}\"")
    return hits


def shorten(text: str, limit: int = 100) -> str:
    text = " ".join(text.split())
    return text if len(text) <= limit else text[:limit - 1].rstrip() + "…"


def untitled(citation: str) -> bool:
    """Whether a credit seems to give no title of the work it cites: no italics, quotation marks or bibliography
    key (TITLED) outside math and code, and, unless it cites a work by a year, an arXiv id or a DOI, not of a kind
    that needs none (UNTITLED_KINDS)."""
    prose = " ".join(prose_parts(citation))
    cites_a_work = re.search(r"\b(?:1[89]|20)\d\d\b|arXiv|doi", citation) is not None
    return not TITLED.search(prose) and (cites_a_work or not UNTITLED_KINDS.search(citation))


def target_path(target) -> str:
    """Where *target*'s declaration is: its module's file, in its library's folder (generate_wiki.module_file), and
    its line when known."""
    path = wiki.module_file(target.module).as_posix()
    return f"{path}:{target.line}" if target.line else path


def docstring_findings(plan: Plan, merged: str) -> list[Finding]:
    found = []
    declared = {name.split(".")[-1] for name in plan.pages}
    for key, target in sorted(plan.pages.items(), key=lambda item: target_path(item[1])):
        where = target_path(target)
        how = " (withheld for a planned page; it becomes a page once the page is linked)" if key in plan.withheld \
            else ""
        statement = target.description
        if spans := code_in(statement):
            found.append(Finding("page-docstring-code", where, f"`{key}`{how}: {len(spans)} code span(s) in a "
                                 f"docstring that becomes a page, such as {shown(spans)}"))
        if names := [name for name in lean_names_in(statement, declared) if name not in "".join(spans)]:
            found.append(Finding("page-docstring-code", where, f"`{key}`{how}: words that look like Lean names in a "
                                 f"docstring that becomes a page: {shown(names)}", unsure=True))
        if not target.citations:
            found.append(Finding("credit", where, f"`{key}`{how}: its docstring becomes a page but has no `Source:` "
                                 "or `Sources:` paragraph, which carries its credit (for a result of the project's "
                                 "own, a credit that says it is derived here); a credit that runs on inside the "
                                 "statement's paragraph counts as none"))
        for citation in target.citations:
            if untitled(citation):
                found.append(Finding("credit", where, f"`{key}`: a credit with no title of the work it cites? "
                                     f"\"{shorten(citation)}\"", unsure=True))
        if hits := derivation_hits(statement):
            found.append(Finding("credit", where, f"`{key}`: what reads like a derivation in a docstring that "
                                 f"becomes a page: {shown(hits, 3)}", unsure=True))
    return found


def page_sections(text: str):
    from autoform_cli.markdown import article_parts

    return article_parts(text)


def linked_page_findings(plan: Plan, merged: str) -> list[Finding]:
    found = []
    for page, how in sorted(plan.linked_pages.items()):
        path = batch.roadmap_path(page)
        text = text_at(merged, path)
        if text is None:
            continue
        for part in page_sections(text).sections:
            title = part.title.strip().casefold()
            if title in DEPENDENCY_HEADINGS:
                found.append(Finding("linked-page-sections", path, f"{how}, but the page still has its own "
                                     f"`{part.heading.strip()}`: a linked page drops it, and the tools write it"))
            elif title == "expansion":
                lists = re.search(r"(?i)prerequisite", part.body) is not None
                found.append(Finding("linked-page-sections", path, f"{how}, but the page still has an `## Expansion`"
                                     + (", with its prerequisite lists" if lists else "")
                                     + ": that section names the prerequisites a good expansion links, on a node "
                                     "still to expand; a linked page drops it, as it drops its dependency sections"))
    return found


def page_findings(base: str, merged: str, changed: list[str], linked: dict[str, str]) -> list[Finding]:
    """Credits and derivations on the pages the change adds or edits: on what it adds or rewrites there only. A proof
    section counts only on a page the change links (*linked*, by path from the roadmap): a planned page keeps its proof
    sketch."""
    linked_paths = {batch.roadmap_path(page) for page in linked}
    found = []
    roadmap = batch.roadmap_path()
    for path in changed:
        if not (path.startswith(roadmap) and path.endswith(".md")) or path.endswith("README.md"):
            continue
        text = text_at(merged, path)
        if text is None:
            continue
        added = added_lines(base, merged, path)

        def touched(part: str) -> bool:
            at = text.find(part)
            if at < 0:
                return True
            first = text.count("\n", 0, at) + 1
            return any(number in added for number in range(first, first + part.count("\n") + 1))

        parts = page_sections(text)
        statement = re.sub(r"(?s)\A---\n.*?\n---\n", "", parts.statement)
        statement = "\n".join(line for line in statement.splitlines() if not line.startswith("# "))
        if statement.strip() and touched(statement.strip()):
            if hits := derivation_hits(statement):
                found.append(Finding("credit", path, f"what reads like a derivation in the page's statement: "
                                     f"{shown(hits, 3)}", unsure=True))
        for part in parts.sections:
            title = part.title.strip().casefold()
            if title in PROOF_HEADINGS and path in linked_paths and part.body.strip() and touched(part.body.strip()):
                found.append(Finding("credit", path, f"the change writes in the `{part.heading.strip()}` of a page it "
                                     "links: a derivation goes in the issue or the pull request's description "
                                     f"({RULES['derivation'].where()})", unsure=True))
            if title not in SOURCES_HEADINGS:
                continue
            for item in re.split(r"\n(?=\s*[-*+]\s)", part.body):
                item = re.sub(r"^\s*[-*+]\s+", "", item).strip()
                if item and touched(item) and untitled(item):
                    found.append(Finding("credit", path, f"a credit with no title of the work it cites? "
                                         f"\"{shorten(item)}\"", unsure=True))
    return found


def wanted_findings(base: str, merged: str, changed: list[str]) -> list[Finding]:
    found = []
    for path in changed:
        if not (path.startswith(WANTED_FOLDER) and path.endswith(".lean")):
            continue
        text = text_at(merged, path)
        if text is None:
            continue
        old = text_at(base, path) or ""
        old_lines = old.splitlines()
        existed = {(match.group("kw"), match.group("name")) for _, match in wiki.declaration_lines(old_lines)}
        lines = text.splitlines()
        private = wiki.module_private_lines(lines)
        heads = list(wiki.declaration_lines(lines))
        code = wiki.code_lines(lines)
        # Each declaration's text, from its line to the next declaration's, comments and literals blanked.
        spans = {number: "\n".join(code[number:heads[at + 1][0] if at + 1 < len(heads) else len(code)])
                 for at, (number, _) in enumerate(heads)}
        # The predicates that spell out the target: Prop- or Set-valued definitions that a wanted statement names, or
        # that such a predicate names in turn.
        def signature(number: int) -> str:
            return re.split(r":=|\bwhere\b|\|", spans[number], maxsplit=1)[0].strip()

        def named_in(short: str, text: str) -> bool:
            return re.search(rf"(?<![\w']){re.escape(short)}(?![\w'])", text) is not None

        predicates = {number: match.group("name").split(".")[-1] for number, match in heads
                      if match.group("kw") in {"def", "abbrev", "structure"}
                      and re.search(r":\s*(?:Prop|Set\b[^:]*)$", signature(number))}
        spelled: set[int] = set()
        reach = "\n".join(spans[number] for number, match in heads if match.group("kw") in wiki.WANTED)
        while added := {number for number, short in predicates.items() if number not in spelled
                        and named_in(short, reach)}:
            spelled |= added
            reach = "\n".join(spans[number] for number in added)
        for number, match in heads:
            keyword, name = match.group("kw"), match.group("name")
            if keyword not in WANTED_PUBLIC or (keyword, name) in existed or not wiki.visible(match, number, private):
                continue
            if number in spelled:
                continue  # a predicate that spells out the target
            what = "a proved result" if keyword in {"theorem", "lemma"} else "a finished definition"
            found.append(Finding("wanted-contents", f"{path}:{number + 1}", f"public `{keyword} {name}` added to a "
                                 f"WantedExt module, {what} beside the wanted statements: move it to a proved library, "
                                 "or make it private if only the statements use it"))
    return found


def run(base_rev: str, head_rev: str, body: str | None) -> Result:
    base, head = batch.commit_of(base_rev), batch.commit_of(head_rev)
    with scratch_objects():
        merged = merged_commit(base, head)
        result = Result(base, head, merged)
        changed = changed_paths(base, merged)
        result.counted["paths"] = len(changed)
        plan = plan_of(base, merged, changed, body, result)
        result.counted["linked_pages"] = len(plan.linked_pages)
        result.findings += linked_page_findings(plan, merged)
        result.findings += docstring_findings(plan, merged)
        result.findings += page_findings(base, merged, changed, plan.linked_pages)
        result.findings += wanted_findings(base, merged, changed)
    order = list(CHECKS)
    result.findings.sort(key=lambda finding: (order.index(finding.check), finding.path))
    return result


# The command -------------------------------------------------------------------------------------------------------


def report_lines(result: Result) -> list[str]:
    lines = []
    for check, (title, rules) in CHECKS.items():
        mine = [finding for finding in result.findings if finding.check == check]
        if not mine:
            continue
        lines.append(f"== {title} [{check}]: {len(mine)} warning(s)")
        for name in rules:
            rule = RULES[name]
            stated = rule_text(rule)
            lines.append(f"   rule, {rule.where()}: " + (f"\"{stated}\"" if stated is not None
                                                        else f"(not found in the docs: \"{rule.phrase}\")"))
        lines += [finding.line() for finding in mine]
    return lines


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--base", required=True, help="the commit the change starts from, such as "
                        "\"$(git merge-base origin/main HEAD)\"")
    parser.add_argument("--head", default="HEAD", help="the commit to check (HEAD by default)")
    parser.add_argument("--body", type=Path, help="the pull request's description, for its `Graph:` and `Place:` lines")
    parser.add_argument("--report", type=Path, help="also write the findings as JSON")
    options = parser.parse_args(argv)
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(errors="backslashreplace")
    started = time.monotonic()
    try:
        body = options.body.read_text(encoding="utf-8") if options.body else None
    except OSError as error:
        parser.error(f"--body: {error}")
    try:
        result = run(options.base, options.head, body)
    except Exception as error:  # noqa: BLE001 - it cannot run: exit 2, never a finding
        print(f"error: the precheck cannot run: {type(error).__name__}: {shorten(str(error), 400)}", file=sys.stderr)
        return 2
    elapsed = time.monotonic() - started
    for line in report_lines(result):
        print(line)
    for note in result.notes:
        print(f"note: {note}")
    unsure = sum(finding.unsure for finding in result.findings)
    print(f"{elapsed:.1f} s: {result.counted.get('paths', 0)} changed paths, "
          f"{result.counted.get('page_docstrings', 0)} of {result.counted.get('docstrings', 0)} added or edited "
          f"docstrings becoming pages, {result.counted.get('linked_pages', 0)} pages linked, between "
          f"{result.base[:12]} and {result.head[:12]}; {len(result.findings)} warnings ({unsure} unsure)"
          + ("" if body is not None else "; no `Graph:` line read (--body)"))
    if options.report:
        report = {"schema": SCHEMA, "base": result.base, "head": result.head, "elapsed_seconds": round(elapsed, 3),
                  "checked": result.counted, "notes": result.notes, "warning_count": len(result.findings),
                  "warnings": [finding.record() for finding in result.findings]}
        options.report.write_text(json.dumps(report, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
