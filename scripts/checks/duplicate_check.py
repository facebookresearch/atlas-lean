#!/usr/bin/env python3
"""List the existing results nearest to each new theorem and planned page of a branch, for a duplicate check.

    python3 scripts/checks/duplicate_check.py [--head REV] [--main REF] [--base REV] [--out DIR] [--judge CMD]

What is new comes from the diff between `--base` (default: the merge base of `--head` and `--main`) and `--head`
(default HEAD): the theorems and lemmas that the branch adds to MathlibExt, CSLibExt, PhyslibExt or Domains, or whose
statement (without comments) or applicable `variable` binders it changes, its new `theorem_wanted` statements, and the
planned pages it adds or whose statement it changes. A statement is compared and shown with its string and character
literals as written. A page is matched by its article id (a moved page keeps its id), and is planned when its row in
the graph's links/ credits no existing declaration (docs/graph/maintaining.md: a page's own declaration is its Lean link
to this project with role `states`, or its only such link when none has a role, or the one declaration that the module
and name an earlier sync wrote give; a row is about a page only when its subject names that one page whole). A
declaration a page holds back has no page, and the hold is shown with it. What
is available comes from the tip of `--main` (default origin/main), the branch the pull request targets, without what
the branch deletes. Both revisions are printed. The graph is read in the folder of the tip of `--main`, graph/ since
the move or blueprint/ before it, and the base and the head as if theirs had that name (scripts/graph/graph_folder.py),
so that a page keeps its path across the move; a revision with both folders, or neither roadmap, stops the check. The
Lean is read likewise in the libraries' layout at the tip of `--main`, each library in library/<library>/ or, before
that layout, at the top (generate_wiki.library_folder), and module names leave the folder out; a revision with no
library folder stops the check. The graph's rows are read in either layout of its links/, a file a subject
(links/<Subject>.jsonl) or a file a row (links/<id[3:5]>/<id>.json), as scripts/graph/fragments.py reads them, so that a
row reads alike in both; a revision with rows in both layouts, or in neither, stops the check. A branch with more than
`--max-targets` targets (default 200) is refused before the library is read, and again once pages' owners are resolved,
and a changed file over 1 MiB at either revision is skipped unread.

For each declaration it retrieves the 10 nearest proved theorems and lemmas of the four libraries and `theorem_wanted`
statements, at most 5 of them private, up to 5 public theorems of the modules the new file imports directly, taken in
turn across those modules, and, for a documented public declaration or a `theorem_wanted` statement, which the next
graph-sync batch gives a page, the 5 nearest planned pages. For a page it retrieves the 5 nearest public theorems, each
shown with its page, the 5 nearest other pages (planned, or linked to a wanted statement or to Mathlib) and the 3
nearest pages of definitions; expositions, which record no kind, are left out. Nearness is lexical: BM25 over the
name, docstring and source statement, split into identifier parts, fused by reciprocal rank. The new item itself, the
branch's other new items, what the branch deletes, theorems the new proof (without comments) names, a page's own
prerequisites and, for a restated theorem, the theorems whose proofs use it are left out; a target that changes an
existing theorem or page is left out of its own query only. The row reader mirrors sync_wiki's, so that listing
needs only Python and Git, and `MirrorTest` holds it to the original where Autoform is installed: run it, as
scripts/README.md (Tests) says, after a change to `row_state`, `local`, `is_project`,
`subject_page`, `legacy_name`, `field_names`, or to `sync_wiki.page_owner`, `sync_wiki.read_subject`,
`sync_wiki.legacy_lean_name` or Autoform's index. A page's statement and prerequisites are read with a small reader of
its own.

It writes packet.md (scripts/checks/duplicate_check/RUBRIC.md, then one section per target, every repository text in
it a JSON string with `<` and `&` escaped) and packet.json, in a new directory under the system's temporary directory
(printed), or in `--out`, where it refuses existing files and symbolic links. An agent judges the packet by the rubric,
as the atlas-duplicate-check skill says. With `--judge CMD`, a command whose model has no tools (no shell, files or
web), the command is run once per target that has candidates, four at a time, in an empty temporary directory with only
PATH, HOME, the locale and the variables `--judge-env` names, with the rubric and that target's section on standard
input but for the rubric's "What to report" section, for at most `--judge-timeout` seconds (default 1800). Its program
and any argument naming an existing file are made absolute first. The empty directory and the short environment keep the
checkout and credentials passed in environment variables out of its way; they are no filesystem or network isolation,
which is the caller's to arrange. It must print exactly one valid assessment per candidate, with a reason, as the rubric
asks; a target whose answer is incomplete after one retry, or that times out, is reported as not judged, and Ctrl-C,
SIGTERM or SIGHUP stops the judges and writes the report of what was judged. report.md then lists the level-3 overlaps
with the judge's reason, quoted and cut to 300 characters, and the rubric's suggested action. Nothing here is a gate:
the exit status is 0 whatever is found, 2 for a usage or Git error, a revision whose graph folder cannot be told (both
folders, or neither roadmap), that has no library folder or whose links hold rows in both layouts or in neither,
existing output files or too many targets, and 1 when a target could not be judged.
"""
from __future__ import annotations

import argparse
import array
import bisect
import concurrent.futures
import functools
import heapq
import json
import math
import os
import posixpath
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import unicodedata
import urllib.parse
from collections import Counter, defaultdict
from pathlib import Path

if __package__:
    from ..graph import fragments, graph_folder
else:
    # graph_folder.py and fragments.py, which import nothing of scripts/, live in scripts/graph/.
    if str(Path(__file__).resolve().parents[1] / "graph") not in sys.path:
        sys.path.append(str(Path(__file__).resolve().parents[1] / "graph"))
    import fragments
    import graph_folder

ROOT = Path(__file__).resolve().parents[2]
RUBRIC = Path(__file__).resolve().parent / "duplicate_check" / "RUBRIC.md"
LIBRARIES = ("MathlibExt", "CSLibExt", "PhyslibExt", "Domains")
SOURCES = LIBRARIES + ("WantedExt",)  # the libraries whose Lean the check reads
SOURCE_FOLDER = "library"  # generate_wiki.SOURCE_FOLDER: the libraries' folder since that layout, library/<library>/
# The graph's folder, graph or blueprint (graph_folder): the checkout's when the module is imported, then the target
# branch's, in which branch() reads every revision.
FOLDER = graph_folder.at_import(ROOT)
# Each library's folder, as generate_wiki.library_folder finds it in a checkout: this one's when the module is
# imported, then the target branch's, in which branch() reads every revision (library_folders).
LIBRARY = {n: n if not (ROOT / SOURCE_FOLDER / n).is_dir() and (ROOT / n).is_dir() else f"{SOURCE_FOLDER}/{n}"
           for n in SOURCES}
K, SCOPE, PAGE_K, DEFINITION_K = 10, 5, 5, 3
MAX_PRIVATE = 5  # private theorems among the K nearest, so that private copies do not crowd out a public result
# The project libraries each library may import (docs/contributing/code-style.md, Library roles); WantedExt may import
# them all.
IMPORTS = {"MathlibExt": {"MathlibExt"}, "CSLibExt": {"MathlibExt", "CSLibExt"},
           "PhyslibExt": {"MathlibExt", "CSLibExt", "PhyslibExt"},
           "Domains": {"MathlibExt", "CSLibExt", "PhyslibExt", "Domains"}}
MAX_BYTES = 1 << 20  # a changed file larger than this at either revision is skipped, with a message
CONTINUATION_LINES = 200  # a declaration's header goes on at column 0 for at most this many lines
OVERLAP = ("exact", "equivalent", "target_from_candidate", "candidate_from_target", "shared_core")
RELATIONS = OVERLAP + ("related", "unrelated", "uncertain")
# The suggested actions, as the table in RUBRIC.md words them.
LIST_NEW = ("list the new one under `duplicates` on the existing page's row in this pull request, which makes it a "
            "graph pull request, so that the sync gives it no page")
LIST_ONE = ("a graph pull request lists one under `duplicates` on the other's page's row and retires its own page, if "
            "it has one")
SAME_RESULT = ("if a clause-by-clause check shows that the two state the same result and both stay documented and "
               "public, ")
DUPLICATES = "; if both stay documented and public, " + LIST_NEW
DUPLICATES_CHECKED = "; " + SAME_RESULT + LIST_NEW
ACTION = {
    "exact": "Drop it and cite the existing result, or derive one from the other in a line" + DUPLICATES,
    "equivalent": "Drop it and cite the existing result, or derive one from the other in a line" + DUPLICATES_CHECKED,
    "target_from_candidate": "Derive it from the existing result, or drop it and cite that",
    "candidate_from_target": "Keep it if it generalizes the existing result, and consider deriving that from it",
    "shared_core": "Factor the shared core into one public lemma, or cite the existing result in the new proof when it "
                   "is public",
}
PRIVATE_ACTION = ("Make one copy public, use it in both places and delete the other; if that would change modules the "
                  "pull request does not otherwise touch, keep both and say why in the description")
# A declaration against a wanted statement or a planned page.
PROVE_WANTED = ("Prove the wanted statement itself, keeping its name and its page: a proof takes the place of the "
                "wanted statement it moves")
UNPROVED = "Keep it: the existing statement is not proved, so there is nothing to cite"
GRAPH_LINE = ("Name the page's article id on the pull request's `Graph:` line only if the declaration states the page "
              "exactly. Without it the batch gives the declaration a second page; with it the batch links the page "
              "when the pull request has exactly one fitting candidate in the page's module or topic and the page "
              "lists no prerequisites of its own, without comparing statements, and otherwise leaves the page for an "
              "editor")
EQUIVALENT = ("Check the two statements clause by clause. Link only if the declaration states the page's main result "
              "exactly and records its prerequisites; otherwise keep the page planned and record the verified "
              "relationship")
EQUIVALENT_DECLARATION = ("Check the two statements clause by clause. Name the page on the `Graph:` line only if the "
                          "declaration states the page's main result exactly and records its prerequisites; otherwise "
                          "leave the page planned, and record the verified relationship as a counterpart in a graph "
                          "pull request")
PAGE_EQUIVALENT = ("Check the two statements clause by clause: if they state the same result, act as for `exact`; "
                   "otherwise keep both, and when a planned page's proof uses the other result, list that result's "
                   "page under the planned page's `## Proof depends on`")
HOLD = ("Leave the page planned; do not link or retire it on this match. Check the hold and its recorded repair "
        "first")
HOLD_DECLARATION = (HOLD + ". If the declaration is the hold's repair and states the page's main result, name the page "
                    "on the `Graph:` line, so that the batch leaves it to an editor rather than giving the declaration "
                    "a second page")
STALE_LINK = ("The page's row names a Lean declaration but credits none: relink the row to a declaration that states "
              "the page, or remove the link it names, before recording a counterpart (docs/graph/cards.md, "
              "Counterparts)")
PAGE_TWICE = ("The declaration already has a page, so two pages state one result (One page per result): keep its own "
              "page true in this pull request, and retire one of the two in a graph pull request with a move-ledger "
              "row (`replaced_by`), or open a page-problem issue for it")
GRAPH_LINE_PART = ("Name the page on the `Graph:` line only if the declaration states it, alone or with others; "
                   "otherwise leave the page to its own declaration")
# A new wanted statement.
WANTED_PAGED = ("Do not add the wanted statement, as the theorem proves it: use the theorem's page, and retire a "
                "planned page the wanted statement would state to it with a move-ledger row (`replaced_by`)")
WANTED_UNPAGED = ("Do not add the wanted statement, as the theorem proves it: link the planned page it would state to "
                  "the theorem once the theorem's Lean records the page's prerequisites, and until then keep the page "
                  "planned")
SECOND_WANTED = "Do not add a second wanted statement: use the existing one and its page"
WANTED_PRIVATE = ("Do not add the wanted statement, as the theorem proves it: make that theorem public, then link the "
                  "planned page the wanted statement would state to it if the theorem states it exactly, or else "
                  "prove the statement from it in a library module")
WANTED_KEEP = "Keep the wanted statement: the existing result does not prove it"
WANTED_EQUIVALENT = ("Do not add the wanted statement, as the theorem proves it (once public, if it is private to "
                     "another file). For a planned page the wanted statement would state, check the two statements "
                     "clause by clause: act as for `exact` only if the theorem states the page's main result exactly "
                     "and records its prerequisites; otherwise keep the page planned and record the verified "
                     "relationship")
WANTED_STRONGER = ("Do not add the wanted statement: prove the statement from the theorem in a library module, or keep "
                   "its page planned with the theorem as a counterpart with relation `stronger`")
WANTED_PAGE = ("Link the planned page's row to the wanted statement, keeping its article id, so that the sync gives "
               "the statement no second page: in this pull request if it is a graph pull request, which runs the "
               "scoped sync, and otherwise by naming the page on the `Graph:` line")
# A declaration the target branch already has, or a result in a library the target's library may not import.
CHANGED = ("Keep it in this pull request, as other code may use it; derive it from the existing result or deprecate it "
           "in a separate pull request")
CHANGED_EXACT = CHANGED + "; if both stay documented and public, " + LIST_ONE
CHANGED_EQUIVALENT = CHANGED + "; " + SAME_RESULT + LIST_ONE
OTHER_LIBRARY = ("Move the existing result to a library that both may import and use it in both places, or keep both "
                 "and say why in the description")
# A planned page.
PAGE_SAME = "Leave the page out and use the existing page, repointing the pull request's own links to it"
PAGE_SAME_HELD = PAGE_SAME + ", and move the page's hold to that page if the hold is still needed"
PAGE_SAME_EDITED = ("Two pages state one result: keep one and retire the other with a move-ledger row (`replaced_by`), "
                    "repointing every link to it")
PAGE_SAME_UNPAGED = ("Link the page to the theorem once the theorem's Lean records the page's prerequisites; until "
                     "then keep it planned and record the theorem as a counterpart with relation `same`")
PAGE_WEAKER = ("If it adds nothing beyond the existing page, leave it out and use that page; otherwise list that page "
               "under `## Proof depends on` when its proof uses it")
PAGE_WEAKER_EDITED = ("If it adds nothing beyond the existing page, retire it to that page with a move-ledger row "
                      "(`replaced_by`); otherwise list that page under `## Proof depends on` when its proof uses it")
PAGE_WEAKER_THEOREM = ("Record the theorem as a counterpart with relation `stronger`, and list the theorem's page, if "
                       "it has one, under `## Proof depends on` when the proof uses it")
PAGE_STRONGER = ("Keep it; a planned existing page whose proof uses this result may list it under "
                 "`## Proof depends on`")
PAGE_STRONGER_THEOREM = "Keep it, and record the theorem as a counterpart with relation `weaker`"
PAGE_SHARED = ("Keep both; when a planned page's proof uses the shared fact, list the other page under the planned "
               "page's `## Proof depends on`")
PAGE_SHARED_THEOREM = "Keep it, and record the theorem as a counterpart with relation `variant`"
ACTIONS = [*ACTION.values(), PRIVATE_ACTION, PROVE_WANTED, UNPROVED, PAGE_TWICE, GRAPH_LINE, GRAPH_LINE_PART,
           EQUIVALENT, EQUIVALENT_DECLARATION, PAGE_EQUIVALENT, HOLD, HOLD_DECLARATION, STALE_LINK, PAGE_SAME_HELD,
           CHANGED_EXACT, CHANGED_EQUIVALENT,
           WANTED_EQUIVALENT, WANTED_PAGED,
           WANTED_UNPAGED, SECOND_WANTED, WANTED_PRIVATE, WANTED_KEEP, WANTED_STRONGER, WANTED_PAGE, CHANGED,
           OTHER_LIBRARY, PAGE_SAME, PAGE_SAME_EDITED, PAGE_SAME_UNPAGED, PAGE_WEAKER, PAGE_WEAKER_EDITED,
           PAGE_WEAKER_THEOREM, PAGE_STRONGER, PAGE_STRONGER_THEOREM, PAGE_SHARED, PAGE_SHARED_THEOREM]


# --- Git ---------------------------------------------------------------------------------------------------------

def git(*args: str) -> str:
    return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True, encoding="utf-8",
                          errors="replace", check=True).stdout


WARNED: set[str] = set()


def warn(text: str) -> None:
    """Print a message once per run."""
    if text not in WARNED:
        WARNED.add(text)
        print(f"duplicate_check: {text}", file=sys.stderr)


def usable(paths: list[str]) -> list[str]:
    """The paths that Git can be asked for by name: a path holding a line break, or bytes that are not UTF-8, is
    skipped with a message."""
    out = []
    for p in paths:
        if "\n" in p or "\ufffd" in p:
            warn(f"skipping {quoted(p)}: its name holds a line break or bytes that are not UTF-8")
        else:
            out.append(p)
    return out


def batch(objects: list[str]):
    """The bytes of each object Git names by *objects* (`rev:path`, or an object id, much faster for many), through one
    `git cat-file --batch`, in their order; None for one that is missing."""
    if not objects:
        return
    run = subprocess.run(["git", "-C", str(ROOT), "cat-file", "--batch"], input="".join(
        f"{o}\n" for o in objects).encode(), capture_output=True)
    if run.returncode:
        raise subprocess.CalledProcessError(run.returncode, run.args, stderr=run.stderr.decode("utf-8", "replace"))
    data, i = run.stdout, 0
    for _ in objects:
        nl = data.index(b"\n", i)
        head = data[i:nl].split()
        if head[-1] == b"missing":
            i = nl + 1
            yield None
            continue
        size = int(head[2])
        yield data[nl + 1:nl + 1 + size]
        i = nl + 1 + size + 1


def read_blobs(rev: str, paths: list[str]) -> dict[str, str]:
    """{path: text} at rev, through one `git cat-file --batch`; a path missing at rev is left out."""
    paths = usable(paths)
    return {p: blob.decode("utf-8", "replace") for p, blob in zip(paths, batch([f"{rev}:{p}" for p in paths]))
            if blob is not None}


def blob_sizes(rev: str, paths: list[str]) -> dict[str, int]:
    """{path: size in bytes} at rev, through one `git cat-file --batch-check`; a path missing at rev is left out."""
    paths = usable(paths)
    lines = subprocess.run(["git", "-C", str(ROOT), "cat-file", "--batch-check"], input="".join(
        f"{rev}:{p}\n" for p in paths).encode(), capture_output=True, check=True).stdout.decode().splitlines()
    return {p: int(line.split()[2]) for p, line in zip(paths, lines) if not line.endswith(" missing")}


def tree_files(rev: str, *prefixes: str) -> list[str]:
    return usable([p for p in git("ls-tree", "-r", "--name-only", "-z", rev, "--", *prefixes).split("\0") if p])


def changed_files(old: str, new: str) -> list[tuple[str, str]]:
    """(status, path) for each file that differs between two revisions, a rename as a deletion and an addition."""
    fields = git("diff", "--no-renames", "--name-status", "-z", old, new).split("\0")
    pairs = [(fields[k], fields[k + 1]) for k in range(0, len(fields) - 1, 2)]
    kept = set(usable([p for _, p in pairs]))
    return [(status, p) for status, p in pairs if p in kept]


# --- Lean declarations, read from source (no build) ---------------------------------------------------------------

MODIFIERS = {"private", "protected", "public", "noncomputable", "partial", "unsafe", "nonrec", "scoped", "local",
             "meta"}
KEYWORDS = {"theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive", "axiom", "example",
            "opaque", "irreducible_def", "theorem_wanted", "def_wanted"}
NAME = r"[^\s(){}\[\]⦃⦄:,]+"
HEAD = re.compile(r"\s*((?:(?:" + "|".join(MODIFIERS) + r")\s+)*)(\S+)\s+(" + NAME + ")")


LEXEME = re.compile(r"/-|--|(?<![\w'.])r#*\"|\"|'")
DELIMITER = re.compile(r"/-|-/")
STRING = re.compile(r'"(?:\\.|[^"\\])*"', re.S)
CHAR = re.compile(r"'(?:\\.|[^'\\])'")


def mask(text: str) -> tuple[str, str, dict[int, str], list[tuple[int, int]]]:
    """The text with comments, strings and character literals blanked (newlines kept), the text with only comments
    blanked, the docstrings by the line on which each one ends, and where each string or character literal is."""
    code, clean, docs, literals, i, n, line, counted = [], [], {}, [], 0, len(text), 0, 0
    while True:
        match = LEXEME.search(text, i)
        if not match:
            code.append(text[i:])
            clean.append(text[i:])
            break
        start, lexeme = match.start(), match.group()
        code.append(text[i:start])
        clean.append(text[i:start])
        comment = True
        if lexeme == "/-":
            depth, end = 1, n
            for mark in DELIMITER.finditer(text, start + 2):
                depth += 1 if mark.group() == "/-" else -1
                if depth == 0:
                    end = mark.end()
                    break
            if text.startswith("/--", start) and not text.startswith("/--/", start):
                line, counted = line + text.count("\n", counted, end), end
                docs[line] = text[start + 3:end - 2].strip()
        elif lexeme == "--":
            end = text.find("\n", start)
            end = n if end < 0 else end
        elif lexeme == '"':
            literal = STRING.match(text, start)
            end, comment = literal.end() if literal else n, False
        elif lexeme[0] == "r":  # a raw string, r"…" or r#"…"#, which has no escapes
            close = text.find('"' + lexeme[1:-1], match.end())
            end, comment = n if close < 0 else close + len(lexeme) - 1, False
        else:
            literal = CHAR.match(text, start)
            if not literal or (start and (text[start - 1].isalnum() or text[start - 1] in "_'.")):
                code.append("'")
                clean.append("'")
                i = start + 1
                continue
            end, comment = literal.end(), False
        blank = re.sub(r"[^\n]", " ", text[start:end])
        code.append(blank)
        clean.append(blank if comment else text[start:end])
        if not comment:
            literals.append((start, end))
        i = end
    return "".join(code), "".join(clean), docs, literals


def squeezed(text: str, literals: list[tuple[int, int]], start: int, end: int) -> tuple[str, str]:
    """text[start:end] as shown, its layout kept but blank lines, trailing spaces and runs of spaces after the
    indentation dropped, and as compared, all its whitespace squeezed: both outside the literals only, which stay as
    written (`"a  b"` is no `"a b"`)."""
    k = bisect.bisect_left(literals, (start,))
    inside = []
    while k < len(literals) and literals[k][0] < end:
        inside.append(literals[k])
        k += 1
    pieces, held, i = [], [], start
    mark = next(chr(c) for c in range(0xE000, 0xF900) if chr(c) not in text[start:end])  # a character not in it
    for a, b in inside:
        pieces += [text[i:a], f"{mark}{len(held)}{mark}"]
        held.append(text[a:b])
        i = b
    part = "".join(pieces) + text[i:end]
    hole = re.compile(f"{mark}(\\d+){mark}")
    shown = "\n".join(re.sub(r"(?<=\S)\s{2,}", " ", line.rstrip()) for line in part.split("\n") if line.strip())
    return tuple(hole.sub(lambda m: held[int(m.group(1))], form) for form in (shown, " ".join(part.split())))


PROOF_TOKEN = re.compile(r"[(\[{⦃⟨]|[)\]}⦄⟩]|:=|\swhere\b|\n *\| |(?<![\w.'])(?:let|letI|have|haveI|match|with)\b")


def proof_start(body: str, start: int) -> int:
    """Where the proof starts: the first `:=`, ` where` or line-leading `|` at bracket depth 0 after `start` that
    belongs to no `let`, `have` or `match` of the statement; with no proof, the end of the masked body, before any
    trailing comment or docstring."""
    depth, binders, matches, arms = 0, 0, 0, False
    for match in PROOF_TOKEN.finditer(body, start):
        token = match.group()
        if token in "([{⦃⟨":
            depth += 1
        elif token in ")]}⦄⟩":
            depth -= 1
        elif depth == 0:
            if token == "match":
                matches += 1
            elif token == "with":
                arms, matches = arms or matches > 0, max(0, matches - 1)  # the `|` lines after it are its arms
            elif token[0].isalpha():
                binders += 1  # a `let` or `have` of the statement: the next `:=` is its own
            elif token == ":=" and binders:
                binders -= 1
            elif not (arms and token.lstrip().startswith("|")):
                return match.start()
    return len(body.rstrip())


def binder_groups(code: str, raw: str) -> list[str]:
    """The bracketed binder groups of a `variable` command, as written (code is raw with comments blanked)."""
    out, depth, start = [], 0, 0
    for k, c in enumerate(code):
        if c in "({[⦃":
            start = k if depth == 0 else start
            depth += 1
        elif c in ")}]⦄" and depth:
            depth -= 1
            if depth == 0:
                out.append(" ".join(raw[start:k + 1].split()))
    return out


def binder_names(group: str) -> list[str]:
    """The names a binder group binds; none for an anonymous instance binder such as `[Group G]`."""
    inner = group.strip("({[⦃⦄]})")
    depth, colon = 0, -1
    for k, c in enumerate(inner):
        depth += (c in "({[⦃") - (c in ")}]⦄")
        if c == ":" and depth == 0 and not inner.startswith(":=", k):
            colon = k
            break
    if colon < 0:
        return [] if group.startswith("[") else inner.split()
    return inner[:colon].split()


@functools.lru_cache(maxsize=1 << 16)
def words(text: str) -> frozenset[str]:
    return frozenset(part for w in IDENT.findall(text) for part in (w, w.split(".")[0]))


def own_binders(statement: str) -> set[str]:
    """The names a declaration binds itself, in the binder groups before its type's colon."""
    depth = 0
    for k, c in enumerate(statement):
        depth += (c in "({[⦃") - (c in ")}]⦄")
        if c == ":" and depth == 0 and not statement.startswith(":=", k):
            return {n for g in binder_groups(statement[:k], statement[:k]) for n in binder_names(g)}
    return set()


def binder_maps(groups: list[str]) -> tuple[dict, dict]:
    """For applicable: the groups binding each name, and the instance groups mentioning each name."""
    binds, instances = defaultdict(list), defaultdict(list)
    for i, g in enumerate(groups):
        for n in binder_names(g):
            binds[n].append(i)
        if g.startswith("["):
            for w in words(g):
                instances[w].append(i)
    return binds, instances


def applicable(groups: list[str], statement: str, maps: tuple[dict, dict] | None = None) -> list[str]:
    """The binder groups in scope that a statement uses: those naming a variable that it (outside its own binders),
    or a group already chosen, mentions, and the instance binders that mention a chosen variable. Lean's own rule
    decides from elaborated terms; this reads names, so it may keep a group that Lean leaves out. maps is
    binder_maps(groups), which a caller with many statements in one scope builds once."""
    if not groups:
        return []
    binds, instances = maps or binder_maps(groups)
    chosen, stack = set(), []
    for w in words(statement) - own_binders(statement):
        stack += binds.get(w, [])
    while stack:
        i = stack.pop()
        if i in chosen:
            continue
        chosen.add(i)
        stack += [j for w in words(groups[i]) for j in binds.get(w, [])]
        stack += [j for n in binder_names(groups[i]) for j in instances.get(n, [])]
    return [groups[i] for i in sorted(chosen)]


ATTRIBUTE = re.compile(r"\s*@\[")
IN_PREFIX = re.compile(r"\s*(?:open|set_option|omit|include)\b[^\n]*?\sin(?=\s)")
DECLARATION_WORD = re.compile(r"\b(?:" + "|".join(sorted(KEYWORDS - {"example"})) + r")\b")
SCOPES = ("namespace", "section", "mutual", "end")


def skip_prefixes(body: str, pos: int) -> int:
    """The position after the attributes and `open … in`-style prefixes of a command."""
    while True:
        if ATTRIBUTE.match(body, pos):  # attributes, possibly over several lines
            depth, pos = 1, ATTRIBUTE.match(body, pos).end()
            while pos < len(body) and depth:
                depth += {"[": 1, "]": -1}.get(body[pos], 0)
                pos += 1
        elif IN_PREFIX.match(body, pos):
            pos = IN_PREFIX.match(body, pos).end()
        else:
            return pos


def command_of(text: str) -> str:
    """A command's first word after its attributes, prefixes and modifiers."""
    return next((w for w in text[skip_prefixes(text, 0):].split() if w not in MODIFIERS), "")


def starts_declaration(line: str) -> bool:
    """An indented line, or one after a one-line doc comment, that starts a declaration (in a `mutual` block, say)."""
    return bool(DECLARATION_WORD.search(line)) and command_of(line) in KEYWORDS - {"example"}


def unfinished(body: str) -> bool:
    """Whether a declaration's header has not reached its proof, so that a column-0 line continues it."""
    pos = skip_prefixes(body, 0)
    head = HEAD.match(body, pos)
    kind = head.group(2) if head else command_of(body)
    if kind not in ("theorem", "lemma", "def", "abbrev", "instance"):
        return False
    start = head.end() if head else body.index(kind, pos) + len(kind)  # an anonymous instance has no name
    return proof_start(body, start) >= len(body.rstrip())


def attribute_lines(code: str, offsets: list[int]) -> set[int]:
    """The lines that attributes cover, so that a docstring above a multi-line attribute stays its declaration's;
    offsets are the lines' start positions."""
    out, end = set(), 0
    for match in re.finditer(r"@\[", code):
        if match.start() < end:
            continue  # inside the attribute before
        depth, pos = 1, match.end()
        while pos < len(code) and depth:
            depth += {"[": 1, "]": -1}.get(code[pos], 0)
            pos += 1
        end = pos
        out.update(range(bisect.bisect_right(offsets, match.start()) - 1, bisect.bisect_right(offsets, pos)))
    return out


FIELD_ID = r"[^\W\d][\w'!?₀-₉]*"
NO_FIELD = KEYWORDS | MODIFIERS | {"where", "extends", "by", "do", "in", "let", "letI", "have", "haveI", "show", "fun",
                                  "calc", "if", "then", "else", "match", "deriving"}


def field_names(body: str) -> list[str]:
    """The fields a `structure` or `class` command (masked) declares, close to how Autoform's index lists them
    (autoform_cli.lean._fields): the parents its header names after `extends`, then each line after `where` at the
    first field's indentation that starts with a name or a binder group and has a `:`, past a constructor's `mk ::`;
    a field given only a default counts when the structure extends nothing."""
    where = re.search(r"\bwhere\b", body)
    header = body[:where.start()] if where else body
    extends = re.search(r"\bextends\b", header)
    typed = r":(?![:=])" if extends else r":(?!:)"
    out, column = re.findall(rf"({FIELD_ID})\s*:(?![:=])", header[extends.end():]) if extends else [], None
    for line in body[where.end():].split("\n") if where else []:
        text = re.sub(r"@\[[^\]]*\]|\b(?:private|protected)\b", " ", line).strip()
        text = re.sub(rf"^{FIELD_ID}\s*(?:\([^)]*\)\s*)?::\s*", "", text)  # the constructor
        if not text:
            continue
        indent = len(line) - len(line.lstrip())
        column = indent if column is None else column
        if indent < column or text.startswith("deriving"):
            break
        if indent > column:
            continue
        if text[0] in "({[⦃":
            groups = re.findall(rf"[({{\[⦃]([^:()\[\]{{}}]*){typed}", text)
            out += [n for group in groups for n in re.findall(FIELD_ID, group)]
        elif name := re.match(rf"({FIELD_ID})[^:]*?{typed}", text):
            out.append(name.group(1))
    return [n for n in out if n not in NO_FIELD]


def declarations(text: str, path: str) -> list[dict]:
    """The declarations of one Lean file, named by their namespaces as Lean 4 scopes them (one scope per name
    component), private when marked so or, in a `module` file, when neither marked `public` nor in a `public
    section`, each with its statement without comments and the `variable` binder groups in scope that it uses."""
    code, clean, docs, literals = mask(text)
    lines = code.split("\n")
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line) + 1)
    starts = []
    for k, line in enumerate(lines):
        if not line.strip():
            continue
        if line[0].isspace():
            if starts_declaration(line):
                starts.append(k)
            continue
        word = line.split()[0]
        if starts and k - starts[-1] <= CONTINUATION_LINES and word not in KEYWORDS | MODIFIERS | set(SCOPES) and \
                not word.startswith("@[") and unfinished(code[offsets[starts[-1]]:offsets[k] - 1]):
            continue  # the previous declaration's header goes on at column 0
        starts.append(k)
    in_attribute = attribute_lines(code, offsets) if "@[" in code else set()
    module = module_of(path)
    is_module = code.split()[:1] == ["module"]
    out, scopes, file_groups = [], [], []  # scopes: one per name component, each [component, public, groups]
    groups, maps = None, None  # the binder groups in scope and their maps, rebuilt when a scope or a `variable` changes
    for index, k in enumerate(starts):
        end = starts[index + 1] if index + 1 < len(starts) else len(lines)
        body, plain = code[offsets[k]:offsets[end] - 1], clean[offsets[k]:offsets[end] - 1]
        pos = skip_prefixes(body, 0)
        fields = body[pos:].split()
        command = next((w for w in fields if w not in MODIFIERS), "")
        public = scopes[-1][1] if scopes else not is_module
        if command in SCOPES:
            rest = fields[fields.index(command) + 1:]
            parts = rest[0].split(".") if rest and command != "mutual" else [""]
            if command == "end":
                del scopes[max(0, len(scopes) - len(parts)):]
            elif command != "namespace" or rest:
                opened = public or "public" in fields[:fields.index(command)]
                scopes += [[part if command == "namespace" else "", opened, []] for part in parts]
            groups = None
            continue
        if command == "variable":
            after = body.index("variable", pos) + len("variable")
            (scopes[-1][2] if scopes else file_groups).extend(binder_groups(body[after:], plain[after:]))
            groups = None
            continue
        head = HEAD.match(body, pos)
        if not head or head.group(2) not in KEYWORDS or head.group(2) == "example":
            continue
        mods, kind, name = head.group(1).split(), head.group(2), head.group(3).rstrip(".")  # `foo.{u}` is `foo`
        first = head.start(1)
        stop = proof_start(body, head.end())
        full = name[len("_root_."):] if name.startswith("_root_.") else ".".join(
            [scope[0] for scope in scopes if scope[0]] + [name])
        doc_line = k if k in docs else next((d for d in range(k - 1, -1, -1) if d in docs or (
            lines[d].strip() and d not in in_attribute)), None)
        statement, compared = squeezed(clean, literals, offsets[k] + first, offsets[k] + stop)  # comments gone
        if groups is None:
            groups = file_groups + [g for scope in scopes for g in scope[2]]
            maps = binder_maps(groups)
        out.append({"name": full, "kind": kind, "private": "private" in mods or ("public" not in mods and not public),
                    "module": module, "file": path, "line": k + 1 + body.count("\n", 0, first),
                    "statement": statement, "compared": compared,
                    "variables": " ".join(applicable(groups, statement, maps)),
                    "docstring": docs.get(doc_line, "") if doc_line in docs else "",
                    "proof": body[stop:len(body.rstrip())], "complete": not re.search(r"\b(sorry|admit)\b", body),
                    "fields": [f"{full}.{f}" for f in field_names(body[head.end():])] if kind in ("structure", "class")
                    else []})
    return out


def is_library(d: dict) -> bool:
    """A proved theorem or lemma of the four libraries, or a `theorem_wanted` statement of WantedExt: what a new
    statement is compared against."""
    return (d["kind"] in ("theorem", "lemma") and d["complete"] and library_of(d["file"]) in LIBRARIES) or (
        d["kind"] == "theorem_wanted" and library_of(d["file"]) == "WantedExt")


def library_rows(items: list[tuple[str, str]]) -> tuple[list[tuple[dict, dict]], dict[str, str]]:
    """The library theorems of some files, without their proofs, each with its tokens by field, and the kind of
    each of their declarations by name."""
    out, names = [], {}
    for path, text in items:
        for d in declarations(text, path):
            names[d["name"]] = d["kind"]
            if is_library(d):
                d = {k: v for k, v in d.items() if k not in ("proof", "complete", "compared", "fields")}
                out.append((d, {f: [sys.intern(t) for t in tokens(d[f])] for f in Library.FIELDS}))
    return out, names


def is_target(d: dict) -> bool:
    return (d["kind"] in ("theorem", "lemma") and library_of(d["file"]) in LIBRARIES) or d["kind"] == "theorem_wanted"


def imports(text: str) -> list[str]:
    """The modules a Lean file imports directly."""
    out = []
    for line in mask(text)[0].split("\n"):  # once per file
        match = re.match(r"\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.'«»]+)", line)
        if match:
            out.append(match.group(1))
        elif line.strip() and line.split()[0] not in ("module", "prelude"):
            break
    return out


# --- Pages ----------------------------------------------------------------------------------------------------------

OWN, AUTOFORM = "org.atlas-wiki", "org.autoform"
KINDS = {"theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive", "opaque"}
DEFINITIONS = KINDS - {"theorem", "lemma"} | {"def_wanted"}
END_TYPES = {"pdf", "latex", "html", "lean", "generic"}
MATHLIB = "https://github.com/leanprover-community/mathlib4"
DEFAULTS = {"object": {"type": "lean", "uri": "../.."}}  # the graph's links/_defaults.json, which a test compares
NO_ROW = {"id": None, "state": "planned", "name": None, "kind": None, "not_ready": False, "held": False,
          "held_name": None, "others": [], "linked": False}
STATEMENT_SECTIONS = {"statement", "definition", "setting"}
PREREQUISITES = {"depends on", "proof depends on", "informally uses"}
LINK_TARGET = re.compile(r"\]\(\s*(?:<([^<>\n]*)>|([^\s()<>]+))")
REFERENCE = re.compile(r"\[([^\[\]\n]+)\](?:\[([^\[\]\n]*)\])?")
DEFINITION = re.compile(r" {0,3}\[([^\[\]\n]+)\]:[ \t]*<?([^\s<>]+)>?")


def without_comments(line: str, inside: bool) -> tuple[str, bool]:
    """A Markdown line with its HTML comments blanked, and whether a comment is still open at its end."""
    out, i = [], 0
    while i < len(line):
        j = line.find("-->" if inside else "<!--", i)
        if j < 0:
            out.append(" " * (len(line) - i) if inside else line[i:])
            break
        out.append(" " * (j + 3 - i) if inside else line[i:j])
        i, inside = (j + 3, False) if inside else (j, True)
    return "".join(out), inside


def page_lines(text: str) -> list[tuple[str, bool]]:
    """A page's lines below its frontmatter, with HTML comments blanked, each with whether a fenced block holds it."""
    lines = text.splitlines()
    if lines and lines[0].strip() == "---":
        lines = lines[next((k for k in range(1, len(lines)) if lines[k].strip() == "---"), len(lines)) + 1:]
    out, inside, fence = [], False, None
    for line in lines:
        line, inside = without_comments(line, inside)
        marker = re.match(r" {0,3}(`{3,}|~{3,})", line)
        code = fence is not None or marker is not None
        if marker and (fence is None or marker.group(1)[0] == fence):
            fence = marker.group(1)[0] if fence is None else None
        out.append((line.rstrip(), code))
    return out


def heading(line: str) -> tuple[int, str]:
    """A Markdown heading's level and title, in lower case; (0, "") for any other line."""
    match = re.match(r" {0,3}(#{1,6})[ \t]+(.*)", line)
    return (len(match.group(1)), match.group(2).strip().rstrip("#").strip().casefold()) if match else (0, "")


def statement_of(text: str) -> str:
    """A page's statement: its text before the first `## ` heading, without its `# ` title and its comments, and a
    leading `## Statement`, `## Definition` or `## Setting` section, which some pages use for the statement proper."""
    out, leading = [], None
    for line, code in page_lines(text):
        level, title = (0, "") if code else heading(line)
        if level == 2:
            if leading is not None or title not in STATEMENT_SECTIONS:
                break
            leading = True
        elif level != 1 or leading is not None:
            out.append(line)
    return "\n".join(out).strip()


def prerequisite_targets(text: str) -> list[str]:
    """The link targets under a page's `## Depends on`, `## Proof depends on` and `## Informally uses`, in order and
    once: inline links, whatever brackets their text holds, and reference links."""
    lines = [line for line, code in page_lines(text) if not code]
    definitions = {m.group(1).strip().lower(): m.group(2) for m in map(DEFINITION.match, lines) if m}
    out, inside = [], False
    for line in lines:
        level, title = heading(line)
        if level in (1, 2):
            inside = level == 2 and title in PREREQUISITES
        elif inside and not DEFINITION.match(line):
            out += [a or b for a, b in LINK_TARGET.findall(line)]
            out += [definitions[label] for m in REFERENCE.finditer(line) if line[m.end():m.end() + 1] != "("
                    and (label := (m.group(2) or m.group(1)).strip().lower()) in definitions]
    return list(dict.fromkeys(out))


def prerequisites(path: str, text: str) -> set[str]:
    """The pages a page lists as its own prerequisites, by path from the repository's root."""
    base = posixpath.dirname(path)
    return {posixpath.normpath(posixpath.join(base, urllib.parse.unquote(target.split("#")[0])))
            for target in prerequisite_targets(text) if "://" not in target and target.split("#")[0].endswith(".md")}


def local(uri) -> str | None:
    """The path a relative reference in the graph's links/ names from the repository's root, percent-decoded and without
    its query or fragment, as Autoform reads it (autoform_cli.annotations._local); None for any other value."""
    if not isinstance(uri, str) or not uri:
        return None
    try:
        split = urllib.parse.urlsplit(uri)
    except ValueError:
        return None
    path = urllib.parse.unquote(split.path)
    if split.scheme or split.netloc or not path or "\\" in path:
        return None
    return posixpath.normpath(posixpath.join(f"{FOLDER}/links", path))


def is_project(uri) -> bool:
    """Whether a Lean link's uri, read from the graph's links/, names this repository's root."""
    return local(uri) == "."


def subject_page(row: dict) -> str | None:
    """The page a row is about, as sync_wiki.read_subject finds it: its subject's ends must name exactly one Markdown
    file below the graph's roadmap/, and one of them all of it, with no query, fragment or location; otherwise None."""
    pages: dict[str, bool] = {}
    subjects = row.get("subject")
    for end in subjects if isinstance(subjects, list) else []:
        uri = end.get("uri") if isinstance(end, dict) else None
        page = local(uri)
        if page and page.startswith(f"{FOLDER}/roadmap/") and page.endswith(".md"):
            split = urllib.parse.urlsplit(uri)
            pages[page] = pages.get(page, False) or not (split.query or split.fragment or "location" in end)
    return next(iter(pages)) if len(pages) == 1 and any(pages.values()) else None


def module_file(module: str) -> str:
    """The file of a module in the libraries' layout of the revisions being read (LIBRARY)."""
    first, *rest = module.split(".")
    return "/".join([LIBRARY.get(first, first), *rest]) + ".lean"


def module_of(path: str) -> str:
    """The module a Lean file holds, as generate_wiki.module_parts reads it in either layout: its path without
    `.lean`, and without library/ (or library/tests/) above its library."""
    parts = path[:-len(".lean")].split("/")
    if parts[:2] == [SOURCE_FOLDER, "tests"] and len(parts) > 2:
        parts = parts[2:]
    elif parts[0] == SOURCE_FOLDER and len(parts) > 1:
        parts = parts[1:]
    return ".".join(parts)


def library_of(path: str) -> str | None:
    """The library of SOURCES a file is in, in either layout; None for any other file, a test library's included."""
    parts = path.split("/")
    parts = parts[1:] if parts[0] == SOURCE_FOLDER else parts
    return parts[0] if len(parts) > 1 and parts[0] in SOURCES else None


class LayoutError(Exception):
    """A revision with no library folder, or whose links hold rows in both layouts or in neither."""


def library_folders(rev: str) -> dict[str, str]:
    """Each library of SOURCES at *rev*, with its folder there: library/<library>, or <library> at the top in a
    revision from before that layout, as generate_wiki.library_folder finds them in a checkout. A revision with none is
    a LayoutError: the check would read no Lean, and lists nothing silently never."""
    trees = set(git("ls-tree", "-d", "--name-only", rev, "--", *SOURCES,
                    *(f"{SOURCE_FOLDER}/{n}" for n in SOURCES)).split("\n"))
    found = {n: f"{SOURCE_FOLDER}/{n}" if f"{SOURCE_FOLDER}/{n}" in trees else n
             for n in SOURCES if n in trees or f"{SOURCE_FOLDER}/{n}" in trees}
    if not found:
        raise LayoutError(f"no library folder at {LAID_OUT.get(rev, rev)[:12]}: none of {', '.join(SOURCES)} at the "
                          f"top or in {SOURCE_FOLDER}/")
    return found


def libraries_laid_out(rev: str, folders: dict[str, str]) -> str:
    """A tree-ish of *rev* whose libraries sit in *folders*, as graph_folder.laid_out does for the graph's folder:
    *rev* itself when they do, else a tree Git writes (`git mktree`), each library's tree moved there, every file the
    same object, so that a module keeps its path across the move to library/."""
    moves = {n: (own, folders[n]) for n, own in library_folders(rev).items() if folders.get(n, own) != own}
    if not moves:
        return rev

    def entries(tree: str) -> dict[str, str]:
        return {line.split("\t", 1)[1]: line.split("\t", 1)[0]
                for line in git("ls-tree", "-z", "--full-tree", tree).split("\0") if line}

    def mktree(found: dict[str, str]) -> str:
        data = "".join(f"{meta}\t{name}\0" for name, meta in found.items())
        return subprocess.run(["git", "-C", str(ROOT), "mktree", "-z"], input=data, capture_output=True, text=True,
                              check=True).stdout.strip()
    top = entries(rev)
    inner = entries(f"{rev}:{SOURCE_FOLDER}") if top.get(SOURCE_FOLDER, "").split()[1:2] == ["tree"] else {}
    for n, (own, new) in moves.items():
        meta = (top if own == n else inner).pop(n)
        (top if new == n else inner)[n] = meta
    top.pop(SOURCE_FOLDER, None)
    if inner:
        top[SOURCE_FOLDER] = f"040000 tree {mktree(inner)}"
    return mktree(top)


def legacy_name(module: str, name: str, names_in) -> str | None:
    """sync_wiki.legacy_lean_name: the one declaration of the module's file, whose names (structure and class fields
    included) `names_in(file)` gives, whose last name component is the name's; None when there is none or more than
    one. Like the Lean index it counts each full name once; the index keeps one occurrence of a full name, preferring
    a public one, so a name private in this module and public in another may resolve differently (none on main)."""
    last = name.split(".")[-1]
    found = list(dict.fromkeys(n for n in names_in(module_file(module)) if n.split(".")[-1] == last))
    return found[0] if len(found) == 1 else None


def row_state(row: dict) -> dict:
    """What a page's row says, as sync_wiki.page_owner, legacy_pair and graph_batch.page_state read it: "atlas" with
    the declaration of this project it credits (its Lean link to this project with role `states`, or its only such
    link when none has a role, never the first by position), "legacy" with the name an earlier sync wrote, "mathlib"
    for a row flagged as Mathlib's, "other" for a row whose Lean links credit nothing (several, or stated elsewhere),
    and "planned" for a row with no such link; any other link is a reference. With the kind it records, whether it
    is a node still to expand or holds a declaration back, and the declarations it lists as duplicates or holds back
    ("others"), which have its page, but not the one it holds back ("held_name"), which has none, and whether it
    links a Lean declaration at all, as cards.lean_linked reads it ("linked"; a counterpart belongs only on a page
    whose row links none). A legacy row's name
    is resolved by page_rows. A value of the wrong type raises TypeError, AttributeError or ValueError. A row
    whose only Lean link is an unflagged Mathlib reference reads as planned, as for sync_wiki.page_owner, where
    graph_batch.page_state sees a Lean link; main has none."""
    extensions = row.get("extensions", {})
    own, autoform = extensions.get(OWN, {}), extensions.get(AUTOFORM, {})
    ours, mathlib, elsewhere, linked = [], [], False, False
    for end in row.get("object", []):
        end = end if "uri" in end else {**DEFAULTS["object"], **end}  # the links folder's defaults
        role, uri, location = end.get("role"), end.get("uri"), end.get("location")
        if end.get("type") not in END_TYPES:
            elsewhere = elsewhere or role == "states"
        elif end["type"] == "lean" and location is None:
            elsewhere = elsewhere or (role == "states" and not is_project(uri))
        elif end["type"] == "lean":
            linked = linked or location.get("declaration") is not None  # cards.lean_linked
            name = location.get("declaration") if location.get("declaration", "").strip() else None
            if name and is_project(uri):
                ours.append((name, role))
                continue
            if name and isinstance(uri, str) and re.split("[?#]", uri)[0].removesuffix("/").removesuffix(".git") == \
                    MATHLIB:
                mathlib.append(name)
            elsewhere = elsewhere or role == "states"
    held, listed = own.get("held"), own.get("duplicates")
    out = {"id": row.get("id"), "kind": own.get("kind") if own.get("kind") in KINDS else None,
           "not_ready": bool(autoform.get("not_ready")), "held": "held" in own, "state": "planned", "name": None,
           "held_name": held["declaration"] if isinstance(held, dict) and isinstance(held.get("declaration"), str)
           else None, "others": [n for n in (listed if isinstance(listed, list) else []) if isinstance(n, str) and n],
           "linked": linked or (not row.get("object") and "module" in own and "name" in own)}
    states = list(dict.fromkeys(n for n, role in ours if role == "states"))
    names = list(dict.fromkeys(n for n, _ in ours))
    if autoform.get("mathlib") is True:
        out.update(state="mathlib", name=mathlib[0] if len(mathlib) == 1 and not ours else None)
    elif not elsewhere and len(states) == 1:
        out.update(state="atlas", name=states[0])
    elif not elsewhere and not states and len(names) == 1 and all(role is None for _, role in ours):
        out.update(state="atlas", name=names[0])
    elif ours or elsewhere:
        out["state"] = "other"
    elif not row.get("object") and isinstance(own.get("module"), str) and isinstance(own.get("name"), str) and \
            "held" not in own:
        out.update(state="legacy", name=own["name"], module=own["module"])
    return out


def is_exposition(row: dict) -> bool:
    """A planned page that records no kind, is no node still to expand and holds nothing back: nothing counts it."""
    return row["state"] == "planned" and not (row["kind"] or row["not_ready"] or row["held"])


class Revision:
    """A revision's files as fragments.read_links reads them, its entries and their bytes, from Git's objects; also a
    tree that branch() lays out, which fragments.Revision, a commit's, cannot read."""

    KINDS = {"100644": "file", "100755": "file", "040000": "folder", "120000": "link"}  # fragments._kind

    def __init__(self, rev: str):
        self.rev, self.listed, self.objects = rev, {}, {}

    def __repr__(self) -> str:
        return LAID_OUT.get(self.rev, self.rev)[:12]

    def entries(self, folder: str) -> dict[str, str]:
        if folder not in self.listed:
            self.listed[folder] = {}
            for meta, _, path in (r.partition("\t") for r in git("ls-tree", "-r", "-t", "-z", self.rev, "--",
                                                                    folder).split("\0") if r):
                if path.startswith(folder + "/"):
                    mode, _, self.objects[path] = meta.split(" ")
                    self.listed[folder][path] = self.KINDS.get(mode, "other")
        return self.listed[folder]

    def read(self, paths) -> dict[str, bytes]:
        """The bytes of the listed files *paths*, by object id; one missing is left out, as read_blobs leaves it."""
        paths = list(paths)
        return {p: blob for p, blob in zip(paths, batch([self.objects[p] for p in paths])) if blob is not None}


def page_rows(rev: str) -> dict[str, dict]:
    """{page path: row_state(row)} for the rows of the graph's links/ at rev that are about one page (subject_page), a
    legacy row with the declaration its module and name give at rev, or none; a malformed row is skipped with a
    message. The rows are read in the links' layout at rev, as fragments.read_links reads them: in the legacy form,
    their references relative to links/. A revision with rows in both layouts, or in neither, is a LayoutError."""
    tree, out = Revision(rev), {}
    try:
        if fragments.links_layout(tree, FOLDER) == "none":
            raise fragments.LayoutError(f"{tree!r} has no rows in {FOLDER}/links/, in either layout")
        links = fragments.read_links(tree, FOLDER)
    except fragments.LayoutError as error:
        raise LayoutError(str(error)) from None
    for link in links:
        try:
            row = link.row  # None for a line or file that holds no JSON object
            if row.get("id") is not None and not isinstance(row["id"], str):
                raise TypeError("id")
            state, page = row_state(row), subject_page(row)
        except (ValueError, TypeError, AttributeError, KeyError, RecursionError):
            warn(f"skipping the malformed row {quoted(link.path)}, line {link.line}, at {tree!r}")
            continue
        if page:
            out[page] = state
    legacy = {p: r for p, r in out.items() if r["state"] == "legacy"}
    texts = read_blobs(rev, list({module_file(r["module"]) for r in legacy.values()}))
    found = {f: [n for d in declarations(t, f) for n in [d["name"], *d["fields"]]] for f, t in texts.items()}
    for p, r in legacy.items():
        out[p] = dict(r, name=legacy_name(r["module"], r["name"], lambda f: found.get(f, [])))
    return out


def is_statement_page(path: str) -> bool:
    return path.startswith(f"{FOLDER}/roadmap/") and path.endswith(".md") and posixpath.basename(path) != "README.md"


# --- Retrieval ------------------------------------------------------------------------------------------------------

STOP = set("""a an and are as at be by for from if in into is it its of on or such that the then this to with which
where when whose we let all any each every there their these those than not no only also both either one two can may
has have holds hold given gives give show shows shown note our over under via up so do does theorem lemma def abbrev
private public protected noncomputable instance fun by using else match return true false prop type sort example
theorem_wanted def_wanted""".split())
IDENT = re.compile(r"[^\W\d][\w'!?₀-₉]*(?:\.[^\W\d][\w'!?₀-₉]*)*|\d+")
PART = re.compile(r"[A-Z]+(?=[A-Z][a-z])|[A-Z]?[a-z]+|[A-Z]+|\d+|[^\W\d_a-zA-Z]+")


@functools.lru_cache(maxsize=1 << 18)
def word_parts(word: str) -> tuple[str, ...]:
    out = []
    for component in re.split(r"[._'!?₀-₉]+", word):
        for part in PART.findall(component):
            t = part.lower()
            if len(t) > 3 and t.endswith("s") and not t.endswith("ss"):
                t = t[:-1]
            if t not in STOP and not (len(t) == 1 and t.isascii()):
                out.append(t)
    return tuple(out)


def tokens(text: str) -> list[str]:
    """Identifier parts (split at dots, underscores and case changes, lower case, a plural `s` dropped), words and
    mathematical symbols; stop words, keywords and single ASCII letters are left out."""
    out = [t for word in IDENT.findall(text or "") for t in word_parts(word)]
    return out + re.findall(r"[^\w\s\x00-\x7f]", text or "")


class BM25:
    """Okapi BM25 over token lists, with postings in compact arrays."""

    def __init__(self, documents: list[list[str]], k1: float = 1.2, b: float = 0.75):
        self.k1, self.b = k1, b
        self.ids: dict[str, array.array] = defaultdict(lambda: array.array("I"))
        self.tfs: dict[str, array.array] = defaultdict(lambda: array.array("H"))
        self.lengths = array.array("I", (len(d) for d in documents))
        for i, document in enumerate(documents):
            for t, n in Counter(document).items():
                self.ids[t].append(i)
                self.tfs[t].append(min(n, 65535))
        self.average = sum(self.lengths) / max(1, len(self.lengths))

    def scores(self, query: list[str], max_share: float = 0.25) -> dict[int, float]:
        """Scores of the documents that share a term with the query; terms in more than a quarter of a large
        collection, which weigh almost nothing, are skipped."""
        n, out = len(self.lengths), defaultdict(float)
        for t in set(query):
            ids = self.ids.get(t)
            if not ids or len(ids) > max(1000, max_share * n):
                continue
            idf = math.log(1 + (n - len(ids) + 0.5) / (len(ids) + 0.5))
            k1, b, average = self.k1, self.b, self.average
            for i, tf in zip(ids, self.tfs[t]):
                out[i] += idf * tf * (k1 + 1) / (tf + k1 * (1 - b + b * self.lengths[i] / average))
        return out


def ranked(scores: dict[int, float], keep, limit: int = 500) -> list[int]:
    """The best `limit` documents that `keep` keeps, best first."""
    best = heapq.nlargest(2 * limit, scores.items(), key=lambda kv: kv[1])
    if len(best) < len(scores) and sum(1 for i, _ in best if keep(i)) < limit:
        best = sorted(scores.items(), key=lambda kv: -kv[1])
    return [i for i, _ in best if keep(i)][:limit]


def fused(lists: list[list[int]], c: int = 60) -> dict[int, float]:
    """Reciprocal-rank fusion of ranked lists."""
    out = defaultdict(float)
    for items in lists:
        for rank, i in enumerate(items[:500]):
            out[i] += 1 / (c + rank + 1)
    return out


class Library:
    """The proved theorems and lemmas and the planned pages at the base, with their lexical indexes."""

    FIELDS = ("name", "docstring", "statement")

    def __init__(self, theorems: list[dict], pages: list[dict], parts: list[dict] | None = None):
        self.theorems, self.pages = theorems, pages
        parts = parts or [{f: tokens(d[f]) for f in self.FIELDS} for d in theorems]
        self.index = {f: BM25([p[f] for p in parts]) for f in self.FIELDS}
        self.index["all"] = BM25([p["name"] + p["docstring"] + p["statement"] for p in parts])
        self.page_index = BM25([tokens(p["statement"]) for p in pages])
        self.by_module = defaultdict(list)
        for i, d in enumerate(theorems):
            self.by_module[d["module"]].append(i)

    def nearest(self, query: dict[str, str], keep) -> tuple[list[int], dict[int, float]]:
        q = {f: tokens(query.get(f, "")) for f in self.FIELDS}
        everything = q["name"] + q["docstring"] + q["statement"]
        scores = {f: self.index[f].scores(q[f]) for f in self.FIELDS}
        scores["all"] = self.index["all"].scores(everything)
        return ranked(fused([ranked(s, keep) for s in scores.values()]), keep), scores["all"]

    def in_scope(self, modules: list[str], scores: dict[int, float], keep, n: int) -> list[int]:
        """Up to n public theorems of the modules, taken in turn across them, each module's by score."""
        lists = [sorted((i for i in self.by_module.get(m, ()) if not self.theorems[i]["private"] and keep(i)),
                        key=lambda i: -scores.get(i, 0)) for m in modules]
        lists = sorted((items for items in lists if items), key=lambda items: -scores.get(items[0], 0))
        picked, depth = [], 0
        while len(picked) < n and any(depth < len(items) for items in lists):
            picked += [items[depth] for items in lists if depth < len(items)][:n - len(picked)]
            depth += 1
        return picked


# --- The branch -----------------------------------------------------------------------------------------------------

def normal(text: str) -> str:
    return " ".join((text or "").split())


def key(d: dict) -> tuple[str, str]:
    """A declaration's identity: its name, and for a private one also its file, as private names are per file."""
    return d["name"], d["file"] if d["private"] else ""


class TooManyTargets(Exception):
    pass


# {tree-ish read: the revision it lays out}, for messages: a revision from before the move is read through a tree
# with its folder renamed (graph_folder.laid_out).
LAID_OUT: dict[str, str] = {}


def changed_texts(base: str, head: str, paths: list[str]) -> tuple[dict[str, str], dict[str, str]]:
    """The changed files at base and at head, without a file that is larger than MAX_BYTES at either, which is not
    read."""
    old, new = blob_sizes(base, paths), blob_sizes(head, paths)
    for p in paths:
        if max(old.get(p, 0), new.get(p, 0)) > MAX_BYTES:
            warn(f"skipping {quoted(p)}: larger than {MAX_BYTES} bytes")
    small = [p for p in paths if max(old.get(p, 0), new.get(p, 0)) <= MAX_BYTES]
    return read_blobs(base, small), read_blobs(head, small)


def branch(base: str, head: str, library: str, max_targets: int | None = None) -> dict:
    """What the branch adds, changes and deletes from base to head, and the library at the tip it targets. Raise
    TooManyTargets before reading the library when the branch has more than max_targets candidate targets, and
    graph_folder.FolderError for a revision with both folders or neither roadmap, and LayoutError for one with no
    library folder."""
    global FOLDER, LIBRARY
    # The graph is read in the target branch's folder: a base or head from before the move to graph/ (or after it,
    # against a branch from before) is read as if its folder had that name, so that every page keeps its path.
    FOLDER = graph_folder.at(library, ROOT)
    # The Lean likewise, in the target's libraries' layout; a library the target lacks takes the layout of the others.
    found = library_folders(library)
    under = any(folder.startswith(f"{SOURCE_FOLDER}/") for folder in found.values())
    LIBRARY = {n: found.get(n, f"{SOURCE_FOLDER}/{n}" if under else n) for n in SOURCES}
    laid = {}
    for rev in (base, head):
        tree = graph_folder.laid_out(rev, FOLDER, ROOT)
        LAID_OUT[tree] = rev
        laid[rev] = libraries_laid_out(tree, LIBRARY)
        LAID_OUT[laid[rev]] = rev
    base, head = laid[base], laid[head]
    changed = changed_files(base, head)
    lean = [p for _, p in changed if p.endswith(".lean") and library_of(p)]
    old, new = changed_texts(base, head, lean)
    before = {key(d): d for p, t in old.items() for d in declarations(t, p)}
    after = {key(d): d for p, t in new.items() for d in declarations(t, p)}
    imported = {p: imports(t) for p, t in new.items()}

    def shape(d: dict) -> tuple[str, str, str]:
        return d["name"], d["compared"], normal(d["variables"])
    moved = {shape(d) for k, d in before.items() if d["private"] and k not in after}  # a private one in a moved file
    targets = [dict(d, imports=imported[d["file"]], base_file=before[key(d)]["file"] if key(d) in before else None)
               for d in after.values() if is_target(d) and (key(d) not in before or shape(before[key(d)]) != shape(d))
               and not (d["private"] and shape(d) in moved)]
    deleted = {k for k in before if k not in after}
    pages_changed = [(status, p) for status, p in changed if is_statement_page(p)]

    # Pages: an added or edited planned page whose article is new, or whose statement changed, is a target.
    page_targets, deleted_pages, deleted_ids = [], set(), set()
    if pages_changed or any(p.startswith(f"{FOLDER}/links/") for _, p in changed):
        rows_before, rows_after = page_rows(base), page_rows(head)
        path_of = {r["id"]: p for p, r in rows_before.items() if r["id"]}
        deleted_ids = set(path_of) - {r["id"] for r in rows_after.values() if r["id"]}
        deleted_pages = {p for status, p in pages_changed if status == "D"
                         and (rows_before.get(p) or {}).get("id") in deleted_ids | {None}}  # not a moved article
        texts = changed_texts(base, head, [p for status, p in pages_changed if status in ("A", "M")])[1]
        old_texts = read_blobs(base, [path_of.get((rows_after.get(p) or {}).get("id"), p) for p in texts])
        for p, text in texts.items():
            row = rows_after.get(p) or NO_ROW
            if row["state"] in ("mathlib", "other"):
                continue  # credited at head, or stated elsewhere
            old_path = path_of.get(row["id"], p)
            if old_path in old_texts and normal(statement_of(old_texts[old_path])) == normal(statement_of(text)):
                continue  # the same article with the same statement, perhaps moved
            page_targets.append(dict(row, path=p, old_path=old_path if old_path in old_texts else None,
                                     statement=statement_of(text), depends_on=prerequisites(p, text)))
    unlinked = [t for t in page_targets if t["state"] not in ("atlas", "legacy")]  # linked: checked below
    if max_targets is not None and len(targets) + len(unlinked) > max_targets:
        raise TooManyTargets(len(targets) + len(unlinked))
    if not targets and not page_targets:
        return {"targets": [], "page_targets": [], "deleted_pages": set(), "deleted_ids": set(), "page_of": {},
                "held_on": {}, "library": Library([], [], [])}

    files = [p for p in tree_files(library, *LIBRARY.values()) if p.endswith(".lean")]
    items = list(read_blobs(library, files).items())
    rows, kinds = [], {}
    with concurrent.futures.ProcessPoolExecutor() as pool:
        for chunk, chunk_kinds in pool.map(library_rows, [items[k:k + 500] for k in range(0, len(items), 500)]):
            rows += [r for r in chunk if key(r[0]) not in deleted]
            kinds.update(chunk_kinds)
    del items  # the files' text, which only the rows needed
    names = set(kinds) - {k[0] for k in deleted} | {k[0] for k in after}  # the declarations at head, nearly
    theorems = [r[0] for r in rows]
    # A row that names a declaration that exists credits it; one that names nothing that exists credits nothing. A
    # legacy row's name is the declaration page_rows found at head, if any.
    page_targets = [dict(t, stale=t["state"] in ("atlas", "legacy")) for t in page_targets
                    if not (t["state"] == "atlas" and t["name"] in names or t["state"] == "legacy" and t["name"])]
    if max_targets is not None and len(targets) + len(page_targets) > max_targets:
        raise TooManyTargets(len(targets) + len(page_targets))

    # The pages of the target branch: a theorem's own page, and the pages shown as candidates: the planned ones,
    # and for a page target also those of definitions, wanted statements and Mathlib, but no exposition.
    rows_library = page_rows(library)
    page_of = {name: (p, r["id"]) for p, r in rows_library.items()  # a duplicate has the listing page
               for name in ([r["name"]] if r["state"] in ("atlas", "legacy") and r["name"] else []) + r["others"]}
    held_on = {r["held_name"]: (p, r["id"]) for p, r in rows_library.items() if r["held_name"]}  # no page
    for d in theorems + targets:
        d["page"], d["held_on"] = page_of.get(d["name"]), held_on.get(d["name"])
    shown_theorems = {d["name"] for d in theorems if d["kind"] != "theorem_wanted" and not d["private"]}
    def in_pool(p: str) -> bool:
        row = rows_library.get(p)
        if row is None or row["id"] in deleted_ids:
            return row is None  # a page with no row is planned; a deleted article's page is gone
        if row["state"] == "planned":
            return not is_exposition(row)
        return bool(page_targets) and row["name"] not in shown_theorems  # a theorem's page is shown with it
    pool = [p for p in tree_files(library, f"{FOLDER}/roadmap/")
            if is_statement_page(p) and p not in deleted_pages and in_pool(p)]
    pages = []
    for p, text in read_blobs(library, pool).items():
        row = rows_library.get(p) or NO_ROW
        kind = row["kind"] if row["state"] == "planned" else kinds.get(row["name"] or "")
        pages.append(dict(row, path=p, statement=statement_of(text), declaration_kind=kinds.get(row["name"] or ""),
                          group="definition" if kind in DEFINITIONS else "result"))
    return {"targets": targets, "page_targets": page_targets, "deleted_pages": deleted_pages,
            "deleted_ids": deleted_ids, "page_of": page_of, "held_on": held_on,
            "library": Library(theorems, pages, [r[1] for r in rows]),
            "library_rev": library}


def candidates(b: dict) -> list[dict]:
    """One query per target: the target and its candidates, in the order they are shown. A target that changes an
    existing theorem or page is left out of its own query only."""
    lib, queries, proofs = b["library"], [], {}
    planned = [i for i, page in enumerate(lib.pages) if page["state"] == "planned"]

    def uses(d: dict, t: dict) -> bool:
        """Whether a library theorem's proof names the target: its caller cannot replace it."""
        if d["file"] not in proofs:
            text = read_blobs(b["library_rev"], [d["file"]]).get(d["file"], "")
            proofs[d["file"]] = {e["name"]: set(re.findall(r"[\w.'₀-₉]+", e["proof"]))
                                 for e in declarations(text, d["file"])}
        used = proofs[d["file"]].get(d["name"], set())
        return t["name"] in used or t["name"].rsplit(".", 1)[-1] in used
    targets = b["page_targets"]
    own_pages = {p for t in targets for p in (t["path"], t["old_path"]) if p}  # the branch's own pages, at any address
    own_ids = {t["id"] for t in targets if t["id"]}
    for t in b["targets"]:
        used = set(re.findall(r"[\w.'₀-₉]+", t["proof"]))  # the proof without comments or strings
        named = {".".join(w.split(".")[:n]) for w in used for n in range(1, w.count(".") + 2)}  # `foo.mp` names foo

        def keep(i: int, strict: bool = True) -> bool:
            d = lib.theorems[i]
            if key(d) == key(t) and d["file"] in (t["file"], t.get("base_file")):
                return False  # the target itself, as the target branch has it
            if d["private"] and d["file"] != t["file"]:
                return True  # the new proof cannot name a private theorem of another file
            return d["name"] not in named and not (strict and d["name"].rsplit(".", 1)[-1] in used)
        near, scores = lib.nearest(t, keep)
        restated = bool(t.get("base_file"))
        top, private = [], 0
        for i in near:
            if len(top) == K:
                break
            if not (lib.theorems[i]["private"] and private == MAX_PRIVATE) and not (
                    restated and uses(lib.theorems[i], t)):
                top.append(i)
                private += lib.theorems[i]["private"]
        scope = lib.in_scope(t["imports"], scores, lambda i: i not in top and keep(i, strict=False) and not (
            restated and uses(lib.theorems[i], t)), SCOPE)
        # A planned page matters to a declaration that the next graph-sync batch would give a page: a documented
        # public one, or a wanted statement.
        paged = t["kind"] == "theorem_wanted" or (t["docstring"] and not t["private"])
        query = tokens(" ".join([t["name"], t["docstring"], t["statement"]]))
        pages = ranked(lib.page_index.scores(query), lambda i: lib.pages[i]["state"] == "planned" and not lib.pages[i][
            "linked"] and lib.pages[i]["path"] not in own_pages and lib.pages[i]["id"] not in own_ids)[
            :PAGE_K] if planned and paged else []
        queries.append({"target": t, "candidates": [lib.theorems[i] for i in top],
                        "scope": [lib.theorems[i] for i in scope], "pages": [lib.pages[i] for i in pages]})
    for t in targets:
        skip = own_pages | b["deleted_pages"] | t["depends_on"]
        skip_ids = b["deleted_ids"] | own_ids

        def keep_theorem(i: int) -> bool:
            d = lib.theorems[i]
            path, article = d.get("page") or (None, None)
            return not d["private"] and d["kind"] != "theorem_wanted" and path not in skip and article not in skip_ids

        def keep_page(group: str):
            return lambda i: (lib.pages[i]["group"] == group and lib.pages[i]["path"] not in skip
                              and lib.pages[i]["id"] not in skip_ids)
        near, _ = lib.nearest(dict.fromkeys(Library.FIELDS, t["statement"]), keep_theorem)
        scores = lib.page_index.scores(tokens(t["statement"]))
        shown = ranked(scores, keep_page("result"))[:PAGE_K] + ranked(scores, keep_page("definition"))[:DEFINITION_K]
        queries.append({"target": t, "candidates": [lib.theorems[i] for i in near[:PAGE_K]], "scope": [],
                        "pages": [lib.pages[i] for i in shown]})
    return queries


# --- Packet, judge and report ---------------------------------------------------------------------------------------

def clip(text: str, limit: int) -> str:
    """The text, or its start and end around a marker when it is longer than limit, so a conclusion stays shown."""
    text = (text or "").strip()
    if len(text) <= limit:
        return text
    head = limit * 2 // 3
    return f"{text[:head]} … [{len(text) - limit} characters clipped] … {text[head - limit:]}"


SUSPECT = re.compile(r"[^\x20-\x3b\x3d-\x7e\n]|[<&]")  # what JSON output can hold beyond printable ASCII


def escape(match: re.Match) -> str:
    """`<`, `&`, their look-alikes, and every control, format, separator or variation-selector character, as a JSON
    escape: what could close a unit, look like a tag or a line break, or hide text from a reader."""
    c = match.group()
    if not (c in "<&\uff1c\ufe64" or unicodedata.category(c) in ("Cc", "Cf", "Zl", "Zp")
            or "\ufe00" <= c <= "\ufe0f" or "\U000e0100" <= c <= "\U000e01ef"):
        return c
    code = ord(c)
    if code > 0xFFFF:  # a surrogate pair, as JSON writes such a character
        code -= 0x10000
        return f"\\u{0xD800 + (code >> 10):04x}\\u{0xDC00 + (code & 0x3FF):04x}"
    return f"\\u{code:04x}"


def quoted(value) -> str:
    """A value as JSON, with every character that escape() names escaped in its strings: no character from the
    repository can start a line, form a tag or hide text."""
    return SUSPECT.sub(escape, json.dumps(value, ensure_ascii=False, indent=1))


def page_kind(page: dict) -> str:
    """What a page is, in words: planned, with what it records, or the page of which declaration."""
    if page.get("stale"):
        return (f"page whose row names {page['name'] or 'a declaration'} by "
                f"{'the module and name an earlier sync wrote' if page['state'] == 'legacy' else 'a Lean link'}, "
                "which credits no declaration at the head")
    if page["state"] == "planned":
        notes = [f"records the kind {page['kind']}" if page["kind"] else "", "a node still to expand"
                 if page["not_ready"] else "", "holds a declaration back" if page["held"] else ""]
        head = "page whose row names a Lean declaration only by a reference and credits none" if page.get(
            "linked") else "planned page (no Lean link)"
        return ", ".join([head] + [n for n in notes if n])
    if page["state"] in ("atlas", "legacy") and page["name"]:
        return f"page of the {page.get('declaration_kind') or 'declaration'} {page['name']}"
    if page["state"] == "legacy":
        return "page whose module and name, which an earlier sync wrote, match no single declaration"
    if page["state"] == "mathlib":
        return f"page of Mathlib's {page['name'] or 'declaration'}"
    return "page whose Lean links credit no declaration"


def unit(label: str, item: dict) -> str:
    """One item as the rubric shows it: a fixed tag and one JSON object of the repository's text."""
    if "path" in item:
        fields = {"kind": page_kind(item), "file": item["path"], "id": item["id"],
                  "statement": clip(item["statement"], 6000)}
    else:
        kind = "theorem_wanted (stated, not proved)" if item["kind"] == "theorem_wanted" else item["kind"]
        fields = {"name": item["name"], "kind": f"{kind}, {'private' if item['private'] else 'public'}",
                  "file": item["file"], "line": item["line"], "docstring": clip(item["docstring"], 1000)}
        if "page" in item:
            fields["page"] = f"{item['page'][0]} ({item['page'][1]})" if item["page"] else "none"
        if item.get("held_on"):
            fields["held back by"] = f"{item['held_on'][0]} ({item['held_on'][1]})"
        if item.get("variables"):
            fields["context from variable"] = clip(item["variables"], 1000)
        fields["statement"] = clip(item["statement"], 2000)
    return f'<unit label="{label}">\n{quoted(fields)}\n</unit>'


def shown(query: dict) -> list[dict]:
    """A query's candidates in the order they are shown and labeled C1, C2, ...: the nearest theorems, those of the
    imported modules, then pages."""
    return query["candidates"] + query["scope"] + query["pages"]


def section(n: int, query: dict) -> str:
    """One target's part of the packet; its heading and its last line are the script's own text."""
    shown_ = shown(query)
    lines = [f"## Target {n}", "", f"Assess the target T against each of the {len(shown_)} candidate(s) below.", "",
             unit("T", query["target"])]
    for k, c in enumerate(shown_, 1):
        lines += ["", unit(f"C{k}", c)]
    lines += ["", f"End of target {n}: assess T against each of C1 to C{len(shown_)}." if shown_ else
              f"End of target {n}: no candidates."]
    return "\n".join(lines) + "\n"


def checked(assessments: list, labels: list[str]) -> list[dict]:
    """The assessments if they are exactly one valid assessment, with a reason, for each label shown; ValueError
    otherwise."""
    seen = Counter()
    for a in assessments:
        if not isinstance(a, dict) or a.get("candidate") not in labels:
            raise ValueError("an assessment of no candidate shown")
        relation, level = a.get("relation"), a.get("level")
        if not (relation in RELATIONS and type(level) is int and ((relation in OVERLAP and level in (2, 3)) or (
                relation, level) in (("unrelated", 0), ("related", 1), ("uncertain", 2)))):
            raise ValueError(f"an invalid assessment of {a['candidate']}")
        if not (isinstance(a.get("reason"), str) and a["reason"].strip()):
            raise ValueError(f"an assessment of {a['candidate']} with no reason")
        seen[a["candidate"]] += 1
    missing, repeated = [c for c in labels if not seen[c]], [c for c in labels if seen[c] > 1]
    if missing or repeated:
        raise ValueError(f"no assessment of {', '.join(missing)}" if missing else
                         f"more than one assessment of {', '.join(repeated)}")
    return assessments


JUDGE_ENV = ("PATH", "HOME", "USER", "LOGNAME", "LANG", "LC_ALL", "LC_CTYPE", "TMPDIR", "SYSTEMROOT")


class Interrupted(Exception):
    """The judge was stopped by a signal (Ctrl-C, say): not worth a retry."""


RUNNING: set = set()  # the judge processes running, to stop on Ctrl-C


def stop(process) -> None:
    """Stop a judge process and everything it started."""
    if hasattr(os, "killpg"):
        try:
            os.killpg(process.pid, 9)
        except (ProcessLookupError, PermissionError):
            pass
    process.kill()


def run_judge(command: str, prompt: str, env: tuple[str, ...], timeout: float) -> str:
    """Run the judge command on one prompt, in an empty temporary directory, with only the variables in JUDGE_ENV
    and env, and its whole process group stopped on timeout; return what it prints."""
    argv = shlex.split(command)
    # The judge runs in an empty directory: its program, and any argument that names a file here, by absolute path.
    program = shutil.which(argv[0])
    argv = [os.path.abspath(program) if program else argv[0]] + [os.path.abspath(a) if os.path.isfile(a) else a
                                                                 for a in argv[1:]]
    with tempfile.TemporaryDirectory(prefix="atlas-duplicate-judge-") as cwd:
        process = subprocess.Popen(argv, cwd=cwd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE, text=True, encoding="utf-8", errors="replace",
                                   env={k: os.environ[k] for k in JUDGE_ENV + env if k in os.environ},
                                   start_new_session=True)
        RUNNING.add(process)
        try:
            out, err = process.communicate(prompt, timeout=timeout)
        except BaseException:  # a timeout: stop the judge and everything it started
            stop(process)
            process.communicate()
            raise
        finally:
            RUNNING.discard(process)
    if process.returncode < 0 or process.returncode == 130:
        raise Interrupted(f"the judge command was stopped by a signal ({process.returncode})")
    if process.returncode:
        raise RuntimeError(f"the judge command exited {process.returncode}: {quoted(err.strip()[-300:])}")
    return out


def answer_of(text: str):
    """The last JSON object in the judge's output that has an `assessments` list, whatever prose or fences surround
    it; None if there is none."""
    decoder, found, start = json.JSONDecoder(), None, text.find("{")
    while start >= 0:
        try:
            value, end = decoder.raw_decode(text, start)
        except (ValueError, RecursionError):
            start = text.find("{", start + 1)
            continue
        if isinstance(value, dict) and isinstance(value.get("assessments"), list):
            found = value
        start = text.find("{", end)
    return found


def judge(command: str, prompt: str, labels: list[str], env: tuple[str, ...] = (), timeout: float = 1800,
          attempts: int = 2) -> list[dict]:
    """Judge one prompt, once more if the answer is not exactly one valid assessment per label (but not after a
    timeout or a signal), and return the assessments; raise the last error if no attempt gives a complete answer."""
    error: Exception = ValueError("no attempt")
    for _ in range(attempts):
        try:
            found = answer_of(run_judge(command, prompt, env, timeout))
            if found is None:
                raise ValueError('the judge printed no {"assessments": [...]} object')
            return checked(found["assessments"], labels)
        except (OSError, RuntimeError, ValueError) as caught:
            error = caught
    raise error


def action(target: dict, candidate: dict, relation: str) -> str:
    """The rubric's suggested action for an overlap of a target with a candidate, checked in the order of the rubric's
    table: page targets, `theorem_wanted` targets, then declarations. A hold (a page holding a declaration back) is no
    page credit, `equivalent` is no licence to link a page, and a counterpart goes only on a page whose row links no
    Lean declaration."""
    same, page = relation in ("exact", "equivalent"), "path" in candidate
    held = candidate["held"] if page else candidate.get("held_on")
    if "path" in target:
        edited = target["old_path"] is not None
        if relation == "exact" and target["held"] and not edited and page and candidate["state"] == "planned" and \
                not candidate["held"] and not candidate.get("linked"):
            return PAGE_SAME_HELD  # a hold sits only on a planned row that links nothing
        if (target["held"] or held) and relation in ("exact", "equivalent", "target_from_candidate"):
            return HOLD
        if target.get("linked") and not page and not (same and candidate.get("page")):
            return STALE_LINK
        if relation == "equivalent":
            return PAGE_EQUIVALENT if page or candidate.get("page") else EQUIVALENT
        if page:
            return {"target_from_candidate": PAGE_WEAKER_EDITED if edited else PAGE_WEAKER,
                    "candidate_from_target": PAGE_STRONGER, "shared_core": PAGE_SHARED}.get(
                relation, PAGE_SAME_EDITED if edited else PAGE_SAME)
        if relation == "exact":
            return (PAGE_SAME_EDITED if edited else PAGE_SAME) if candidate.get("page") else PAGE_SAME_UNPAGED
        return {"target_from_candidate": PAGE_WEAKER_THEOREM, "candidate_from_target": PAGE_STRONGER_THEOREM,
                "shared_core": PAGE_SHARED_THEOREM}[relation]
    elsewhere = candidate.get("private") and candidate.get("file") != target["file"]
    if target["kind"] == "theorem_wanted":
        if held and relation in ("exact", "equivalent", "target_from_candidate"):
            return HOLD
        if page:
            return (WANTED_PAGE if relation == "exact" else EQUIVALENT) if same else WANTED_KEEP
        if candidate["kind"] == "theorem_wanted":
            return SECOND_WANTED if same else WANTED_KEEP
        if relation == "equivalent":
            return WANTED_EQUIVALENT
        if elsewhere and relation in ("exact", "target_from_candidate"):
            return WANTED_PRIVATE
        if relation == "exact":
            return WANTED_PAGED if candidate.get("page") else WANTED_UNPAGED
        return WANTED_STRONGER if relation == "target_from_candidate" else WANTED_KEEP
    if page:
        if held or target.get("held_on"):
            return HOLD_DECLARATION
        if same and target.get("page"):
            return PAGE_TWICE if relation == "exact" else PAGE_EQUIVALENT
        return (GRAPH_LINE if relation == "exact" else EQUIVALENT_DECLARATION) if same else GRAPH_LINE_PART
    if candidate["kind"] == "theorem_wanted":
        return PROVE_WANTED if same or relation == "candidate_from_target" else UNPROVED
    if elsewhere and relation != "shared_core":
        return PRIVATE_ACTION
    library = library_of(candidate["file"])
    if relation != "candidate_from_target" and library not in IMPORTS.get(library_of(target["file"]), {library}):
        return OTHER_LIBRARY
    if target.get("base_file") and relation in ("exact", "equivalent", "target_from_candidate"):
        return {"exact": CHANGED_EXACT, "equivalent": CHANGED_EQUIVALENT}.get(relation, CHANGED)
    return ACTION[relation]


def describe(item: dict) -> str:
    """A theorem with its file and its page, or a page with its article id, for the report."""
    if "path" in item:
        held = "; holds a declaration back" if item.get("held") else ""
        return f"page {quoted(item['path'])} ({quoted(item['id'] or 'no id')}{held})"
    page = f"page {quoted(item['page'][0])} ({quoted(item['page'][1])})" if item.get("page") else "no page"
    if item.get("held_on"):
        page += f", held back by {quoted(item['held_on'][0])} ({quoted(item['held_on'][1])})"
    return (f"{quoted(item['name'])} ({'private, ' if item['private'] else ''}{quoted(item['file'])}, line "
            f"{item['line']}; {page})")


def finding(query: dict, a: dict) -> str:
    """One level-3 overlap, labeled as in the packet (T is the target) so that the judge's reason reads."""
    c = shown(query)[int(a["candidate"][1:]) - 1]
    reason = quoted(normal(a["reason"])[:300])
    return (f"- {a['candidate']}, {describe(c)}: {a['relation']}. Reason given: {reason}. Suggested action: "
            f"{action(query['target'], c, a['relation'])}.")


def what(target: dict) -> str:
    return describe(target) if "path" in target else quoted(target["name"])


OUTPUTS = ("packet.md", "packet.json", "report.md")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--head", default="HEAD", help="the branch to check (default HEAD)")
    parser.add_argument("--main", default="origin/main",
                        help="the branch the pull request targets, whose tip is searched (default origin/main)")
    parser.add_argument("--base", help="the revision new items are counted from (default: merge base of --head and "
                                       "--main)")
    parser.add_argument("--out", type=Path, help="output directory (default: a new temporary directory)")
    parser.add_argument("--judge", help="a command that runs a model without tools on one target's prompt and prints "
                                        "the rubric's JSON")
    parser.add_argument("--judge-env", default="", help="comma-separated variables the judge needs, such as its API "
                                                         "key; it gets no others beyond PATH, HOME and the locale")
    parser.add_argument("--judge-timeout", type=float, default=1800, help="seconds per judge call (default 1800)")
    parser.add_argument("--max-targets", type=int, default=200, help="list and judge at most this many targets "
                                                                      "(default 200)")
    args = parser.parse_args(argv)
    if args.max_targets < 1 or args.judge_timeout <= 0:
        print("duplicate_check: --max-targets and --judge-timeout must be positive", file=sys.stderr)
        return 2
    if args.judge:
        try:
            words = shlex.split(args.judge)
        except ValueError as error:
            words, problem = [], str(error)
        else:
            problem = "" if words and shutil.which(words[0]) else "not found, or not executable"
        if problem:
            print(f"duplicate_check: judge command {args.judge!r}: {problem}", file=sys.stderr)
            return 2
    if args.out and [name for name in OUTPUTS if os.path.lexists(args.out / name)]:
        print(f"duplicate_check: {args.out} holds the output of an earlier run; choose another --out", file=sys.stderr)
        return 2
    try:
        head = git("rev-parse", "--verify", args.head + "^{commit}").strip()
        library = git("rev-parse", "--verify", args.main + "^{commit}").strip()
        base = git("rev-parse", "--verify", args.base + "^{commit}").strip() if args.base else git(
            "merge-base", head, library).strip()
        if subprocess.run(["git", "-C", str(ROOT), "merge-base", "--is-ancestor", base, head]).returncode:
            print(f"duplicate_check: the base {base[:12]} is not an ancestor of {head[:12]}; leave out --base, or "
                  "pass the merge base", file=sys.stderr)
            return 2
        commits = git("rev-list", "--count", f"{base}..{head}").strip()
        print(f"New items: {commits} commit(s) from {base[:12]} to {head[:12]}. "
              f"Existing results: {args.main} at {library[:12]}.", flush=True)
        queries = candidates(branch(base, head, library, args.max_targets))
    except TooManyTargets as error:
        print(f"duplicate_check: {error} targets, more than --max-targets {args.max_targets}; nothing is listed. "
              "Check the base, or raise --max-targets.", file=sys.stderr)
        return 2
    except (graph_folder.FolderError, LayoutError) as error:
        print(f"duplicate_check: {error}", file=sys.stderr)
        return 2
    except (OSError, subprocess.CalledProcessError) as error:
        print(f"duplicate_check: {getattr(error, 'stderr', None) or error}".strip(), file=sys.stderr)
        if "merge-base" in str(getattr(error, "cmd", "")):
            print("duplicate_check: no merge base found; in a shallow clone, fetch more history (git fetch "
                  "--unshallow)", file=sys.stderr)
        return 2
    try:
        out = args.out or Path(tempfile.mkdtemp(prefix="atlas-duplicate-check-"))
        out.mkdir(parents=True, exist_ok=True)
    except OSError as error:
        print(f"duplicate_check: {error}", file=sys.stderr)
        return 2

    def write(name: str, text: str) -> None:
        """Create the file, refusing an existing file or a symbolic link in its place."""
        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
        with os.fdopen(os.open(out / name, flags, 0o644), "w", encoding="utf-8") as f:
            f.write(text)
    rubric = RUBRIC.read_text(encoding="utf-8")
    sections = [section(n, q) for n, q in enumerate(queries, 1)]

    def slim(d: dict) -> dict:
        return {k: v for k, v in d.items() if k not in ("proof", "complete")}
    try:
        write("packet.md", rubric + "\n# Targets\n\n" + f"New items from {base} to {head}; existing results at "
              f"{library}.\n\n" + "\n".join(sections))
        write("packet.json", json.dumps({"base": base, "head": head, "library": library, "queries": [
            {"target": slim(q["target"]), "candidates": [slim(c) for c in shown(q)], "import_scope": len(q["scope"]),
             "pages": len(q["pages"])} for q in queries]}, ensure_ascii=False, indent=1, default=sorted))
    except OSError as error:
        print(f"duplicate_check: {error}", file=sys.stderr)
        return 2
    print(f"{len(queries)} target(s): {out / 'packet.md'}")
    if not args.judge or not queries:
        return 0
    env = tuple(name.strip() for name in args.judge_env.split(",") if name.strip())
    instructions = rubric.split("\n## What to report")[0]  # the script, not the judge, picks the action

    def assess(job: tuple[dict, str]) -> list[dict] | Exception:
        query, text = job
        labels = [f"C{k}" for k in range(1, len(shown(query)) + 1)]
        if not labels:
            return []
        try:
            return [a for a in judge(args.judge, instructions + "\n" + text, labels, env, args.judge_timeout)
                    if a["level"] == 3 and a["relation"] in OVERLAP]
        except (OSError, RuntimeError, ValueError, Interrupted, subprocess.TimeoutExpired) as error:
            return error
    report, status = [f"# Duplicate check of {head[:12]} from {base[:12]} against {library[:12]}", ""], 0
    def interrupt(signum, frame):
        raise KeyboardInterrupt
    saved = {}
    for name in ("SIGTERM", "SIGHUP"):  # a closed terminal or a supervisor stops the judges as Ctrl-C does
        try:
            saved[name] = signal.signal(getattr(signal, name), interrupt)
        except (AttributeError, ValueError):  # no such signal here, or not the main thread
            pass
    pool = concurrent.futures.ThreadPoolExecutor(max_workers=4)
    futures = [pool.submit(assess, job) for job in zip(queries, sections)]
    try:
        results = [future.result() for future in futures]
    except KeyboardInterrupt:  # keep what was judged; the rest is not judged
        pool.shutdown(wait=False, cancel_futures=True)
        for process in list(RUNNING):
            stop(process)
        results = [f.result() if f.done() and not f.cancelled() else Interrupted("stopped") for f in futures]
        status = 130
    else:
        pool.shutdown()
    finally:
        for name, handler in saved.items():
            signal.signal(getattr(signal, name), handler)
    failed = []
    for n, (query, found) in enumerate(zip(queries, results), 1):
        if isinstance(found, Exception):
            print(f"duplicate_check: target {n}: {found}", file=sys.stderr)
            failed.append(f"target {n} ({what(query['target'])})")
            status = status or 1
        elif found:
            report += [f"## Target {n} (T): {what(query['target'])}"] + [finding(query, a) for a in found] + [""]
    if failed:
        report.append(f"Not judged (no complete answer after a retry, a timeout or Ctrl-C): {', '.join(failed)}.")
    elif len(report) == 2:
        report.append("No level-3 overlap.")
    try:
        write("report.md", "\n".join(report) + "\n")
    except OSError as error:
        print(f"duplicate_check: {error}", file=sys.stderr)
        return 2
    print("\n".join(report))
    return status


if __name__ == "__main__":
    sys.exit(main())
