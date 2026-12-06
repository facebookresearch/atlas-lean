#!/usr/bin/env python3
"""List the existing results nearest to each new theorem and planned page of a branch, for a duplicate check.

    python3 scripts/duplicate_check.py [--head REV] [--base REV] [--main REF] [--out DIR] [--judge CMD]

The targets are the theorems and lemmas that the branch adds or whose statement it changes in MathlibExt, CSLibExt,
PhyslibExt and Domains, its new `theorem_wanted` statements, and its new planned pages (statement pages under
blueprint/roadmap/ that no row of blueprint/links/ links to a declaration). `--base` defaults to the merge base of
`--head` (default HEAD) and `--main` (default origin/main): the library a reviewer compares against.

For each declaration it retrieves the 10 nearest proved theorems and lemmas of the four libraries at the base, and up
to 5 public theorems of the modules the new file imports directly, taken in turn across those modules. For a page it
retrieves the 5 nearest public theorems and the 5 nearest planned pages. Nearness is lexical: BM25 over the name,
docstring and source statement, split into identifier parts, fused by reciprocal rank. The new item itself, the
branch's other new items, what the branch deletes, theorems the new proof names, and a page's own `## Depends on`
links are left out.

It writes DIR/packet.md (scripts/duplicate_check/RUBRIC.md, then one section per target) and DIR/packet.json, by
default in a folder of the system's temporary directory named after the head. An agent judges the packet by the
rubric, as the atlas-duplicate-check skill says. With `--judge CMD`, the command is run once per target, four at a
time, with the rubric and that target's section on standard input, and must print the JSON object the rubric asks for;
DIR/report.md then lists the level-3 overlaps with the rubric's suggested action for each. `--judge` refuses a branch
with more than `--max-targets` targets (default 200), as each target is one model call. Nothing here is a gate: the
exit status is 0 whatever is found, 2 for a usage or Git error or too many targets to judge, and 1 when a judge
command fails.
"""
from __future__ import annotations

import argparse
import array
import concurrent.futures
import functools
import heapq
import json
import math
import posixpath
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RUBRIC = Path(__file__).resolve().parent / "duplicate_check" / "RUBRIC.md"
LIBRARIES = ("MathlibExt", "CSLibExt", "PhyslibExt", "Domains")
ROADMAP = "blueprint/roadmap/"
K, SCOPE, PAGE_K = 10, 5, 5
OVERLAP = ("exact", "equivalent", "target_from_candidate", "candidate_from_target", "shared_core")
RELATIONS = OVERLAP + ("related", "unrelated", "uncertain")
# The suggested actions, as the table in RUBRIC.md words them.
ACTION = {
    "exact": "Drop it and cite the existing result, or derive one from the other in a line",
    "equivalent": "Drop it and cite the existing result, or derive one from the other in a line",
    "target_from_candidate": "Derive it from the existing result, or drop it and cite that",
    "candidate_from_target": "Keep it if it generalizes the existing result, and consider deriving that from it",
    "shared_core": "Factor the shared core into one public lemma, or cite the existing result in the new proof when it "
                   "is public",
}
PAGE_ACTION = {
    "exact": "Drop the page, or retire it to the existing result",
    "equivalent": "Drop the page, or retire it to the existing result",
    "target_from_candidate": "If it adds nothing beyond the existing result, drop it or state it as a corollary "
                             "citing it; otherwise add a cross-reference",
    "candidate_from_target": "Keep it and add a cross-reference to the existing result",
    "shared_core": "Add a cross-reference; merge only if one page contains the other's whole statement",
}
PRIVATE_ACTION = ("Make one copy public, use it in both places and delete the other; if that would change modules the "
                  "pull request does not otherwise touch, keep both and say why in the description")
WANTED_ACTION = ("Prove the target from the existing theorem, or retire it in favor of that theorem and repoint "
                 "its page")


# --- Git ---------------------------------------------------------------------------------------------------------

def git(*args: str) -> str:
    return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True, check=True).stdout


def read_blobs(rev: str, paths: list[str]) -> dict[str, str]:
    """{path: text} at rev, through one `git cat-file --batch`; a path missing at rev is left out."""
    if not paths:
        return {}
    run = subprocess.run(["git", "-C", str(ROOT), "cat-file", "--batch"], input="".join(
        f"{rev}:{p}\n" for p in paths).encode(), capture_output=True)
    if run.returncode:
        raise subprocess.CalledProcessError(run.returncode, run.args, stderr=run.stderr.decode("utf-8", "replace"))
    data = run.stdout
    out, i = {}, 0
    for p in paths:
        nl = data.index(b"\n", i)
        head = data[i:nl].split()
        if head[-1] == b"missing":
            i = nl + 1
            continue
        size = int(head[2])
        out[p] = data[nl + 1:nl + 1 + size].decode("utf-8", "replace")
        i = nl + 1 + size + 1
    return out


def tree_files(rev: str, *prefixes: str) -> list[str]:
    return [p for p in git("ls-tree", "-r", "--name-only", rev, "--", *prefixes).splitlines() if p]


# --- Lean declarations, read from source (no build) ---------------------------------------------------------------

MODIFIERS = {"private", "protected", "public", "noncomputable", "partial", "unsafe", "nonrec", "scoped", "local",
             "meta"}
KEYWORDS = {"theorem", "lemma", "def", "abbrev", "instance", "structure", "class", "inductive", "axiom", "example",
            "opaque", "irreducible_def", "theorem_wanted", "def_wanted"}
NAME = r"[^\s(){}\[\]⦃⦄:,]+"


LEXEME = re.compile(r"/-|--|\"|'")
DELIMITER = re.compile(r"/-|-/")
STRING = re.compile(r'"(?:\\.|[^"\\])*"', re.S)
CHAR = re.compile(r"'(?:\\.|[^'\\])'")


def mask(text: str) -> tuple[str, dict[int, str]]:
    """The text with comments, strings and character literals blanked (newlines kept), and the docstrings by the
    line on which each one ends."""
    out, docs, i, n = [], {}, 0, len(text)
    while True:
        match = LEXEME.search(text, i)
        if not match:
            out.append(text[i:])
            break
        start, lexeme = match.start(), match.group()
        out.append(text[i:start])
        if lexeme == "/-":
            depth, end = 1, n
            for mark in DELIMITER.finditer(text, start + 2):
                depth += 1 if mark.group() == "/-" else -1
                if depth == 0:
                    end = mark.end()
                    break
            if text.startswith("/--", start) and not text.startswith("/--/", start):
                docs[text.count("\n", 0, end)] = text[start + 3:end - 2].strip()
        elif lexeme == "--":
            end = text.find("\n", start)
            end = n if end < 0 else end
        elif lexeme == '"':
            literal = STRING.match(text, start)
            end = literal.end() if literal else n
        else:
            literal = CHAR.match(text, start)
            if not literal or (start and (text[start - 1].isalnum() or text[start - 1] in "_'.")):
                out.append("'")
                i = start + 1
                continue
            end = literal.end()
        out.append(re.sub(r"[^\n]", " ", text[start:end]))
        i = end
    return "".join(out), docs


PROOF_TOKEN = re.compile(r"[(\[{⦃⟨]|[)\]}⦄⟩]|:=|\swhere\b|\n *\| ")


def proof_start(body: str, start: int) -> int:
    """Where the proof starts: the first `:=`, ` where` or line-leading `|` at bracket depth 0 after `start`."""
    depth = 0
    for match in PROOF_TOKEN.finditer(body, start):
        token = match.group()
        if token in "([{⦃⟨":
            depth += 1
        elif token in ")]}⦄⟩":
            depth -= 1
        elif depth == 0:
            line = body[body.rfind("\n", 0, match.start()) + 1:match.start()]
            if token == ":=" and re.search(r"(?<![\w.'])(let|letI|have|haveI)\b", line):
                continue  # a `let` or `have` inside the statement
            return match.start()
    return len(body)


def declarations(text: str, path: str) -> list[dict]:
    """The declarations of one Lean file: commands that start at column 0, named by their namespaces."""
    code, docs = mask(text)
    lines = code.split("\n")
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line) + 1)
    starts = [k for k, line in enumerate(lines) if line and not line[0].isspace()]
    module = path[:-len(".lean")].replace("/", ".")
    out, namespaces = [], []
    for index, k in enumerate(starts):
        end = starts[index + 1] if index + 1 < len(starts) else len(lines)
        body, raw = code[offsets[k]:offsets[end] - 1], text[offsets[k]:offsets[end] - 1]
        pos = 0
        while re.match(r"\s*@\[", body[pos:]):  # attributes, possibly over several lines
            depth, pos = 1, pos + re.match(r"\s*@\[", body[pos:]).end()
            while pos < len(body) and depth:
                depth += {"[": 1, "]": -1}.get(body[pos], 0)
                pos += 1
        words = body[pos:].split()
        command = next((w for w in words if w not in MODIFIERS), "")
        if command == "namespace" and words[-1] != "namespace":
            namespaces.append(words[words.index("namespace") + 1].split("."))
            continue
        if command in ("section", "mutual"):
            namespaces.append([])
            continue
        if command == "end":
            if namespaces:
                namespaces.pop()
            continue
        head = re.match(r"\s*((?:(?:" + "|".join(MODIFIERS) + r")\s+)*)(\S+)\s+(" + NAME + ")", body[pos:])
        if not head or head.group(2) not in KEYWORDS or head.group(2) == "example":
            continue
        mods, kind, name = head.group(1).split(), head.group(2), head.group(3).rstrip(".")  # `foo.{u}` is `foo`
        first = pos + len(body[pos:]) - len(body[pos:].lstrip())
        stop = proof_start(body, pos + head.end())
        full = name[len("_root_."):] if name.startswith("_root_.") else ".".join(
            [part for parts in namespaces for part in parts] + [name])
        doc_line = next((d for d in range(k - 1, -1, -1) if d in docs or (
            lines[d].strip() and not lines[d].lstrip().startswith("@["))), None)
        out.append({"name": full, "kind": kind, "private": "private" in mods, "module": module, "file": path,
                    "line": k + 1 + body[:first].count("\n"), "statement": raw[first:stop].strip(),
                    "docstring": docs.get(doc_line, "") if doc_line in docs else "",
                    "proof": raw[stop:], "complete": not re.search(r"\b(sorry|admit)\b", body)})
    return out


def is_library(d: dict) -> bool:
    """A proved theorem or lemma of the four libraries: what a new statement is compared against."""
    return d["kind"] in ("theorem", "lemma") and d["complete"] and d["file"].split("/")[0] in LIBRARIES


def library_rows(items: list[tuple[str, str]]) -> list[tuple[dict, dict]]:
    """The library theorems of some files, without their proofs, each with its tokens by field."""
    out = []
    for path, text in items:
        for d in declarations(text, path):
            if is_library(d):
                d = {k: v for k, v in d.items() if k not in ("proof", "complete")}
                out.append((d, {f: tokens(d[f]) for f in Library.FIELDS}))
    return out


def is_target(d: dict) -> bool:
    return (d["kind"] in ("theorem", "lemma") and d["file"].split("/")[0] in LIBRARIES) or d["kind"] == "theorem_wanted"


def imports(text: str) -> list[str]:
    """The modules a Lean file imports directly."""
    out = []
    for line in mask(text)[0].split("\n"):
        match = re.match(r"\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.'«»]+)", line)
        if match:
            out.append(match.group(1))
        elif line.strip() and line.split()[0] not in ("module", "prelude"):
            break
    return out


# --- Pages ----------------------------------------------------------------------------------------------------------

def statement_of(text: str) -> str:
    """A page's statement: its body up to the first `## ` heading."""
    return re.split(r"^## ", text, maxsplit=1, flags=re.M)[0].strip()


def linked_pages(rev: str) -> dict[str, str]:
    """{page path: declaration} for the pages that blueprint/links/ links to a declaration at rev."""
    out = {}
    for text in read_blobs(rev, [p for p in tree_files(rev, "blueprint/links") if p.endswith(".jsonl")]).values():
        for line in text.splitlines():
            row = json.loads(line) if line.strip() else {}
            decl = next((o["location"]["declaration"] for o in row.get("object") or []
                         if isinstance(o, dict) and (o.get("location") or {}).get("declaration")), None)
            for subject in row.get("subject") or []:
                if decl and isinstance(subject, dict) and subject.get("uri", "").startswith("../"):
                    out["blueprint/" + subject["uri"][3:]] = decl
    return out


def depends_on(path: str, text: str) -> set[str]:
    """The pages a page links under its `## Depends on` heading."""
    match = re.search(r"^## Depends on\s*$(.*?)(?=^## |\Z)", text, re.M | re.S)
    base = posixpath.dirname(path)
    return {posixpath.normpath(posixpath.join(base, url.split("#")[0]))
            for url in re.findall(r"\]\(([^)\s]+\.md)(?:#[^)]*)?\)", match.group(1) if match else "")}


def is_statement_page(path: str) -> bool:
    return path.startswith(ROADMAP) and path.endswith(".md") and not path.endswith("README.md")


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


def branch(base: str, head: str) -> dict:
    """What the branch adds, changes and deletes, and the library at its base."""
    changed = [line.split("\t") for line in git("diff", "--no-renames", "--name-status", base, head).splitlines()]
    lean = [p for _, p in changed if p.endswith(".lean") and p.split("/")[0] in LIBRARIES + ("WantedExt",)]
    old, new = read_blobs(base, lean), read_blobs(head, lean)
    old_decls = {p: declarations(t, p) for p, t in old.items()}
    new_decls = {p: declarations(t, p) for p, t in new.items()}
    before = {key(d): d for ds in old_decls.values() for d in ds}
    after = {key(d): d for ds in new_decls.values() for d in ds}
    targets = [dict(d, imports=imports(new[d["file"]])) for ds in new_decls.values() for d in ds if is_target(d) and (
        key(d) not in before or normal(before[key(d)]["statement"]) != normal(d["statement"]))]
    deleted = {k for k in before if k not in after}
    added_pages = [p for status, p in changed if status == "A" and is_statement_page(p)]
    deleted_pages = {p for status, p in changed if status == "D" and is_statement_page(p)}
    head_links = linked_pages(head) if added_pages else {}
    page_texts = read_blobs(head, [p for p in added_pages if p not in head_links])
    page_targets = [{"path": p, "statement": statement_of(t), "depends_on": depends_on(p, t)}
                    for p, t in page_texts.items()]

    files = [p for p in tree_files(base, *LIBRARIES) if p.endswith(".lean")]
    items = list(read_blobs(base, files).items())
    with concurrent.futures.ProcessPoolExecutor() as pool:
        rows = [r for chunk in pool.map(library_rows, [items[k:k + 500] for k in range(0, len(items), 500)])
                for r in chunk if key(r[0]) not in deleted]
    base_links = linked_pages(base) if page_targets else {}
    planned = [p for p in tree_files(base, ROADMAP) if is_statement_page(p) and p not in base_links
               and p not in deleted_pages] if page_targets else []
    pages = [{"path": p, "statement": statement_of(t)} for p, t in read_blobs(base, planned).items()]
    return {"targets": targets, "page_targets": page_targets, "deleted_pages": deleted_pages,
            "page_of": {d: p for p, d in base_links.items()},
            "library": Library([r[0] for r in rows], pages, [r[1] for r in rows])}


def candidates(b: dict) -> list[dict]:
    """One query per target: the target and its candidates, in the order they are shown."""
    lib, own = b["library"], {key(d) for d in b["targets"]}
    queries = []
    for t in b["targets"]:
        named = set(re.findall(r"[\w.'₀-₉]+", t["proof"]))

        def keep(i: int, strict: bool = True) -> bool:
            d = lib.theorems[i]
            return key(d) not in own and d["name"] not in named and not (
                strict and d["name"].rsplit(".", 1)[-1] in named)
        near, scores = lib.nearest(t, keep)
        top = near[:K]
        scope = lib.in_scope(t["imports"], scores, lambda i: i not in top and keep(i, strict=False), SCOPE)
        queries.append({"target": t, "candidates": [lib.theorems[i] for i in top],
                        "scope": [lib.theorems[i] for i in scope]})
    own_pages = {p["path"] for p in b["page_targets"]}
    for t in b["page_targets"]:
        skip = own_pages | b["deleted_pages"] | t["depends_on"]

        def keep_theorem(i: int) -> bool:
            d = lib.theorems[i]
            return not d["private"] and b["page_of"].get(d["name"]) not in skip
        near, _ = lib.nearest(dict.fromkeys(Library.FIELDS, t["statement"]), keep_theorem)
        planned = ranked(lib.page_index.scores(tokens(t["statement"])), lambda i: lib.pages[i]["path"] not in skip)
        queries.append({"target": t, "candidates": [lib.theorems[i] for i in near[:PAGE_K]]
                        + [lib.pages[i] for i in planned[:PAGE_K]], "scope": []})
    return queries


# --- Packet, judge and report ---------------------------------------------------------------------------------------

def clip(text: str, limit: int) -> str:
    text = (text or "").strip()
    return text if len(text) <= limit else text[:limit] + " … [clipped]"


def fence(text: str) -> str:
    """Quoted text that cannot close its code block or its unit."""
    return text.replace("```", "``\u200b`").replace("</unit", "<\u200b/unit")


def unit(label: str, item: dict) -> str:
    """One item as the rubric shows it."""
    if "path" in item:
        return "\n".join([f'<unit label="{label}">', f"kind: planned page; file: {item['path']}",
                          "statement (informal):", "```markdown", fence(clip(item["statement"], 3000)), "```",
                          "</unit>"])
    vis = "private" if item["private"] else "public"
    kind = "theorem_wanted (stated, not proved)" if item["kind"] == "theorem_wanted" else item["kind"]
    return "\n".join([f'<unit label="{label}">', f"name: {item['name']}",
                      f"kind: {kind}, {vis}; file: {item['file']}:{item['line']}",
                      f"docstring: {fence(clip(item['docstring'], 400)) or '(none)'}", "statement (source):",
                      "```lean", fence(clip(item["statement"], 1200)), "```", "</unit>"])


def section(n: int, query: dict) -> str:
    t = query["target"]
    what = f"page `{t['path']}`" if "path" in t else f"`{t['name']}`"
    shown = query["candidates"] + query["scope"]
    lines = [f"## Target {n}: {what}", "", f"Assess the target T against each of the {len(shown)} candidate(s) "
             "below.", "", unit("T", t)]
    for k, c in enumerate(shown, 1):
        lines += ["", unit(f"C{k}", c)]
    return "\n".join(lines) + "\n"


def judge(command: str, prompt: str, labels: list[str], attempts: int = 2) -> list[dict]:
    """Run the judge command on one prompt, once more if it fails, and return its valid assessments."""
    for attempt in range(attempts):
        try:
            run = subprocess.run(shlex.split(command), input=prompt, capture_output=True, text=True, timeout=1800)
            if run.returncode:
                raise RuntimeError(f"the judge command exited {run.returncode}: {run.stderr.strip()[-500:]}")
            text = run.stdout
            found = json.loads(text[text.find("{"):text.rfind("}") + 1] or "null")
            if not isinstance(found, dict) or not isinstance(found.get("assessments"), list):
                raise ValueError('the judge printed no {"assessments": [...]} object')
            break
        except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired):
            if attempt == attempts - 1:
                raise
    valid = []
    for a in found["assessments"]:
        if not isinstance(a, dict):
            continue
        level, relation = a.get("level"), a.get("relation")
        if a.get("candidate") in labels and relation in RELATIONS and level in (0, 1, 2, 3) and (
                (relation in OVERLAP and level >= 2) or (relation, level) in
                (("unrelated", 0), ("related", 1), ("uncertain", 2))):
            valid.append(a)
    return valid


def action(target: dict, candidate: dict, relation: str) -> str:
    """The rubric's suggested action for an overlap of a target with a candidate."""
    if "path" in target:
        return PAGE_ACTION[relation]
    if candidate.get("private") and candidate.get("file") != target["file"] and relation != "shared_core":
        return PRIVATE_ACTION
    if target["kind"] == "theorem_wanted" and relation in ("exact", "equivalent", "target_from_candidate"):
        return WANTED_ACTION
    return ACTION[relation]


def finding(query: dict, a: dict) -> str:
    c = (query["candidates"] + query["scope"])[int(a["candidate"][1:]) - 1]
    if "path" in c:
        existing = f"page `{c['path']}`"
    else:
        existing = f"`{c['name']}` ({'private, ' if c['private'] else ''}{c['file']}:{c['line']})"
    reason = str(a.get("reason", "")).strip()
    return f"- {existing}: {a['relation']}. {reason} Suggested action: {action(query['target'], c, a['relation'])}."


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--head", default="HEAD", help="the branch to check (default HEAD)")
    parser.add_argument("--base", help="the library to compare against (default: merge base of --head and --main)")
    parser.add_argument("--main", default="origin/main", help="the main branch, for the default base")
    parser.add_argument("--out", type=Path, help="output directory")
    parser.add_argument("--judge", help="a command that reads one target's prompt and prints the rubric's JSON")
    parser.add_argument("--max-targets", type=int, default=200, help="judge at most this many targets (default 200)")
    args = parser.parse_args(argv)
    if args.judge:
        try:
            words = shlex.split(args.judge)
        except ValueError as error:
            words, problem = [], str(error)
        else:
            problem = "" if words and shutil.which(words[0]) else "not found"
        if problem:
            print(f"duplicate_check: judge command {args.judge!r}: {problem}", file=sys.stderr)
            return 2
    try:
        head = git("rev-parse", "--verify", args.head + "^{commit}").strip()
        base = git("rev-parse", "--verify", args.base + "^{commit}").strip() if args.base else git(
            "merge-base", head, args.main).strip()
        commits = git("rev-list", "--count", f"{base}..{head}").strip()
        print(f"Comparing {commits} commit(s) from {base[:12]} to {head[:12]}.", flush=True)
        queries = candidates(branch(base, head))
    except (OSError, subprocess.CalledProcessError) as error:
        print(f"duplicate_check: {getattr(error, 'stderr', None) or error}".strip(), file=sys.stderr)
        return 2
    args.out = args.out or Path(tempfile.gettempdir()) / "atlas-duplicate-check" / head[:12]
    args.out.mkdir(parents=True, exist_ok=True)
    rubric = RUBRIC.read_text(encoding="utf-8")
    sections = [section(n, q) for n, q in enumerate(queries, 1)]
    (args.out / "packet.md").write_text(rubric + "\n# Targets\n\n" + f"Base {base}, head {head}.\n\n"
                                        + "\n".join(sections), encoding="utf-8")
    def slim(d: dict) -> dict:
        return {k: v for k, v in d.items() if k not in ("proof", "complete")}
    (args.out / "packet.json").write_text(json.dumps({"base": base, "head": head, "queries": [
        {"target": slim(q["target"]), "candidates": [slim(c) for c in q["candidates"] + q["scope"]],
         "import_scope": len(q["scope"])} for q in queries]}, ensure_ascii=False, indent=1, default=sorted),
        encoding="utf-8")
    print(f"{len(queries)} target(s): {args.out / 'packet.md'}")
    if not args.judge or not queries:
        return 0
    if len(queries) > args.max_targets:
        print(f"duplicate_check: {len(queries)} targets, more than --max-targets {args.max_targets}; the packet is "
              "written but not judged. Check the base, judge the packet in parts, or raise --max-targets.",
              file=sys.stderr)
        return 2
    def assess(job: tuple[dict, str]) -> list[dict] | Exception:
        query, text = job
        labels = [f"C{k}" for k in range(1, len(query["candidates"]) + len(query["scope"]) + 1)]
        try:
            return [a for a in judge(args.judge, rubric + "\n" + text, labels) if a["level"] == 3
                    and a["relation"] in OVERLAP]
        except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired) as error:
            return error
    report, status = [f"# Duplicate check of {head[:12]} against {base[:12]}", ""], 0
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
        results = list(pool.map(assess, zip(queries, sections)))
    failed = []
    for query, text, found in zip(queries, sections, results):
        if isinstance(found, Exception):
            print(f"duplicate_check: {text.splitlines()[0][3:]}: {found}", file=sys.stderr)
            failed.append(text.splitlines()[0][3:].split(":")[0])
            status = 1
        elif found:
            report += [text.splitlines()[0]] + [finding(query, a) for a in found] + [""]
    if failed:
        report.append(f"Not judged, as the judge command failed: {', '.join(failed)}.")
    elif len(report) == 2:
        report.append("No level-3 overlap.")
    (args.out / "report.md").write_text("\n".join(report) + "\n", encoding="utf-8")
    print("\n".join(report))
    return status


if __name__ == "__main__":
    sys.exit(main())
