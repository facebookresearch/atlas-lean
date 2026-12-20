#!/usr/bin/env python3
"""Check scripts/mathgraph-map.jsonl, the record of the pages imported from mathgraph (docs/graph/maintaining.md, The map).

    python scripts/graph/check_mathgraph_map.py [--base REV]

It checks the map's lines (see map_problems) and, with --base, that the map only grows from its state at REV (see
growth_problems) and that each line appended since records a page the change adds (see appended_problems). It writes
nothing: a check that fails names the problems found and exits 1. These are the checks the retired importer,
scripts/import_mathgraph.py, ran with --check-map. Symbolic links are refused on the files whose content it reads, each
checked on the path, from the repository root down, before it is opened (see symlink_on).

Run it with a Python that has Autoform installed, as CI's `check the graph` does.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from pathlib import Path

if __package__:
    from . import fragments
    from . import generate_wiki as wiki
    from . import graph_folder
    from . import sync_wiki as sync
else:
    import fragments
    import generate_wiki as wiki
    import graph_folder
    import sync_wiki as sync
from autoform_cli.markdown import article_parts  # noqa: E402  (autoform/'s, which generate_wiki puts on sys.path)

MAP = wiki.ROOT / "scripts" / "mathgraph-map.jsonl"
SKETCH = "Proof sketch"
# The folder a page of the map lies in: every page the importer wrote lies in a folder a manifest's page_dir could
# name, at least one folder below its subject, in the wiki's folder, blueprint/ or, since the move, graph/
# (graph_folder): a page is named in either, and read in the folder of the tree that holds it.
PAGE_DIR = f"^{graph_folder.PATTERN}/roadmap/[A-Z][A-Za-z]*(?:/[a-z0-9]+(?:-[a-z0-9]+)*)+$"
REVISION = {"type": "string", "pattern": "^[0-9a-f]{40}$"}

# A line of scripts/mathgraph-map.jsonl: its fields, in the order the importer wrote them (see map_line), a Mathlib
# credit last when the line has one, and their schema, whose pending list, key, digests, id, revision and credit are
# those of the importer's manifest rows.
MAP_FIELDS = ("key", "node", "revision", "page", "statement_sha256", "sketch_sha256", "mg_statement_sha256",
              "mg_sketch_sha256", "reference_sha256", "edges_sha256", "pending")
MAP_SCHEMA = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "title": "A line of the mathgraph import map",
    "type": "object",
    "additionalProperties": False,
    "required": list(MAP_FIELDS),
    "properties": {
        "key": {"$ref": "#/$defs/key"},
        "node": {"type": "string", "pattern": "^mg_[0-9a-f]{24}$"},
        "revision": REVISION,
        "page": {"type": "string", "pattern": (f"^{graph_folder.PATTERN}/roadmap/[A-Z][A-Za-z]*"
                                               "(?:/[a-z0-9]+(?:-[a-z0-9]+)*)*/[a-z0-9]+(?:-[a-z0-9]+)*\\.md$")},
        **{name: {"$ref": "#/$defs/sha256"} for name in MAP_FIELDS if name.endswith("_sha256")},
        "pending": {"type": "array", "items": {
            "type": "object",
            "additionalProperties": False,
            "required": ["key", "kind", "reason"],
            "properties": {
                "key": {"$ref": "#/$defs/key"},
                "kind": {"enum": ["statement", "proof"]},
                "reason": {"enum": ["not-imported", "under-review", "source-unverified", "covered-by-generalization"]},
            },
        }},
        "mathlib": {
            "type": "object",
            "additionalProperties": False,
            "required": ["declaration", "module", "rev"],
            "properties": {"declaration": {"$ref": "#/$defs/declaration"}, "module": {"$ref": "#/$defs/module"},
                           "rev": REVISION},
        },
    },
    # A line with a Mathlib credit records a row with no sketch and no pending prerequisite.
    "if": {"required": ["mathlib"]},
    "then": {"properties": {"pending": {"maxItems": 0},
                            "sketch_sha256": {"const": hashlib.sha256(b"").hexdigest()}}},
    "$defs": {
        "key": {"type": "string", "pattern": "^[a-z0-9]+(?:-[a-z0-9]+)*$", "maxLength": 96},
        "sha256": {"type": "string", "pattern": "^[0-9a-f]{64}$"},
        "declaration": {"type": "string", "pattern": "^\\S+$"},
        "module": {"type": "string", "pattern": "^Mathlib(?:\\.[A-Za-z0-9_']+)+$"},
    },
}


# The JSON types MAP_SCHEMA names, as json.loads gives them.
SCHEMA_TYPES = {"object": dict, "array": list, "string": str}
# The keywords MAP_SCHEMA uses, which schema_errors applies; those that only annotate or hold definitions are ignored.
SCHEMA_KEYWORDS = frozenset({"type", "additionalProperties", "required", "properties", "items", "enum", "pattern",
                             "maxLength", "maxItems", "const", "$ref", "if", "then"})
SCHEMA_ANNOTATIONS = frozenset({"$schema", "title", "$defs"})


def schema_errors(instance, schema: dict, path: tuple = ()):
    """What is wrong with *instance* against *schema*, MAP_SCHEMA or a part of it, as Draft 2020-12 says, each as its
    path in the instance and a message: the keywords MAP_SCHEMA uses (SCHEMA_KEYWORDS, additionalProperties only as
    false, const and enum only with strings), in the schema's order, as jsonschema 4.26 applies them and with its
    messages, but for `pattern`, which the whole string must match (re.fullmatch): a JSON Schema validator searches
    for the pattern (re.search), and `$` also matches before a final line break, so that "foo\\n" would match
    `^[a-z]+$`. Any other keyword is refused, so that nothing in the schema goes unchecked."""
    for keyword, value in schema.items():
        if keyword in SCHEMA_ANNOTATIONS or keyword == "then":  # `then` is applied with `if`
            continue
        if keyword not in SCHEMA_KEYWORDS:
            raise ValueError(f"MAP_SCHEMA uses {keyword!r}, which schema_errors does not apply")
        if keyword == "$ref":
            yield from schema_errors(instance, MAP_SCHEMA["$defs"][value.removeprefix("#/$defs/")], path)
        elif keyword == "type":
            if not isinstance(instance, SCHEMA_TYPES[value]):
                yield path, f"{instance!r} is not of type {value!r}"
        elif keyword == "additionalProperties":
            extras = sorted(set(instance) - set(schema.get("properties", {})), key=str) \
                if isinstance(instance, dict) and value is False else []
            if extras:
                yield path, (f"Additional properties are not allowed ({', '.join(repr(extra) for extra in extras)} "
                             f"{'was' if len(extras) == 1 else 'were'} unexpected)")
        elif keyword == "required":
            if isinstance(instance, dict):
                yield from ((path, f"{name!r} is a required property") for name in value if name not in instance)
        elif keyword == "properties":
            if isinstance(instance, dict):
                for name, part in value.items():
                    if name in instance:
                        yield from schema_errors(instance[name], part, (*path, name))
        elif keyword == "items":
            if isinstance(instance, list):
                for index, item in enumerate(instance):
                    yield from schema_errors(item, value, (*path, index))
        elif keyword == "enum":
            if instance not in value:
                yield path, f"{instance!r} is not one of {value!r}"
        elif keyword == "pattern":
            if isinstance(instance, str) and not re.fullmatch(value, instance):
                yield path, f"{instance!r} does not match {value!r} as a whole string"
        elif keyword in ("maxLength", "maxItems"):
            if isinstance(instance, str if keyword == "maxLength" else list) and len(instance) > value:
                yield path, f"{instance!r} {'is expected to be empty' if value == 0 else 'is too long'}"
        elif keyword == "const":
            if instance != value:
                yield path, f"{value!r} was expected"
        elif keyword == "if":
            if next(schema_errors(instance, value, path), None) is None and "then" in schema:
                yield from schema_errors(instance, schema["then"], path)


class Refused(Exception):
    """The map fails a check."""

    def __init__(self, problems: list[str]) -> None:
        super().__init__(f"{len(problems)} problems")
        self.problems = problems


def sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def repo_path(path: Path) -> str:
    try:
        return path.relative_to(wiki.ROOT).as_posix()
    except ValueError:
        return str(path)


def symlink_on(path: Path) -> Path | None:
    """The first component of *path*, a path in the repository, from the repository root down, that is a symbolic
    link; None when none is. A component that is not there ends the search, as nothing can be below it."""
    current = wiki.ROOT
    for part in path.relative_to(wiki.ROOT).parts:
        current = current / part
        if current.is_symlink():
            return current
        if not os.path.lexists(current):
            return None
    return None


def symlink_problem(path: Path) -> str | None:
    """What refuses *path* when it is, or lies below, a symbolic link (see symlink_on), naming the link; None if not."""
    found = symlink_on(path)
    if found is None:
        return None
    where = repo_path(path) if found == path else f"{repo_path(path)}: its folder {repo_path(found)}"
    return f"{where} is a symbolic link; the check reads no path through one"


def input_problems() -> list[str]:
    """Symbolic links on what the importer read before any page, in either layout of the graph's data
    (scripts/graph/fragments.py): the roadmap folder; the links folder and every entry below it, each row's own file
    or, before the cutover, each links file; the taxonomy, its core and its folder of placements and every entry below
    it, or, before the cutover, scripts/taxonomy.json; the card move ledger (its frozen file, its folder of fragments
    and every entry of that folder); and the map."""
    ledger = wiki.ROOT / "scripts" / "card-moves.d"
    paths = [wiki.ROADMAP, sync.LINKS, wiki.TAXONOMY, wiki.PLACEMENTS, wiki.ROOT / fragments.LEGACY_TAXONOMY,
             wiki.ROOT / "scripts" / "card-moves.jsonl", ledger, MAP]
    # Below a folder that is none, only an entry that is a link can be one: the walk follows none.
    tree = fragments.Worktree(wiki.ROOT)
    for folder in (sync.LINKS, wiki.PLACEMENTS):
        if symlink_on(folder) is None and folder.is_dir():
            paths += [wiki.ROOT / path for path, kind in sorted(tree.entries(repo_path(folder)).items())
                      if kind == "link"]
    if symlink_on(ledger) is None and ledger.is_dir():
        paths += sorted(ledger.iterdir())
    return [problem for path in paths if (problem := symlink_problem(path))]


def mathgraph_id(key: str) -> str:
    """mathgraph's id of the result with *key*: `mg_` and the first 24 hex digits of the SHA-256 of `result:<key>`."""
    return "mg_" + sha256(f"result:{key}")[:24]


def article_id(seed: dict) -> str:
    """A page's annotation id, from its seed alone: `af_` and the first 24 hex digits of the SHA-256 of the compact
    JSON array `["<source>","<node>","<revision>"]`."""
    return "af_" + sha256(json.dumps([seed["source"], seed["node"], seed["revision"]], separators=(",", ":")))[:24]


def statement_sha256(page: Path) -> str:
    """The SHA-256 of a page's statement as Autoform reads it: its body before the first `##` section, without its
    title (autoform_cli.markdown.article_parts)."""
    return sha256(article_parts(page.read_text(encoding="utf-8")).statement)


def sketch_sha256(page: Path) -> str | None:
    """The SHA-256 of a planned page's sketch as Autoform reads it (autoform_cli.markdown.article_parts): the body of
    its `## Proof sketch` section, or the empty string when it has none; None when the page has more than one such
    section."""
    sketches = [section.body for section in article_parts(page.read_text(encoding="utf-8")).sections
                if section.title == SKETCH]
    return None if len(sketches) > 1 else sha256(sketches[0] if sketches else "")


def pending_problems(key: str, pending: list[dict]) -> list[tuple[int, str]]:
    """What is wrong with a line's pending list on its own, whatever else the wiki holds, each with the entry's
    position: an entry that names the line's own result, and an entry whose key an earlier entry has."""
    found, listed = [], set()
    for number, entry in enumerate(pending):
        if entry["key"] == key:
            found.append((number, f"{entry['key']} is the row itself"))
        elif entry["key"] in listed:
            found.append((number, f"{entry['key']} is pending twice"))
        listed.add(entry["key"])
    return found


def stem_problem(stem: str) -> str | None:
    """What keeps *stem* from being the file name of a page the importer wrote, whatever its folder: a name reserved
    for folder pages and parts (generate_wiki.RESERVED_SLUGS, sync_wiki.PART), or one longer than a key may be
    (MAP_SCHEMA)."""
    if stem in wiki.RESERVED_SLUGS or sync.PART.fullmatch(stem):
        return "a name reserved for folder pages and parts"
    if len(stem) > MAP_SCHEMA["$defs"]["key"]["maxLength"]:
        return f"longer than a stem may be ({MAP_SCHEMA['$defs']['key']['maxLength']} characters)"
    return None


def map_page_problem(page: str) -> str | None:
    """What keeps *page*, a line's page, from being a path the importer wrote, whatever the wiki holds: every page it
    wrote lies in a folder a manifest's page_dir could name (PAGE_DIR), at least one folder below its subject, under a
    stem a new page could take (see stem_problem)."""
    folder, _, name = page.rpartition("/")
    if not re.fullmatch(PAGE_DIR, folder):
        return f"its folder {folder} is no folder a manifest's page_dir can name, as every page the importer wrote is"
    reserved = stem_problem(name.removesuffix(".md"))
    return f"its file name {name} is {reserved}" if reserved else None


def map_line(row: dict) -> str:
    """A line of the map as the importer wrote it for *row*, without its line break: its fields in MAP_FIELDS' order,
    a pending entry's as key, kind, reason, and then its Mathlib credit, if it has one, as declaration, module, rev, as
    json.dumps writes them, with its default separators (`, ` and `: `) and non-ASCII characters as they are."""
    ordered = {name: row[name] for name in MAP_FIELDS}
    ordered["pending"] = [{name: entry[name] for name in ("key", "kind", "reason")} for entry in row["pending"]]
    if "mathlib" in row:
        ordered["mathlib"] = {name: row["mathlib"][name] for name in ("declaration", "module", "rev")}
    return json.dumps(ordered, ensure_ascii=False)


def map_problems(data: bytes, label: str) -> tuple[list[tuple[int, dict]], list[str]]:
    """The rows of a map, from its bytes, each with its line number, and what is wrong with them, each named by *label*
    and its line: every line must be a JSON object that matches MAP_SCHEMA, each pattern a full-string match (see
    schema_errors), in the form the importer wrote (see map_line), with a key and a page no other line has;
    and the map, unless it is empty, ends in a line break. A line is held to the rules of a manifest row that need
    nothing but the line: its node is mathgraph's id of its key, its pending list passes pending_problems, and its page
    map_page_problem. Across lines, it looks strictly backwards: no pending key of a line is an earlier line's key, as
    the importer refused that row. A line is never judged by a later one, nor against the pages: it keeps its row's
    pending list as it was imported when one of those prerequisites was imported later, below it."""
    if not data:
        return [], []
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError as error:
        return [], [f"{label} is not UTF-8: {error}"]
    lines = text.split("\n")
    problems = []
    if lines[-1]:
        problems.append(f"{label} line {len(lines)}: the map does not end in a line break, as the importer wrote it")
    else:
        lines.pop()
    rows: list[tuple[int, dict]] = []
    seen: dict[str, dict[str, int]] = {"key": {}, "page": {}}
    for number, line in enumerate(lines, 1):
        where = f"{label} line {number}"
        try:
            row = fragments.strict_loads(line)
        except ValueError as error:
            problems.append(f"{where}: not a JSON object: {error}")
            continue
        if not isinstance(row, dict):
            problems.append(f"{where}: not a JSON object")
            continue
        errors = sorted(schema_errors(row, MAP_SCHEMA), key=lambda error: [str(part) for part in error[0]])
        for path, message in errors:
            at = "/".join(str(part) for part in path)
            problems.append(f"{where}: {at}: {message}" if at else f"{where}: {message}")
        if errors:
            continue
        if row["node"] != mathgraph_id(row["key"]):
            problems.append(f"{where}: node {row['node']} is not mathgraph's id of the result {row['key']}, "
                            f"{mathgraph_id(row['key'])}")
        # The rules of a manifest row that a line can be held to on its own (see pending_problems, map_page_problem).
        own = dict(pending_problems(row["key"], row["pending"]))
        problems += [f"{where}: pending/{index}: {problem}" for index, problem in own.items()]
        unwritten = map_page_problem(row["page"])
        if unwritten:
            problems.append(f"{where}: page: {unwritten}")
        # Strictly backwards: a pending key may not be the key of an earlier line, as the importer refused a pending
        # key the map held. An earlier line is never judged by a later one: its pending list is its row's as it was
        # imported, and a prerequisite imported after it was appended below it.
        problems += [f"{where} ({row['key']}): pending/{index}: {entry['key']} is the key of line "
                     f"{seen['key'][entry['key']]}, an earlier line, and a row may not list as pending a key the map "
                     "holds" for index, entry in enumerate(row["pending"])
                     if index not in own and entry["key"] in seen["key"]]
        if line != map_line(row):
            problems.append(f"{where}: it is not written as the importer wrote its row: the fields in the map's "
                            "order, json.dumps's separators `, ` and `: `, non-ASCII characters as they are")
        for field, lines_of in seen.items():
            # A page named in either folder is the same page.
            value = graph_folder.rebase(row[field], graph_folder.NEW) if field == "page" else row[field]
            if value in lines_of:
                problems.append(f"{where}: its {field} {row[field]} is line {lines_of[value]}'s too")
            else:
                lines_of[value] = number
        rows.append((number, row))
    return rows, problems


def annotation_owners(files: dict[Path, list[dict]] | None = None) -> tuple[dict[Path, dict], set[Path]]:
    """Each page's annotation, of the rows *files* as the sync reads them (sync_wiki.read_annotations, which reads them
    afresh without *files*), by the page's resolved path, and the pages with more than one."""
    owners: dict[Path, dict] = {}
    doubled: set[Path] = set()
    for rows in (sync.read_annotations() if files is None else files).values():
        for annotation in rows:
            path = sync.subject_path(annotation)
            if path in owners:
                doubled.add(path)
            owners[path] = annotation
    return owners, doubled


def pinned_mathlib() -> tuple[str | None, str | None]:
    """The Mathlib revision lake-manifest.json pins, as sync_wiki reads it (sync_wiki.mathlib_revision), and None with
    why when it pins none, as when the file is missing or cannot be read, is no JSON object or names no Mathlib
    commit."""
    try:
        revision = sync.mathlib_revision()
    except (OSError, ValueError, AttributeError, TypeError) as error:
        return None, f"lake-manifest.json cannot be read as sync_wiki reads it: {error}"
    if not isinstance(revision, str) or not re.fullmatch(r"[0-9a-f]{40}", revision):
        return None, "lake-manifest.json pins no Mathlib commit"
    return revision, None


def claimants(files: dict[Path, list[dict]], names: set[str]) -> dict[str, list[tuple[Path, str]]]:
    """The pages that credit each of *names*, as sync_wiki reads credit (page_owner), to Mathlib or as a declaration of
    this project, each with the kind of its owner (`mathlib` or `atlas`), as a declaration has one page. A row whose
    credit sync_wiki cannot read one way (CreditError) is no claimant here, as sync_wiki's own checks refuse it; nor is
    a row an earlier sync wrote with a module and a name only, which credits the declaration the Lean index gives it, as
    the build resolves; nor a row whose only link to the declaration is a Mathlib link without the `mathlib` flag, a
    reference that credits nothing."""
    found: dict[str, list[tuple[Path, str]]] = {name: [] for name in names}
    for file_rows in files.values():
        for annotation in file_rows:
            page = sync.subject_path(annotation)
            if page is None:
                continue  # about no one page, which sync_wiki's own checks refuse
            try:
                owner, name, _module = sync.page_owner(annotation)
            except sync.CreditError:
                continue
            if owner != "none" and name in found:
                found[name].append((page, owner))
    return found


def claim_problems(name: str, claims: list[tuple[Path, str]], own: Path) -> list[str]:
    """Each page that credits the Mathlib declaration *name* (see claimants) other than *own*, the page of an appended
    line of the map; a declaration has one page."""
    how = {"mathlib": "to Mathlib", "atlas": "as a declaration of this project"}
    return [f"{repo_path(page)} credits {name} {how[owner]} too; a declaration has one page" for page, owner in claims
            if page.resolve() != own.resolve()]


def credit_text(owner: tuple[str, str | None, str | None]) -> str:
    """What sync_wiki.page_owner's reading of a row says it credits, in words."""
    kind, name, module = owner
    if kind == "mathlib":
        return f"the Mathlib declaration {name}" + (f" in {module}" if module else "")
    return f"the declaration {name} of this project" if kind == "atlas" else "no declaration"


def git(*args: str) -> subprocess.CompletedProcess:
    """A git command run in the repository, its output in bytes; its exit status is the caller's to read."""
    return subprocess.run(["git", "-C", str(wiki.ROOT), *args], capture_output=True, check=False)


def base_map(rev: str) -> tuple[bytes, str]:
    """The map's bytes at the commit *rev* names, read from git, and the commit; empty bytes when the map is absent
    there. Refused when *rev* names no commit of the repository, or the map is no regular file there."""
    relative = MAP.relative_to(wiki.ROOT).as_posix()
    found = git("rev-parse", "--verify", "--quiet", f"{rev}^{{commit}}") if rev and not rev.startswith("-") else None
    if found is None or found.returncode != 0:
        raise Refused([f"--base {rev!r} names no commit of the repository; fetch it first, as CI's check of the graph does "
                       "(git fetch --no-tags --depth=1 origin <commit>)"])
    commit = found.stdout.decode("ascii").strip()
    listed = git("ls-tree", "-z", commit, "--", relative)
    if listed.returncode != 0:
        raise Refused([f"the tree of {commit} cannot be read: {listed.stderr.decode(errors='replace').strip()}"])
    if not listed.stdout:
        return b"", commit
    mode, kind, blob = listed.stdout.split(b"\t", 1)[0].decode("ascii").split()
    if kind != "blob" or mode not in ("100644", "100755"):
        raise Refused([f"{relative} at {commit} is no regular file (mode {mode})"])
    read = git("cat-file", "blob", blob)
    if read.returncode != 0:
        raise Refused([f"{relative} at {commit} cannot be read: {read.stderr.decode(errors='replace').strip()}"])
    return read.stdout, commit


def in_one_folder(data: bytes) -> bytes:
    """The map's bytes with every page named in the folder graph/: a line whose page moved from blueprint/ to graph/,
    and nothing else, is the same line (see growth_problems)."""
    return data.replace(b'"page": "blueprint/roadmap/', b'"page": "graph/roadmap/')


def growth_problems(base: bytes, head: bytes, commit: str) -> list[str]:
    """What keeps the map's bytes *head* from being the map at *commit*, *base*, with lines appended: the base must be
    the head's start, ending at a line break, so that no line of it is edited, removed or moved. Each problem names
    the first line that differs. A page's folder, blueprint/ or graph/, is no difference (in_one_folder): the move of
    the wiki to graph/ may rename the map's pages."""
    base, head = in_one_folder(base), in_one_folder(head)
    if head.startswith(base) and (not base or base.endswith(b"\n")):
        return []
    label, rule = repo_path(MAP), "the map only grows: lines are appended to it, never edited, removed or moved"
    before, after = base.split(b"\n"), head.split(b"\n")
    for lines in (before, after):
        if lines[-1] == b"":
            lines.pop()
    for number, line in enumerate(before, 1):
        if number > len(after):
            return [f"{label} line {number}: line {number} of the map at {commit} is gone; {rule}"]
        if after[number - 1] != line:
            moved = next((index for index, other in enumerate(after, 1) if other == line), None)
            what = f"that line is now line {moved}" if moved else "that line is edited or removed"
            return [f"{label} line {number}: not line {number} of the map at {commit}: {what}; {rule}"]
    if base.endswith(b"\n"):
        return [f"{label} line {len(before)}: line {len(before)} no longer ends in a line break, as it does in the map "
                f"at {commit}; {rule}"]
    return [f"{label} line {len(before)}: the map at {commit} does not end in a line break there; {rule}"]


def paths_at(commit: str, paths: list[str]) -> set[str]:
    """Which of *paths*, repository paths read literally, the tree of *commit* holds, read from git."""
    listed = git("--literal-pathspecs", "ls-tree", "-r", "-z", "--name-only", commit, "--", *paths)
    if listed.returncode != 0:
        raise Refused([f"the tree of {commit} cannot be read: {listed.stderr.decode(errors='replace').strip()}"])
    return {name.decode("utf-8", errors="replace") for name in listed.stdout.split(b"\0")} & set(paths)


def appended_problems(appended: list[tuple[int, dict]], commit: str, label: str) -> list[str]:
    """What keeps each line appended to the map since *commit* from recording a page the same change adds, as an import
    wrote them: the page is not in the commit's tree and is a file in the worktree, with no symbolic link on its path;
    it has exactly one annotation row, whose seed is the line's (source mathgraph, the line's node and revision), whose
    id is the one that seed gives (article_id), whose pending list, none when it records none, is the line's, and which
    credits, as sync_wiki reads it (page_owner), the Mathlib declaration and module of the line's `mathlib`, which no
    other page credits, to Mathlib or as a declaration of this project (claimants), and whose rev is the one
    lake-manifest.json pins, or nothing when the line has no `mathlib`; and the line's statement_sha256 and
    sketch_sha256 are those of the page (statement_sha256, sketch_sha256). The line's mg_statement_sha256,
    mg_sketch_sha256, reference_sha256 and edges_sha256 come from mathgraph, which no tool here reads, and are not
    checked; nor is whether the declaration is Mathlib's. The lines of the map at *commit* are never checked against
    the pages, which may have moved since."""
    if not appended:
        return []
    problems = input_problems()
    if problems:
        return problems
    # Each page as the commit's tree names it, in its own folder, and as the worktree names it, in the checkout's.
    try:
        base_folder = graph_folder.at(commit, wiki.ROOT)
    except (subprocess.CalledProcessError, graph_folder.FolderError) as error:
        raise Refused([f"the tree of {commit} cannot be read: {error}"]) from None
    at_base = {row["page"]: graph_folder.rebase(row["page"], base_folder) for _, row in appended}
    before = paths_at(commit, sorted(set(at_base.values())))
    # The rows, in either layout, read once: a folder that holds a file for each row is slow to read.
    files = sync.read_annotations()
    owners, doubled = annotation_owners(files)
    # The pages crediting each Mathlib declaration an appended line records (claimants), and the Mathlib revision
    # lake-manifest.json pins.
    names = {row["mathlib"]["declaration"] for _, row in appended if "mathlib" in row}
    claims = claimants(files, names) if names else {}
    pinned = pinned_mathlib() if names else (None, None)
    for number, row in appended:
        where = f"{label} line {number} ({row['key']}), appended since {commit}"
        page = wiki.ROOT / graph_folder.rebase(row["page"], wiki.VAULT.name)
        unsafe = symlink_problem(page)
        if at_base[row["page"]] in before:
            problems.append(f"{where}: its page {row['page']} is in the tree of {commit} already, so this change did "
                            "not add it")
            continue
        if unsafe or not page.is_file():
            problems.append(f"{where}: {unsafe}" if unsafe else f"{where}: its page {row['page']} is no file in the "
                            "worktree, so this change did not add it")
            continue
        annotation = owners.get(page.resolve())
        if annotation is None or page.resolve() in doubled:
            problems.append(f"{where}: its page {row['page']} has "
                            f"{'no annotation' if annotation is None else 'more than one annotation row'}")
            continue
        seed = {"source": "mathgraph", "node": row["node"], "revision": row["revision"]}
        extensions = annotation.get("extensions")
        own = extensions.get(sync.OWN) if isinstance(extensions, dict) else None
        own = own if isinstance(own, dict) else {}
        if own.get("seed") != seed:
            problems.append(f"{where}: the seed of its page's annotation is {json.dumps(own.get('seed'))}, not the "
                            f"line's {json.dumps(seed)}")
        if annotation.get("id") != article_id(seed):
            problems.append(f"{where}: its page's annotation id is {json.dumps(annotation.get('id'))}, not "
                            f"{article_id(seed)}, which the line's seed gives")
        if own.get("pending", []) != row["pending"]:
            problems.append(f"{where}: its pending list is not that of its page's annotation, "
                            f"{json.dumps(own.get('pending', []), ensure_ascii=False)}")
        try:
            statement, found = statement_sha256(page), sketch_sha256(page)
        except UnicodeDecodeError as error:
            problems.append(f"{where}: its page is not UTF-8: {error}")
            continue
        if row["statement_sha256"] != statement:
            problems.append(f"{where}: statement_sha256 is {row['statement_sha256']}, but its page's statement, as "
                            f"Autoform reads it, has the SHA-256 {statement}")
        if found is None:
            problems.append(f"{where}: its page has more than one `## {SKETCH}` section")
        elif row["sketch_sha256"] != found:
            problems.append(f"{where}: sketch_sha256 is {row['sketch_sha256']}, but its page's sketch, as Autoform "
                            f"reads it (the empty string when it has none), has the SHA-256 {found}")
        credit = row.get("mathlib")
        expected = ("mathlib", credit["declaration"], credit["module"]) if credit else ("none", None, None)
        try:
            owner = sync.page_owner(annotation)
        except sync.CreditError as error:
            problems.append(f"{where}: {error}")
        else:
            if owner != expected:
                problems.append(f"{where}: its page's annotation credits {credit_text(owner)}, as sync_wiki reads it, "
                                f"not {credit_text(expected)}")
        if credit:
            problems += [f"{where}: {problem}" for problem in claim_problems(credit["declaration"],
                                                                             claims[credit["declaration"]], own=page)]
        if credit and credit["rev"] != pinned[0]:
            problems.append(f"{where}: mathlib/rev is {credit['rev']}, not the Mathlib revision lake-manifest.json "
                            f"pins: {pinned[1] or pinned[0]}")
    return problems


def check_map(rev: str | None) -> int:
    """Check every line of the map (see map_problems) and, with *rev*, that it only grows from the map at that commit
    (see growth_problems) and that each line appended since records a page the change adds (see appended_problems);
    print what is wrong, or what was checked. Writes nothing."""
    label = repo_path(MAP)
    try:
        unsafe = symlink_problem(MAP)
        if unsafe or os.path.lexists(MAP) and not MAP.is_file():
            raise Refused([unsafe or f"{label} is not a file"])
        head = MAP.read_bytes() if os.path.lexists(MAP) else b""
        rows, problems = map_problems(head, label)
        if rev is not None:
            base, commit = base_map(rev)
            older, found = map_problems(base, f"{label} at {commit}")
            problems += found + growth_problems(base, head, commit)
            if not problems:
                problems += appended_problems(rows[len(older):], commit, label)
        if problems:
            raise Refused(problems)
    except Refused as refused:
        for problem in refused.problems:
            print(f"error: {problem}", file=sys.stderr)
        print(f"{len(refused.problems)} problems; nothing written", file=sys.stderr)
        return 1
    if rev is None:
        print(f"{label}: {len(rows)} valid lines; nothing written")
    else:
        print(f"{label}: {len(rows)} valid lines; the {len(older)} lines of the map at {commit} are its first, "
              f"unchanged, and {len(rows) - len(older)} are appended, each recording a page this change adds, with its "
              "annotation and its statement and sketch digests; nothing written")
    return 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Check scripts/mathgraph-map.jsonl (docs/graph/maintaining.md); write "
                                                 "nothing.")
    parser.add_argument("--base", metavar="REV", help="the commit whose map must be the map's start; each line "
                                                      "appended since must record a page the change adds")
    args = parser.parse_args(argv)
    return check_map(args.base)


if __name__ == "__main__":
    sys.exit(main())
