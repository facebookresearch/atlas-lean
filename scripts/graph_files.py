"""Where the graph's shared records live, in today's layout and in the per-record layout that replaces it.

Every pull request that changes the graph shares three kinds of records:

- the links rows, one per page: today in blueprint/links/<Subject>.jsonl (roadmap.jsonl for the root page); in the
  per-record layout in blueprint/links/roadmap/<folder>/README.jsonl, the file of the folder the page is in;
- the placements of the five libraries' modules: today in the "placements" of scripts/taxonomy.json; in the per-record
  layout in the module's sidecar, blueprint/modules/<library>/<path>.json, as its "placement";
- the docstring digests: today in the "docstrings" of scripts/wiki-sync.json; in the per-record layout in the sidecar of
  the declaration's module, as its "docstrings".

While the records move, a reader reads both layouts as one set and refuses a record that both hold (DoubleRecord). A
writer keeps each record in the file that holds it, and puts a new one where its kind's switch in NEW_PLACE says:
today's file while the switch is off, as it is until the kind's cutover moves its records, and the record's own file
once it is on, where an edited record then moves too. Directory placements and the Mathlib layer's placements stay in
scripts/taxonomy.json in both layouts.

A row's relative references name files from the file that holds it, as Autoform reads them, and a per-record file is
deeper than today's: the rows are given to every reader in today's frame, as today's files hold them, and written in the
frame of the file that holds them (canonical, local). Autoform rebases blueprint/links/_defaults.json to the files below
it, so the per-record layout has no defaults file of its own.

A source is the files of a checkout (Checkout) or of a commit (Commit), which are read with git, never through a
checkout, or files a tool read itself (Files). The writers' forms that return bytes (placements_written,
digests_written, replaced_rows, added_rows, removed_rows, placed_rows) read a source and write nothing; write puts what
they return in a checkout. Standard library only, so that every script can import it.

    python3 scripts/graph_files.py place-rows   move each per-record row to its page's folder file
"""

from __future__ import annotations

import json
import os
import posixpath
import re
import stat
import subprocess
import sys
from collections import defaultdict
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath
from typing import NamedTuple
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parent.parent

# The libraries whose modules have sidecars (generate_wiki.LIBRARIES, which a test keeps in step).
LIBRARIES = ("MathlibExt", "CSLibExt", "PhyslibExt", "Domains", "WantedExt")
LINKS = "blueprint/links"
MODULES = "blueprint/modules"
ROADMAP = "blueprint/roadmap"
TAXONOMY = "scripts/taxonomy.json"
DIGESTS = "scripts/wiki-sync.json"
SCHEMA = "atlas-module/v1"
# Where a writer puts a new record of each kind: off, today's file; on, the record's own file (see the module's
# docstring). Each kind's cutover moves its records and turns its switch on.
NEW_PLACE = {"rows": False, "placements": False, "digests": False}
# What a tool that writes the shared records adds to the index: every path kind_of names, by the folders and files
# that hold them.
SHARED_PATHSPECS = (TAXONOMY, DIGESTS, LINKS, MODULES, ROADMAP)

OLD_ROWS = re.compile(r"blueprint/links/[^/]+\.jsonl")
NEW_ROWS = re.compile(r"blueprint/links/roadmap/(?:[^/]+/)*README\.jsonl")
# A links file of either layout.
ROWS = re.compile(f"{OLD_ROWS.pattern}|{NEW_ROWS.pattern}")
# The links folder's defaults file, which Autoform rebases to every file below it, and the one below
# blueprint/links/roadmap/ that Autoform reads as the mark of its own moved layout, which the per-record layout is not.
LINKS_DEFAULTS = f"{LINKS}/_defaults.json"
MOVED_MARKER = f"{LINKS}/roadmap/_defaults.json"
SIDECAR = re.compile(r"blueprint/modules/(?:%s)(?:/[^/]+)+\.json" % "|".join(LIBRARIES))
FOLDER_PAGE = re.compile(r"blueprint/roadmap/(?:[^/]+/)*README\.md")
# The first line of a placement entry of scripts/taxonomy.json: two spaces, then the module as a JSON string.
PLACEMENT_START = re.compile(r'  "(?:[^"\\]|\\.)*": ')
SIDECAR_MEMBERS = ("schema", "placement", "docstrings")


class LayoutError(ValueError):
    """A shared record or file that cannot be read or written as this module reads and writes them."""


class DoubleRecord(LayoutError):
    """A record that both layouts hold: a reader cannot tell which one counts."""


# Paths.

def roadmap_parts(page: str) -> tuple[str, ...]:
    """The parts of *page*, a page's path from the repository's root, below blueprint/roadmap/."""
    parts = PurePosixPath(page).parts
    if parts[:2] != ("blueprint", "roadmap") or len(parts) < 3 or not page.endswith(".md") or ".." in parts:
        raise LayoutError(f"{page} is no page of blueprint/roadmap/")
    return parts[2:]


def links_file(page: str) -> str:
    """The links file of *page* in the per-record layout: the file of the folder the page is in,
    blueprint/links/roadmap/<folder>/README.jsonl, which holds a folder page's own row too; the root page's is
    blueprint/links/roadmap/README.jsonl."""
    return "/".join(("blueprint", "links", "roadmap", *roadmap_parts(page)[:-1], "README.jsonl"))


def subject_file(page: str) -> str:
    """The links file of *page* in today's layout: its subject's, blueprint/links/<Subject>.jsonl, or
    blueprint/links/roadmap.jsonl for the root page."""
    parts = roadmap_parts(page)
    return f"blueprint/links/{parts[0] if len(parts) > 1 else 'roadmap'}.jsonl"


def module_key(module: str) -> tuple[str, ...]:
    """The parts of *module*, a module of the five libraries as scripts/taxonomy.json keys it (a path of Lean names,
    without `.lean`); LayoutError for anything else."""
    parts = tuple(module.split("/"))
    if len(parts) < 2 or parts[0] not in LIBRARIES or any(part in ("", ".", "..") or "\\" in part for part in parts):
        raise LayoutError(f"{module!r} is no module of the five libraries")
    return parts


def sidecar(module: str) -> str:
    """The sidecar of *module*: `MathlibExt/Algebra/Foo` -> `blueprint/modules/MathlibExt/Algebra/Foo.json`."""
    return f"{MODULES}/{'/'.join(module_key(module))}.json"


def module_of_sidecar(path: str) -> str:
    """The module whose sidecar *path* is (see sidecar); LayoutError for a path that is no sidecar's."""
    if not SIDECAR.fullmatch(path):
        raise LayoutError(f"{path} is no module's sidecar")
    module = path[len(MODULES) + 1:-len(".json")]
    module_key(module)
    return module


def kind_of(path: str) -> str | None:
    """Which kind of shared file *path* (from the repository's root) is: "taxonomy", "digests", "rows" (a links file
    of either layout), "sidecar", "folder-page", or None for any other path."""
    if path == TAXONOMY:
        return "taxonomy"
    if path == DIGESTS:
        return "digests"
    if OLD_ROWS.fullmatch(path) or NEW_ROWS.fullmatch(path):
        return "rows"
    if SIDECAR.fullmatch(path):
        return "sidecar"
    if FOLDER_PAGE.fullmatch(path):
        return "folder-page"
    return None


def is_shared(path: str) -> bool:
    """Whether *path* is one of the shared files (see kind_of)."""
    return kind_of(path) is not None


# Sources.

class Source:
    """The files records are read from, by their paths from the repository's root."""

    def read(self, path: str) -> bytes | None:
        """The bytes of the file *path*, or None if there is none."""
        raise NotImplementedError

    def files(self, folder: str) -> dict[str, bool]:
        """The files below *folder* at any depth, sorted, each with whether it is a regular file."""
        raise NotImplementedError

    def is_dir(self, path: str) -> bool:
        """Whether *path* is a folder."""
        raise NotImplementedError

    def read_many(self, paths: Iterable[str]) -> dict[str, bytes | None]:
        """The bytes of each file of *paths*, as read gives them."""
        return {path: self.read(path) for path in paths}


@dataclass(frozen=True)
class Checkout(Source):
    """The files of a checkout at *root*. *taxonomy* and *digests* name scripts/taxonomy.json and
    scripts/wiki-sync.json elsewhere, *vault* blueprint/ and *links* blueprint/links/, for a tool that reads them from
    another place (see sync_wiki.relocated); without *sidecars*, it has no module sidecars (see beside)."""

    root: Path = ROOT
    taxonomy: Path | None = None
    digests: Path | None = None
    vault: Path | None = None
    sidecars: bool = True
    links: Path | None = None

    def path(self, name: str) -> Path:
        """Where the file *name* (from the repository's root) is."""
        if name == TAXONOMY and self.taxonomy is not None:
            return self.taxonomy
        if name == DIGESTS and self.digests is not None:
            return self.digests
        if self.links is not None and (name == LINKS or name.startswith(LINKS + "/")):
            return self.links / name[len(LINKS) + 1:] if name != LINKS else self.links
        if self.vault is not None and (name == "blueprint" or name.startswith("blueprint/")):
            return self.vault / name[len("blueprint/"):] if name != "blueprint" else self.vault
        return self.root / name

    def read(self, path: str) -> bytes | None:
        try:
            return self.path(path).read_bytes()
        except (FileNotFoundError, NotADirectoryError, IsADirectoryError):
            return None

    def files(self, folder: str) -> dict[str, bool]:
        top = self.path(folder)
        found: dict[str, bool] = {}
        if not self.sidecars and (folder == MODULES or folder.startswith(MODULES + "/")):
            return found
        if top.is_symlink():
            return {folder: False}
        if not top.is_dir():
            return found
        for directory, folders, names in os.walk(top):
            folders.sort()
            here = Path(directory).relative_to(top).as_posix()
            for name in folders:
                if os.path.islink(os.path.join(directory, name)):
                    found[posix_join(folder, here, name)] = False
            folders[:] = [name for name in folders if not os.path.islink(os.path.join(directory, name))]
            for name in names:
                mode = os.lstat(os.path.join(directory, name)).st_mode
                found[posix_join(folder, here, name)] = stat.S_ISREG(mode)
        return dict(sorted(found.items()))

    def is_dir(self, path: str) -> bool:
        return self.path(path).is_dir()


def beside(path: Path, name: str) -> Checkout:
    """The checkout whose scripts/ file *name* (TAXONOMY or DIGESTS) is read at *path*, with the sidecars of the tree
    that file is in when *path* is <tree>/scripts/<file>, and none when it is elsewhere, as a file a test puts in a
    folder of its own: a run that reads another tree's file (see sync_wiki.relocated) reads that tree's sidecars."""
    return Checkout(path.parents[1], **{"taxonomy" if name == TAXONOMY else "digests": path},
                    sidecars=path.parent.name == "scripts")


def posix_join(folder: str, here: str, name: str) -> str:
    return "/".join(part for part in (folder, "" if here == "." else here, name) if part)


@dataclass
class Commit(Source):
    """The files of commit (or tree) *rev* of the repository at *repo*, read with git."""

    rev: str
    repo: Path = ROOT
    listed: dict[str, dict[str, tuple[str, str]]] = field(default_factory=dict, repr=False)

    def git(self, *args: str, data: bytes | None = None) -> bytes:
        result = subprocess.run(["git", "-C", os.fspath(self.repo), *args], input=data, capture_output=True,
                                check=False)
        if result.returncode:
            raise LayoutError(result.stderr.decode("utf-8", "replace").strip() or f"git {args[0]} failed")
        return result.stdout

    def entries(self, folder: str) -> dict[str, tuple[str, str]]:
        """The mode and object of each file below *folder*, by its path."""
        if folder not in self.listed:
            found: dict[str, tuple[str, str]] = {}
            for record in self.git("ls-tree", "-r", "-z", "--full-tree", self.rev, "--", folder).split(b"\0"):
                if record:
                    meta, raw = record.split(b"\t", 1)
                    mode, kind, name = meta.decode("ascii").split(" ")
                    if kind == "blob":
                        found[os.fsdecode(raw)] = (mode, name)
            self.listed[folder] = dict(sorted(found.items()))
        return self.listed[folder]

    def entry(self, path: str) -> tuple[str, str] | None:
        """The mode and object of the file *path*, from the listing of any folder above it already made, else from
        its own."""
        folder = path
        while folder:
            if folder in self.listed:
                return self.listed[folder].get(path)
            folder = posix_parent(folder)
        return self.entries(path).get(path)

    def read(self, path: str) -> bytes | None:
        return self.read_many([path])[path]

    def read_many(self, paths: Iterable[str]) -> dict[str, bytes | None]:
        paths = list(paths)
        found = {path: entry for path in paths if (entry := self.entry(path)) is not None}
        objects = sorted({name for _, name in found.values()})
        blobs: dict[str, bytes] = {}
        if objects:
            out = self.git("cat-file", "--batch", data="".join(f"{name}\n" for name in objects).encode("ascii"))
            at = 0
            for _ in objects:
                end = out.index(b"\n", at)
                header = out[at:end].decode("ascii").split(" ")
                if len(header) != 3:
                    raise LayoutError(f"git cannot read the object {header[0]} of {self.rev}: {' '.join(header[1:])}")
                name, _kind, size = header
                blobs[name] = out[end + 1:end + 1 + int(size)]
                at = end + 1 + int(size) + 1
        return {path: blobs[found[path][1]] if path in found else None for path in paths}

    def files(self, folder: str) -> dict[str, bool]:
        return {path: mode in ("100644", "100755") for path, (mode, _) in self.entries(folder).items()}

    def is_dir(self, path: str) -> bool:
        return bool(self.git("ls-tree", "-d", "--full-tree", "--name-only", self.rev, "--", path).strip())


def posix_parent(path: str) -> str:
    return path.rpartition("/")[0]


@dataclass(frozen=True)
class Files(Source):
    """Files a tool read itself (a snapshot of a folder, the blobs of a commit), by their paths from the repository's
    root, with their bytes."""

    contents: Mapping[str, bytes]

    def read(self, path: str) -> bytes | None:
        return self.contents.get(path)

    def files(self, folder: str) -> dict[str, bool]:
        return {path: True for path in sorted(self.contents) if path.startswith(folder.rstrip("/") + "/")}

    def is_dir(self, path: str) -> bool:
        return any(name.startswith(path.rstrip("/") + "/") for name in self.contents)


# Sidecars.

def sidecar_bytes(value: Mapping) -> bytes:
    """A sidecar's text: its schema, then its placement as scripts/taxonomy.json writes an entry (one line, the keys
    in their order), then its docstring digests one a line, sorted by name, as scripts/wiki-sync.json writes them;
    a member it lacks is left out, and the text ends with a line feed. LayoutError for a value that is no sidecar's
    (see sidecar_problems)."""
    if problems := sidecar_problems(value):
        raise LayoutError("; ".join(problems))
    lines = [f' "schema": {json.dumps(SCHEMA)}']
    if "placement" in value:
        lines.append(f' "placement": {json.dumps(value["placement"], ensure_ascii=False)}')
    if value.get("docstrings"):
        digests = sorted(value["docstrings"].items())
        lines.append(' "docstrings": {\n' + ",\n".join(f"  {json.dumps(name, ensure_ascii=False)}: {json.dumps(digest)}"
                                                       for name, digest in digests) + "\n }")
    return ("{\n" + ",\n".join(lines) + "\n}\n").encode("utf-8")


def sidecar_problems(value: object) -> list[str]:
    """Why *value* is no sidecar's: one is an object with the schema, and a placement (an object) or docstring digests
    (an object of strings), or both, and nothing else."""
    if not isinstance(value, Mapping):
        return ["a sidecar is a JSON object"]
    problems = []
    if value.get("schema") != SCHEMA:
        problems.append(f"its schema is not {SCHEMA}")
    if extra := sorted(set(value) - set(SIDECAR_MEMBERS)):
        problems.append(f"it holds {', '.join(map(repr, extra))}, which a sidecar does not")
    if "placement" in value and not isinstance(value["placement"], Mapping):
        problems.append("its placement is not an object")
    digests = value.get("docstrings", {})
    if not isinstance(digests, Mapping) or not all(isinstance(key, str) and isinstance(digest, str)
                                                    for key, digest in digests.items()):
        problems.append("its docstrings are not an object of strings")
    if "placement" not in value and not digests:
        problems.append("it holds neither a placement nor docstring digests")
    return problems


def unique_keys(pairs: list[tuple[str, object]]) -> dict:
    keys = [key for key, _ in pairs]
    if repeated := sorted({key for key in keys if keys.count(key) > 1}):
        raise LayoutError(f"it repeats {', '.join(map(repr, repeated))}")
    return dict(pairs)


def parse_sidecar(data: bytes, path: str) -> dict:
    """The sidecar *path* holding *data*; LayoutError if it is not UTF-8 JSON, repeats a key or is no sidecar."""
    try:
        value = json.loads(data.decode("utf-8"), object_pairs_hook=unique_keys)
    except LayoutError as error:
        raise LayoutError(f"{path}: {error}") from None
    except ValueError as error:
        raise LayoutError(f"{path}: it is not UTF-8 JSON ({error})") from None
    if problems := sidecar_problems(value):
        raise LayoutError(f"{path}: {'; '.join(problems)}")
    return value


def sidecars(source: Source) -> dict[str, dict]:
    """Every sidecar in *source*, by its module. LayoutError for anything in blueprint/modules/ that is no regular
    sidecar file of a module (see sidecar), or that cannot be read as one."""
    listed = source.files(MODULES)
    problems = [f"{path}: blueprint/modules/ holds only the sidecars of the five libraries' modules"
                for path in listed if not SIDECAR.fullmatch(path) and path != MODULES]
    problems += [f"{path}: it is not a regular file" for path, regular in listed.items() if not regular]
    if problems:
        raise LayoutError("; ".join(problems))
    found = {}
    for path, data in source.read_many(listed).items():
        if data is None:
            raise LayoutError(f"{path}: it cannot be read")
        found[module_of_sidecar(path)] = parse_sidecar(data, path)
    return found


def sidecar_written(old: dict | None, member: str, value: object | None) -> bytes | None:
    """The bytes of a sidecar *old* (None if there is none) with *member* set to *value*, or removed when *value* is
    None; None when the sidecar is then empty, as a sidecar with neither member is deleted."""
    new = {"schema": SCHEMA, **{key: item for key, item in (old or {}).items() if key != "schema"}}
    if value is None:
        new.pop(member, None)
    else:
        new[member] = value
    new = {key: new[key] for key in SIDECAR_MEMBERS if key in new and (key != "docstrings" or new[key])}
    return None if set(new) == {"schema"} else sidecar_bytes(new)


def new_place(kind: str, source: Source) -> bool:
    """Whether a new record of *kind* goes to its own file in *source*: NEW_PLACE's switch, and a source that has
    sidecars (see beside)."""
    return NEW_PLACE[kind] and not (isinstance(source, Checkout) and not source.sidecars)


def placed_in_sidecar(source: Source, key: str) -> bool:
    """Whether the placement *key* goes in a sidecar once records go in their own files: a module of the five
    libraries, and not a folder of them that no module of that name shares (a directory placement); a key that names
    neither, a stale placement, goes in a sidecar too."""
    try:
        module_key(key)
    except LayoutError:
        return False
    return not source.is_dir(key) or source.read(key + ".lean") is not None


# Placements.

@dataclass(frozen=True)
class Placements:
    """The placements of a source: *entries*, today's file's in its order and then the sidecars' by module; where each
    is (*where*: scripts/taxonomy.json or a sidecar); the taxonomy as its file holds it, and its text."""

    entries: dict[str, dict]
    where: dict[str, str]
    taxonomy: dict
    text: str
    sidecars: dict[str, dict]


def with_sidecars(taxonomy: dict, source: Source) -> dict:
    """*taxonomy*, scripts/taxonomy.json's JSON as read, with the placements of *source*'s sidecars added to its own
    (see placements): *taxonomy* itself when there are none, as on today's layout. DoubleRecord for a module that both
    place."""
    found = sidecars(source)
    if not any("placement" in value for value in found.values()):
        return taxonomy
    old = taxonomy.get("placements", {})
    entries, _ = merged_placements(old, found)
    return {**taxonomy, "placements": entries}


def merged_placements(old: dict, found: dict[str, dict]) -> tuple[dict[str, dict], dict[str, str]]:
    """The placements *old* (scripts/taxonomy.json's) and those of the sidecars *found*, in that order, the sidecars'
    by module, and where each is; DoubleRecord for a module that both place."""
    if both := sorted(module for module, value in found.items() if "placement" in value and module in old):
        raise DoubleRecord(f"placed both in {TAXONOMY} and by their sidecars: {', '.join(both)}")
    entries = dict(old)
    where = dict.fromkeys(old, TAXONOMY)
    for module, value in sorted(found.items()):
        if "placement" in value:
            entries[module] = value["placement"]
            where[module] = sidecar(module)
    return entries, where


def placements(source: Source) -> Placements:
    """The placements of *source* (see Placements). LayoutError if scripts/taxonomy.json is missing or no JSON object,
    or for a sidecar that cannot be read; DoubleRecord for a module that both layouts place."""
    data = source.read(TAXONOMY)
    if data is None:
        raise LayoutError(f"{TAXONOMY}: there is none")
    text = data.decode("utf-8")
    taxonomy = json.loads(text)
    if not isinstance(taxonomy, dict):
        raise LayoutError(f"{TAXONOMY}: it is not a JSON object")
    found = sidecars(source)
    entries, where = merged_placements(taxonomy.get("placements", {}), found)
    return Placements(entries, where, taxonomy, text, found)


def read_placements(source: Source) -> dict[str, dict]:
    """Every placement of *source*, by its key, both layouts' (see placements)."""
    return placements(source).entries


def placement_files(source: Source) -> dict[str, str]:
    """The file that holds each placement of *source*, by its key: scripts/taxonomy.json or a module's sidecar."""
    return placements(source).where


def read_taxonomy(source: Source) -> dict:
    """scripts/taxonomy.json of *source* as its file holds it, its placements those of both layouts (see placements):
    on today's layout, exactly the file's JSON."""
    found = placements(source)
    if "placements" not in found.taxonomy and found.entries == {}:
        return found.taxonomy
    return {**found.taxonomy, "placements": found.entries}


def placement_entries(lines: list[str]) -> list[tuple[str, list[str]]]:
    """The entries of the lines of scripts/taxonomy.json's placements block, in order, each as its module and its
    lines without the comma that ends the last of them: one line, as the file writes an entry, or several, as a hand
    edit may leave one. ValueError if the lines are not such entries."""
    entries, number = [], 0
    while number < len(lines):
        if not PLACEMENT_START.match(lines[number]):
            raise ValueError(f"scripts/taxonomy.json: not a placement entry: {lines[number][:80]}")
        for last in range(number, len(lines)):
            if last > number and PLACEMENT_START.match(lines[last]):
                raise ValueError(f"scripts/taxonomy.json: a placement entry does not end before the next one: "
                                 f"{lines[number][:80]}")
            chunk = lines[number:last + 1]
            comma = chunk[-1].endswith(",")
            text = "\n".join(chunk)[:-1] if comma else "\n".join(chunk)
            try:
                entry = json.loads("{" + text + "}")
            except ValueError:
                continue
            if len(entry) == 1 and isinstance(next(iter(entry.values())), dict):
                entries.append((next(iter(entry)), chunk[:-1] + [chunk[-1][:-1] if comma else chunk[-1]]))
                number = last + 1
                break
        else:
            raise ValueError(f"scripts/taxonomy.json: a placement entry does not end: {lines[number][:80]}")
    return entries


def edit_placements(text: str, added: Mapping[str, dict], dropped: Iterable[str]) -> str:
    """scripts/taxonomy.json's *text* with the placements *added* and without those *dropped*. Each added entry is one
    line, as the file writes it, right after the entry whose module comes last before its own in plain string order,
    or first if none does: its place depends on the entries, not on when it is added, as a links file's rows are
    placed. A dropped entry loses all its lines, and every other line stays as it is, an entry over several lines
    included. ValueError if the placements block cannot be read entry by entry (placement_entries), if an added
    entry is placed already and not dropped, or a dropped one is not placed."""
    dropped = set(dropped)
    lines = text.split("\n")
    try:
        start = lines.index(' "placements": {')
        end = next(number for number in range(start + 1, len(lines)) if lines[number] in (" }", " },"))
    except (ValueError, StopIteration):
        raise ValueError("scripts/taxonomy.json has no placements block") from None
    entries = placement_entries(lines[start + 1:end])
    keys = {key for key, _ in entries}
    if overlap := sorted((keys - dropped) & set(added)):
        raise ValueError(f"already placed: {', '.join(overlap)}")
    if missing := sorted(dropped - keys):
        raise ValueError(f"no such placement: {', '.join(missing)}")
    kept = [(key, chunk) for key, chunk in entries if key not in dropped]
    for key, spot in sorted(added.items()):
        line = f"  {json.dumps(key, ensure_ascii=False)}: {json.dumps(spot, ensure_ascii=False)}"
        at = max(((other, number) for number, (other, _) in enumerate(kept) if other < key), default=(None, -1))[1]
        kept.insert(at + 1, (key, [line]))
    block = [line for number, (_, chunk) in enumerate(kept)
             for line in chunk[:-1] + [chunk[-1] + ("," if number < len(kept) - 1 else "")]]
    edited = "\n".join(lines[:start + 1] + block + lines[end:])
    before, after = json.loads(text), json.loads(edited)
    expected = {key: value for key, value in before["placements"].items() if key not in dropped} | dict(added)
    if after["placements"] != expected or {**after, "placements": None} != {**before, "placements": None}:
        raise ValueError("editing the placements changed something else")
    return edited


def placements_written(source: Source, added: Mapping[str, dict], dropped: Iterable[str]) -> dict[str, bytes | None]:
    """The files that change when *source* gets the placements *added* and loses those *dropped* (a changed placement
    is dropped and added), by their path, with their new bytes, or None for a sidecar that goes. A placement stays in
    the file that holds it; a new one goes to scripts/taxonomy.json, as edit_placements writes it, or, once
    NEW_PLACE["placements"] is on, to its module's sidecar (placed_in_sidecar), where an edited one then moves too.
    ValueError as edit_placements gives it: an added placement placed already and not dropped, or a dropped one not
    placed."""
    found = placements(source)
    dropped = list(dict.fromkeys(dropped))
    keys = set(found.entries)
    if overlap := sorted((keys - set(dropped)) & set(added)):
        raise ValueError(f"already placed: {', '.join(overlap)}")
    if missing := sorted(set(dropped) - keys):
        raise ValueError(f"no such placement: {', '.join(missing)}")
    old_added: dict[str, dict] = {}
    old_dropped: list[str] = []
    side: dict[str, dict | None] = {}
    for key in dropped:
        if found.where[key] == TAXONOMY:
            old_dropped.append(key)
        else:
            side[key] = None
    for key, spot in added.items():
        home = found.where.get(key) if key in set(dropped) else None
        if home is not None and home != TAXONOMY or new_place("placements", source) and placed_in_sidecar(source, key):
            side[key] = spot
        else:
            old_added[key] = spot
    written: dict[str, bytes | None] = {}
    if old_added or old_dropped:
        written[TAXONOMY] = edit_placements(found.text, old_added, old_dropped).encode("utf-8")
    for key, spot in sorted(side.items()):
        written[sidecar(key)] = sidecar_written(found.sidecars.get(key), "placement", spot)
    return changed(source, written)


# Digests.

@dataclass(frozen=True)
class Digests:
    """The docstring digests of a source: *entries*, today's file's in its order and then the sidecars' by module and
    name; where each is (*where*); today's file as JSON, or None if there is none; and the sidecars."""

    entries: dict[str, str]
    where: dict[str, str]
    old: dict | None
    sidecars: dict[str, dict]

    @property
    def exists(self) -> bool:
        """Whether the source has a baseline at all: today's file, or a sidecar with digests."""
        return self.old is not None or any(value.get("docstrings") for value in self.sidecars.values())


def digests(source: Source) -> Digests:
    """The docstring digests of *source* (see Digests). LayoutError if scripts/wiki-sync.json is no JSON object with
    its "docstrings", or for a sidecar that cannot be read; DoubleRecord for a declaration both layouts hold."""
    data = source.read(DIGESTS)
    old = None
    if data is not None:
        old = json.loads(data.decode("utf-8"))
        if not isinstance(old, dict) or not isinstance(old.get("docstrings"), dict):
            raise LayoutError(f"{DIGESTS}: it is no JSON object with its docstrings")
    entries = dict(old["docstrings"]) if old else {}
    where = dict.fromkeys(entries, DIGESTS)
    found = sidecars(source)
    both, owners = [], {}
    for module, value in sorted(found.items()):
        for name, digest in sorted(value.get("docstrings", {}).items()):
            if name in entries:
                both.append(f"{name} ({where[name]} and {sidecar(module)})")
                continue
            entries[name] = digest
            where[name] = sidecar(module)
            owners[name] = module
    if both:
        raise DoubleRecord(f"docstring digests held twice: {', '.join(both)}")
    return Digests(entries, where, old, found)


def read_digests(source: Source) -> dict[str, str]:
    """Every docstring digest of *source*, by its declaration, both layouts' (see digests)."""
    return digests(source).entries


def old_digests_bytes(entries: Mapping[str, str]) -> bytes:
    """scripts/wiki-sync.json holding *entries*, as the sync writes it: sorted by name, one a line."""
    return (json.dumps({"docstrings": dict(sorted(entries.items()))}, indent=0, ensure_ascii=False) + "\n").encode()


def digests_written(source: Source, changes: Mapping[str, str | None],
                    module: Callable[[str], str | None] | None = None, *, whole: bool = False
                    ) -> dict[str, bytes | None]:
    """The files that change when *source*'s docstring digests take *changes* (a digest by its declaration, None for
    one that goes), by their path, with their new bytes, or None for a sidecar that goes. With *whole*, *changes* is
    the whole baseline: every digest it lacks goes. A digest stays in the file that holds it; a new one goes to
    scripts/wiki-sync.json or, once NEW_PLACE["digests"] is on, to the sidecar of the module *module* gives for its
    declaration, where an edited one then moves too. scripts/wiki-sync.json is written as the sync writes it, sorted,
    one digest a line, whenever its text would change, and made, while the switch is off, when it is not there."""
    found = digests(source)
    if whole:
        changes = {**dict.fromkeys(found.entries.keys() - changes.keys()), **changes}
    old = dict(found.old["docstrings"]) if found.old else {}
    side: dict[str, dict[str, str | None]] = {}
    for name, digest in changes.items():
        home = found.where.get(name)
        if home is not None and home != DIGESTS:
            side.setdefault(home, {})[name] = digest
        elif digest is not None and new_place("digests", source):
            owner = module(name) if module else None
            if owner is None:
                raise LayoutError(f"{name}: its module is not known, so its digest has no sidecar to go in")
            old.pop(name, None)
            side.setdefault(sidecar(owner), {})[name] = digest
        elif digest is None:
            old.pop(name, None)
        else:
            old[name] = digest
    written: dict[str, bytes | None] = {}
    # The sync writes scripts/wiki-sync.json whole, sorted, whenever it has one or makes the baseline there.
    if found.old is not None or not new_place("digests", source):
        text = old_digests_bytes(old)
        if source.read(DIGESTS) != text:
            written[DIGESTS] = text
    for path, names in sorted(side.items()):
        owner = module_of_sidecar(path)
        current = dict((found.sidecars.get(owner) or {}).get("docstrings", {}))
        for name, digest in names.items():
            if digest is None:
                current.pop(name, None)
            else:
                current[name] = digest
        written[path] = sidecar_written(found.sidecars.get(owner), "docstrings", current or None)
    return changed(source, written)


def changed(source: Source, written: dict[str, bytes | None]) -> dict[str, bytes | None]:
    """*written* without the sidecars it would leave as *source* holds them."""
    sidecars = [path for path in written if SIDECAR.fullmatch(path)]
    now = source.read_many(sidecars)
    return {path: data for path, data in written.items() if path not in now or now[path] != data}


def unsafe(checkout: Checkout, name: str) -> str | None:
    """Why *checkout* cannot write the file *name* of blueprint/links/ or blueprint/modules/ in place: that folder, or
    one between it and the file, is a symbolic link or no folder, or the file is there and is no regular file, so a
    write would go through a link, perhaps out of the checkout; None when it can."""
    top = LINKS if name.startswith(LINKS + "/") else MODULES if name.startswith(MODULES + "/") else None
    if top is None:
        return None
    parts = name[len(top) + 1:].split("/")
    for depth in range(len(parts)):
        folder = "/".join((top, *parts[:depth]))
        path = checkout.path(folder)
        if path.is_symlink() or os.path.lexists(path) and not path.is_dir():
            return f"{folder}: not a folder (a symbolic link, say), which writing {name} would go through"
        if not os.path.lexists(path):
            return None
    path = checkout.path(name)
    if os.path.lexists(path) and (path.is_symlink() or not path.is_file()):
        return f"{name}: not a regular file (a symbolic link, say), which writing it would go through"
    return None


def write(checkout: Checkout, written: Mapping[str, bytes | None]) -> list[Path]:
    """Put *written* (bytes by path, None for a file that goes, as the writers' forms that return bytes give them) in
    *checkout*; the files written or removed. A sidecar's or a per-record links file's folder is made as needed, and
    removed when it is empty. LayoutError, before anything is written, for a file of blueprint/links/ or
    blueprint/modules/ it would write or remove through a symbolic link (unsafe)."""
    if problems := [problem for name in sorted(written) if (problem := unsafe(checkout, name))]:
        raise LayoutError("; ".join(problems) + "; make it a regular folder or file first")
    done = []
    for name, data in sorted(written.items()):
        path = checkout.path(name)
        if data is None:
            if path.exists() or path.is_symlink():
                path.unlink()
                done.append(path)
                parent = path.parent
                top = checkout.path(LINKS if name.startswith(LINKS + "/") else MODULES)
                while parent != top and parent.is_relative_to(top) and not any(parent.iterdir()):
                    parent.rmdir()
                    parent = parent.parent
            continue
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        done.append(path)
    return done


def write_placements(checkout: Checkout, added: Mapping[str, dict], dropped: Iterable[str]) -> list[Path]:
    """placements_written, written in *checkout*."""
    return write(checkout, placements_written(checkout, added, dropped))


def write_digests(checkout: Checkout, changes: Mapping[str, str | None],
                  module: Callable[[str], str | None] | None = None, *, whole: bool = False) -> list[Path]:
    """digests_written, written in *checkout*."""
    return write(checkout, digests_written(checkout, changes, module, whole=whole))


# Rows.

# A relative reference, as literature-links' companion rebase reads one (its _rebased): a nonempty reference that has
# no scheme and does not start with "/".
SCHEME = re.compile(r"[A-Za-z][A-Za-z0-9+.-]*:")
# What moves each per-record row to its page's folder file (placed_rows).
PLACE_ROWS = "python3 scripts/graph_files.py place-rows"


class Row(NamedTuple):
    """A row of a links file: the file, by its path from the repository's root; its record's number, from 1, as
    sync_wiki.records counts the records of a file; the record as the file holds it; and its JSON object in today's
    frame (canonical)."""

    file: str
    line: int
    raw: str
    data: dict


def frame_depth(file: str | None) -> int:
    """How many folders deeper than blueprint/links/ the links file *file* is, and so how many `../` more each relative
    reference of its rows has than in today's files: 0 for today's (and for None), 1 for
    blueprint/links/roadmap/README.jsonl, 3 for blueprint/links/roadmap/A/B/README.jsonl. LayoutError for a path that
    is no links file."""
    if file is None or OLD_ROWS.fullmatch(file):
        return 0
    if NEW_ROWS.fullmatch(file):
        return file.count("/") - 2
    raise LayoutError(f"{file} is no links file")


def relative(reference: object) -> bool:
    """Whether *reference* is a relative reference, as literature-links' companion rebase reads one (its _rebased): a
    nonempty string that has no scheme (SCHEME) and does not start with "/"."""
    return (isinstance(reference, str) and bool(reference) and not SCHEME.match(reference)
            and not reference.startswith("/"))


def reframed(data, depth: int, inward: bool):
    """*data* with each relative reference of a row *depth* folders below blueprint/links/ without (*inward*) or with
    the `../` that depth adds; *data* itself at depth 0, or when it is no object. The references are those
    literature-links' companion rebase moves: the row's `$schema`, and each end's `uri` and `location.profile` in its
    `subject` and `object`, a side being an end or a list of ends. Only the objects that hold them, and the sides, are
    copied: the rest is shared with *data*, which is left as it is. LayoutError, without the file, for a reference
    that has no such frame: a fragment or a query alone, which names the file that holds the row, or, inward, one that
    lacks those `../` and so names a file inside blueprint/links/."""
    if depth == 0 or not isinstance(data, Mapping):
        return data
    prefix = "../" * depth

    def moved(reference: str, key: str) -> str:
        rest = reference[len(prefix):] if inward and reference.startswith(prefix) else None
        if reference.startswith(("#", "?")) or rest is not None and (not rest or rest.startswith(("#", "?"))):
            raise LayoutError(f"its {key} {reference!r} names its own file or folder, which a row of a per-record file "
                              "may not")
        if inward and rest is None:
            raise LayoutError(f"its {key} {reference!r} does not start with the {depth} `../` of its file's depth, so "
                              "it names a file inside blueprint/links/, which a row may not")
        return rest if inward else prefix + reference

    def end_moved(end):
        if not isinstance(end, dict):
            return end
        if relative(end.get("uri")):
            end = {**end, "uri": moved(end["uri"], "uri")}
        location = end.get("location")
        if isinstance(location, dict) and relative(location.get("profile")):
            end = {**end, "location": {**location, "profile": moved(location["profile"], "profile")}}
        return end

    result = dict(data)
    if relative(result.get("$schema")):
        result["$schema"] = moved(result["$schema"], "$schema")
    for side in ("subject", "object"):
        ends = result.get(side)
        if isinstance(ends, list):
            result[side] = [end_moved(end) for end in ends]
        elif isinstance(ends, dict):
            result[side] = end_moved(ends)
    return result


def canonical(data, file: str | None):
    """The row *data* of the links file *file* in today's frame: each relative reference (references) without the
    `../` the file's depth adds (frame_depth), so that it names from blueprint/links/ what it names from the file's
    folder, as Autoform reads it; *data* itself in today's files. LayoutError for a reference that lacks those `../`,
    and so names a file inside blueprint/links/, or that names the file holding the row by a fragment or a query
    alone."""
    try:
        return reframed(data, frame_depth(file), True)
    except LayoutError as error:
        raise LayoutError(f"{file}: {error}") from None


def local(data, file: str | None):
    """The row *data*, in today's frame, as the links file *file* holds it: canonical undone, each relative reference
    with the `../` the file's depth adds; *data* itself for today's files. LayoutError for a reference that names the
    file holding the row by a fragment or a query alone."""
    try:
        return reframed(data, frame_depth(file), False)
    except LayoutError as error:
        raise LayoutError(f"{file}: {error}") from None


def subject_pages(data: Mapping) -> dict[str, bool]:
    """The pages the ends of a row's subject name, in today's frame, by their path from the repository's root, each
    with whether an end names all of it, as Autoform's reader reads them from the links folder (sync_wiki.subject_of):
    a Markdown file below blueprint/roadmap/, percent-decoded and without query or fragment, named all of when an end
    has neither and no location. The links folder's defaults give no subject."""
    pages: dict[str, bool] = {}
    subjects = data.get("subject") if isinstance(data, Mapping) else None
    for end in subjects if isinstance(subjects, list) else []:
        uri = end.get("uri") if isinstance(end, dict) else None
        if not isinstance(uri, str) or not uri:
            continue
        try:
            split = urlsplit(uri)
        except ValueError:
            continue
        path = unquote(split.path)
        if split.scheme or split.netloc or not path or "\\" in path:
            continue
        page = posixpath.normpath(posixpath.join(LINKS, path))
        if page.startswith(ROADMAP + "/") and page.endswith(".md"):
            pages[page] = pages.get(page, False) or not (split.query or split.fragment or "location" in end)
    return pages


def page_of(data: Mapping) -> str | None:
    """The page a row in today's frame is about, by its path from the repository's root: the one page its subject names
    (subject_pages) when an end names all of it, as Autoform's reader reads it; None otherwise."""
    pages = subject_pages(data)
    return next(iter(pages)) if len(pages) == 1 and any(pages.values()) else None


def row_order(data: Mapping) -> tuple[str, ...]:
    """Where a row in today's frame goes among the others of a links file, as sync_wiki.row_order puts it: by its
    page's path below blueprint/roadmap/, folder by folder; a row about no one page by its first subject's uri."""
    page = page_of(data)
    if page is not None:
        return PurePosixPath(page[len(ROADMAP) + 1:]).parts
    subjects = data.get("subject")
    first = subjects[0] if isinstance(subjects, list) and subjects else None
    return PurePosixPath(str(first.get("uri", "?")) if isinstance(first, dict) else "?").parts


def links_files(source: Source, *, listed: Iterable[str] | None = None) -> list[str]:
    """The links files of *source*, by their path from the repository's root, sorted: today's, each `*.jsonl` file
    right in blueprint/links/, and the per-record layout's, each README.jsonl below blueprint/links/roadmap/. A file of
    any kind is listed (a symbolic link, say), for a caller that writes to refuse. *listed*, source.files(LINKS) when
    a caller has it, saves listing the folder again. LayoutError when blueprint/links/ itself is no folder, as a
    symbolic link is not: its files would be read and written through it, and Source.files does not enter it."""
    listed = source.files(LINKS) if listed is None else listed
    if LINKS in listed:
        raise LayoutError(f"{LINKS}: not a regular folder (a symbolic link, say), which the links rows would be read "
                          "and written through; make it one")
    return [path for path in listed if ROWS.fullmatch(path)]


def defaults_problems(source: Source, *, listed: Iterable[str] | None = None) -> list[str]:
    """The defaults files below blueprint/links/ that the per-record layout refuses: the mark of Autoform's moved layout
    (MOVED_MARKER), and any other below the folder's own, which no row needs, as Autoform rebases that one to every
    file below it. *listed* as for links_files."""
    problems = []
    for path in source.files(LINKS) if listed is None else listed:
        if path == MOVED_MARKER:
            problems.append(f"{path}: Autoform reads it as the mark of its own moved layout, which the per-record "
                            "layout is not: remove it")
        elif path.endswith("/_defaults.json") and path != LINKS_DEFAULTS:
            problems.append(f"{path}: a defaults file below {LINKS}/, which no row needs, as Autoform rebases "
                            f"{LINKS_DEFAULTS} to every file below it: remove it")
    return problems


def split_records(text: str) -> tuple[list[str], list[str]]:
    """The records of a links file and the separator after each, as sync_wiki.records splits them: at a line feed, a
    carriage return or both; the last record has none, and is empty when the file ends with a separator."""
    parts = re.split(r"(\r\n|\r|\n)", text)
    return parts[0::2], parts[1::2] + [""]


def parsed_rows(source: Source, *, placed: bool = True) -> dict[str, list[Row]]:
    """read_rows; with *placed* false, a per-record row in another folder's file than its page's is read too."""
    listed = source.files(LINKS)
    if problems := defaults_problems(source, listed=listed):
        raise LayoutError("; ".join(problems))
    found: dict[str, list[Row]] = {}
    for file, data in source.read_many(links_files(source, listed=listed)).items():
        if data is None:
            raise LayoutError(f"{file}: it cannot be read")
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError as error:
            raise LayoutError(f"{file}: it is not UTF-8 ({error})") from None
        rows, depth = [], frame_depth(file)
        # The records as split_records splits them, without their separators.
        for number, record in enumerate(text.replace("\r\n", "\n").replace("\r", "\n").split("\n"), 1):
            if not record.strip():
                continue
            try:
                value = json.loads(record)
            except (ValueError, RecursionError):
                value = None
            if not isinstance(value, dict):
                raise LayoutError(f"{file}:{number}: a line that is no JSON object")
            if depth:
                try:
                    value = reframed(value, depth, True)
                except LayoutError as error:
                    raise LayoutError(f"{file}:{number}: {error}") from None
            rows.append(Row(file, number, record, value))
        found[file] = rows
    problems = []
    nested = [file for file in found if NEW_ROWS.fullmatch(file)]
    # The pages of each per-record row, read once.
    pages_of: dict[tuple[str, int], dict[str, bool]] = {}
    for row in (row for file in nested for row in found[file]):
        pages = pages_of[(row.file, row.line)] = subject_pages(row.data)
        if len(pages) != 1:
            problems.append(f"{row.file}:{row.line}: it is about {'several pages' if pages else 'no page'} of "
                            f"{ROADMAP}/, so no folder's file holds it")
        # links_file of a page subject_pages gives, which is a normalized page below blueprint/roadmap/.
        elif placed and (home := f"{LINKS}/roadmap{posix_parent(next(iter(pages)))[len(ROADMAP):]}/README.jsonl") \
                != row.file:
            problems.append(f"{row.file}:{row.line}: it is about {next(iter(pages))}, whose row belongs in {home}: "
                            f"run `{PLACE_ROWS}`")
    if problems:
        raise LayoutError("; ".join(problems))
    # Only rows of both layouts can be held by both.
    both = double_records(found, pages_of) if nested and len(nested) < len(found) else []
    if both:
        raise DoubleRecord(f"rows both layouts hold: {'; '.join(both)}")
    return found


def double_records(found: Mapping[str, list[Row]], pages_of: Mapping[tuple[str, int], dict] | None = None) -> list[str]:
    """The pages and article ids that rows of both layouts hold, each with where; *pages_of*, the subject_pages of
    rows already read, by file and record."""
    pages_of = pages_of or {}
    held: dict[tuple[str, str], dict[bool, list[str]]] = defaultdict(lambda: defaultdict(list))
    for rows in found.values():
        for row in rows:
            new = bool(NEW_ROWS.fullmatch(row.file))
            if isinstance(article := row.data.get("id"), str):
                held[("the id", article)][new].append(f"{row.file}:{row.line}")
            pages = pages_of.get((row.file, row.line)) or subject_pages(row.data)
            if len(pages) == 1:
                held[("the page", next(iter(pages)))][new].append(f"{row.file}:{row.line}")
    return [f"{what} {name} ({', '.join(places[False] + places[True])})" for (what, name), places in sorted(
        held.items(), key=lambda item: (item[0][0] != "the page", item[0][1])) if places[False] and places[True]]


def read_rows(source: Source) -> dict[str, list[Row]]:
    """Every row of *source*'s links files of both layouts (links_files), by file, in path order, each file's rows in
    its order, as one set: in today's frame (canonical), each with its record (Row). Its lines are split as Autoform
    splits them, and a blank one holds no row. A file read through a symbolic link is read as source.read reads it.
    LayoutError for a file that is not UTF-8, a line that holds no JSON object, a reference out of its file's frame, a
    per-record row in another file than its page's folder file (which Autoform's move of a single page leaves; see
    placed_rows), one about no page or several, and a defaults file the per-record layout refuses
    (defaults_problems); DoubleRecord for a page or an article id that rows of both layouts hold."""
    return parsed_rows(source)


def rows_by_id(source: Source) -> dict[str, Row]:
    """Each row of *source* that has an article id, by its id (read_rows); DoubleRecord for an id two rows hold, in
    one layout or both."""
    found: dict[str, list[Row]] = defaultdict(list)
    for rows in read_rows(source).values():
        for row in rows:
            if isinstance(article := row.data.get("id"), str):
                found[article].append(row)
    if twice := sorted(article for article, rows in found.items() if len(rows) > 1):
        raise DoubleRecord("article ids two rows hold: " + "; ".join(
            f"{article} ({', '.join(f'{row.file}:{row.line}' for row in found[article])})" for article in twice))
    return {article: rows[0] for article, rows in found.items()}


def row_text(data: Mapping, file: str | None) -> str:
    """The record of the row *data*, in today's frame, in the links file *file*, as the sync writes a row: one line of
    JSON in the file's frame (local)."""
    return json.dumps(local(data, file), ensure_ascii=False)


def inserted(text: str, rows: list[dict], file: str | None = None,
             order: Callable[[dict], tuple] = row_order) -> str:
    """The links file *file* holding *text* with *rows* (in today's frame) added as the sync adds them
    (sync_wiki.inserted): each as row_text writes it, right after the row whose page's path comes last before its own
    (*order*, read of each row in today's frame), wherever that row stands, or ahead of every row if none does; every
    other character of *text* stays as it is, and an empty *text* gives the rows alone. *file* None is a file of
    today's layout."""
    return inserted_records(text, [(order(row), row_text(row, file)) for row in rows], file, order)


def inserted_records(text: str, records: list[tuple[tuple, str]], file: str | None,
                     order: Callable[[dict], tuple] = row_order) -> str:
    """*text* with *records* (each a record as the file *file* holds it, with its place, order's) added as inserted adds
    rows."""
    lines, ends = split_records(text)
    depth = frame_depth(file)
    placed = [(order(reframed(json.loads(line), depth, True)), number) for number, line in enumerate(lines)
              if line.strip()]
    after: dict[int, list[str]] = defaultdict(list)
    for key, record in sorted(records, key=lambda pair: pair[0]):
        after[max(((other, number) for other, number in placed if other < key), default=(None, -1))[1]].append(record)
    # Each record keeps its own separator. A row added after one takes that separator too, or, after the last record
    # when it has none, follows it after the separator before it (a line feed if none): taking the added rows out
    # gives back the file's bytes.
    def separator(number: int) -> str:
        return ends[number] or next((end for end in reversed(ends[:number]) if end), "\n")

    result = "".join(record + separator(0) for record in after[-1])
    for number, (line, end) in enumerate(zip(lines, ends)):
        result += line + (end + "".join(record + end for record in after[number]) if end else
                          "".join(separator(number) + record for record in after[number]))
    return result


def without_records(text: str, numbers: Iterable[int]) -> str:
    """*text* without its records *numbers* (from 1, as split_records counts them), each with the separator after it;
    the record before the last keeps its own when the last goes."""
    lines, ends = split_records(text)
    gone = set(numbers)
    kept = [(line, end) for number, (line, end) in enumerate(zip(lines, ends), 1) if number not in gone]
    return "".join(line + end for line, end in kept)


def home_of(data: Mapping, file: str | None, source: Source) -> str:
    """The links file a row in today's frame, held by *file* (None for a new row) in *source*, is written to: a
    per-record file's row in its page's folder file, which is its own unless its page moved; a row of today's files in
    the file that holds it while the rows' switch is off (new_place), and else in its page's folder file; a new row in
    its subject's file (subject_file) while the switch is off, and else in its page's folder file. LayoutError for a
    row about no one page."""
    switch = new_place("rows", source)
    if file is not None and OLD_ROWS.fullmatch(file) and not switch:
        return file
    page = page_of(data)
    if page is None:
        raise LayoutError(f"a row about {'several pages' if subject_pages(data) else 'no page'}, which has no file of "
                          "its own")
    if file is None and not switch:
        return subject_file(page)
    return links_file(page)


def rewritten(source: Source, removed: Mapping[str, set[int]], added: Mapping[str, list[tuple[tuple, str]]],
              replaced: Mapping[tuple[str, int], str]) -> dict[str, bytes | None]:
    """The links files that change, with their bytes: records *removed* (by file, their numbers), *replaced* (by file
    and number, with their new record) and *added* (by file, records with their place, as inserted_records takes
    them); None for a per-record file left with no row."""
    texts = source.read_many(sorted(set(removed) | set(added) | {file for file, _ in replaced}))
    written: dict[str, bytes | None] = {}
    for file, data in texts.items():
        text = data.decode("utf-8") if data is not None else ""
        lines, ends = split_records(text)
        for (where, number), record in replaced.items():
            if where == file:
                lines[number - 1] = record
        text = without_records("".join(line + end for line, end in zip(lines, ends)), removed.get(file, ()))
        text = inserted_records(text, added.get(file, []), file)
        if NEW_ROWS.fullmatch(file) and not any(line.strip() for line in split_records(text)[0]):
            if data is not None:
                written[file] = None
            continue
        if text.encode("utf-8") != data:
            written[file] = text.encode("utf-8")
    return written


def replaced_rows(source: Source, rows: Mapping[str, dict]) -> dict[str, bytes | None]:
    """The links files that change when the rows of *rows* (each by its article id, in today's frame, keeping that id)
    replace those that hold their ids, by path, with their new bytes, or None for a per-record file left with no row;
    nothing else changes. A row stays in the file that holds it (home_of): a per-record row in its page's folder file,
    and a row of today's files there while the rows' switch is off (new_place), its record replaced in place, as
    row_text writes it; else it goes to its folder file, placed as inserted places a row. LayoutError for an id no row
    holds, a row whose id is another, or one about no one page that has to move; read_rows' errors."""
    found = parsed_rows(source)
    by_id = {row.data["id"]: row for rows_ in found.values() for row in rows_ if isinstance(row.data.get("id"), str)}
    removed: dict[str, set[int]] = defaultdict(set)
    added: dict[str, list[tuple[tuple, str]]] = defaultdict(list)
    replaced: dict[tuple[str, int], str] = {}
    for article, data in rows.items():
        if article not in by_id:
            raise LayoutError(f"no row has the id {article}")
        if data.get("id") != article:
            raise LayoutError(f"the row replacing {article} has the id {data.get('id')!r}")
        old = by_id[article]
        home = home_of(data, old.file, source)
        if home == old.file:
            replaced[(old.file, old.line)] = row_text(data, home)
        else:
            removed[old.file].add(old.line)
            added[home].append((row_order(data), row_text(data, home)))
    return rewritten(source, removed, added, replaced)


def replaced_row(source: Source, article_id: str, data: dict) -> tuple[str, bytes]:
    """The links file that holds the row *article_id* of *source* and its new bytes, with *data* (in today's frame,
    keeping that id) in its place, as replaced_rows writes it in place. LayoutError when the row moves to another file
    (replaced_rows then gives both files), and as replaced_rows gives it."""
    written = replaced_rows(source, {article_id: data})
    if len(written) > 1 or any(value is None for value in written.values()):
        raise LayoutError(f"the row {article_id} moves to another file, which changes two: use replaced_rows")
    if not written:
        row = rows_by_id(source)[article_id]
        return row.file, source.read(row.file) or b""
    return next(iter(written.items()))


def added_rows(source: Source, rows: list[dict]) -> dict[str, bytes]:
    """The links files that change when *source* gets *rows* (in today's frame), by path, with their new bytes: each
    in its subject's file while the rows' switch is off (new_place), and else in its page's folder file (home_of), as
    inserted places it. LayoutError for a row about no one page, or for an article id or a page that a row holds
    already; read_rows' errors."""
    found = parsed_rows(source)
    held_ids = {row.data["id"] for rows_ in found.values() for row in rows_ if isinstance(row.data.get("id"), str)}
    held_pages = {page for rows_ in found.values() for row in rows_ if (page := page_of(row.data))}
    added: dict[str, list[tuple[tuple, str]]] = defaultdict(list)
    for data in rows:
        page = page_of(data)
        if isinstance(data.get("id"), str) and data["id"] in held_ids:
            raise LayoutError(f"a row has the id {data['id']} already")
        if page in held_pages:
            raise LayoutError(f"{page} has a row already")
        home = home_of(data, None, source)
        added[home].append((row_order(data), row_text(data, home)))
        held_pages.add(page)
        if isinstance(data.get("id"), str):
            held_ids.add(data["id"])
    return {path: data for path, data in rewritten(source, {}, added, {}).items() if data is not None}


def removed_rows(source: Source, ids: Iterable[str]) -> dict[str, bytes | None]:
    """The links files that change when *source*'s rows with the article ids *ids* go, by path, with their new bytes,
    or None for a per-record file left with no row; each record goes with its separator, and every other byte stays.
    LayoutError for an id no row holds; read_rows' errors."""
    found = parsed_rows(source)
    by_id = {row.data["id"]: row for rows_ in found.values() for row in rows_ if isinstance(row.data.get("id"), str)}
    removed: dict[str, set[int]] = defaultdict(set)
    for article in ids:
        if article not in by_id:
            raise LayoutError(f"no row has the id {article}")
        removed[by_id[article].file].add(by_id[article].line)
    return rewritten(source, removed, {}, {})


def placed_rows(source: Source) -> dict[str, bytes | None]:
    """The links files that change when each per-record row in another folder's file than its page's, as Autoform's
    move of a single page leaves its row, goes to its page's folder file (links_file): placed there as inserted places
    a row, its record as written when both files have one depth and else as row_text writes it, and taken out of its
    file with its separator, a file left with no row going (None). Every other byte stays. LayoutError for a file it
    would write that is no regular file; read_rows' other errors."""
    found = parsed_rows(source, placed=False)
    removed: dict[str, set[int]] = defaultdict(set)
    added: dict[str, list[tuple[tuple, str]]] = defaultdict(list)
    for row in (row for rows in found.values() for row in rows if NEW_ROWS.fullmatch(row.file)):
        home = links_file(next(iter(subject_pages(row.data))))
        if home != row.file:
            removed[row.file].add(row.line)
            same = frame_depth(home) == frame_depth(row.file)
            added[home].append((row_order(row.data), row.raw if same else row_text(row.data, home)))
    listed = source.files(LINKS)
    if irregular := sorted(path for path in set(removed) | set(added) if path in listed and not listed[path]):
        raise LayoutError(f"{', '.join(irregular)}: not a regular file (a symbolic link, say), which this would write "
                          "through; make it one first")
    return rewritten(source, removed, added, {})


def replace_row(checkout: Checkout, article_id: str, data: dict) -> list[Path]:
    """replaced_rows of the one row, written in *checkout*."""
    return write(checkout, replaced_rows(checkout, {article_id: data}))


def add_rows(checkout: Checkout, rows: list[dict]) -> list[Path]:
    """added_rows, written in *checkout*."""
    return write(checkout, added_rows(checkout, rows))


def remove_rows(checkout: Checkout, ids: Iterable[str]) -> list[Path]:
    """removed_rows, written in *checkout*."""
    return write(checkout, removed_rows(checkout, ids))


def main(argv: list[str]) -> int:
    if argv != ["place-rows"]:
        print(__doc__.rstrip().rpartition("\n\n")[2], file=sys.stderr)
        return 2
    checkout = Checkout()
    try:
        written = placed_rows(checkout)
        done = write(checkout, written)
    except LayoutError as error:
        print(f"error: {error}", file=sys.stderr)
        return 1
    for path in done:
        print(f"{'wrote' if path.exists() else 'removed'} {path.relative_to(checkout.root).as_posix()}")
    print(f"{len(written)} links files changed")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
