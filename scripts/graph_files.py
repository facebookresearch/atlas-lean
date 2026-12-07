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

A source is the files of a checkout (Checkout) or of a commit (Commit), which are read with git, never through a
checkout. The writers' forms that return bytes (placements_written, digests_written) read a source and write nothing;
write puts what they return in a checkout. Standard library only, so that every script can import it.
"""

from __future__ import annotations

import json
import os
import re
import stat
import subprocess
from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath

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
    scripts/wiki-sync.json elsewhere, and *vault* blueprint/, for a tool that reads them from another place (see
    sync_wiki.relocated); without *sidecars*, it has no module sidecars (see beside)."""

    root: Path = ROOT
    taxonomy: Path | None = None
    digests: Path | None = None
    vault: Path | None = None
    sidecars: bool = True

    def path(self, name: str) -> Path:
        """Where the file *name* (from the repository's root) is."""
        if name == TAXONOMY and self.taxonomy is not None:
            return self.taxonomy
        if name == DIGESTS and self.digests is not None:
            return self.digests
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


def write(checkout: Checkout, written: Mapping[str, bytes | None]) -> list[Path]:
    """Put *written* (bytes by path, None for a file that goes, as the writers' forms that return bytes give them) in
    *checkout*; the files written or removed. A sidecar's folder is made as needed, and removed when it is empty."""
    done = []
    for name, data in sorted(written.items()):
        path = checkout.path(name)
        if data is None:
            if path.exists() or path.is_symlink():
                path.unlink()
                done.append(path)
                parent = path.parent
                top = checkout.path(MODULES)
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
