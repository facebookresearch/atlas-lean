#!/usr/bin/env python3
"""The graph's data as per-entity files: one file a links row, a taxonomy placement and a bibliography entry. This
script holds their layout, their one canonical form, the one reader every tool reads them with, and their check.

    python3 -I scripts/graph/fragments.py check [--base REV] [--rev REV] [--fix | --missing]
    python3 -I scripts/graph/fragments.py new links PAGE
    python3 -I scripts/graph/fragments.py new taxonomy MODULE --to FIELD --title TITLE [--folder SLUG] [--replace]
    python3 -I scripts/graph/fragments.py new bib [FILE]
    python3 -I scripts/graph/fragments.py export [--legacy] --out DIR [--rev REV]
    python3 -I scripts/graph/fragments.py split
    python3 -I scripts/graph/fragments.py convert [--base REV] [--head REV] [--reverse]

The layout, by path from the repository's root:

- graph/links/<id[3:5]>/<id>.json: the links row of one article, its file named by its article id (`af_` and 24
  hexadecimal digits) in the folder of the id's first two digits. Its references (each end's `uri` and
  `location.profile`, and `$schema`) are relative to that folder, as Autoform's reader reads them: a page is
  `../../roadmap/...`. graph/links/_defaults.json, the folder's defaults, stays where it is.
- graph/taxonomy.json: the taxonomy's hand-edited core: its schema, regions, subjects with their fields and
  subfields, and Mathlib exclusions. It holds no placement.
- graph/taxonomy/<module>.json: where a module sits, `{"folder"?, "module", "title", "to"}`, its file named by its
  module as the taxonomy keys it (`MathlibExt/Algebra/Foo`: a path of Lean identifiers, without `.lean`). The module
  is in the file too, as a row's id is in its: no two placements' files are then alike, so git never pairs one module's
  dropped file with another's added one as a rename and carries an edit of the one onto the other.
- graph/references/<key>.bib: one BibTeX entry, its file named by its citation key.

A links or taxonomy file holds one JSON object, written as json.dumps(value, ensure_ascii=False, allow_nan=False,
separators=(", ", ": ")) with its top-level keys in the order `subject`, `id`, then the others sorted, and a line
feed (dumps); a bibliography file holds its entry, as bib_entry reads one, and a line feed. Every file is UTF-8 with
no byte-order mark and line feeds alone, and is not executable (Git's mode 100644). Every writer writes through dumps,
so writing the same data twice writes the same bytes.

The readers, writers and removers reach each path of a checkout from its root one folder at a time: a symbolic link on
the way, or at a file to read, write or delete, is refused (SymbolicLinkError) and never followed, and a file is
written as a new file that replaces the old one at once.

Before the cutover the same data sat in three combined files, the legacy layout: the rows in graph/links/<Area>.jsonl
(one file a subject, roadmap.jsonl for the root page), their references relative to graph/links/; the taxonomy with
its placements in scripts/taxonomy.json; and the entries in docs/references.bib. The reader reads either layout, of a
checkout or of a commit's Git objects (Worktree, Revision), and gives every row in the legacy form, its references
relative to graph/links/ (to_legacy), so that a row reads alike in both. A tree that holds both layouts of one kind
of data is refused (LayoutError).

check reads the checkout, or the commit --rev names, and fails closed: every entry of the three folders is a regular
file, not executable, named and placed as above, with canonical bytes (--fix rewrites a links or taxonomy file whose
JSON is strict but whose bytes are not); a links row's id is its file's name, its subject's first end a page below
graph/roadmap/ that exists, and each relative reference of it leaves its folder (`../`) for a reference that is still
relative, so that to_fragment gives back the row to_legacy reads; a placement is a strict object of a string `to` and
`title` and maybe a string `folder`; an entry is one BibTeX entry (bib_entry) whose key is its file's name; no two
paths of the placements or of the entries differ only in case, at a file or at a folder on the way to one;
graph/taxonomy.json is a strict object of the taxonomy's schema with no placements; and no file of the legacy layout is
there. With --base, a commit, it checks the change since then too, reading only the base's rows whose files changed or
are gone (every row of a base in the legacy layout, the cutover's parent): the card move ledger reads and checks as
card_moves reads and checks it, and every article id it names is a row's or one it retires; a row whose page changed
moved with its page (the old page gone, the new one new) or the ledger records the move; and a page whose row has a
new id is one where the ledger retires the old id. In the checkout, while a merge of a branch in the legacy layout is
under way, the data must be that branch replayed onto main, as convert writes it.

With --base, check also checks each merge commit since the base, up to the commit checked (--rev, or the checkout's
HEAD), on its own, so that a commit after a bad merge does not hide it; it reads them from Git's objects. A merge that
holds the fragments, as its parents do, takes each data file from one of its parents, compared by blob id: a file one
parent alone has comes through as it is or not at all, one no parent has does not appear, and one its parents have
alike is not changed or dropped. So no edit rides git's rename detection from one entity's file onto another's, as it
can between two bibliography entries alike. A merge that holds the fragments with a parent in the legacy layout, a
branch made before the cutover brought up to date or the cutover's own landing, holds what convert writes: that
parent's change since the two parents' merge base replayed onto the other parent, and no legacy file. That rule reads
the legacy files of the branch and of the merge base strictly, as convert does, and the other parent's taxonomy core
when the branch changed the core; decides as replay does, by value (_replays); and compares the merge's files by blob id
with the bytes convert writes (_fragment). The other parent's file of an entity the branch changed holds the value at
the merge base or at the branch when it is, by blob id, the bytes convert writes for that value; any other is read, as a
value may be in other bytes (a nested object's members in another order), so that no other file of an older commit is
read. A branch whose legacy files are the merge base's, blob for blob, replays nothing and reads none. A merge that
holds no fragments, a branch's history from before it was brought up to date, is not checked; an octopus merge, a merge
that holds the fragments with both parents in the legacy layout, and one with a parent in the legacy layout whose
parents have no single merge base cannot be, a problem each. History the clone lacks fails closed, exit 2, saying what
to fetch: a shallow clone's history that stops on the way from the commit checked to the base, or from a merge's parents
to their merge base, and an object a partial clone lacks, which nothing here fetches. check --missing prints the ids of
the objects the check reads that the clone lacks, one a line, and checks nothing, so that they can be fetched together.
Of a merge with a branch in the legacy layout, it can name the other parent's files the check reads once the legacy
files it lists first are there, and not before: fetch what it prints until it prints nothing. In a clone of the
history's commits alone (`git fetch --filter=tree:0`), it names the root trees of the commits whose files the check
compares, before the files that only they tell: of each merge since the base and of its parents, then of a legacy
branch's merge base. Fetched by its id with `--filter=blob:none`, a tree brings every tree below it and no file. It
never names trees and files together, as Git, asked for both in one such request, leaves out a file a tree holds too.

new writes the file of a new entity and refuses one that exists: `new links PAGE` a row with a fresh article id for a
page below graph/roadmap/ that no row names, its uri the page's path with `%`, `#` and `?` percent-quoted; `new
taxonomy` a placement (--replace rewrites one), refused beside a module whose path differs from its only in case;
`new bib` the entry FILE or standard input holds.

export writes the combined files of the checkout's data, or of --rev's: DIR/links/<Area>.jsonl, DIR/taxonomy.json and
DIR/references.bib, or, with --legacy, the legacy files at their paths below DIR, so that `export --legacy --out .`
puts the legacy layout back in a checkout (the rollback). They come in export order: rows by their subject's uri
within each file, placements by module, entries by key. references.bib holds the same entries, each byte for byte;
the other two hold the same rows and placements, in that order. It reads the data strictly, as convert does, and
makes every file before it writes one: data that does not read as it must refuses the export. Without --legacy DIR
is empty or new; with it, only the export's own files below DIR change: it writes them, removes a
graph/links/*.jsonl the data no longer has, and refuses one of them that is not a regular file.

split, run once in a clean checkout of the cutover's parent, replaces the legacy layout with the fragments: it reads
the legacy files from HEAD's Git objects, writes every fragment and graph/taxonomy.json (scripts/taxonomy.json's text
without its placements, byte for byte) and deletes the legacy files. Before it writes anything, it reads every legacy
file strictly and checks in memory that the fragments read back as the same rows, placements and bibliography and pass
check, so that a refusal leaves the checkout as it was; after, it compares the files written with the ones checked.
A write that fails on the way (a full disk) leaves the checkout half split: in a disposable clone,
`git checkout -- . && git clean -fdq graph` puts it back. Its output depends on HEAD alone, so a split made again on
a newer main is the same command.

convert replays a branch made before the cutover onto a merge of it with main after the cutover, whichever side the
merge started from: each row (by article id), placement (by module), entry (by key) and the taxonomy's core, as one,
that the branch changed from --base to --head is written into the fragments, unless main changed it too and otherwise:
then nothing is written and each conflict is named. Values compare as JSON values, types and all (same): a branch that
turns true into 1 changes the row. A placement or an entry of the branch's whose path differs only in case from one of
main's, at its file or at a folder on the way to it, is a conflict too, as a disk that ignores case holds the two as
one. It deletes the legacy files the merge left, and puts back as main has it the file of any entity the branch did
not change that git's rename detection carried a change onto. The merge's sides are HEAD and MERGE_HEAD while it is
under way, and HEAD's parents once it is committed: --head is by default the side in the legacy layout, and --base
their merge base, so that a merge git made without a conflict (of a branch that deleted a whole legacy file, say) has
the branch's deletions replayed too; with --head, a checkout that stands on no merge has the data alone replayed onto
HEAD, the pages its rows name coming separately. It reads the base, the branch and main strictly from Git's objects: a
line cut short, a key given twice, a row in another subject's file or a tree of fragments that check does not pass
refuses. Before it writes anything it checks its whole plan. Each file it would write or remove holds what Git's own
merge of the sides left there (git merge-tree, of Git 2.38 or later, with rename detection as the repository sets it or
without it; HEAD, with no merge), or what convert writes there already: in Git's index, the merge's entry, a side's or
the merge's conflict stages; on disk, the index's file, a conflict stage's (a modify/delete conflict leaves the side
kept) or the conflict's output, its marker lines compared without the names they give the sides; and the file has the
mode the index holds for it (one Git does not track, as convert writes one: not executable). Anything else, while the
merge is under way or once it is committed, refuses, naming the file: an edit staged or committed, one on disk alone, a
change of mode on disk alone, a note in a file in conflict, a file Git does not track. And the data as the plan would
leave the checkout, a file it writes with the bytes it holds keeping its mode, passes check, or, replayed into the
legacy layout, reads as it must. It writes only the checkout's files, never the index, and removes only the files it
named, then the folders they leave empty; one that fails on the way can be run again. --reverse replays a branch made in
the fragment layout onto a merge with main in the legacy layout, after a rollback. A branch made before the cutover
comes up to date with:

    git merge --no-commit origin/main
    python3 -I scripts/graph/fragments.py convert --base "$(git merge-base HEAD MERGE_HEAD)"
    git add -A
    python3 -I scripts/graph/fragments.py check --base origin/main
    git commit

It imports only the standard library, and for check --base card_moves.py beside it, which does too, so it runs as
`python3 -I` anywhere, with no package installed. Its exit status is 0, or 1 when check finds a problem or a command
refuses, and 2 for a usage error or a tree it cannot read.
"""

from __future__ import annotations

import argparse
import bisect
import contextlib
import functools
import gc
import hashlib
import json
import os
import posixpath
import re
import secrets
import stat
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path
from typing import NamedTuple
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[2]
# The graph's folder: the fragments are only ever in graph/, the move from blueprint/ having come first. A reader or
# writer takes another folder (a test's, say) as its `folder`.
GRAPH = "graph"
# The legacy layout's taxonomy and bibliography; its links files are <folder>/links/*.jsonl.
LEGACY_TAXONOMY = "scripts/taxonomy.json"
LEGACY_REFERENCES = "docs/references.bib"
# The card move ledger, whose article ids check --base resolves: its frozen file and its folder of fragments.
LEDGER = "scripts/card-moves.jsonl"
LEDGER_FRAGMENTS = "scripts/card-moves.d"

ARTICLE_ID = re.compile(r"af_[0-9a-f]{24}")
SHARD = re.compile(r"[0-9a-f]{2}")
# A module as the taxonomy keys it (graph_batch.MODULE): a path of Lean identifiers, without `.lean`.
MODULE = re.compile(r"[A-Za-z0-9_]+(?:/[A-Za-z0-9_]+)+")
PLACEMENT_KEYS = frozenset({"module", "to", "title", "folder"})
# A citation key, as generate_wiki reads one (_BIB_KEY) and docs/contributing/code-style.md asks for.
BIB_KEY = re.compile(r"[A-Za-z][A-Za-z0-9_-]*")
# docs/references.bib's first line, which no fragment holds: export writes it back.
BIB_HEADER = "% Each citation key identifies one edition. Keep its url field on a single line."
TAXONOMY_SCHEMA = "atlas-wiki-taxonomy/v1"
# A reference with a scheme, which no rebasing changes (literature-links' companion._SCHEME).
SCHEME = re.compile(r"[A-Za-z][A-Za-z0-9+.-]*:")
# The legacy links file of the root page, and of a row whose subject names no subject's folder.
ROOT_AREA = "roadmap"
# Git's modes of a regular file, an executable one, a folder and a symbolic link.
REGULAR, EXECUTABLE, FOLDER, LINK = "100644", "100755", "040000", "120000"


class LayoutError(ValueError):
    """A tree that holds a kind of data in both layouts, or data a command cannot read or write as it must."""


class SymbolicLinkError(LayoutError):
    """A path of a tree that is a symbolic link, or that has one on the way to it from the tree's root: nothing here
    reads, writes or deletes through one, so that nothing outside the checkout is touched."""


class MissingObjects(LayoutError):
    """What a command reads of Git's objects that this clone lacks and nothing here fetches: a shallow clone's history
    past where it is cut, or a partial clone's blobs or trees. The message says what to fetch, and *objects* lists
    those objects."""

    def __init__(self, message: str, objects=()) -> None:
        super().__init__(message)
        self.objects = list(objects)


class StrictJSONError(ValueError):
    """Why a text is no strict JSON (strict_loads): no JSON at all, an object with a key given twice, NaN or Infinity,
    or nesting too deep to read."""


# Canonical form ------------------------------------------------------------------------------------------------------


def canonical(value: dict) -> dict:
    """*value* with its top-level keys in canonical order: `subject`, `id`, then the others sorted."""
    first = [key for key in ("subject", "id") if key in value]
    return {key: value[key] for key in [*first, *sorted(key for key in value if key not in ("subject", "id"))]}


def dumps(value: dict) -> bytes:
    """The bytes of a links or taxonomy file holding *value*: one line of JSON in canonical order and a line feed.
    ValueError for a value JSON cannot hold (NaN) or a string UTF-8 cannot (a lone surrogate)."""
    try:
        text = json.dumps(canonical(value), ensure_ascii=False, allow_nan=False, separators=(", ", ": "))
        return (text + "\n").encode("utf-8")
    except UnicodeEncodeError:
        raise ValueError("it holds a lone surrogate, which UTF-8 cannot encode") from None


def same(a: object, b: object) -> bool:
    """Whether *a* and *b*, values JSON reads (None for none at all), are one JSON value: each value of the same
    type, so that true is not 1, nor 1.0 1, as they are to Python's ==, and an object's keys in any order. How the
    tools compare two rows, placements, entries or taxonomies, to replay a change or to skip a write."""
    if a is b:
        return True
    if type(a) is not type(b) or a != b:
        return False
    if isinstance(a, dict):
        return all(same(value, b[key]) for key, value in a.items())
    if isinstance(a, (list, tuple)):
        return all(same(x, y) for x, y in zip(a, b))
    return True


def _unique(pairs: list[tuple[str, object]]) -> dict:
    value = dict(pairs)
    if len(value) != len(pairs):  # the first key given twice, found in one pass: an object may hold 30,000 keys
        seen: set[str] = set()
        for key, _ in pairs:
            if key in seen:
                raise StrictJSONError(f"the key {json.dumps(key, ensure_ascii=False)} is given twice")
            seen.add(key)
    return value


def _constant(name: str) -> None:
    raise StrictJSONError(f"it holds {name}, which JSON does not allow")


def strict_loads(text: str | bytes) -> object:
    """JSON as RFC 8259 has it, the one strict reader of the graph's tools: StrictJSONError, a ValueError that says
    why, for a text that is no JSON (or bytes that are not UTF-8), a key given twice in an object, NaN or Infinity,
    or nesting too deep to read."""
    try:
        return json.loads(text.decode("utf-8") if isinstance(text, bytes) else text, object_pairs_hook=_unique,
                          parse_constant=_constant)
    except UnicodeDecodeError:
        raise StrictJSONError("it is not UTF-8") from None
    except json.JSONDecodeError as error:
        raise StrictJSONError(str(error)) from None
    except RecursionError:
        raise StrictJSONError("it nests too deep to read") from None


def decode(data: bytes) -> str:
    """A data file's text: ValueError unless it is UTF-8 with no byte-order mark and no carriage return, ending with
    one line feed."""
    if data.startswith(b"\xef\xbb\xbf"):
        raise ValueError("it starts with a byte-order mark")
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        raise ValueError("it is not UTF-8") from None
    if "\r" in text:
        raise ValueError("it holds a carriage return")
    if not text.endswith("\n") or text.endswith("\n\n"):
        raise ValueError("it does not end with exactly one line feed")
    return text


# Paths ---------------------------------------------------------------------------------------------------------------


def link_name(article_id: str) -> str:
    """The file of the row of *article_id*, from the links folder: `<id[3:5]>/<id>.json`."""
    if not isinstance(article_id, str) or not ARTICLE_ID.fullmatch(article_id):
        raise ValueError(f"{article_id!r} is no article id, `af_` and 24 hexadecimal digits")
    return f"{article_id[3:5]}/{article_id}.json"


def link_path(article_id: str, folder: str = GRAPH) -> str:
    """The file of the row of *article_id*, from the repository's root."""
    return f"{folder}/links/{link_name(article_id)}"


def placement_path(module: str, folder: str = GRAPH) -> str:
    if not MODULE.fullmatch(module):
        raise ValueError(f"{module!r} is no module path of Lean identifiers")
    return f"{folder}/taxonomy/{module}.json"


def reference_path(key: str, folder: str = GRAPH) -> str:
    if not BIB_KEY.fullmatch(key):
        raise ValueError(f"{key!r} is no citation key")
    return f"{folder}/references/{key}.bib"


@functools.lru_cache(maxsize=None)
def _patterns(folder: str) -> dict[str, re.Pattern]:
    graph = re.escape(folder)
    return {"link": re.compile(rf"{graph}/links/({SHARD.pattern})/({ARTICLE_ID.pattern})\.json"),
            "legacy_link": re.compile(rf"{graph}/links/[^/]+\.jsonl"),
            "placement": re.compile(rf"{graph}/taxonomy/({MODULE.pattern})\.json"),
            "reference": re.compile(rf"{graph}/references/({BIB_KEY.pattern})\.bib")}


def link_id(path: str, folder: str = GRAPH) -> str | None:
    """The article id a links fragment's path names, or None for any other path."""
    match = _patterns(folder)["link"].fullmatch(path)
    return match.group(2) if match and match.group(2)[3:5] == match.group(1) else None


def is_legacy_link_file(path: str, folder: str = GRAPH) -> bool:
    """Whether *path* is a links file of the legacy layout, <folder>/links/*.jsonl."""
    return _patterns(folder)["legacy_link"].fullmatch(path) is not None


def placement_module(path: str, folder: str = GRAPH) -> str | None:
    match = _patterns(folder)["placement"].fullmatch(path)
    return match.group(1) if match else None


def reference_key(path: str, folder: str = GRAPH) -> str | None:
    match = _patterns(folder)["reference"].fullmatch(path)
    return match.group(1) if match else None


# References: a row's relative references, one folder deeper in a fragment -------------------------------------------


def _reference_holders(row: dict):
    """Each (object, key) of *row* that holds a reference literature-links rebases (companion.rebase): `$schema`, and
    each end's `uri` and `location.profile`, a side being an end or a list of ends."""
    if isinstance(row.get("$schema"), str):
        yield row, "$schema"
    for side in ("subject", "object"):
        ends = row.get(side)
        for end in ends if isinstance(ends, list) else [ends]:
            if isinstance(end, dict):
                if isinstance(end.get("uri"), str):
                    yield end, "uri"
                location = end.get("location")
                if isinstance(location, dict) and isinstance(location.get("profile"), str):
                    yield location, "profile"


def _relative(reference: str) -> bool:
    """Whether literature-links rebases *reference*: a nonempty one with no scheme that is not absolute."""
    return bool(reference) and not SCHEME.match(reference) and not reference.startswith("/")


def _rebased(row: dict, change, copy: bool = True) -> dict:
    """*row* with *change* made to each relative reference: a copy, which shares with *row* each value that holds no
    reference it changes, or *row* itself without *copy*, which a ValueError of *change* may then leave half
    changed."""
    if not copy:
        for holder, key in _reference_holders(row):
            if _relative(holder[key]):
                holder[key] = change(holder[key])
        return row
    result = dict(row)
    if isinstance(row.get("$schema"), str) and _relative(row["$schema"]):
        result["$schema"] = change(row["$schema"])
    for side in ("subject", "object"):
        ends = row.get(side)
        if isinstance(ends, list):
            result[side] = [_rebased_end(end, change) for end in ends]
        elif ends is not None:
            result[side] = _rebased_end(ends, change)
    return result


def _rebased_end(end: object, change) -> object:
    """An end of a row with *change* made to its relative `uri` and `location.profile`: a copy when either changes,
    its keys in their order."""
    if not isinstance(end, dict):
        return end
    result = end
    if isinstance(end.get("uri"), str) and _relative(end["uri"]):
        result = {**end, "uri": change(end["uri"])}
    location = end.get("location")
    if isinstance(location, dict) and isinstance(location.get("profile"), str) and _relative(location["profile"]):
        result = {**result, "location": {**location, "profile": change(location["profile"])}}
    return result


def _deeper(reference: str) -> str:
    if reference.startswith(("#", "?")):
        raise ValueError(f"the reference {reference!r} names its links file itself, which no fragment can")
    return "../" + reference


def _shallower(reference: str) -> str:
    """A fragment's relative *reference* in the legacy form, without its leading `../`; ValueError unless what is left
    is a relative reference still, one _deeper gives back as it was: not empty, not absolute (`..//x`), with no
    scheme (`../https://x`) and not naming its links file itself (`../#x`)."""
    if not reference.startswith("../"):
        raise ValueError(f"the reference {reference!r} does not leave its folder with ../")
    legacy = reference[3:]
    if not _relative(legacy) or legacy.startswith(("#", "?")):
        raise ValueError(f"the reference {reference!r} would read as {legacy!r} in the legacy form, which is no "
                         "relative reference: the row would not read back as it is written")
    return legacy


def to_fragment(row: dict) -> dict:
    """A legacy-form row (references relative to graph/links/) as its fragment holds it, one folder deeper: each
    relative reference gains a leading `../`. ValueError for one that names its links file itself (`#...`, `?...`)."""
    return _rebased(row, _deeper)


def to_legacy(row: dict) -> dict:
    """A fragment's row in the legacy form, to_fragment's inverse: to_fragment gives back each row it reads.
    ValueError for a relative reference that does not leave its folder with `../` for one that is still relative
    (_shallower)."""
    return _rebased(row, _shallower)


def _subject_uri(row: dict) -> str | None:
    """The uri of the first end of *row*'s subject, None when it names none."""
    subjects = row.get("subject")
    end = subjects[0] if isinstance(subjects, list) and subjects else subjects
    uri = end.get("uri") if isinstance(end, dict) else None
    return uri if isinstance(uri, str) else None


# A relative uri that urlsplit leaves whole and unquote as it is: no `%`, `?` or `#`, and no space or control character,
# which urlsplit may take out.
_PLAIN_URI = re.compile(r"[^%?#\x00-\x20\x7f]*")


def subject_page(row: dict, folder: str = GRAPH) -> str | None:
    """The file, by path from the repository's root, that the first end of a legacy-form row's subject names: its uri
    percent-decoded, without query or fragment, normalized; None when it names none."""
    uri = _subject_uri(row)
    if uri is None or not _relative(uri):
        return None
    if _PLAIN_URI.fullmatch(uri):  # what urlsplit and unquote give as it is, as nearly every row's uri
        return posixpath.normpath(f"{folder}/links/{uri}")
    try:
        path = unquote(urlsplit(uri).path)
    except ValueError:
        return None
    return posixpath.normpath(posixpath.join(folder, "links", path)) if path else None


def area_of(row: dict, folder: str = GRAPH) -> str:
    """The legacy links file of a legacy-form row, without `.jsonl`: the folder below the roadmap that its subject is
    in, or `roadmap` for the root page and for a row naming no such folder."""
    page = subject_page(row, folder)
    roadmap = f"{folder}/roadmap/"
    if page and page.startswith(roadmap) and "/" in page[len(roadmap):]:
        return page[len(roadmap):].split("/")[0]
    return ROOT_AREA


# Trees: a checkout, or a commit read from Git's objects --------------------------------------------------------------

# How a checkout's folders and files are opened: by name from the folder above, never through a symbolic link; a file
# without waiting on a pipe or a device that has its name, which no data file is; and a new file only where none is.
_OPEN_FOLDER = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC
_OPEN_FILE = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC
_NEW_FILE = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC


def _names(path: str) -> list[str]:
    """The names of *path*, a path from a checkout's root ("" for the root itself); LayoutError for one that could
    leave it."""
    names = path.split("/") if path else []
    if "" in names or "." in names or ".." in names:
        raise LayoutError(f"{path!r} is no path below a checkout's root")
    return names


def _kind_in(folder: int, name: str) -> str | None:
    """The kind of the entry *name* of the open *folder*, as it is and not where a link leads (see Worktree.entries),
    or None when there is none."""
    try:
        mode = os.stat(name, dir_fd=folder, follow_symlinks=False).st_mode
    except (FileNotFoundError, NotADirectoryError):
        return None
    return ("link" if stat.S_ISLNK(mode) else "folder" if stat.S_ISDIR(mode)
            else "file" if stat.S_ISREG(mode) else "other")


def _open_folder(parent: int, name: str, path: str, create: bool = False) -> int:
    """The folder *name* of the open folder *parent*, *path* from the root, opened through no symbolic link
    (SymbolicLinkError for one), or made first with *create*."""
    try:
        return os.open(name, _OPEN_FOLDER, dir_fd=parent)
    except FileNotFoundError:
        if not create:
            raise
    except OSError:
        if _kind_in(parent, name) == "link":
            raise SymbolicLinkError(f"{path} is a symbolic link, which nothing here reads or writes through") from None
        raise
    try:
        os.mkdir(name, dir_fd=parent)
    except FileExistsError:
        pass
    return _open_folder(parent, name, path)


class _Folders:
    """The folders that one operation on a checkout reaches, each opened by name from the folder above it, from the
    root down, so that no symbolic link is followed: the folder last asked for stays open, with each folder above it,
    and the files of one folder are all reached from it. An operation opens its own and closes them as it ends:
    nothing found of a path outlives the operation that found it."""

    def __init__(self, root: Path) -> None:
        self.names: list[str] = []
        self.opened = [os.open(root, os.O_RDONLY | os.O_DIRECTORY | os.O_CLOEXEC)]

    def __enter__(self) -> _Folders:
        return self

    def __exit__(self, *_) -> None:
        while self.opened:
            os.close(self.opened.pop())

    def open(self, names: list[str], create: bool = False) -> int:
        """The folder of *names* below the root, opened (or made, with *create*); SymbolicLinkError for a symbolic link
        on the way, FileNotFoundError or NotADirectoryError for a name that is no folder."""
        kept = 0
        for mine, wanted in zip(self.names, names):
            if mine != wanted:
                break
            kept += 1
        while len(self.names) > kept:
            self.names.pop()
            os.close(self.opened.pop())
        for name in names[kept:]:
            self.opened.append(_open_folder(self.opened[-1], name, "/".join([*self.names, name]), create))
            self.names.append(name)
        return self.opened[-1]


def _read_file(folder: int, name: str, path: str) -> tuple[bytes, int]:
    """The bytes and mode of the regular file *name* of the open *folder*, *path* from the root: SymbolicLinkError for
    a symbolic link, LayoutError for anything else that is no regular file, FileNotFoundError for nothing there."""
    try:
        handle = os.open(name, _OPEN_FILE, dir_fd=folder)
    except FileNotFoundError:
        raise
    except OSError:
        if _kind_in(folder, name) == "link":
            raise SymbolicLinkError(f"{path} is a symbolic link, which nothing here reads through") from None
        raise
    try:
        found = os.fstat(handle)
        if not stat.S_ISREG(found.st_mode):
            raise LayoutError(f"{path} is no regular file")
        chunks, size = [], found.st_size + 1
        while chunk := os.read(handle, size):
            chunks.append(chunk)
            size = 1 << 16
        return b"".join(chunks), found.st_mode
    finally:
        os.close(handle)


def _walk(folder: int, here: str, found: dict[str, str]) -> None:
    """Add each entry below the open *folder*, *here* from the root, to *found* with its kind (see Worktree.entries),
    each folder in it opened by name from it."""
    with os.scandir(folder) as listing:
        entries = list(listing)
    for entry in entries:
        path = f"{here}/{entry.name}"
        if entry.is_symlink():
            found[path] = "link"
        elif entry.is_dir(follow_symlinks=False):
            try:
                below = os.open(entry.name, _OPEN_FOLDER, dir_fd=folder)
            except OSError:
                if (kind := _kind_in(folder, entry.name)) == "folder":
                    raise  # a folder that cannot be opened, as one not to be read
                if kind is not None:  # it changed since it was listed
                    found[path] = kind
                continue
            found[path] = "folder"
            try:
                _walk(below, path, found)
            finally:
                os.close(below)
        else:
            found[path] = "file" if entry.is_file(follow_symlinks=False) else "other"


class Worktree:
    """A checkout's files, read from the disk: each path is reached from the root one folder at a time, and a symbolic
    link on the way to it, or at a file to read, is refused (SymbolicLinkError), never followed."""

    def __init__(self, root: Path = ROOT) -> None:
        self.root = Path(root)

    def __repr__(self) -> str:
        return f"the checkout {self.root}"

    def entries(self, folder: str) -> dict[str, str]:
        """Every entry below *folder* (not *folder* itself), by path from the repository's root, with its kind: `file`
        (a regular file), `link` (a symbolic link, never followed), `folder` or `other`; empty when *folder* is not
        there or is no folder. SymbolicLinkError when *folder* is a symbolic link, or one is on the way to it."""
        found: dict[str, str] = {}
        try:
            with _Folders(self.root) as folders:
                _walk(folders.open(_names(folder)), folder, found)
        except (FileNotFoundError, NotADirectoryError):  # no such folder, or no such checkout
            return {}
        return found

    def kind(self, path: str) -> str | None:
        """The kind of the entry at *path* (see entries), None when there is none; SymbolicLinkError for a symbolic
        link on the way to it."""
        names = _names(path)
        if not names:
            return "folder"
        try:
            with _Folders(self.root) as folders:
                return _kind_in(folders.open(names[:-1]), names[-1])
        except (FileNotFoundError, NotADirectoryError):
            return None

    def read(self, paths) -> dict[str, bytes]:
        """The bytes of each regular file *paths* names, by path: SymbolicLinkError for a symbolic link at one or on the
        way to it, LayoutError for anything else that is no regular file, FileNotFoundError for nothing there."""
        return self._read(paths)[0]

    def _read(self, paths) -> tuple[dict[str, bytes], set[str]]:
        """read, and the paths of the files that are executable, as Git would commit them (mode 100755)."""
        found: dict[str, bytes] = {}
        executable: set[str] = set()
        with _Folders(self.root) as folders:
            above, folder = None, -1
            for path in paths:
                parent, _, name = path.rpartition("/")
                if parent != above:
                    folder, above = folders.open(_names(parent)), parent
                if name in ("", ".", ".."):
                    raise LayoutError(f"{path!r} is no file's path below a checkout's root")
                found[path], mode = _read_file(folder, name, path)
                if mode & stat.S_IXUSR:
                    executable.add(path)
        return found, executable


class Revision:
    """A commit's files, read from Git's objects alone, as data: nothing of it is checked out or run. An object that a
    partial clone lacks is fetched only with *fetch*, which lets Git fetch each one as it is read; without it, nothing
    is fetched and reading one refuses (MissingObjects), and missing tells which objects the clone lacks."""

    def __init__(self, revision: str, root: Path = ROOT, fetch: bool = False) -> None:
        self.root, self.fetch = Path(root), fetch
        found = self.git("rev-parse", "--verify", "--quiet", "--end-of-options", f"{revision}^{{commit}}", ok=(0, 1))
        self.commit = found.decode().strip()
        if not re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", self.commit):
            raise LayoutError(f"{revision!r} is no commit Git can read here")
        self._listed: set[str] = set()
        self._entries: dict[str, tuple[str, str]] = {}
        self._cut: frozenset[str] | None = None

    def __repr__(self) -> str:
        return f"commit {self.commit[:12]}"

    def git(self, *arguments: str, data: bytes | None = None, ok: tuple[int, ...] = (0,)) -> bytes:
        result = subprocess.run(["git", "-C", str(self.root), *arguments], input=data, capture_output=True,
                                env=os.environ if self.fetch else dict(os.environ, GIT_NO_LAZY_FETCH="1"))
        if result.returncode not in ok:
            message = result.stderr.decode("utf-8", "replace").strip()
            raise LayoutError(f"git {' '.join(arguments[:2])} failed: {message[:400]}")
        return result.stdout

    def _list(self, *paths: str, recursive: bool = True) -> dict[str, tuple[str, str]]:
        """The entries `git ls-tree` gives for *paths*: each with its mode and object, by path."""
        found = {}
        flags = ("-r", "-t") if recursive else ()
        listing = self.git("ls-tree", *flags, "-z", "--full-tree", self.commit, "--", *paths)
        for record in listing.decode("utf-8", "surrogateescape").split("\0"):
            if record:
                meta, _, path = record.partition("\t")
                mode, _type, oid = meta.split(" ")
                found[path] = (mode, oid)
        self._entries.update(found)
        return found

    def entries(self, folder: str) -> dict[str, str]:
        """Every entry below *folder*, as Worktree.entries gives a checkout's."""
        if folder not in self._listed:
            self._list(folder)
            self._listed.add(folder)
        if (kind := self.kind(folder)) == "link":
            raise SymbolicLinkError(f"{folder} is a symbolic link in {self!r}, which nothing here reads through")
        if kind != "folder":
            return {}
        prefix = folder + "/"
        return {path: _kind(mode) for path, (mode, _) in self._entries.items() if path.startswith(prefix)}

    def kind(self, path: str) -> str | None:
        """The kind of the entry at *path*, as Worktree.kind gives a checkout's."""
        if path not in self._entries and not any(path == f or path.startswith(f + "/") for f in self._listed):
            self._list(path, recursive=False)
        entry = self._entries.get(path)
        if entry is None:
            self._no_link_above(path)
            return None
        return _kind(entry[0])

    def _no_link_above(self, path: str) -> None:
        """SymbolicLinkError when a folder on the way to *path* is a symbolic link in the commit, as Worktree refuses
        one in a checkout."""
        names = path.split("/")
        for depth in range(1, len(names)):
            above = "/".join(names[:depth])
            if above not in self._entries:
                self._list(above, recursive=False)
            mode = self._entries.get(above, ("", ""))[0]
            if mode == LINK:
                raise SymbolicLinkError(f"{above} is a symbolic link in {self!r}, which nothing here reads through")
            if mode != FOLDER:
                return

    def read(self, paths) -> dict[str, bytes]:
        """The bytes of each regular file *paths* names, by path, as Worktree.read reads a checkout's."""
        return self._read(paths)[0]

    def _read(self, paths) -> tuple[dict[str, bytes], set[str]]:
        """read, and the paths of the files that are executable (mode 100755)."""
        paths = list(paths)
        missing = [path for path in paths if path not in self._entries]
        for start in range(0, len(missing), 1000):  # a run of paths well within the command line's limit
            self._list(*missing[start:start + 1000], recursive=False)
        oids = {}
        for path in paths:
            entry = self._entries.get(path)
            if entry is None or _kind(entry[0]) != "file":
                if entry is None:
                    self._no_link_above(path)
                elif entry[0] == LINK:
                    raise SymbolicLinkError(f"{path} is a symbolic link in {self!r}, which nothing here reads through")
                raise LayoutError(f"{self!r} has no file {path}")
            oids[path] = entry[1]
        wanted = list(dict.fromkeys(oids.values()))
        # --buffer: Git writes the blobs in full buffers rather than one flush each, which is most of the read's time.
        output = (self.git("cat-file", "--batch", "--buffer", data="".join(f"{oid}\n" for oid in wanted).encode())
                  if wanted else b"")
        blobs, lacking, at = {}, [], 0
        for oid in wanted:
            end = output.index(b"\n", at)
            header = output[at:end].split(b" ")
            if header[1:] == [b"missing"]:  # an object this clone lacks, which Git was not let fetch
                lacking.append(oid)
                at = end + 1
                continue
            if len(header) != 3 or header[1] != b"blob":
                raise LayoutError(f"{self!r}: the object {oid} is no blob Git can read here")
            size = int(header[2])
            blobs[oid] = output[end + 1:end + 1 + size]
            at = end + 2 + size
        if lacking:
            raise MissingObjects(f"{self!r}: this clone lacks {len(lacking)} of the objects read here, the first "
                                 f"{lacking[0]}, and nothing here fetches one (a partial clone's): fetch them first, "
                                 "as `fragments.py check --missing` lists those a check reads", lacking)
        found = {path: blobs[oids[path]] for path in paths}
        return found, {path for path in found if self._entries[path][0] == EXECUTABLE}

    def missing(self, oids) -> list[str]:
        """Those of the objects *oids* that this clone lacks, in their order, told from their ids alone with none
        fetched, even with *fetch*: what a partial clone would fetch to read them."""
        wanted = list(dict.fromkeys(oids))
        git = Revision(self.commit, self.root) if self.fetch else self
        output = (git.git("cat-file", "--batch-check", "--buffer", data="".join(f"{oid}\n" for oid in wanted).encode())
                  if wanted else b"")
        return [line.split(" ")[0] for line in output.decode("ascii").splitlines() if line.endswith(" missing")]

    def cut(self) -> frozenset[str]:
        """The commits whose parents this clone lacks, where a shallow clone's history stops; none when it has the
        whole history."""
        if self._cut is None:
            self._cut = frozenset()
            if self.git("rev-parse", "--is-shallow-repository").strip() == b"true":
                shallow = self.git("rev-parse", "--path-format=absolute", "--git-path", "shallow").decode().strip()
                self._cut = frozenset(Path(shallow).read_text(encoding="ascii").split())
        return self._cut


def _kind(mode: str) -> str:
    """The kind of an entry of Git's *mode* (see Worktree.entries): a file, executable or not, is a regular file."""
    return {REGULAR: "file", EXECUTABLE: "file", FOLDER: "folder", LINK: "link"}.get(mode, "other")


def tree_of(revision: str | None, root: Path = ROOT):
    """The checkout at *root* for no *revision*, else that commit's Git objects."""
    return Worktree(root) if revision is None else Revision(revision, root)


# The reader ----------------------------------------------------------------------------------------------------------


class Link:
    """A links row as read: the file and line it is on, its text, and its JSON object in the legacy form, None when
    the text holds no JSON object. A fragment's line is 1, its *row* to_legacy of what the file holds, and its *text*
    that row's canonical line (legacy_text), made when it is first asked for (ValueError for a row JSON cannot hold,
    such as one with NaN), so that a row reads alike in both layouts; a fragment whose references do not all leave its
    folder keeps its own text and object (check reports it)."""

    __slots__ = ("path", "line", "row", "_text")

    def __init__(self, path: str, line: int, text: str | None, row: dict | None) -> None:
        self.path, self.line, self.row, self._text = path, line, row, text

    def __repr__(self) -> str:
        # The text is None until it is made from the row (text).
        return f"Link({self.path!r}, {self.line!r}, {self._text!r}, {self.row!r})"

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, Link):
            return NotImplemented
        return ((self.path, self.line, self.row) == (other.path, other.line, other.row)
                and (self._text == other._text or self.text == other.text))

    __hash__ = None  # its row is a dict

    @property
    def text(self) -> str:
        if self._text is None:
            self._text = legacy_text(self.row)
        return self._text

    @property
    def id(self) -> str | None:
        found = self.row.get("id") if isinstance(self.row, dict) else None
        return found if isinstance(found, str) else None


def legacy_text(row: dict) -> str:
    """A legacy links file's line for *row*, in canonical form, without its line feed."""
    return dumps(row).decode("utf-8")[:-1]


def links_layout(tree, folder: str = GRAPH) -> str:
    """`fragments`, `legacy`, or `none` when the links folder holds no rows file; LayoutError for both at once."""
    return _links_layout(tree, tree.entries(f"{folder}/links"), folder)


def _links_layout(tree, entries: dict[str, str], folder: str) -> str:
    """links_layout, from the links folder's *entries*."""
    legacy = any(kind == "file" and is_legacy_link_file(path, folder) for path, kind in entries.items())
    depth = folder.count("/") + 2
    split = any(kind == "folder" and path.count("/") == depth and SHARD.fullmatch(posixpath.basename(path))
                for path, kind in entries.items())
    if legacy and split:
        raise LayoutError(f"{tree!r} holds rows both in {folder}/links/*.jsonl and in its id folders")
    return "legacy" if legacy else "fragments" if split else "none"


def read_links(tree, folder: str = GRAPH, layout: str | None = None) -> list[Link]:
    """Every row of the links folder of *tree*, in either layout (or the one *layout* names, whatever else is there),
    by file then line: each nonblank line of a legacy file, its lines split as Autoform splits them (at a line feed, a
    carriage return or both), or each fragment, a file whose path link_id reads. Rows come in the legacy form (Link).
    The folder is walked once, and each file read once."""
    entries = tree.entries(f"{folder}/links")
    layout = layout or _links_layout(tree, entries, folder)
    if layout == "legacy":
        paths = sorted(path for path, kind in entries.items() if kind == "file" and is_legacy_link_file(path, folder))
    else:
        paths = sorted(path for path, kind in entries.items() if kind == "file" and link_id(path, folder))
    found: list[Link] = []
    for path, data in tree.read(paths).items():
        if layout == "legacy":
            text = data.decode("utf-8", "surrogateescape")
            found += [Link(path, number, line, json_object(line))
                      for number, line in enumerate(re.split(r"\r\n|\r|\n", text), 1) if line.strip()]
            continue
        try:
            line = data.decode("utf-8").removesuffix("\n")
        except UnicodeDecodeError:
            found.append(Link(path, 1, data.decode("utf-8", "surrogateescape").removesuffix("\n"), None))
            continue
        row = _json_object(line)
        if row is None:
            found.append(Link(path, 1, line, None))
            continue
        try:
            # to_legacy of an object read just now, which no copy needs: its text is made when asked for (Link).
            found.append(Link(path, 1, None, _rebased(row, _shallower, copy=False)))
        except ValueError:  # kept as written, read again: rebasing may have changed part of it
            found.append(Link(path, 1, line, _json_object(line)))
    return found


def json_object(text: str) -> dict | None:
    """The JSON object *text* holds, None for any other text and for one that held bytes that were not UTF-8 (each
    decoded as a lone surrogate): how a legacy links file's line, or a ledger's, reads permissively."""
    return None if re.search("[\udc80-\udcff]", text) else _json_object(text)


def _json_object(text: str) -> dict | None:
    try:
        value = json.loads(text)
    except (ValueError, RecursionError):
        return None
    return value if isinstance(value, dict) else None


def decode_link(data: bytes, strict: bool = False) -> dict:
    """The row a row's own file holds, *data*, in the legacy form (to_legacy). ValueError for bytes that hold no JSON
    object; with *strict*, also for a row whose references do not leave the file's folder, which without it comes back
    as written."""
    row = json.loads(data.decode("utf-8"))
    if not isinstance(row, dict):
        raise ValueError("a row's file that holds no JSON object")
    try:
        return to_legacy(row)
    except ValueError:
        if strict:
            raise
        return row


def rows_by_id(links: list[Link]) -> dict[str, dict]:
    """The rows of *links* by article id, in their order; LayoutError for an id on two rows."""
    found: dict[str, dict] = {}
    for link in links:
        if link.id is not None:
            if link.id in found:
                raise LayoutError(f"{link.path}:{link.line}: the article id {link.id} is on two rows")
            found[link.id] = link.row
    return found


def taxonomy_layout(tree, folder: str = GRAPH) -> str:
    legacy = tree.kind(LEGACY_TAXONOMY) is not None
    split = tree.kind(f"{folder}/taxonomy.json") is not None or tree.kind(f"{folder}/taxonomy") is not None
    if legacy and split:
        raise LayoutError(f"{tree!r} holds both {LEGACY_TAXONOMY} and {folder}/taxonomy.json or {folder}/taxonomy/")
    return "legacy" if legacy else "fragments" if split else "none"


def read_taxonomy(tree, folder: str = GRAPH, layout: str | None = None) -> dict:
    """The taxonomy of *tree* as scripts/taxonomy.json held it: its core's keys in their order, with `placements` (by
    module in byte order for the fragments) after `subjects`, or last without it; {} when there is none. ValueError
    for a file that is not JSON; a file of the placements folder no placement's path names is not read."""
    layout = layout or taxonomy_layout(tree, folder)
    if layout == "none":
        return {}
    if layout == "legacy":
        return json.loads(tree.read([LEGACY_TAXONOMY])[LEGACY_TAXONOMY].decode("utf-8"))
    core_path = f"{folder}/taxonomy.json"
    # A core that is a symbolic link is read, which refuses it, rather than taken for no core.
    core = (json.loads(tree.read([core_path])[core_path].decode("utf-8")) if tree.kind(core_path) in ("file", "link")
            else {})
    files = sorted(path for path, kind in tree.entries(f"{folder}/taxonomy").items()
                   if kind == "file" and placement_module(path, folder))
    placements = {placement_module(path, folder): _without_module(json.loads(data.decode("utf-8")))
                  for path, data in tree.read(files).items()}
    return with_placements(core, dict(sorted(placements.items(), key=lambda item: item[0].encode())))


def placement_value(data: bytes) -> object:
    """The placement a placement's file holds, as scripts/taxonomy.json held it: its object without its module."""
    return _without_module(json.loads(data.decode("utf-8")))


def _without_module(value: object) -> object:
    """A placement's file's object as scripts/taxonomy.json held the placement: without its module, which the file's
    name gives (check holds the two to one)."""
    return {key: item for key, item in value.items() if key != "module"} if isinstance(value, dict) else value


def with_placements(core: dict, placements: dict) -> dict:
    """The taxonomy's dict as scripts/taxonomy.json held it: *core*'s keys, with `placements` after `subjects`."""
    result, placed = {}, False
    for key, value in core.items():
        if key != "placements":
            result[key] = value
        if key == "subjects":
            result["placements"], placed = placements, True
    if not placed:
        result["placements"] = placements
    return result


def references_layout(tree, folder: str = GRAPH) -> str:
    legacy = tree.kind(LEGACY_REFERENCES) is not None
    split = tree.kind(f"{folder}/references") is not None
    if legacy and split:
        raise LayoutError(f"{tree!r} holds both {LEGACY_REFERENCES} and {folder}/references/")
    return "legacy" if legacy else "fragments" if split else "none"


def read_references(tree, folder: str = GRAPH, layout: str | None = None) -> dict[str, str]:
    """The bibliography of *tree*: each entry's text, without its last line feed, by citation key in byte order. A
    file of the folder no entry's path names is not read; LayoutError for a legacy file that is not its header line
    and entries, one blank line between each."""
    layout = layout or references_layout(tree, folder)
    if layout == "legacy":
        return parse_bibliography(tree.read([LEGACY_REFERENCES])[LEGACY_REFERENCES].decode("utf-8"))
    files = sorted(path for path, kind in tree.entries(f"{folder}/references").items()
                   if kind == "file" and reference_key(path, folder))
    entries = {reference_key(path, folder): data.decode("utf-8").removesuffix("\n")
               for path, data in tree.read(files).items()}
    return dict(sorted(entries.items(), key=lambda item: item[0].encode()))


def parse_bibliography(text: str) -> dict[str, str]:
    """docs/references.bib's entries by key (bib_entries): its header line, then entries, one blank line between each.
    LayoutError for anything else."""
    if text.removesuffix("\n") != BIB_HEADER and not text.startswith(BIB_HEADER + "\n"):
        raise LayoutError(f"{LEGACY_REFERENCES} does not start with its header line")
    try:
        entries = bib_entries(text)
    except ValueError as error:
        raise LayoutError(f"{LEGACY_REFERENCES}: {error}") from None
    if "\n\n".join([BIB_HEADER, *entries.values()]) != text.removesuffix("\n"):
        raise LayoutError(f"{LEGACY_REFERENCES} holds more than its header line and its entries, one blank line "
                          "between each")
    return entries


def bibliography_text(entries: dict[str, str]) -> str:
    """docs/references.bib's text for *entries*: its header line, then each entry by key in byte order, one blank line
    between each."""
    return "\n\n".join([BIB_HEADER, *(entries[key] for key in sorted(entries, key=str.encode))]) + "\n"


# BibTeX: a bibliography file's one entry, and a combined file's entries ---------------------------------------------


class BibEntry(NamedTuple):
    """A BibTeX entry as bib_entry reads it: its type, its key, and its fields by name. The type and the names are in
    lower case, as BibTeX reads them; each value is as written, without the braces or quotes around it."""

    kind: str
    key: str
    fields: dict[str, str]


# An entry's first line, `@type{key,`; a type's or a field's name; a value with neither braces nor quotes, a number or
# a month's name (`month = apr`); space between tokens; a blank line; what a combined file holds between entries,
# blank space and comments, `%` to the end of its line; and what a value in braces, or in quotes, is scanned for.
_BIB_HEAD = re.compile(rf"@([A-Za-z]+)\{{({BIB_KEY.pattern}),\n")
_BIB_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_-]*")
_BIB_WORD = re.compile(r"[0-9]+|[A-Za-z][A-Za-z0-9_]*")
_BIB_SPACE = re.compile(r"[ \t\n]*")
_BIB_BLANK = re.compile(r"\n[ \t]*\n")
_BIB_BETWEEN = re.compile(r"(?:[ \t\n]|%[^\n]*)*")
_BRACES = re.compile(r"[{}]")
_BRACES_OR_QUOTE = re.compile(r'[{}"]')


def bib_entry(text: str) -> BibEntry:
    """The BibTeX entry *text* holds, the whole text, as a bibliography file holds one without its last line feed:
    `@type{key,` alone on its first line, its key a citation key (BIB_KEY); fields `name = value`, each but the last
    followed by a comma (the last may have one), a value being `{...}`, its braces balanced, `"..."`, whose braces
    balance too, a number or a month's name; and `}` alone on its last line, no line blank. ValueError, naming the
    line, for anything else, such as text after the entry, braces or quotes that do not close, a field with no name,
    `=` or value, or a field given twice. It reads the text in one pass, which no input makes long."""
    entry, end = _bib_scan(text, 0)
    if end != len(text):
        raise ValueError(f"line {_line(text, end)}: text after the entry's closing brace, which is one entry")
    return entry


def bib_entries(text: str) -> dict[str, str]:
    """The entries of a combined BibTeX file's *text*, as docs/references.bib was before the cutover and export
    writes: each entry's text, from its `@` to its closing brace, by key in the file's order, each read as bib_entry
    reads one. Between entries the file holds blank space and comments, from `%` to the end of the line, and nothing
    else. ValueError, naming the line, for anything else and for a key with two entries."""
    entries: dict[str, str] = {}
    at = _BIB_BETWEEN.match(text).end()
    while at < len(text):
        entry, end = _bib_scan(text, at)
        if entry.key in entries:
            raise ValueError(f"line {_line(text, at)}: a second entry of the key {entry.key}")
        entries[entry.key] = text[at:end]
        at = _BIB_BETWEEN.match(text, end).end()
    return entries


def _bib_scan(text: str, start: int) -> tuple[BibEntry, int]:
    """The entry that starts at *start* of *text*, as bib_entry reads one, and where it ends, past its closing
    brace."""
    head = _BIB_HEAD.match(text, start)
    if head is None or head.group(1).lower() in ("comment", "preamble", "string"):
        raise ValueError(f"line {_line(text, start)}: no entry starts here, `@type{{key,` alone on its line, its key a "
                         "citation key")
    fields: dict[str, str] = {}
    at = _BIB_SPACE.match(text, head.end()).end()
    while not text.startswith("}", at):
        name = _BIB_NAME.match(text, at)
        if name is None:
            raise ValueError(f"line {_line(text, at)}: neither a field's name nor the `}}` that closes the entry")
        at = _BIB_SPACE.match(text, name.end()).end()
        if not text.startswith("=", at):
            raise ValueError(f"line {_line(text, at)}: no `=` after the field's name {name.group()}")
        value, at = _bib_value(text, _BIB_SPACE.match(text, at + 1).end(), name.group())
        if name.group().lower() in fields:
            raise ValueError(f"line {_line(text, name.start())}: the field {name.group()} is given twice")
        fields[name.group().lower()] = value
        at = _BIB_SPACE.match(text, at).end()
        if text.startswith(",", at):
            at = _BIB_SPACE.match(text, at + 1).end()
        elif not text.startswith("}", at):
            raise ValueError(f"line {_line(text, at)}: no `,` or `}}` after the value of {name.group()}")
    if text[at - 1] != "\n":
        raise ValueError(f"line {_line(text, at)}: the `}}` that closes the entry is not alone on its line")
    if blank := _BIB_BLANK.search(text, start, at):
        raise ValueError(f"line {_line(text, blank.start()) + 1}: a blank line in the entry")
    return BibEntry(head.group(1).lower(), head.group(2), fields), at + 1


def _bib_value(text: str, at: int, name: str) -> tuple[str, int]:
    """The value of the field *name* that starts at *at* of *text*, without the braces or quotes around it, and where
    it ends."""
    if not text.startswith(("{", '"'), at):
        if word := _BIB_WORD.match(text, at):
            return word.group(), word.end()
        raise ValueError(f"line {_line(text, at)}: the field {name} has no value: `{{...}}`, `\"...\"`, a number or a "
                         "month's name")
    quoted = text[at] == '"'
    depth = 0 if quoted else 1
    for mark in (_BRACES_OR_QUOTE if quoted else _BRACES).finditer(text, at + 1):
        if mark.group() == "{":
            depth += 1
        elif mark.group() == "}":
            depth -= 1
            if depth < 0:
                raise ValueError(f"line {_line(text, mark.start())}: a `}}` in the value of {name} that closes no `{{`")
            if depth == 0 and not quoted:
                return text[at + 1:mark.start()], mark.end()
        elif depth == 0:
            return text[at + 1:mark.start()], mark.end()
    raise ValueError(f"line {_line(text, at)}: the value of {name} does not close, its braces or quotes unbalanced")


def _line(text: str, at: int) -> int:
    """The line of *text* that the offset *at* is on, from 1."""
    return text.count("\n", 0, at) + 1


# Writers -------------------------------------------------------------------------------------------------------------


def _write(root: Path, path: str, data: bytes) -> None:
    """Write *data* at *path* below *root*, making the folders on the way, through no symbolic link (SymbolicLinkError
    for one on the way or at *path*, LayoutError for anything else there that is no regular file): a new file that
    replaces the old one at once (_replace). An unchanged file is left as it is."""
    *above, name = _names(path)
    with _Folders(root) as folders:
        folder = folders.open(above, create=True)
        try:
            if _read_file(folder, name, path)[0] == data:
                return
        except FileNotFoundError:
            pass
        _replace(folder, name, data)


def _replace(folder: int, name: str, data: bytes) -> None:
    """Make *name* of the open *folder* a regular file of *data*: a new file written beside it, then renamed over it,
    so that a reader finds the old file or the new one and never part of either, and a file linked to the old one from
    elsewhere keeps its bytes."""
    temporary = f".{name}.{secrets.token_hex(6)}.tmp"
    handle = os.open(temporary, _NEW_FILE, 0o666, dir_fd=folder)
    try:
        try:
            view = memoryview(data)
            while view:
                view = view[os.write(handle, view):]
        finally:
            os.close(handle)
        os.replace(temporary, name, src_dir_fd=folder, dst_dir_fd=folder)
    except BaseException:
        try:
            os.unlink(temporary, dir_fd=folder)
        except OSError:
            pass
        raise


def _remove(root: Path, path: str, stop: str) -> None:
    """Delete the file *path* below *root*, through no symbolic link (SymbolicLinkError for one on the way or at *path*,
    LayoutError for anything else there that is no regular file), and the folders that leaves empty up to *stop*, a
    folder above it, which stays."""
    *above, name = _names(path)
    kept = _names(stop)
    if above[:len(kept)] != kept:
        raise LayoutError(f"{path} is not below {stop}")
    with _Folders(root) as folders:
        try:
            folder = folders.open(above)
        except (FileNotFoundError, NotADirectoryError):
            return
        kind = _kind_in(folder, name)
        if kind == "link":
            raise SymbolicLinkError(f"{path} is a symbolic link, which nothing here deletes")
        if kind not in (None, "file"):
            raise LayoutError(f"{path} is no regular file to delete")
        if kind == "file":
            os.unlink(name, dir_fd=folder)
        for depth in range(len(above), len(kept), -1):
            parent = folders.open(above[:depth - 1])
            try:
                os.rmdir(above[depth - 1], dir_fd=parent)
            except OSError:  # a folder that is not empty
                break


def link_bytes(row: dict) -> tuple[str, bytes]:
    """The fragment of a legacy-form *row*: its file, from the links folder (link_name), and its bytes. ValueError for
    a row with no article id, or one no fragment can hold (to_fragment, dumps)."""
    return link_name(row.get("id")), dumps(to_fragment(row))


def write_link(row: dict, root: Path = ROOT, folder: str = GRAPH) -> str:
    """Write a legacy-form *row* as its fragment; returns its path from the repository's root."""
    name, data = link_bytes(row)
    _write(root, f"{folder}/links/{name}", data)
    return f"{folder}/links/{name}"


def remove_link(article_id: str, root: Path = ROOT, folder: str = GRAPH) -> None:
    _remove(root, link_path(article_id, folder), f"{folder}/links")


def placement_bytes(module: str, value: dict) -> bytes:
    """The bytes of the file of *module*'s placement *value*, `{"folder"?, "title", "to"}`: the value with its module,
    in canonical form."""
    placement_path(module)
    return dumps({**value, "module": module})


def write_placement(module: str, value: dict, root: Path = ROOT, folder: str = GRAPH) -> str:
    path = placement_path(module, folder)
    _write(root, path, placement_bytes(module, value))
    return path


def remove_placement(module: str, root: Path = ROOT, folder: str = GRAPH) -> None:
    _remove(root, placement_path(module, folder), f"{folder}/taxonomy")


def write_reference(key: str, entry: str, root: Path = ROOT, folder: str = GRAPH) -> str:
    path = reference_path(key, folder)
    _write(root, path, (entry.removesuffix("\n") + "\n").encode("utf-8"))
    return path


def remove_reference(key: str, root: Path = ROOT, folder: str = GRAPH) -> None:
    _remove(root, reference_path(key, folder), f"{folder}/references")


# The combined files, as export writes them ---------------------------------------------------------------------------


def _uri_key(row: dict) -> bytes:
    """A row's place in its legacy links file: its subject's uri (as subject_page finds it) in byte order."""
    return (_subject_uri(row) or "").encode("utf-8", "surrogatepass")


def legacy_links(rows, folder: str = GRAPH) -> dict[str, str]:
    """The legacy links files of legacy-form *rows*, by name (`<Area>.jsonl`): each row's canonical line in its
    subject's file (area_of), by its subject's uri in byte order, then by article id."""
    files: dict[str, list[tuple[bytes, str, str]]] = {}
    for row in rows:
        files.setdefault(f"{area_of(row, folder)}.jsonl", []).append((_uri_key(row), str(row.get("id")),
                                                                     legacy_text(row)))
    return {name: "".join(line + "\n" for _, _, line in sorted(lines)) for name, lines in sorted(files.items())}


def legacy_taxonomy(core_text: str, placements: dict) -> str:
    """scripts/taxonomy.json's text: the core's *core_text*, every byte kept, with a `placements` member after
    `subjects` (last without it), one placement a line by module in byte order."""
    lines = [f"  {json.dumps(module, ensure_ascii=False)}: {legacy_text(placements[module])}"
             for module in sorted(placements, key=str.encode)]
    block = ' "placements": {' + ("\n" + ",\n".join(lines) + "\n }" if lines else "}")
    keys = list(strict_loads(core_text))
    if not keys:
        return "{\n" + block + "\n}\n"
    anchor = keys.index("subjects") if "subjects" in keys else len(keys) - 1
    end = _member_ends(core_text)[anchor]
    return core_text[:end] + ",\n" + block + core_text[end:]


def _member_ends(text: str) -> list[int]:
    """Where each top-level member's value ends in the JSON object *text*."""
    decoder, space = json.JSONDecoder(), re.compile(r"[ \t\n\r]*")
    ends: list[int] = []
    at = space.match(text).end()
    if text[at:at + 1] != "{":
        raise ValueError("not a JSON object")
    at = space.match(text, at + 1).end()
    while text[at:at + 1] != "}":
        if ends:
            at = space.match(text, at + 1).end()  # past the comma
        _key, at = decoder.raw_decode(text, at)
        at = space.match(text, at).end() + 1  # past the colon
        _value, at = decoder.raw_decode(text, space.match(text, at).end())
        ends.append(at)
        at = space.match(text, at).end()
    return ends


def without_placements(text: str) -> str:
    """scripts/taxonomy.json's *text* without its `placements` member, every other byte kept: graph/taxonomy.json.
    The member goes with the comma before it, or, when it comes first, the one after it."""
    value = strict_loads(text)
    keys = list(value)
    if "placements" not in keys:
        return text
    index, ends = keys.index("placements"), _member_ends(text)
    if index > 0:
        result = text[:ends[index - 1]] + text[ends[index]:]
    else:
        start = text.index("{") + 1
        stop = text.index(",", ends[0]) + 1 if len(keys) > 1 else ends[0]
        result = text[:start] + text[stop:]
    if not same(strict_loads(result), {key: item for key, item in value.items() if key != "placements"}):
        raise LayoutError(f"{LEGACY_TAXONOMY}: taking out its placements would change the rest")
    return result


# check ---------------------------------------------------------------------------------------------------------------


class Findings(list):
    def add(self, path: str, message: str) -> None:
        self.append(f"{path}: {message}")


def check(tree, base=None, fix: bool = False) -> list[str]:
    """Every problem of the graph's data files of *tree*, sorted, as `path: what` (see the module's docstring); with
    *base*, a tree, those of the change since it too. With *fix*, a checkout's links or taxonomy file whose JSON is
    strict but whose bytes are not canonical is rewritten and not reported."""
    found = Findings()
    for path in (LEGACY_TAXONOMY, LEGACY_REFERENCES):
        if tree.kind(path) is not None:
            found.add(path, "a file of the legacy layout, which the cutover retired (scripts/graph/fragments.py)")
    pages = _pages(tree, found)
    rows = _check_links(tree, found, pages, fix)
    _check_taxonomy(tree, found, fix)
    _check_references(tree, found)
    if base is not None:
        _check_change(tree, base, rows, pages, found)
        if isinstance(base, Revision):
            _check_history(tree, base, found)
    if isinstance(tree, Worktree):
        _check_merging(tree, found)
    return sorted(found)


def _pages(tree, found: Findings) -> set[str]:
    """The pages a row may name: the regular files below graph/roadmap/, a folder (reported when it is not)."""
    roadmap = f"{GRAPH}/roadmap"
    if tree.kind(roadmap) not in (None, "folder"):
        found.add(roadmap, "not a folder, whose files are the pages rows name")
        return set()
    return {path for path, kind in tree.entries(roadmap).items() if kind == "file"}


def _read_data(tree, paths: list[str], found: Findings) -> dict[str, bytes]:
    """The bytes of the data files *paths* of *tree*, by path, each that is executable reported: a data file is a
    regular file that is not, Git's mode 100644, in a checkout as in a commit."""
    data, executable = tree._read(paths)
    for path in sorted(executable):
        found.add(path, "executable, which a data file is not: its mode is Git's 100644 (chmod -x)")
    return data


def _case_collisions(entries: dict[str, str], found: Findings) -> None:
    """Report each path of *entries* that differs from another only in case, at the first folder or file where the two
    part: a disk that ignores case holds them as one, which merges two folders or loses a file."""
    first: dict[str, str] = {}
    reported: list[str] = []
    for path in sorted(entries):
        if reported and any(path.startswith(f"{other}/") for other in reported):
            continue
        if (other := first.setdefault(path.casefold(), path)) != path:
            found.add(path, f"differs from {other} only in case, which a disk that ignores case cannot hold")
            reported.append(path)


def _check_links(tree, found: Findings, pages: set[str], fix: bool) -> dict[str, dict]:
    links, rows, files, defaults = f"{GRAPH}/links", {}, {}, []
    if (kind := tree.kind(links)) != "folder":
        found.add(links, "no such folder" if kind is None else "not a folder")
        return rows
    for path, kind in sorted(tree.entries(links).items()):
        relative = path[len(links) + 1:]
        if relative == "_defaults.json":
            if kind != "file":
                found.add(path, "not a regular file")
            else:
                defaults.append(path)  # read for its mode
        elif "/" not in relative:
            if kind == "file" and relative.endswith(".jsonl"):
                found.add(path, "a links file of the legacy layout, which the cutover retired: each row is "
                                f"{links}/<id[3:5]>/<id>.json")
            elif not (kind == "folder" and SHARD.fullmatch(relative)):
                found.add(path, "neither a folder of two hexadecimal digits nor _defaults.json")
        elif kind != "file":
            found.add(path, "not a regular file")
        elif (article_id := link_id(path)) is None:
            found.add(path, "not a row's file: <id[3:5]>/<id>.json, its article id af_ and 24 hexadecimal digits")
        else:
            files[path] = article_id
    data = _read_data(tree, defaults + list(files), found)
    for path, article_id in files.items():
        row = _strict_object(path, data[path], found, fix, tree)
        if row is None:
            continue
        if row.get("id") != article_id:
            found.add(path, f"its id is {json.dumps(row.get('id'), ensure_ascii=False)}, not its file's name")
            continue
        try:
            # to_legacy of the object just read, which no copy needs; _shallower holds each reference to one that
            # rebases back, so that to_fragment gives the row back.
            legacy = _rebased(row, _shallower, copy=False)
        except ValueError as error:
            found.add(path, str(error))
            continue
        page = subject_page(legacy)
        if page is None or not page.startswith(f"{GRAPH}/roadmap/") or not page.endswith(".md"):
            found.add(path, f"its subject names no page below {GRAPH}/roadmap/")
        elif page not in pages:
            found.add(path, f"its subject names {page}, which is no file")
        rows[legacy["id"]] = legacy
    return rows


def _strict_object(path: str, data: bytes, found: Findings, fix: bool, tree) -> dict | None:
    """The object a links or taxonomy file holds, reported unless it is strict JSON in canonical bytes; with *fix*,
    a checkout's file that is strict but not canonical is rewritten."""
    try:
        value = json.loads(data.decode("utf-8"))
        # Bytes that are an object's canonical form are strict JSON too: dumps writes no key twice and no NaN.
        if isinstance(value, dict) and dumps(value) == data:
            return value
    except (ValueError, RecursionError):
        pass
    # Read again, strictly, for what is wrong and whether --fix may rewrite it.
    try:
        value = strict_loads(data)
    except StrictJSONError as error:
        found.add(path, f"not strict JSON in UTF-8 ({str(error)[:120]})")
        return None
    if not isinstance(value, dict):
        found.add(path, "not one JSON object")
        return None
    try:
        expected = dumps(value)
    except ValueError as error:
        found.add(path, str(error))
        return None
    if data != expected:
        if fix and isinstance(tree, Worktree):
            _write(tree.root, path, expected)
        else:
            found.add(path, "not in canonical form: one line of JSON, its keys `subject`, `id`, then sorted, the "
                            "separators ', ' and ': ', non-ASCII as is, and a line feed (check --fix rewrites it)")
    return value


def _check_taxonomy(tree, found: Findings, fix: bool) -> None:
    core, folder = f"{GRAPH}/taxonomy.json", f"{GRAPH}/taxonomy"
    kind = tree.kind(core)
    if kind != "file":
        found.add(core, "missing: the taxonomy's core" if kind is None else "not a regular file")
    else:
        data = _read_data(tree, [core], found)[core]
        try:
            value = strict_loads(decode(data))
        except ValueError as error:
            found.add(core, f"not strict JSON in UTF-8 with line feeds alone ({str(error)[:120]})")
        else:
            if not isinstance(value, dict) or value.get("schema") != TAXONOMY_SCHEMA:
                found.add(core, f"not an object of the schema {TAXONOMY_SCHEMA}")
            elif "placements" in value:
                found.add(core, f"holds placements, which are files of {folder}/<module>.json")
    if (kind := tree.kind(folder)) not in (None, "folder"):
        found.add(folder, "not a folder")
    entries = tree.entries(folder) if kind == "folder" else {}
    _case_collisions(entries, found)
    files = []
    for path, entry in sorted(entries.items()):
        if entry == "folder":
            continue
        if entry != "file":
            found.add(path, "not a regular file")
        elif placement_module(path) is None:
            found.add(path, "not a placement's file: <module>.json, its module a path of Lean identifiers")
        else:
            files.append(path)
    data = _read_data(tree, files, found)
    for path in files:
        value = _strict_object(path, data[path], found, fix, tree)
        if value is None:
            continue
        if (not {"module", "to", "title"} <= value.keys() or value.keys() - PLACEMENT_KEYS
                or not all(isinstance(item, str) and item for item in value.values())):
            found.add(path, "not a placement: a string `module`, `to` and `title`, maybe a string `folder`, and "
                            "nothing else")
        elif value["module"] != placement_module(path):
            found.add(path, f"holds the module {value['module']}, not its file's name")


def _check_references(tree, found: Findings) -> None:
    folder = f"{GRAPH}/references"
    if (kind := tree.kind(folder)) not in (None, "folder"):
        found.add(folder, "not a folder")
    entries = tree.entries(folder) if kind == "folder" else {}
    _case_collisions(entries, found)
    files = []
    for path, entry in sorted(entries.items()):
        if entry != "file":
            found.add(path, "not a regular file")
        elif reference_key(path) is None:
            found.add(path, "not an entry's file: <key>.bib, its key a citation key")
        else:
            files.append(path)
    data = _read_data(tree, files, found)
    for path in files:
        try:
            text = decode(data[path])
        except ValueError as error:
            found.add(path, str(error))
            continue
        try:
            entry = bib_entry(text[:-1])
        except ValueError as error:
            found.add(path, f"not one BibTeX entry as bib_entry reads one: {error}")
            continue
        if entry.key != reference_key(path):
            found.add(path, f"its key is {entry.key}, not its file's name")


def _card_moves():
    """card_moves, the card move ledger's own reader and check, imported when check --base needs it: from beside this
    file, which `python3 -I` leaves off the path."""
    try:
        if __package__:
            from . import card_moves
        else:
            here = str(Path(__file__).resolve().parent)
            if here not in sys.path:
                sys.path.insert(0, here)
            import card_moves
    except ImportError as error:
        raise LayoutError(f"check --base reads the card move ledger with card_moves.py, which cannot be imported: "
                          f"{error}") from None
    return card_moves


def _ledger(tree, found: Findings):
    """The card move ledger of *tree*, read as card_moves reads its files and checked by card_moves.check, each of its
    problems added to *found*: a missing frozen file, a fragment's entry that is no fragment, and each row that breaks
    a rule of the ledger. What check returns, card_moves.Ledger, is what the ledger records, of no row it refused."""
    card_moves = _card_moves()
    if tree.kind(LEDGER) != "file":
        found.add(LEDGER, "missing or not a regular file: the card move ledger starts with it")
        return card_moves.check([])[1]
    wanted = []
    for path, kind in sorted(tree.entries(LEDGER_FRAGMENTS).items(), key=lambda item: os.fsencode(item[0])):
        if posixpath.dirname(path) != LEDGER_FRAGMENTS:
            continue
        problem = card_moves.name_problem(posixpath.basename(path)) or (None if kind == "file" else "no regular file")
        if problem:
            found.add(path, problem)
        else:
            wanted.append(path)
    data = tree.read([LEDGER, *wanted])
    files = [(LEDGER, data[LEDGER])]
    for path in wanted:
        if problem := card_moves.content_problem(data[path]):
            found.add(path, problem)
        else:
            files.append((path, data[path]))
    errors, ledger = card_moves.check(files)
    found.extend(errors)
    return ledger


def _address(page: str) -> tuple[str, str]:
    """A page's node in the card move ledger, of the kind that moves it: (`folder`, its folder below the roadmap) for
    a folder's page, its README.md, else (`page`, its path below the roadmap without `.md`)."""
    relative = page.removeprefix(f"{GRAPH}/roadmap/")
    if relative == "README.md" or relative.endswith("/README.md"):
        return "folder", posixpath.dirname(relative) or "roadmap"
    return "page", relative.removesuffix(".md")


def _moved_to(ledger, article_id: str, page: str) -> tuple[str, str]:
    """Where the ledger's moves of *article_id* lead from *page*, as _address gives a node: the end of its chain of
    moves from there, the page's own node when none starts there."""
    kind, at = _address(page)
    chain, seen = ledger.chains[kind], set()
    while at in chain and at not in seen and chain[at][1] == article_id:
        seen.add(at)
        at = chain[at][0]
    return kind, at


def _retired_at(ledger, article_id: str, page: str) -> bool:
    """Whether the ledger retires *article_id* where its moves from *page* end: a statement at a page, a card at a
    folder's page."""
    kind, at = _moved_to(ledger, article_id, page)
    retirement = (ledger.statements if kind == "page" else ledger.retired).get(article_id)
    return retirement is not None and retirement[1] == at


def _check_change(tree, base, rows: dict[str, dict], pages: set[str], found: Findings) -> None:
    """The rules of the change from *base* to *tree*, its rows by article id *rows* and its pages *pages* (see the
    module's docstring): every article id the card move ledger names is a row's or one it retires; a row whose page
    changed moved with its page, or the ledger records its move; and a page whose row has a new id is one the ledger
    retires the old id at. The ledger is card_moves', every problem it has one of the change."""
    ledger = _ledger(tree, found)
    retired = set(ledger.retired) | set(ledger.statements)
    for record in ledger.rows:
        for key in ("article_id", "statement", "card", "replaced_by"):
            if isinstance(named := record.fields.get(key), str) and named not in rows and named not in retired:
                found.add(f"{record.path}:{record.number}", f"names {named} ({key}), which is neither a row's article "
                                                            "id nor one the ledger retires")
    before = _base_pages(tree, base, found)
    holders: dict[str | None, str] = {}
    for article_id, row in rows.items():
        holders.setdefault(subject_page(row), article_id)
    moves = {article_id: (old, subject_page(rows[article_id])) for article_id, old in before.items()
             if article_id in rows and old and subject_page(rows[article_id]) not in (None, old)}
    had = _files_of(base, {new for _, new in moves.values()})
    for article_id, (old, new) in sorted(moves.items()):
        if (old in pages or new in had) and _moved_to(ledger, article_id, old) != _address(new):
            found.add(link_path(article_id), f"its page changed from {old} to {new}, but {old} is still a page or "
                                             f"{new} was one already, and the card move ledger records no such move: "
                                             "an article keeps its page, or moves with it")
    for article_id, old in sorted(before.items()):
        if article_id not in rows and old in holders and not _retired_at(ledger, article_id, old):
            found.add(link_path(holders[old]), f"its page {old} had the article id {article_id}, which no row keeps "
                                               "and the ledger does not retire there: an article keeps its id")


def _base_pages(tree, base, found: Findings) -> dict[str, str | None]:
    """The page of each row of *base* whose file differs in *tree* or is not there, by article id: only those, from
    Git's diff of the two trees, which reads no file (_base_rows); every row of a base that is no commit, or that holds
    the legacy layout (the cutover's parent), which is read whole."""
    if not isinstance(base, Revision) or _holds_legacy(base, base.commit):
        return {article_id: subject_page(row) for article_id, row in rows_by_id(read_links(base)).items()}
    pages = {}
    for path, data in base.read(sorted(_base_rows(tree, base))).items():
        try:
            pages[link_id(path)] = subject_page(decode_link(data))
        except ValueError as error:
            found.add(path, f"the base's file holds no row ({str(error)[:120]})")
    return pages


def _base_rows(tree, base: Revision) -> dict[str, str]:
    """The files of the rows of the commit *base* that differ in *tree* or are not there, by path, with their blob ids
    at *base*: from Git's diff of the two trees, which reads no file."""
    links = f"{GRAPH}/links"
    if isinstance(tree, Revision):
        diff = base.git("diff-tree", "-r", "-z", "--no-renames", "--no-abbrev", base.commit, tree.commit, "--", links)
    else:
        diff = base.git("--no-optional-locks", "diff", "--raw", "-z", "--no-renames", "--no-abbrev", base.commit, "--",
                        links)
    return {path: old for old_mode, _, old, _, path in _raw_diff(diff) if old_mode != "000000" and link_id(path)}


def _raw_diff(output: bytes) -> list[tuple[str, str, str, str, str]]:
    """Each record of Git's raw diff *output*, written with -z and without renames: the old and new modes, the old
    and new object ids, and the path."""
    fields = output.split(b"\0")
    return [(*meta[1:].decode("ascii").split(" ")[:4], path.decode("utf-8", "surrogateescape"))
            for meta, path in zip(fields[0::2], fields[1::2]) if meta.startswith(b":")]


def _files_of(tree, paths) -> set[str]:
    """Which of *paths* are files of *tree*: of a commit, from its trees alone, which a partial clone holds whole."""
    paths = sorted(paths)
    if not isinstance(tree, Revision):
        return {path for path in paths if tree.kind(path) == "file"}
    found: dict[str, tuple[str, str]] = {}
    for start in range(0, len(paths), 1000):  # a run of paths well within the command line's limit
        found.update(tree._list(*paths[start:start + 1000], recursive=False))
    return {path for path in paths if found.get(path, ("", ""))[0] in (REGULAR, EXECUTABLE, LINK)}


def _layouts(revision: Revision, commit: str) -> set[str]:
    """The layouts the commit *commit* holds data in, `legacy` and `fragments`, read from its tree's names alone."""
    names = revision.git("ls-tree", "-z", "--name-only", "--full-tree", commit, "--", LEGACY_TAXONOMY,
                         LEGACY_REFERENCES, f"{GRAPH}/links/", f"{GRAPH}/taxonomy.json", f"{GRAPH}/taxonomy",
                         f"{GRAPH}/references")
    found = set()
    for name in names.decode("utf-8", "surrogateescape").split("\0"):
        if name in (LEGACY_TAXONOMY, LEGACY_REFERENCES) or is_legacy_link_file(name):
            found.add("legacy")
        elif name in (f"{GRAPH}/taxonomy.json", f"{GRAPH}/taxonomy", f"{GRAPH}/references") or (
                posixpath.dirname(name) == f"{GRAPH}/links" and SHARD.fullmatch(posixpath.basename(name))):
            found.add("fragments")
    return found


def _holds_legacy(revision: Revision, commit: str) -> bool:
    """Whether the commit *commit* holds a file of the legacy layout, read from its tree's names alone."""
    return "legacy" in _layouts(revision, commit)


def _uncut(git: Revision, tips: list[str], bottoms: list[str]) -> None:
    """MissingObjects when this clone is shallow and its history stops on the way from the commits *tips* down to
    *bottoms*, them included: a commit there whose parents it lacks hides the rest of the way, which a walk then
    takes for none."""
    cut = git.cut()
    if not cut:
        return
    walked = git.git("rev-list", *tips, "--not", *bottoms).decode("ascii").split()
    if stopped := [commit for commit in [*walked, *bottoms] if commit in cut]:
        bottom = bottoms[0][:12] if bottoms else "the first commit"
        raise MissingObjects(f"this clone is shallow: its history stops at {stopped[0][:12]}, on the way from "
                             f"{tips[0][:12]} down to {bottom}: fetch the rest (`git fetch --unshallow`, with "
                             "`--filter=blob:none` for no file's contents)")


def _since(tree, base: Revision) -> tuple[Revision, list[list[str]]] | None:
    """The commit checked, *tree*'s (--rev) or the checkout's HEAD, as a Revision that runs Git, and each merge commit
    since *base* up to it, its id and then its parents'; None for a checkout with no commit. MissingObjects when this
    clone's history stops on the way (_uncut)."""
    try:
        head = tree if isinstance(tree, Revision) else Revision("HEAD", tree.root)
    except (LayoutError, OSError):
        return None
    _uncut(head, [head.commit], [base.commit])
    listing = head.git("rev-list", "--merges", "--parents", head.commit, "--not", base.commit)
    return head, [line.split() for line in listing.decode("ascii").splitlines()]


def _lacking_trees(git: Revision, commits) -> list[str]:
    """The root trees of *commits* that this clone lacks, by their ids, none fetched: in a clone of the history's
    commits alone, those of every commit that no other fetch brought whole."""
    if not (commits := list(dict.fromkeys(commits))):
        return []
    listing = git.git("rev-list", "--no-walk=unsorted", "--no-commit-header", "--format=%T", "--stdin",
                      data="".join(f"{commit}\n" for commit in commits).encode())
    return git.missing(listing.decode("ascii").split())


def _rules(git: Revision, merges: list[list[str]]):
    """Each merge of *merges* (its id, then its parents') with the rule that checks it, from the trees' names alone:
    (merge, parents, `intent`) for one that holds the fragments, as its parents do; (merge, parents, `replay`, branch,
    main) for one that holds the fragments with two parents, *branch* in the legacy layout and *main* not; (merge,
    parents, `unchecked`, why) for one that holds the fragments and no rule checks. A merge that holds no fragments, a
    branch's history from before it was brought up to date, has none."""
    layouts = functools.cache(lambda commit: _layouts(git, commit))
    for merge, *parents in merges:
        if "fragments" not in layouts(merge):
            continue
        legacy = [parent for parent in parents if "legacy" in layouts(parent)]
        if len(parents) > 2:
            yield merge, parents, "unchecked", (f"has {len(parents)} parents, an octopus merge, whose data no rule "
                                                "here checks: merge one branch at a time")
        elif not legacy:
            yield merge, parents, "intent"
        elif len(legacy) == 2:
            yield merge, parents, "unchecked", ("holds the fragments, and both its parents the legacy layout: the "
                                                "split belongs in a commit of its own")
        else:
            yield merge, parents, "replay", legacy[0], next(parent for parent in parents if parent != legacy[0])


def _merge_bases(git: Revision, one: str, other: str) -> list[str]:
    """The merge bases of the commits *one* and *other*; MissingObjects when this clone's history stops on the way down
    to them (_uncut)."""
    bases = git.git("merge-base", "--all", one, other, ok=(0, 1)).decode("ascii").split()
    _uncut(git, [one, other], bases)
    return bases


def _check_history(tree, base: Revision, found: Findings) -> None:
    """Each merge commit since *base* up to the commit checked, on its own, by the rule of its layouts and its
    parents' (_rules, see the module's docstring)."""
    if (walked := _since(tree, base)) is None:
        return
    git, merges = walked
    if lacking := _lacking_trees(git, (commit for merge in merges for commit in merge)):
        raise MissingObjects(f"this clone lacks {len(lacking)} of the trees of the merges since {base.commit[:12]} and "
                             f"of their parents, the first {lacking[0]}, and nothing here fetches one: fetch them "
                             "first, as `fragments.py check --missing` lists them", lacking)
    for merge, parents, rule, *sides in _rules(git, merges):
        if rule == "intent":
            _check_merge(git, merge, parents, found)
        elif rule == "replay":
            _check_replay(git, merge, *sides, found)
        else:
            found.add(GRAPH, f"the merge {merge[:12]} {sides[0]}")


def _check_merge(git: Revision, merge: str, parents: list[str], found: Findings) -> None:
    """The data files of the merge commit *merge*, which holds the fragments, as its *parents* do: each comes from one
    of its parents, compared by blob id from the trees of the merge and its parents alone, with no merge base and no
    file's bytes. A file one parent alone has comes through as it is, or not at all; one no parent has does not
    appear; one every parent has alike is not changed or dropped."""
    held: dict[str, dict] = {}
    for number, parent in enumerate(parents):
        diff = git.git("diff-tree", "-r", "-z", "--no-renames", "--no-abbrev", parent, merge, "--", *DATA_PATHS)
        for old_mode, new_mode, old, new, path in _raw_diff(diff):
            sides = held.setdefault(path, {})
            sides[number] = None if old_mode == "000000" else (old_mode, old)
            sides["merge"] = None if new_mode == "000000" else (new_mode, new)
    for path, sides in sorted(held.items()):
        merged = sides["merge"]
        each = [sides.get(number, merged) for number in range(len(parents))]
        having = [blob for blob in each if blob is not None]
        if not having:
            what = "adds it, which none of its parents has"
        elif len(having) == 1 and merged not in (None, having[0]):
            what = "changes it, which one of its parents alone has"
        elif len(having) == len(each) and len(set(having)) == 1 and merged != having[0]:
            what = "changes or drops it, which its parents have alike"
        else:
            continue
        found.add(path, f"the merge {merge[:12]} {what}: git's rename detection carried a change of another file onto "
                        "it, or the merge commit makes the change itself; that change belongs in a commit of its own")


def _check_replay(git: Revision, merge: str, branch: str, main: str, found: Findings) -> None:
    """The merge commit *merge* of *branch*, in the legacy layout, and *main*, which holds the fragments: its data is
    what convert writes, *branch*'s change since the two's merge base replayed onto *main* (_replayed), and no legacy
    file, its files compared by blob id from the trees of *merge* and *main*. A problem names the merge, the first
    entities that differ and the fix."""
    name = f"the merge {merge[:12]} of {branch[:12]}, a branch in the legacy layout,"
    bases = _merge_bases(git, branch, main)
    if len(bases) != 1:
        found.add(GRAPH, f"{name} cannot be checked: its parents have {len(bases)} merge bases, and only a replay of "
                         "the branch from one can be")
        return
    if lacking := _lacking_trees(git, bases):
        raise MissingObjects(f"this clone lacks the tree {lacking[0]} of {bases[0][:12]}, the merge base of the "
                             f"parents of the merge {merge[:12]}, and nothing here fetches it: fetch it first, as "
                             "`fragments.py check --missing` lists it", lacking)
    if lacking := git.missing(_replay_reads(git, bases[0], branch, main)):
        raise MissingObjects(f"this clone lacks {len(lacking)} of the objects the check of the merge {merge[:12]} "
                             f"reads, the legacy files of its branch and of their merge base, the first {lacking[0]}, "
                             "and nothing here fetches one: fetch them first, as `fragments.py check --missing` lists "
                             "them")
    try:
        with _uncollected():  # it reads the whole graph, twice
            expected, conflicts = _replayed(git, bases[0], branch, main)
    except MissingObjects:
        raise
    except LayoutError as error:
        found.add(GRAPH, f"{name} cannot be what convert writes, which refuses it: {str(error)[:400]}")
        return
    if conflicts:
        found.add(GRAPH, f"{name} cannot be what convert writes: since {bases[0][:12]}, main changed {len(conflicts)} "
                         f"entities that the branch changed too, otherwise, which convert does not replay, the first "
                         f"{', '.join(conflicts[:3])}; undo the branch's change of each before the merge, and make it "
                         "again after it")
        return
    diff = git.git("diff-tree", "-r", "-z", "--no-renames", "--no-abbrev", main, merge, "--", *DATA_PATHS)
    differ, changed = [], set()
    for _, new_mode, _, new, path in _raw_diff(diff):
        if _entity(path) is None:
            continue  # the links' defaults, or a stray file: git merges them, and convert leaves them
        changed.add(path)
        if path not in expected or expected[path] != (None if new_mode == "000000" else (new_mode, new)):
            differ.append(path)
    differ = sorted([*differ, *(expected.keys() - changed)])  # the latter hold main's file, not the branch's
    if differ:
        found.add(GRAPH, f"{name} is not what convert writes, the branch's change since {bases[0][:12]} replayed onto "
                         f"{main[:12]}: {len(differ)} differ, the first {', '.join(map(_entity, differ[:3]))}. Run "
                         "convert in a checkout of the merge (`python3 -I scripts/graph/fragments.py convert`, then "
                         "`git add -A`) and amend it (`git commit --amend`)")


def _entity(path: str) -> str | None:
    """What the data file *path* holds, for a problem's message: an entity, the taxonomy's core or a file of the legacy
    layout; None for any other file."""
    if (article_id := link_id(path)) is not None:
        return f"the row {article_id}"
    if (module := placement_module(path)) is not None:
        return f"the placement {module}"
    if (key := reference_key(path)) is not None:
        return f"the entry {key}"
    if path == f"{GRAPH}/taxonomy.json":
        return "the taxonomy's core"
    if path in (LEGACY_TAXONOMY, LEGACY_REFERENCES) or is_legacy_link_file(path):
        return f"{path}, a file of the legacy layout"
    return None


def _replayed(git: Revision, base: str, branch: str, main: str) -> tuple[dict[str, tuple[str, str] | None], list[str]]:
    """What convert writes onto *main*, which holds the fragments, of *branch*'s change since *base*, both in the legacy
    layout: each data file it writes, by path, with Git's mode and the blob id of the bytes it writes (_fragment), or
    None for one it removes; and each entity main changed too, otherwise, which convert does not replay. It reads the
    legacy files of *base* and *branch* strictly (_data), and *main*'s taxonomy core when the branch changed the core,
    and decides as replay does, by value (_replays): the branch changed what is not the same at *base* and at *branch*,
    and main did what it holds as neither. Main's file of an entity that is, by blob id, the bytes convert writes for
    the value at *base* or at *branch* holds that value; any other is read (_held), as a value may be in other bytes,
    the members of a nested object in another order, so that no other file of main's is read. MissingObjects, naming
    them, for main's files to read that this clone lacks. A *branch* whose legacy files are *base*'s, blob for blob, as
    when it is *base*, replays nothing, and nothing is read."""
    if _unchanged(git, base, branch):
        return {}, []
    before, after = (_data(Revision(commit, git.root), "legacy") for commit in (base, branch))
    mains = Revision(main, git.root)
    blob = functools.partial(_blob_id, like=mains.commit)
    path_of = {"row": link_path, "placement": placement_path, "entry": reference_path}
    changes = []
    for kind in ("row", "placement", "entry", "core"):
        for key in sorted(before[kind].keys() | after[kind].keys()):
            old, new = before[kind].get(key), after[kind].get(key)
            if not same(*((old[0], new[0]) if kind == "core" else (old, new))):
                changes.append((kind, key, old, new))
    held = _listed(mains, [path_of[kind](key) for kind, key, _, _ in changes if kind != "core"])
    decided, now, unread = [], {}, {}  # each change (kind, entity, path, old, new, bytes written); main's values
    for kind, key, old, new in changes:
        if kind == "core":  # compared as JSON, and written as the branch's text
            path = f"{GRAPH}/taxonomy.json"
            if mains.kind(path) != "file":
                raise LayoutError(f"{mains!r} has no regular file {path}")
            try:
                now[path] = strict_loads(decode(mains.read([path])[path]))
            except ValueError as error:
                raise LayoutError(f"{mains!r}: {path} is not strict JSON ({str(error)[:120]})") from None
            decided.append((kind, "the taxonomy's core", path, old[0], new[0], new[1].encode("utf-8")))
            continue
        path = path_of[kind](key)
        written = None if new is None else _fragment(kind, key, new)[1]
        decided.append((kind, f"the {kind} {key}", path, old, new, written))
        known = {blob(written): new} if written is not None else {}
        try:
            if old is not None:
                known[blob(_fragment(kind, key, old)[1])] = old
        except LayoutError:
            pass  # a value no fragment can hold, which no file of main's is
        if path not in held:
            now[path] = None
        elif held[path][1] in known:
            now[path] = known[held[path][1]]
        else:
            unread[path] = (kind, key)
    if lacking := git.missing(held[path][1] for path in unread if held[path][0] in (REGULAR, EXECUTABLE)):
        raise MissingObjects(f"this clone lacks {len(lacking)} of the files of {mains!r} that the check reads, those "
                             f"of entities {branch[:12]} changed whose bytes are the value's neither at {base[:12]} "
                             f"nor at {branch[:12]}, the first {lacking[0]}, and nothing here fetches one: fetch them "
                             "first, as `fragments.py check --missing` lists them", lacking)
    for path, data in mains.read(sorted(unread)).items():
        now[path] = _held(*unread[path], path, data)
    expected: dict[str, tuple[str, str] | None] = {}
    conflicts = []
    for kind, entity, path, old, new, written in decided:
        if (replayed := _replays(old, new, now[path])) is None:
            conflicts.append(entity)
        elif replayed:
            expected[path] = None if written is None else (REGULAR, blob(written))
    return expected, conflicts


def _held(kind: str, key: str, path: str, data: bytes):
    """The value of the entity *key* of *kind* that main's file at *path* holds, *data*, as replay reads main's data:
    LayoutError unless *data* is the bytes convert writes for that value (_fragment), as check holds main's files to
    their canonical form."""
    try:
        value = _read_back(kind, data)
        if (kind == "entry" or isinstance(value, dict)) and _fragment(kind, key, value) == (path, data):
            return value
    except (ValueError, RecursionError):
        pass
    raise LayoutError(f"{path} does not read as the {kind} {key}'s file in canonical form, as check passes one")


def _replay_reads(git: Revision, base: str, branch: str, main: str) -> list[str]:
    """The ids of the blobs _replayed reads first: the legacy files of *base* and *branch*, and *main*'s taxonomy core,
    which it reads when the branch changed the core; none when the branch's legacy files are the base's (_unchanged).
    Which of main's files of an entity it reads then, they alone tell (MissingObjects names those this clone lacks)."""
    if _unchanged(git, base, branch):
        return []
    core = _listed(Revision(main, git.root), [f"{GRAPH}/taxonomy.json"])
    return [*(oid for commit in (base, branch) for oid in _legacy_files(Revision(commit, git.root)).values()),
            *(oid for mode, oid in core.values() if mode in (REGULAR, EXECUTABLE))]


def _unchanged(git: Revision, base: str, branch: str) -> bool:
    """Whether the legacy files of the commit *branch* are those of *base*, blob for blob, from their trees alone: a
    branch that changed none of its data, which replays nothing."""
    return base == branch or _legacy_files(Revision(base, git.root)) == _legacy_files(Revision(branch, git.root))


def _listed(tree: Revision, paths) -> dict[str, tuple[str, str]]:
    """The entries of the commit *tree* at *paths*, Git's mode and object by path, from its trees alone."""
    paths, found = sorted(paths), {}
    for start in range(0, len(paths), 1000):  # a run of paths well within the command line's limit
        found.update(tree._list(*paths[start:start + 1000], recursive=False))
    return found


def missing_objects(tree, base=None) -> list[str]:
    """The ids of the objects that check of *tree* with *base* reads from Git and this clone lacks, none fetched (a
    partial clone's): each data file of the commit checked (--rev); with *base*, the card move ledger's files, the
    base's rows check --base reads (_base_pages), and, for each merge since the base that holds the fragments with a
    parent in the legacy layout (_replayed), the legacy files of that parent and of their merge base, and the other
    parent's taxonomy core. Once this clone holds those, it adds the other parent's files that the check of that merge
    reads, which only they tell: so that the list is whole once it lists nothing. The root trees of the commits whose
    files these are, where this clone lacks them, come before, and alone (see the module's docstring): the commit
    checked and the base, the merges since the base and their parents, then the merge bases. MissingObjects when the
    history check --base walks stops short, in a shallow clone."""
    wanted, git = [], tree if isinstance(tree, Revision) else None
    if (commits := [one for one in (tree, base) if isinstance(one, Revision)]) and (
            trees := _lacking_trees(commits[0], [one.commit for one in commits])):
        return trees
    if git is not None:
        ledger = (LEDGER, LEDGER_FRAGMENTS) if base is not None else ()
        read = (f"{GRAPH}/links/_defaults.json", f"{GRAPH}/taxonomy.json", *ledger)
        for path, (mode, oid) in git._list(f"{GRAPH}/links", f"{GRAPH}/taxonomy.json", f"{GRAPH}/taxonomy",
                                           f"{GRAPH}/references", *ledger).items():
            if mode in (REGULAR, EXECUTABLE) and (path in read or posixpath.dirname(path) in ledger or link_id(path)
                                                  or placement_module(path) or reference_key(path)):
                wanted.append(oid)
    if isinstance(base, Revision):
        git = git or base
        if _holds_legacy(base, base.commit):
            wanted += [oid for path, oid in _legacy_files(base).items() if is_legacy_link_file(path)]
        else:
            wanted += _base_rows(tree, base).values()
        if (walked := _since(tree, base)) is not None:
            git, merges = walked
            if trees := _lacking_trees(git, (commit for merge in merges for commit in merge)):
                return trees
            replays = [(bases[0], *sides) for _, _, rule, *sides in _rules(git, merges)
                       if rule == "replay" and len(bases := _merge_bases(git, *sides)) == 1]
            if trees := _lacking_trees(git, (replay[0] for replay in replays)):
                return trees
            for replay in replays:
                wanted += (reads := _replay_reads(git, *replay))
                if not git.missing(reads):
                    try:
                        with _uncollected():
                            _replayed(git, *replay)
                    except MissingObjects as error:
                        wanted += error.objects
                    except LayoutError:
                        pass  # the check refuses the merge, and reads nothing more of it
    return git.missing(wanted) if git is not None else []


def _legacy_files(revision: Revision) -> dict[str, str]:
    """The legacy layout's files of the commit *revision*, by path, with their blob ids, from its trees alone: the links
    files, scripts/taxonomy.json and docs/references.bib, as legacy_data reads them."""
    listing = revision._list(f"{GRAPH}/links/", LEGACY_TAXONOMY, LEGACY_REFERENCES, recursive=False)
    return {path: oid for path, (mode, oid) in listing.items() if mode in (REGULAR, EXECUTABLE)
            and (path in (LEGACY_TAXONOMY, LEGACY_REFERENCES) or is_legacy_link_file(path))}


# split, export and convert -------------------------------------------------------------------------------------------


# The graph's data in either layout, as Git pathspecs.
DATA_PATHS = (f"{GRAPH}/links", f"{GRAPH}/taxonomy.json", f"{GRAPH}/taxonomy", f"{GRAPH}/references", LEGACY_TAXONOMY,
              LEGACY_REFERENCES)


class Snapshot:
    """A tree whose entries and files are each read once, so that check and then the readers see the same bytes: how
    convert and export read a tree of fragments strictly. Anything else is the tree's own."""

    def __init__(self, tree) -> None:
        self.tree = tree
        self._entries: dict[str, dict[str, str]] = {}
        self._kinds: dict[str, str | None] = {}
        self._files: dict[str, bytes] = {}
        self._executable: set[str] = set()

    def __repr__(self) -> str:
        return repr(self.tree)

    def __getattr__(self, name: str):
        return getattr(self.tree, name)

    def entries(self, folder: str) -> dict[str, str]:
        if folder not in self._entries:
            self._entries[folder] = self.tree.entries(folder)
        return self._entries[folder]

    def kind(self, path: str) -> str | None:
        if path not in self._kinds:
            self._kinds[path] = self.tree.kind(path)
        return self._kinds[path]

    def read(self, paths) -> dict[str, bytes]:
        return self._read(paths)[0]

    def _read(self, paths) -> tuple[dict[str, bytes], set[str]]:
        paths = list(paths)
        if missing := [path for path in paths if path not in self._files]:
            files, executable = self.tree._read(missing)
            self._files.update(files)
            self._executable |= executable
        return {path: self._files[path] for path in paths}, {path for path in paths if path in self._executable}


class Overlay:
    """A tree with *files* written over it, by path, and the files *gone* taken out: what a command will leave, read
    before it writes anything, so that a check of it can refuse with the checkout untouched. A file written over the
    tree is not executable, as a new file is not, but for those of *executable*, written as they are: _write leaves a
    file whose bytes are right already as it is, mode and all."""

    def __init__(self, tree, files: dict[str, bytes], gone, executable=()) -> None:
        self.tree, self.files, self.gone, self.executable = tree, files, set(gone), set(executable)
        self.folders: set[str] = set()
        for path in files:
            folder = posixpath.dirname(path)
            while folder and folder not in self.folders:
                self.folders.add(folder)
                folder = posixpath.dirname(folder)

    def __repr__(self) -> str:
        return f"{self.tree!r} as it would be written"

    def entries(self, folder: str) -> dict[str, str]:
        prefix = folder + "/"
        found = {path: kind for path, kind in self.tree.entries(folder).items() if path not in self.gone}
        found.update((path, "folder") for path in self.folders if path.startswith(prefix))
        found.update((path, "file") for path in self.files if path.startswith(prefix))
        return found

    def kind(self, path: str) -> str | None:
        if path in self.files:
            return "file"
        if path in self.folders:
            return "folder"
        return None if path in self.gone else self.tree.kind(path)

    def read(self, paths) -> dict[str, bytes]:
        return self._read(paths)[0]

    def _read(self, paths) -> tuple[dict[str, bytes], set[str]]:
        """read, and the executable files among them: of the files written over the tree, those of *executable*."""
        paths = list(paths)
        below, executable = self.tree._read([path for path in paths if path not in self.files])
        return ({path: self.files[path] if path in self.files else below[path] for path in paths},
                executable | {path for path in paths if path in self.files and path in self.executable})


def legacy_data(tree) -> tuple[list[dict], str, dict[str, str]]:
    """The legacy layout's data of *tree*, read strictly: its rows, in file and line order, scripts/taxonomy.json's
    text and the bibliography's entries, a file that is not there holding none. LayoutError for anything that could
    read two ways, or that the fragments cannot hold as it is: a links file that is no regular file or not UTF-8; a
    row that is no strict JSON object (a key given twice, NaN) or has no article id; an id on two rows; a row in
    another file than its subject's, which export would move; a taxonomy that is no strict JSON object, or one of
    whose placements is not a module's place; and a bibliography that is not its header line and entries."""
    entries = tree.entries(f"{GRAPH}/links")
    paths = sorted(path for path in entries if is_legacy_link_file(path))
    if irregular := [path for path in paths if entries[path] != "file"]:
        raise LayoutError(f"{irregular[0]}: not a regular file")
    rows, ids = [], set()
    for path, data in tree.read(paths).items():
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError:
            raise LayoutError(f"{path}: not UTF-8") from None
        for number, line in enumerate(re.split(r"\r\n|\r|\n", text), 1):
            if not line.strip():
                continue
            try:
                row = strict_loads(line)
            except (ValueError, RecursionError) as error:
                raise LayoutError(f"{path}:{number}: not strict JSON ({error})") from None
            if not isinstance(row, dict) or not isinstance(row.get("id"), str) or not ARTICLE_ID.fullmatch(row["id"]):
                raise LayoutError(f"{path}:{number}: not a row with an article id")
            if row["id"] in ids:
                raise LayoutError(f"{path}:{number}: the article id {row['id']} is on two rows")
            if f"{area_of(row)}.jsonl" != posixpath.basename(path):
                raise LayoutError(f"{path}:{number}: a row of {area_of(row)}.jsonl's subject")
            ids.add(row["id"])
            rows.append(row)
    text = _legacy_text(tree, LEGACY_TAXONOMY)
    text = "{}" if text is None else text
    try:
        value = strict_loads(text)
    except (ValueError, RecursionError) as error:
        raise LayoutError(f"{LEGACY_TAXONOMY}: not strict JSON ({error})") from None
    if not isinstance(value, dict) or not isinstance(value.get("placements", {}), dict):
        raise LayoutError(f"{LEGACY_TAXONOMY}: not a JSON object whose placements are an object")
    for module, place in value.get("placements", {}).items():
        if not (MODULE.fullmatch(module) and isinstance(place, dict) and {"to", "title"} <= place.keys()
                <= {"to", "title", "folder"} and all(isinstance(item, str) and item for item in place.values())):
            raise LayoutError(f"{LEGACY_TAXONOMY}: the placement of {module!r} is not a module's place, a string `to` "
                              "and `title` and maybe a string `folder`")
    bibliography = _legacy_text(tree, LEGACY_REFERENCES)
    return rows, text, {} if bibliography is None else parse_bibliography(bibliography)


def _legacy_text(tree, path: str) -> str | None:
    """The text of the legacy file *path* of *tree*, None when it is not there; LayoutError for one that is no
    regular file or not UTF-8."""
    kind = tree.kind(path)
    if kind is None:
        return None
    if kind != "file":
        raise LayoutError(f"{path}: not a regular file")
    try:
        return tree.read([path])[path].decode("utf-8")
    except UnicodeDecodeError:
        raise LayoutError(f"{path}: not UTF-8") from None


def _data(tree, layout: str) -> dict[str, dict]:
    """*tree*'s data in *layout*, read strictly, by kind and key: rows by article id (legacy form), placements by
    module, entries by key, and the taxonomy's core as one value under `core`, its JSON and its text. LayoutError
    for a tree that holds its rows in another layout or none, or another kind of data in the other layout, and for
    one whose data does not read as it must: a tree in the legacy layout as legacy_data reads it, and one of
    fragments as check reads it, with no problem, the same bytes then read (Snapshot)."""
    found = (links_layout(tree), taxonomy_layout(tree), references_layout(tree))
    if found[0] != layout or not set(found[1:]) <= {layout, "none"}:
        raise LayoutError(f"{tree!r} holds its rows, taxonomy and bibliography in the layouts {', '.join(found)}, not "
                          f"the {layout} one")
    if layout == "legacy":
        rows, text, entries = legacy_data(tree)
        core = without_placements(text)
        return {"row": {row["id"]: row for row in rows}, "placement": strict_loads(text).get("placements", {}),
                "entry": entries, "core": {"core": (strict_loads(core), core)}}
    snapshot = Snapshot(tree)
    if problems := check(snapshot):
        raise LayoutError(f"{tree!r} does not pass check: {len(problems)} problems, the first {problems[0]}")
    path = f"{GRAPH}/taxonomy.json"
    core = snapshot.read([path])[path].decode("utf-8")
    return {"row": rows_by_id(read_links(snapshot, layout=layout)),
            "placement": read_taxonomy(snapshot, layout=layout).get("placements", {}),
            "entry": read_references(snapshot, layout=layout), "core": {"core": (strict_loads(core), core)}}


def _fragment(kind: str, key: str, value) -> tuple[str, bytes]:
    """The file of the entity *key* of *kind* (`row`, `placement` or `entry`) holding *value*, and its bytes;
    LayoutError for a value no fragment can hold."""
    try:
        if kind == "row":
            name, data = link_bytes(value)
            return f"{GRAPH}/links/{name}", data
        if kind == "placement":
            return placement_path(key), placement_bytes(key, value)
        return reference_path(key), (value + "\n").encode("utf-8")
    except ValueError as error:
        raise LayoutError(f"the {kind} {key} has no fragment's form: {error}") from None


def _read_back(kind: str, data: bytes):
    """What a fragment of *kind* holding *data* reads as; ValueError for one that reads as nothing."""
    if kind == "row":
        return decode_link(data, strict=True)
    if kind == "placement":
        return placement_value(data)
    return data.decode("utf-8").removesuffix("\n")


def _folders_to(path: str) -> list[str]:
    """The folders on the way to *path*, from the repository's root: `a`, `a/b` for `a/b/c`."""
    parts = path.split("/")
    return ["/".join(parts[:end]) for end in range(1, len(parts))]


def split(root: Path = ROOT) -> dict[str, float]:
    """Replace the legacy layout of the clean checkout at *root* with the fragments (see the module's docstring);
    returns the seconds each step took. Every input is read strictly, and every fragment made and checked in memory
    (Overlay), before anything is written or a legacy file deleted, so that a refusal leaves the checkout as it was;
    the files written are then compared with the ones checked, byte for byte."""
    times: dict[str, float] = {}
    started = time.monotonic()
    head = Revision("HEAD", root)
    layouts = {"links": links_layout(head), "taxonomy": taxonomy_layout(head), "references": references_layout(head)}
    if set(layouts.values()) != {"legacy"}:
        raise LayoutError(f"HEAD holds its data in no legacy layout to split: {layouts}")
    if head.git("--no-optional-locks", "status", "--porcelain", "-z", "--untracked-files=all", "--", *DATA_PATHS):
        raise LayoutError("the checkout's graph data differs from HEAD's: split runs on a clean checkout")
    data = _data(head, "legacy")
    files = dict(_fragment(kind, key, value) for kind in ("row", "placement", "entry")
                 for key, value in data[kind].items())
    files[f"{GRAPH}/taxonomy.json"] = data["core"]["core"][1].encode("utf-8")
    gone = {path for path in head.entries(f"{GRAPH}/links") if is_legacy_link_file(path)}
    gone |= {LEGACY_TAXONOMY, LEGACY_REFERENCES}
    times["read"] = time.monotonic() - started
    started = time.monotonic()
    # The split's own check, before anything is written: the fragments read back as the legacy files' rows, placements
    # and bibliography, and check finds no problem in the tree they make.
    planned = Overlay(head, files, gone)
    if not same(rows_by_id(read_links(planned)), data["row"]):
        raise LayoutError("the fragments would not read back as the legacy rows")
    if not same(read_taxonomy(planned), with_placements(data["core"]["core"][0], data["placement"])):
        raise LayoutError("the taxonomy's files would not read back as scripts/taxonomy.json")
    # The bibliography's entries come back each byte for byte, by key. The order of a combined file's entries is no
    # data: no reader takes it and nothing kept it, and export writes them in key order. The rest of the file is as
    # export writes it: its header line and its entries, in its own order, one blank line between each and one line
    # feed at its end.
    legacy_bytes = head.read([LEGACY_REFERENCES])[LEGACY_REFERENCES]
    legacy_entries = parse_bibliography(legacy_bytes.decode("utf-8"))
    if ("\n\n".join([BIB_HEADER, *legacy_entries.values()]) + "\n").encode("utf-8") != legacy_bytes:
        raise LayoutError(f"{LEGACY_REFERENCES} is not its header line and its entries, one blank line between each "
                          "and one line feed at its end")
    if read_references(planned) != legacy_entries:
        raise LayoutError("the bibliography's files would not read back as docs/references.bib's entries, byte "
                          "for byte")
    if problems := check(planned):
        raise LayoutError(f"the split would leave {len(problems)} problems, the first: {problems[0]}")
    times["verify"] = time.monotonic() - started
    started = time.monotonic()
    for path, raw in files.items():
        _write(root, path, raw)
    for path in sorted(gone):
        _remove(root, path, posixpath.dirname(path))
    tree = Worktree(root)
    kept = {path for path, kind in head.entries(f"{GRAPH}/links").items() if kind != "folder" and path not in gone}
    written = {path for folder in (f"{GRAPH}/links", f"{GRAPH}/taxonomy", f"{GRAPH}/references")
               for path, kind in tree.entries(folder).items() if kind != "folder"} - kept
    if (written | {f"{GRAPH}/taxonomy.json"} != set(files) or any(tree.kind(path) for path in gone)
            or tree.read(sorted(files)) != files):
        raise LayoutError("the checkout's files are not the ones the split checked: see the module's docstring to "
                          "start again")
    times["write"] = time.monotonic() - started
    return times


def export(tree, out: Path, legacy: bool = False) -> list[Path]:
    """Write the combined files of *tree*'s data below *out* (see the module's docstring); returns their paths. The
    data is read strictly and every file's bytes made before anything is written: LayoutError, having written
    nothing, for a tree whose data does not read as its layout must, for an *out* that holds anything (without
    *legacy*), and for a file of the export's own below *out*, or a folder on the way to one, that is something
    else."""
    layout = links_layout(tree)
    if layout == "none":
        raise LayoutError(f"{tree!r} holds no rows to export")
    data = _data(tree, layout)
    links = f"{GRAPH}/links" if legacy else "links"
    files = {f"{links}/{name}": text.encode("utf-8") for name, text in legacy_links(data["row"].values()).items()}
    files[LEGACY_TAXONOMY if legacy else "taxonomy.json"] = legacy_taxonomy(
        data["core"]["core"][1], data["placement"]).encode("utf-8")
    files[LEGACY_REFERENCES if legacy else "references.bib"] = bibliography_text(data["entry"]).encode("utf-8")
    out, target = Path(out), Worktree(Path(out))
    if not legacy and out.exists() and (not out.is_dir() or any(out.iterdir())):
        raise LayoutError(f"{out} is not an empty folder: export without --legacy writes into an empty or new one")
    stale = []
    if legacy and target.kind(GRAPH) == "folder" and target.kind(links) == "folder":
        with os.scandir(out / links) as listing:
            names = [f"{links}/{entry.name}" for entry in listing]
        stale = sorted(path for path in names if is_legacy_link_file(path) and path not in files)
    problems = []
    for path in [*files, *stale]:
        if folder := next((folder for folder in _folders_to(path) if target.kind(folder) not in (None, "folder")),
                          None):
            problems.append(f"{out / folder} is no folder")
        elif target.kind(path) not in (None, "file"):
            problems.append(f"{out / path} is no regular file")
    if problems:
        raise LayoutError("nothing written: " + "; ".join(sorted(set(problems))))
    out.mkdir(parents=True, exist_ok=True)  # the folder the command names: the root every write below is held to
    for path, raw in files.items():
        _write(out, path, raw)
    for path in stale:
        _remove(out, path, links)
    return [out / path for path in files]


def merge_sides(root: Path = ROOT) -> list[str]:
    """The commits the checkout's merge joins, as Git names them: HEAD and MERGE_HEAD while a merge is under way, else
    HEAD's parents when HEAD is a merge commit; none when it stands on no merge."""
    head = Revision("HEAD", root)
    if head.git("rev-parse", "--quiet", "--verify", "MERGE_HEAD", ok=(0, 1)).strip():
        return ["HEAD", "MERGE_HEAD"]
    parents = head.git("rev-parse", "HEAD^@").split()
    return [f"HEAD^{number}" for number in range(1, len(parents) + 1)] if len(parents) > 1 else []


@dataclass
class Replay:
    """What convert replays: each change the branch made since the merge base, as (kind, key, its new value, None for
    an entity it removed), onto *current*, main's data, read from the commit *main*; each entity main changed too,
    otherwise (*conflicts*); and the commits Git merged in the checkout, as merge_sides names them, or HEAD alone for a
    replay of the data only, onto a checkout that stands on no merge (*sides*)."""

    main: Revision
    current: dict[str, dict]
    changes: list[tuple[str, str, object]]
    conflicts: list[str]
    sides: tuple[str, ...] = ("HEAD",)

    def result(self) -> dict[str, dict]:
        """Main's data with the branch's changes made: what the checkout holds once converted."""
        data = {kind: dict(values) for kind, values in self.current.items()}
        for kind, key, new in self.changes:
            if new is None:
                data[kind].pop(key, None)
            else:
                data[kind][key] = new
        return data


def replay(base: str | None = None, head: str | None = None, reverse: bool = False, root: Path = ROOT) -> Replay:
    """What convert replays onto the checkout at *root* (see the module's docstring), read strictly from Git's
    objects: the branch is *head*, or the side of the checkout's merge in the layout replayed, main the side in the
    other, and *base* by default their merge base. LayoutError for a checkout that stands on no such merge, sides
    with no single merge base, and a source that does not read as its layout must (_data)."""
    theirs, ours = ("fragments", "legacy") if reverse else ("legacy", "fragments")
    trees: dict[str, Revision] = {}

    def tree(revision: str) -> Revision:
        if revision not in trees:
            trees[revision] = Revision(revision, root)
        return trees[revision]

    sides = merge_sides(root)
    if head is not None:
        sides = [side for side in sides if side in ("HEAD", "MERGE_HEAD")] or ["HEAD"]
    layouts = {side: links_layout(tree(side)) for side in sides}
    main = next((side for side in sides if layouts[side] == ours), None)
    head = head or next((side for side in sides if layouts[side] == theirs), None)
    if main is None or head is None:
        raise LayoutError(f"the checkout stands on no merge of a commit in the {ours} layout with a branch in the "
                          f"{theirs} one to replay: merge main first ({layouts or 'no merge'})")
    if base is None:
        found = tree(main).git("merge-base", "--all", tree(main).commit, tree(head).commit, ok=(0, 1)).split()
        if len(found) != 1:
            raise LayoutError(f"{main} and {head} have {len(found)} merge bases: name the one to replay from with "
                              "--base")
        base = found[0].decode("ascii")
    sources = {}
    for name, revision, layout in (("base", base, theirs), ("branch", head, theirs), ("main", main, ours)):
        try:
            sources[name] = _data(tree(revision), layout)
        except LayoutError as error:
            raise LayoutError(f"the {name}, {revision}: {error}") from None
    before, after, current = sources["base"], sources["branch"], sources["main"]
    conflicts, changes = [], []
    for kind in ("row", "placement", "entry", "core"):
        for key in sorted(before[kind].keys() | after[kind].keys()):
            # The core compares as JSON, and is written as the branch's text.
            old, new, now = (side[kind].get(key) for side in (before, after, current))
            if kind == "core":
                old, new, now = (None if value is None else value[0] for value in (old, new, now))
            if (replayed := _replays(old, new, now)) is None:
                conflicts.append(f"the {kind} {key}, which main changes too, otherwise")
            elif replayed:
                changes.append((kind, key, after[kind].get(key)))
    return Replay(tree(main), current, changes, conflicts, tuple(sides))


def _replays(old: object, new: object, now: object) -> bool | None:
    """Whether the replay of a branch writes its change of one entity from *old* to *new* onto main, which holds *now*
    (each None for no entity): not when the branch left it as it was or main holds the change already; when main holds
    it as it was; None, a conflict, when main changed it too, otherwise. The one rule convert and the history check
    decide by, whether they compare the values (same) or the blob ids of the files that hold them."""
    if same(old, new) or same(now, new):
        return False
    return True if same(now, old) else None


@contextlib.contextmanager
def _uncollected():
    """Python's cycle collector held off while a command reads the whole graph: the rows it reads are millions of
    objects in no cycle, which the collector would otherwise scan again and again as they are made, a third of
    convert's time. Reference counting still frees what the command no longer holds; as a decorator, it holds the
    collector off for each call and gives it back as it found it."""
    collecting = gc.isenabled()
    gc.disable()
    try:
        yield
    finally:
        if collecting:
            gc.enable()


@_uncollected()
def convert(base: str | None = None, head: str | None = None, reverse: bool = False, root: Path = ROOT) -> list[str]:
    """Replay what a branch changed from *base* to *head* onto the checkout at *root* (see the module's docstring and
    replay); returns what it wrote. Nothing is written before the whole plan is made and checked: LayoutError, having
    written nothing, names each conflict, a key of the branch's that differs only in case from one of main's among
    them (_case_conflicts); each file of the plan's that holds a change Git's merge did not make, which the plan would
    lose (_preflight); or each problem of the data as the plan would leave it (_check_plan). Only the checkout's files
    change, never Git's index."""
    plan = replay(base, head, reverse, root)
    if conflicts := plan.conflicts + _case_conflicts(plan):
        raise LayoutError("nothing written: " + "; ".join(conflicts))
    checkout, merge = Snapshot(Worktree(root)), _git_merge(plan.main, plan.sides)
    restored = [] if reverse else _restored(plan, merge, checkout)
    steps = _legacy_steps(plan, checkout) if reverse else _fragment_steps(plan, checkout, restored)
    _preflight(plan, checkout, steps, merge)
    _check_plan(plan, checkout, steps, reverse)
    for _, _, action in steps:
        action()
    return ([f"{'removed' if new is None else 'wrote'} the {kind} {key}" for kind, key, new in plan.changes]
            + [f"put the {kind} {key} back as main has it, which Git's merge changed" for kind, key, _ in restored])


def _case_conflicts(plan: Replay) -> list[str]:
    """Each placement or bibliography entry the branch writes whose file's path differs only in case, at the file or
    at a folder on the way to it, from that of one of main's that the replay keeps: a disk that ignores case holds the
    two as one, so that the branch's change and main's conflict."""
    found = []
    for kind, path_of in (("placement", placement_path), ("entry", reference_path)):
        changed = {key: new for change, key, new in plan.changes if change == kind}
        written = sorted(key for key, new in changed.items() if new is not None)
        if not written:
            continue
        spellings: dict[str, set[str]] = {}
        for key in plan.current[kind]:
            if key not in changed:
                path = path_of(key)
                for name in [*_folders_to(path), path]:
                    spellings.setdefault(name.casefold(), set()).add(name)
        for key in written:
            path = path_of(key)
            for name in [*_folders_to(path), path]:
                if others := spellings.get(name.casefold(), set()) - {name}:
                    found.append(f"the {kind} {key}, whose path {name} differs only in case from main's {min(others)}, "
                                 "which a disk that ignores case holds as one: a conflict")
                    break
    return found


class _Merge(NamedTuple):
    """Git's own merge of the commits *sides*, as git merge-tree makes it, writing nothing but objects: its *tree*,
    which holds each conflict's output, and the conflict *stages* it leaves at each path, as Git's index holds them.
    For the one side of a checkout that stands on no merge, HEAD, the tree is HEAD's; so it is for more than two
    sides, a merge Git makes only without a conflict, which HEAD holds once committed."""

    sides: list[str]
    tree: str
    stages: dict[str, dict[int, tuple[str, str]]]


def _git_merge(git: Revision, sides, renames: bool = True) -> _Merge:
    """Git's merge of the commits *sides* names (see _Merge), with git's rename detection as the repository sets it,
    or without it; *git* runs Git in the checkout."""
    commits = [Revision(side, git.root).commit for side in sides]
    if len(commits) != 2:
        return _Merge(commits, Revision("HEAD", git.root).commit, {})
    options = () if renames else ("-c", "merge.renames=false")
    output = git.git(*options, "merge-tree", "--write-tree", "-z", "--no-messages", *commits, ok=(0, 1))
    tree, _, conflicts = output.partition(b"\0")
    stages: dict[str, dict[int, tuple[str, str]]] = {}
    for path, (mode, oid, stage) in _records(conflicts):
        stages.setdefault(path, {})[int(stage)] = (mode, oid)
    return _Merge(commits, tree.decode("ascii"), stages)


def _records(output: bytes) -> list[tuple[str, list[str]]]:
    """Each record `<fields>\\t<path>` of Git's *output*, written with -z (ls-files --stage, ls-tree, merge-tree's
    conflicts), as its path and its fields."""
    found = []
    for record in output.decode("utf-8", "surrogateescape").split("\0"):
        if record:
            meta, _, path = record.partition("\t")
            found.append((path, meta.split(" ")))
    return found


def _restored(plan: Replay, merge: _Merge, checkout) -> list[tuple[str, str, object]]:
    """Each entity of the fragments that the branch did not change, whose file Git's *merge* left other than main has
    it and the checkout (*checkout*) holds so still, with main's value (None for none), as (kind, key, value): git's
    rename detection, which pairs a legacy file the branch changed with a file of main's that reads alike, can carry
    the branch's edit onto any entity's file."""
    if len(merge.sides) != 2:
        return []
    main = plan.main
    diff = main.git("diff-tree", "-r", "-z", "--no-renames", "--no-abbrev", main.commit, merge.tree, "--",
                    f"{GRAPH}/links", f"{GRAPH}/taxonomy", f"{GRAPH}/references")
    changed = {(kind, key) for kind, key, _ in plan.changes}
    found = []
    for *_, path in _raw_diff(diff):
        for kind, key_of in (("row", link_id), ("placement", placement_module), ("entry", reference_key)):
            if (key := key_of(path)) is not None and (kind, key) not in changed:
                value = plan.current[kind].get(key)
                held = checkout.read([path])[path] if checkout.kind(path) == "file" else None
                if held != (None if value is None else _fragment(kind, key, value)[1]):
                    found.append((kind, key, value))
    return found


def _fragment_steps(plan: Replay, checkout, restored=()) -> list[tuple[str, bytes | None, functools.partial]]:
    """Each file the replay of *plan* into the fragments of the checkout (*checkout*) writes, with its bytes, or
    removes, with None, and the call that does it: each changed entity's file, and each one *restored* as main has
    it; graph/taxonomy.json whatever the branch did, as a merge may have carried the branch's scripts/taxonomy.json
    into it; and each legacy file the merge left, by its name."""
    root, steps = checkout.root, []
    writers = {"row": write_link, "placement": write_placement, "entry": write_reference}
    removers = {"row": remove_link, "placement": remove_placement, "entry": remove_reference}
    core = plan.current["core"]["core"][1]
    for kind, key, new in [*plan.changes, *restored]:
        if kind == "core":
            core = new[1]
        elif new is None:
            path = {"row": link_path, "placement": placement_path, "entry": reference_path}[kind](key)
            steps.append((path, None, functools.partial(removers[kind], key, root)))
        else:
            path, data = _fragment(kind, key, new)
            try:
                readable = same(_read_back(kind, data), new)
            except ValueError:
                readable = False
            if not readable:
                raise LayoutError(f"nothing written: the {kind} {key} would not read back as itself from its file")
            arguments = (new,) if kind == "row" else (key, new)
            steps.append((path, data, functools.partial(writers[kind], *arguments, root=root)))
    path, data = f"{GRAPH}/taxonomy.json", core.encode("utf-8")
    steps.append((path, data, functools.partial(_write, root, path, data)))
    for path in sorted(path for path in checkout.entries(f"{GRAPH}/links") if is_legacy_link_file(path)):
        steps.append((path, None, functools.partial(_remove, root, path, f"{GRAPH}/links")))
    for path in (LEGACY_TAXONOMY, LEGACY_REFERENCES):
        if checkout.kind(path) is not None:
            steps.append((path, None, functools.partial(_remove, root, path, posixpath.dirname(path))))
    return steps


def _legacy_steps(plan: Replay, checkout) -> list[tuple[str, bytes | None, functools.partial]]:
    """As _fragment_steps, into the legacy layout: each legacy file, main's with the changes made (_replay_legacy), and
    each file of the fragments the merge left, every one by its name, which a file there that is no entity's refuses.
    The folders the removals leave empty go too, graph/taxonomy/ and graph/references/ included, as the legacy layout
    has none of them."""
    root, links = checkout.root, f"{GRAPH}/links"
    steps = [(path, data, functools.partial(_write, root, path, data)) if data is not None
             else (path, None, functools.partial(_remove, root, path, links))
             for path, data in sorted(_replay_legacy(plan.main, plan.current, plan.changes).items())]
    strays = []
    for folder, name_of, stop in ((links, link_id, links), (f"{GRAPH}/taxonomy", placement_module, GRAPH),
                                  (f"{GRAPH}/references", reference_key, GRAPH)):
        for path, kind in sorted(checkout.entries(folder).items()):
            if kind == "folder" or posixpath.dirname(path) == links:
                continue  # a folder, or a file of the links folder's own: a legacy file or _defaults.json
            if name_of(path) is None:
                strays.append(path)
            else:
                steps.append((path, None, functools.partial(_remove, root, path, stop)))
    if strays:
        raise LayoutError(f"nothing written: {', '.join(strays[:20])} is no entity's file, which the legacy layout "
                          "has no place for: move it out of the folders of the fragments first")
    path = f"{GRAPH}/taxonomy.json"
    if checkout.kind(path) is not None:
        steps.append((path, None, functools.partial(_remove, root, path, GRAPH)))
    return steps


def _preflight(plan: Replay, checkout, steps: list[tuple[str, bytes | None, functools.partial]], merge: _Merge) -> None:
    """Refuse, before anything is written, *steps* that would lose a change of the checkout's (*checkout*) that Git's
    own *merge* of the plan's sides did not make (_lost), staged in Git's index, committed in the merge or on disk
    alone, of a file's bytes or of its mode; each file they write (bytes) or remove (None) is a regular file, or not
    there, and no folder on the way to it is a symbolic link or a file. A file that Git's merge with rename detection
    as the repository sets it did not leave is held to its merge without rename detection too, as `git merge -X
    no-renames` makes it. Git runs in the checkout, reading its index and writing nothing but the merge's objects."""
    problems: dict[str, str] = {}
    for path, _, _ in steps:
        if folder := next((folder for folder in _folders_to(path) if checkout.kind(folder) not in (None, "folder")),
                          None):
            problems[path] = f"{folder} is no folder"
        elif checkout.kind(path) not in (None, "file"):
            problems[path] = f"{path} is no regular file"
    wanted = {path: data for path, data, _ in steps if path not in problems}
    held, executable = checkout._read([path for path in wanted if checkout.kind(path) == "file"])
    index: dict[str, dict[int, tuple[str, str]]] = {}
    paths = list(wanted)
    for start in range(0, len(paths), 1000):  # a run of paths well within the command line's limit
        listing = plan.main.git("--literal-pathspecs", "ls-files", "--stage", "-z", "--", *paths[start:start + 1000])
        for path, (mode, oid, stage) in _records(listing):
            index.setdefault(path, {})[int(stage)] = (mode, oid)

    def losses(merge: _Merge, paths: list[str]) -> dict[str, str]:
        trees = [_entries_at(plan.main, tree, paths) for tree in (*merge.sides, merge.tree)]
        return {path: why for path in paths if (why := _lost(plan.main, path, wanted[path], held.get(path),
                                                             path in executable, index.get(path, {}), merge, trees))}

    lost = losses(merge, paths)
    if lost and len(merge.sides) == 2:  # perhaps merged without rename detection
        lost = losses(_git_merge(plan.main, plan.sides, renames=False), list(lost))
    problems.update(lost)
    if problems:
        listed = sorted(problems.values())
        raise LayoutError("nothing written, as convert would lose what the checkout holds: " + "; ".join(listed[:20])
                          + (f"; and {len(listed) - 20} more" if len(listed) > 20 else "")
                          + ". Move it out of the way first: convert writes only over what Git's merge left")


def _entries_at(git: Revision, tree: str, paths: list[str]) -> dict[str, tuple[str, str]]:
    """The mode and object of each of *paths* that the commit or tree *tree* holds, by path."""
    found = {}
    for start in range(0, len(paths), 1000):
        listing = git.git("--literal-pathspecs", "ls-tree", "-z", "--full-tree", tree, "--", *paths[start:start + 1000])
        found.update((path, (fields[0], fields[2])) for path, fields in _records(listing))
    return found


def _lost(git: Revision, path: str, data: bytes | None, held: bytes | None, executable: bool,
          stages: dict[int, tuple[str, str]], merge: _Merge, trees: list[dict[str, tuple[str, str]]]) -> str | None:
    """Why the step that leaves *data* at *path* (None: no file) would lose something of the checkout's that Git's
    *merge* did not leave there, or None: the checkout's file holds *held* (None: no file) and is *executable* or not,
    Git's index holds the entries *stages* (by stage), and *trees* are the entries of the merge's sides and of its own
    tree. Git's merge leaves at a path a side's entry or its merge of the two, in its tree, or a conflict. The index
    may hold that entry, a side's (a conflict resolved so), the conflict's stages as the merge leaves them, or the
    step's own output (convert run before, its files staged); the file, the index's entry, a stage's (a modify/delete
    conflict leaves the side kept), the conflict's output in the merge's tree, its marker lines compared without the
    names they give the sides (_unlabelled), or the step's own output. The conflict's output counts, in the index as
    in the file, only in the mode the merge's tree gives it. The file has the mode the index holds for it, a stage's in
    a conflict, or, where the index holds none, the step's own output's, not executable: a file whose bytes are right
    already keeps its mode (_write)."""
    entries = {tree.get(path) for tree in trees}  # each side's entry and the merge's, None where one has no file
    conflict, merged = merge.stages.get(path), trees[-1].get(path)
    source = "Git's merge" if len(merge.sides) == 2 else "HEAD"

    def conflict_output(mode: str, found: bytes | str) -> bool:
        """Whether a file of *mode* that holds *found*, bytes or a blob's id, is the conflict's output in the merge's
        tree: in the mode Git's merge gave it, with its bytes but for the names its marker lines give."""
        if not (conflict and merged) or mode != merged[0]:
            return False
        found = git.git("cat-file", "blob", found) if isinstance(found, str) else found
        return _unlabelled(found) == _unlabelled(git.git("cat-file", "blob", merged[1]))

    if set(stages) - {0}:
        if stages != conflict:
            return f"{path} has a conflict in Git's index that {source} does not leave"
    elif 0 in stages:
        if (stages[0] not in entries and (data is None or stages[0] != (REGULAR, _blob_id(data, git.commit)))
                and not conflict_output(*stages[0])):
            return f"{path} has a change in Git's index, staged or committed, that {source} does not have"
    elif data is not None and None not in entries:
        return f"{path} is deleted in Git's index, where {source} has it"
    if held != data:
        if 0 in stages:
            if held is None or _blob_id(held, git.commit) != stages[0][1]:
                return f"{path} has a change Git's index does not hold"
        elif stages:
            # A stage's bytes count only in that stage's mode, or in a mode no stage has, which the check below refuses.
            paired = {oid for mode, oid in stages.values() if mode == (EXECUTABLE if executable else REGULAR)}
            if held is None or (_blob_id(held, git.commit) not in (paired or {oid for _, oid in stages.values()})
                                and not conflict_output(EXECUTABLE if executable else REGULAR, held)):
                return f"{path} has a change of its own beside the conflict Git's merge left"
        elif held is not None:
            return f"{path} is a file Git does not track"
    if held is not None and (EXECUTABLE if executable else REGULAR) not in ({mode for mode, _ in stages.values()}
                                                                             or {REGULAR}):
        return f"{path} has a change of mode Git's index does not hold: it is {'' if executable else 'not '}executable"
    return None


def _blob_id(data: bytes, like: str) -> str:
    """The id Git gives a blob of *data* in a repository whose object ids are as long as *like*: SHA-1's, or
    SHA-256's."""
    digest = hashlib.sha1() if len(like) == 40 else hashlib.sha256()
    digest.update(b"blob %d\0" % len(data))
    digest.update(data)
    return digest.hexdigest()


# The marker lines of a conflict's output that name a side or the base after the marker: `<<<<<<< HEAD`, as git merge
# names a side, is `<<<<<<< 1a2b3c` as git merge-tree does. Each style of merge.conflictStyle writes them alike.
_MARKER_NAME = re.compile(rb"^(<{7,}|\|{7,}|>{7,}) [^\n]*$", re.MULTILINE)


def _unlabelled(data: bytes) -> bytes:
    """A conflict's output *data* without the names its marker lines give the sides and the base."""
    return _MARKER_NAME.sub(rb"\1", data)


def _check_plan(plan: Replay, checkout, steps: list[tuple[str, bytes | None, functools.partial]],
                reverse: bool) -> None:
    """Refuse, before anything is written, *steps* that would leave the data with a problem: the checkout as they would
    leave it (Overlay), a file they write as it is keeping its mode, with the folders of the placements their removals
    empty gone too, passes check, or, replayed into the legacy layout, reads as legacy_data reads it. A replay of the
    data alone, onto a checkout that stands on no merge, writes rows whose pages may come separately, after it: the
    check takes the pages they name to be there."""
    files = {path: data for path, data, _ in steps if data is not None}
    gone = {path for path, data, _ in steps if data is None}
    if reverse:
        try:
            legacy_data(Overlay(checkout, files, gone))
        except LayoutError as error:
            raise LayoutError(f"nothing written: the legacy files would not read as they must: {error}") from None
        return
    gone |= _left_empty(checkout, files, gone)
    if plan.sides == ("HEAD",):
        for kind, _, new in plan.changes:
            page = subject_page(new) if kind == "row" and new is not None else None
            if page and page.startswith(f"{GRAPH}/roadmap/") and page.endswith(".md") and checkout.kind(page) is None:
                files[page] = b""
    held, executable = checkout._read([path for path in files if checkout.kind(path) == "file"])
    kept = {path for path in executable if held[path] == files[path]}  # written as they are, they keep their mode
    if problems := check(Overlay(checkout, files, gone, kept)):
        raise LayoutError(f"nothing written: the data would then have {len(problems)} problems: "
                          + "; ".join(problems[:10]) + ("; ..." if len(problems) > 10 else ""))


def _left_empty(tree, files: dict[str, bytes], gone: set[str]) -> set[str]:
    """The folders of the placements that removing *gone* leaves empty, *files* written, which the removal deletes: so
    that a check of what is left does not find one beside a module's folder spelled in another case."""
    folder = f"{GRAPH}/taxonomy"
    removed = [path for path in gone if path.startswith(f"{folder}/")]
    if not removed:
        return set()
    left = {posixpath.dirname(path) for path, kind in tree.entries(folder).items() if kind != "folder"
            and path not in gone} | {posixpath.dirname(path) for path in files if path.startswith(f"{folder}/")}
    return {above for path in removed for above in _folders_to(path) if above.startswith(f"{folder}/")
            and not any(kept == above or kept.startswith(f"{above}/") for kept in left)}


def _replay_legacy(main, current: dict[str, dict], changes: list) -> dict[str, bytes | None]:
    """The legacy files that *changes* make of main's, *main* a tree and *current* its data, by path, None for a
    links file left with no row: a row's line is taken out, and its new one, if any, put in its subject's file before
    the first row whose uri sorts after it, every other line kept as it is; the taxonomy and the bibliography are
    written whole, in export order. Main's rows are indexed once, by id and by uri, however many the changes."""
    links = f"{GRAPH}/links"
    paths = sorted(path for path, kind in main.entries(links).items() if kind == "file" and is_legacy_link_file(path))
    files: dict[str, tuple[list[str], list[bytes], list[str]]] = {}  # each file's lines, their uris and their ids
    where: dict[str, str] = {}  # each row's file
    for path, data in main.read(paths).items():
        name = posixpath.basename(path)
        lines, keys, ids = files.setdefault(name, ([], [], []))
        for line in re.split(r"\r\n|\r|\n", data.decode("utf-8")):
            if line.strip():
                row = json.loads(line)  # main's rows were read strictly (_data)
                lines.append(line)
                keys.append(_uri_key(row))
                ids.append(row["id"])
                where[row["id"]] = name
    placements, entries, core = dict(current["placement"]), dict(current["entry"]), current["core"]["core"][1]
    for kind, key, new in changes:
        if kind == "row":
            if (name := where.pop(key, None)) is not None:
                lines, keys, ids = files[name]
                at = ids.index(key)
                del lines[at], keys[at], ids[at]
            if new is not None:
                name, uri = f"{area_of(new)}.jsonl", _uri_key(new)
                lines, keys, ids = files.setdefault(name, ([], [], []))
                at = bisect.bisect_right(keys, uri)
                lines.insert(at, legacy_text(new))
                keys.insert(at, uri)
                ids.insert(at, key)
                where[key] = name
        elif kind == "placement":
            placements.pop(key, None) if new is None else placements.__setitem__(key, new)
        elif kind == "entry":
            entries.pop(key, None) if new is None else entries.__setitem__(key, new)
        else:
            core = new[1]
    written: dict[str, bytes | None] = {f"{links}/{name}": "".join(line + "\n" for line in lines).encode("utf-8")
                                        if lines else None for name, (lines, _, _) in files.items()}
    written[LEGACY_TAXONOMY] = legacy_taxonomy(core, placements).encode("utf-8")
    written[LEGACY_REFERENCES] = bibliography_text(entries).encode("utf-8")
    return written


@_uncollected()
def _check_merging(tree: Worktree, found: Findings) -> None:
    """While a merge of a branch in the legacy layout is under way in the checkout, its data must be that branch
    replayed onto main, as convert writes it: even a clean merge, which git completes without a word when the branch
    deleted a whole legacy file, needs convert to replay the deletions."""
    try:
        head = Revision("HEAD", tree.root)
        if not head.git("rev-parse", "--quiet", "--verify", "MERGE_HEAD", ok=(0, 1)).strip():
            return
        if [_holds_legacy(head, side) for side in ("HEAD", "MERGE_HEAD")].count(True) != 1:
            return
    except (LayoutError, OSError):
        return
    command = 'python3 -I scripts/graph/fragments.py convert --base "$(git merge-base HEAD MERGE_HEAD)"'
    try:
        plan = replay(root=tree.root)
        if plan.conflicts:
            raise LayoutError("; ".join(plan.conflicts))
    except (LayoutError, ValueError) as error:
        found.add(GRAPH, f"a merge of a branch in the legacy layout is under way, which convert cannot replay: "
                         f"{str(error)[:400]}")
        return
    wanted = plan.result()
    try:
        core = f"{GRAPH}/taxonomy.json"
        text = tree.read([core])[core].decode("utf-8") if tree.kind(core) == "file" else None
        held = {"row": rows_by_id(read_links(tree, layout="fragments")),
                "placement": read_taxonomy(tree, layout="fragments").get("placements", {}),
                "entry": read_references(tree, layout="fragments"),
                "core": {"core": text}}
    except (LayoutError, ValueError) as error:
        found.add(GRAPH, f"a merge of a branch in the legacy layout is under way, and the checkout's data does not "
                         f"read ({str(error)[:400]}): run `{command}`")
        return
    wanted["core"] = {"core": wanted["core"]["core"][1]}
    differ = [f"the {kind} {key}" for kind in ("row", "placement", "entry", "core")
              for key in sorted(wanted[kind].keys() | held[kind].keys())
              if not same(wanted[kind].get(key), held[kind].get(key))]
    if differ:
        found.add(GRAPH, f"a merge of a branch in the legacy layout is under way, and the checkout's data is not that "
                         f"branch replayed onto main ({len(differ)} entities differ, the first {differ[0]}): run "
                         f"`{command}`")


# new -----------------------------------------------------------------------------------------------------------------


def new_link(page: str, root: Path = ROOT) -> str:
    """Write a row with a fresh article id for *page*, a page below graph/roadmap/ that no row names; returns its
    path. Its uri is the page's path with `%`, `#` and `?` percent-quoted, which a uri reads otherwise, every other
    character as it is."""
    page = posixpath.normpath(page)
    tree = Worktree(root)
    if not page.startswith(f"{GRAPH}/roadmap/") or not page.endswith(".md") or tree.kind(page) != "file":
        raise LayoutError(f"{page} is no page below {GRAPH}/roadmap/ in this checkout")
    path = re.sub("[%#?]", lambda found: f"%{ord(found[0]):02X}", page[len(GRAPH) + 1:])
    subject = [{"type": "generic", "uri": f"../{path}"}]
    if subject_page({"subject": subject}) != page:
        raise LayoutError(f"{page}: no uri of a row names it as it is, which check needs")
    links = read_links(tree)
    if any(link.row is not None and subject_page(link.row) == page for link in links):
        raise LayoutError(f"{page} has a row already")
    taken = {link.id for link in links}
    while (article_id := "af_" + secrets.token_hex(12)) in taken:
        pass
    return write_link({"subject": subject, "id": article_id}, root)


def new_placement(module: str, to: str, title: str, folder: str | None = None, replace: bool = False,
                  root: Path = ROOT) -> str:
    """Write the placement of *module*; returns its path. A module placed already is refused unless *replace*, and
    one whose path differs from another's only in case, at its file or at a folder on the way to it, always."""
    path = placement_path(module)
    entries = Worktree(root).entries(f"{GRAPH}/taxonomy")
    spellings: dict[str, set[str]] = {}
    for entry in entries:
        spellings.setdefault(entry.casefold(), set()).add(entry)
    names = path.split("/")
    for depth in range(len(f"{GRAPH}/taxonomy".split("/")) + 1, len(names) + 1):
        prefix = "/".join(names[:depth])
        if others := spellings.get(prefix.casefold(), set()) - {prefix}:
            raise LayoutError(f"{path}: {min(others)} differs from {prefix} only in case, which a disk that ignores "
                              "case cannot hold beside it")
    if not replace and path in entries:
        raise LayoutError(f"{path} exists: edit it, or --replace")
    value = {"to": to, "title": title, **({"folder": folder} if folder is not None else {})}
    if not all(value.values()):
        raise LayoutError("a placement's to, title and folder are not empty")
    return write_placement(module, value, root)


def new_reference(text: str, root: Path = ROOT) -> str:
    """Write the one BibTeX entry *text* holds (bib_entry); returns its path. A key with an entry already is refused,
    in any case."""
    entry = text.replace("\r\n", "\n").strip("\n")
    try:
        key = bib_entry(entry).key
    except ValueError as error:
        raise LayoutError(f"not one BibTeX entry as bib_entry reads one: {error}") from None
    path = reference_path(key)
    if path.casefold() in {p.casefold() for p in Worktree(root).entries(f"{GRAPH}/references")}:
        raise LayoutError(f"{path} exists, or a key's that differs from it only in case")
    return write_reference(key, entry, root)


# The command line ----------------------------------------------------------------------------------------------------


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    commands = parser.add_subparsers(dest="command", required=True)
    checking = commands.add_parser("check", help="check the graph's data files")
    checking.add_argument("--base", help="check the change since this commit too")
    checking.add_argument("--rev", help="check this commit's Git objects, not the checkout")
    checking.add_argument("--fix", action="store_true", help="rewrite files whose JSON is right but not canonical")
    checking.add_argument("--missing", action="store_true", help="print the ids of the objects the check reads that "
                          "this clone lacks, one a line, and check nothing")
    making = commands.add_parser("new", help="write the file of a new entity")
    kinds = making.add_subparsers(dest="kind", required=True)
    kinds.add_parser("links", help="a row with a fresh article id for a page").add_argument("page")
    placing = kinds.add_parser("taxonomy", help="a module's placement")
    placing.add_argument("module")
    placing.add_argument("--to", required=True)
    placing.add_argument("--title", required=True)
    placing.add_argument("--folder")
    placing.add_argument("--replace", action="store_true")
    kinds.add_parser("bib", help="the entry FILE or standard input holds").add_argument("file", nargs="?")
    exporting = commands.add_parser("export", help="write the combined files")
    exporting.add_argument("--legacy", action="store_true", help="at their legacy paths below --out")
    exporting.add_argument("--out", required=True, type=Path)
    exporting.add_argument("--rev")
    commands.add_parser("split", help="replace the legacy layout of a clean checkout with the fragments")
    converting = commands.add_parser("convert", help="replay a branch made in the other layout")
    converting.add_argument("--base", help="the commit the branch is replayed from: by default the merge base of "
                            "the merge's two sides")
    converting.add_argument("--head", help="the branch's commit: by default the side of the checkout's merge that "
                            "is in the layout replayed")
    converting.add_argument("--reverse", action="store_true")
    options = parser.parse_args(argv)
    try:
        if options.command == "check":
            if options.fix and options.rev:
                parser.error("--fix rewrites the checkout's files, not a commit's")
            if options.fix and options.missing:
                parser.error("--missing checks nothing, and so fixes nothing")
            started = time.monotonic()
            tree, base = tree_of(options.rev), tree_of(options.base) if options.base else None
            if options.missing:
                print("".join(f"{oid}\n" for oid in missing_objects(tree, base)), end="")
                return 0
            problems = check(tree, base, options.fix)
            for problem in problems[:200]:
                print(_printable(problem))
            if len(problems) > 200:
                print(f"... and {len(problems) - 200} more")
            print(f"{len(problems)} problems in the graph's data files ({time.monotonic() - started:.1f} s)",
                  file=sys.stderr)
            return 1 if problems else 0
        if options.command == "new":
            if options.kind == "links":
                path = new_link(options.page)
            elif options.kind == "taxonomy":
                path = new_placement(options.module, options.to, options.title, options.folder, options.replace)
            else:
                path = new_reference(Path(options.file).read_text(encoding="utf-8") if options.file
                                     else sys.stdin.read())
            print(path)
        elif options.command == "export":
            for path in export(tree_of(options.rev), options.out, options.legacy):
                print(path)
        elif options.command == "split":
            print("split: " + ", ".join(f"{step} {seconds:.1f} s" for step, seconds in split().items()))
        else:
            print("\n".join(convert(options.base, options.head, options.reverse)) or "nothing to replay")
        return 0
    except LayoutError as error:
        print(f"error: {_printable(str(error))}", file=sys.stderr)
        return 1 if options.command in ("new", "convert", "split") else 2


def _printable(text: str) -> str:
    """*text* with its control characters escaped, so that nothing a file holds can forge a line."""
    return "".join(f"\\x{ord(c):02x}" if (ord(c) < 0x20 and c != "\t") or 0x7f <= ord(c) < 0xa0 else c for c in text)


if __name__ == "__main__":
    sys.exit(main())
