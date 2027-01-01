#!/usr/bin/env python3
"""Regroup a folder of the wiki: move some of its entries into a new folder below it, with everything a move needs.

    python scripts/graph/regroup_folder.py nest FOLDER ENTRY... --title TITLE [--name SLUG] [--description TEXT]
                                                         [--navigation topic|module|transparent]
    python scripts/graph/regroup_folder.py parts FOLDER [--part-titles numbered|ranges]
    python scripts/graph/regroup_folder.py by-module FOLDER
    python scripts/graph/regroup_folder.py place FOLDER --plan PLAN [--held IDS]
    common options: --dry-run | --plan-only, --slug SLUG, --base REVISION, --skip-checks, --whole-vault,
                    --claims DIR_OR_URL, --allow-claimed, --keep-scratch

FOLDER is a folder below graph/roadmap/, given from the repository's root (`graph/roadmap/A/b`) or from the
roadmap (`A/b`); an ENTRY is one of its pages (`x.md`) or subfolders (`x` or `x/`).

The primitive moves entries of FOLDER into a new folder G inside it (docs/graph/rules.md, "Moving a page"):

- it writes G/README.md, titled, and G's row, a file of its own named by a fresh article id (sync_wiki.new_article_id,
  graph/links/<id[3:5]>/<id>.json, scripts/graph/fragments.py), with, when the mode gives one,
  `extensions["org.autoform"]["navigation"]`;
- it moves each entry into G with `autoform move`, one entry at a time, so that every link and annotation naming it is
  rewritten and its `article_id` kept; a folder entry moves whole;
- it checks that each moved page's and folder page's row names its new path, keeping its id and its file, and rewrites
  a subject `autoform move` left (it rewrites them itself at the pinned Autoform, in place);
- it writes the move ledger's rows, one per moved page and per moved folder, every page and folder inside a moved
  folder included, as docs/graph/cards.md "Move ledger" asks (a folder row moves the folder alone), but, for nest, none
  for a page or folder page the branch added: one that neither main has (the newest commit of origin/main that the
  branch holds; nest refuses without origin/main or a merge base with it) nor a fragment of the branch moved in, so
  that it never had an old address; in a new fragment made
  as `card_moves.py new-moves SLUG` makes one, or, with --fragment NAME, added to that fragment of the branch, which
  BASE (origin/main by default, as `card_moves.py new-moves`) and every remote's main branch must lack: `<remote>/main`
  for every remote the checkout knows, whatever BASE says (a pull request's own pushed topic branch is no
  publication); a remote without a main branch makes adding to a fragment refuse, and so does a fragment that a line
  of history the branch merged in has: main's, merged while origin/main lags (fetch origin/main first), or one that
  `git pull` merged from the branch's pushed copy or a co-author's branch (rebase onto it instead, `git pull
  --rebase`). One fragment holds a pull request's rows (docs/graph/rules.md), so a run without --fragment refuses
  while the branch already has a fragment BASE lacks (one that a main branch or an operation in progress brought in
  excepted); the choice is made again just before the fragment is written;
- it takes the moved entries off FOLDER's own list, listing G there in place of the first of them, and lists them on
  G's page in the order FOLDER listed them, each item as FOLDER wrote it but for its link; an entry FOLDER does not
  list comes after them, by name, titled by its page's heading; a section of FOLDER's page that this leaves empty
  loses its heading, as the sync drops an empty section (sync_wiki.without_empty_headings);
- when FOLDER is a field or a subfield of the taxonomy, G is a new subfield: nest adds it to FOLDER's subfields in
  the taxonomy's core, graph/taxonomy.json, with --description as its description (a subfield may hold subfields of
  its own, at any depth), and gives the subfield as their place to the placements of FOLDER, each a file
  graph/taxonomy/<module>.json, that place a page it moves (found from the module of
  the declaration the page's row credits) or name a topic folder it moves, and to every placement of FOLDER sharing
  their titles, so that the generator and the sync place those modules there; a placement places every page of its
  modules, so a nest that would move one while FOLDER keeps a page it places is refused, naming those pages: nest
  them too;
- after it writes, it runs `card_moves.py check --base BASE`, `fragments.py check` and `autoform check graph
  --lean-root .` (the latter as CI runs it) and reports them, unless --skip-checks; the ledger
  check compares with the newest commit of origin/main the branch holds instead of BASE when BASE is older, as CI
  compares a pull request with main.

The modes choose the entries and G:

- nest: the ENTRY list, into a folder named --name (default: the slug of --title), with no navigation flag unless
  --navigation gives one.
- parts: every entry of FOLDER, split as generate_wiki.chunk lays out a folder of more than MAX_CHILDREN (20) entries:
  parts `part-NN/` of 20 in FOLDER's order, nested when there would be more than 20 of them, each with navigation
  `transparent`, titled "Part N of M" or, for a folder whose row has navigation `module` (as generate_wiki chunks a
  module page, with ranges), "<first> to <last>"; --part-titles overrides that. FOLDER's own list becomes one section
  per part, its heading linking the part and listing a copy of the part's list, as generate_wiki renders a folder of
  transparent parts and sync_wiki refreshes it (with_part_lists).
- by-module: the pages of FOLDER that credit a declaration of this project, one new folder per Lean module holding at
  least two of them, named as generate_wiki names a module page (the module docstring's heading if it makes a title,
  else the humanized module name, slugged), with navigation `module`, and split into parts named by ranges when it
  holds more than MAX_MODULE_CHILDREN (120), as generate_wiki.module_page splits one; a module with one page keeps it
  in FOLDER, as generate_wiki.module_pieces does, and so do subfolders, planned pages and Mathlib-credited pages. The
  module of a page is that of the declaration its row credits (sync_wiki.annotation_key), found by Autoform's Lean
  source index.
- place: topics of FOLDER, a subject's not-yet-classified folder, each into a field or subfield of the subject, as a
  reviewed plan says: PLAN is JSON Lines, a topic a line, `{"topic": "<FOLDER>[/part-N]/<name>[.md]", "to":
  "<Subject>/<field>[/<subfield>...]", "title": TITLE}`, with `"folder"` for its name there (its name now by
  default), `"reason"` (reported) and `"held_ok": true` for a line that moves a page whose article id IDS lists (the
  live holds, an id a line). A topic, a folder or a page, goes to `<to>/<name>`, in the last part of `<to>` when that
  is split into parts; each module one of its pages credits (as by-module finds it) gets the placement `{"to",
  "title"}`, a file graph/taxonomy/<module>.json, with `"folder"` when the topic's folder is not the title's slug, so
  that the generator and the sync place the module there (generate_wiki.topic_folders). A part of FOLDER, and FOLDER
  itself, that the moves empty is reported, to go with its folder page and row (docs/graph/cards.md, an emptied plain
  folder).
  A line that says `"across": true` moves its topic into a field or subfield of another subject: the moves, pages,
  rows and placements are as for any line, each row of what it moves keeping its own file, whose subject `autoform
  move` rewrites; the plan reports each such line, its two subjects and its held pages.
  FOLDER may also be a field or a subfield, for topics placed there already (a subfield of FOLDER is no topic, and is
  refused): a module the taxonomy places in FOLDER keeps its placement, which goes with its topic, given the line's
  `to` and title (and the topic's folder name when it is not the title's slug), and so does every placement of FOLDER
  of the same title, which the generator lists as the same topic; a placement whose modules' pages do not all go with
  one line, a module the taxonomy places elsewhere, and a placement of the same title whose pages stay are refused. A
  placement that also places pages outside FOLDER (a directory's, or a module's with pages in other folders), which
  every row is read for, is refused too, unless they go with the same line. A field or subfield is never
  removed, emptied or not.
  A line that says `"join": true` moves its topic inside the topic of its title already placed in `to` (the folder its
  placements name, else its title's slug, right in `to`), as one more of that topic's modules: the topic keeps its
  name and heading there and is listed on that topic's page, and its modules take that topic's placement (its field,
  title and folder key). It is refused when no such topic is placed in `to` or its folder page is missing, and when
  it names a "folder".
  It refuses a topic outside FOLDER or its parts, or a part; a `to` that is no field or subfield of FOLDER's subject in
  the taxonomy, or, on a line that says `"across": true`, of another subject's (a move to another subject must say
  so); a destination that exists or that the
  ledger records as left; two lines with one topic, destination, or title in one `to`, or a title a placement of `to`
  has already, which the generator would merge; a module the taxonomy places already, of no library of this project,
  whose pages go to two places or stay in FOLDER; and a line that moves a held page without `"held_ok": true`. With
  the plan, it prints, for each line, the pages and folders it moves, the placements it adds, the held pages it moves
  and the size of the folder it goes into, warned about past 24 entries. Its moves run as the other modes' do, in one
  narrowed copy for all of them; then each topic folder's page takes its title, each page that listed a topic loses
  its item (and a section that this empties its heading), each emptied part and an emptied FOLDER go with their rows
  (FOLDER's item on its subject's page too), and each topic is listed on the page of the folder it went into, as the
  sync lists a new page (sync_wiki.add_to_listing), the copy of a part's list following (sync_wiki.with_part_lists).
  After the apply, each moved page's and folder page's row, in its own file, must name its new path, with its id.

--dry-run writes nothing in the checkout: it prints the new folders, each move and the ledger rows, and runs every
`autoform move` in a scratch copy, so that a move Autoform refuses shows; --plan-only prints the plan alone. Both run
the planning checks an apply runs first: what `autoform move` would refuse for what the moves carry (a symbolic link
in a moved folder, say), the fragment's slug, and where the ledger rows can go against BASE.

`autoform move` reads and rewrites the whole vault on every move, which takes minutes on the full wiki. So each move
runs in a scratch copy of the vault narrowed to what the moves can touch, chosen with Autoform's own readers for all
the moves at once (autoform_cli.move): FOLDER with all it holds; what the moves carry, the implementation notes named
by a moved article's node id and the annotation folders mirroring a moved folder, and what is at their destinations;
every page and read-back card one of whose links `autoform move` would retarget, keep stale or warn about, a link to a
carried note included (move._pages, move._cards, move._retargeter, which read a destination percent-decoded, with its
escapes and in any relative spelling); every annotation row it would rebase (move._rebaser) and the page of each; the
roadmap's root page and the folder pages above what the copy holds, the sources, `graph/atlas.json`, and a one-line
page for each page those pages link to.
The files Autoform writes there, the rows' own files among them, are copied back whole, each over a file that must
still read as it was copied. Each move checks the claims as `autoform move` does, in claims-public.json.gz
(--claims, --allow-claimed). --whole-vault moves in the checkout itself instead, for a small checkout or
to compare: each move as `autoform move` makes it (autoform_cli.move.plan_move, then apply_move), in this process, so
that the files it writes are known before it writes them. A dry run with --whole-vault simulates the moves in the
narrowed copy, after the same planning checks, as a dry run without it does.

Nothing is written in the checkout until every move has passed in the copy and card_moves.py new-moves would start
the fragment against BASE, and a file the copy made is never written over one the checkout has. Every file the apply
writes in the checkout is written whole or not at all (a temporary file on its file system, synced, then
os.replace; for scripts/card-moves.d, staged in scripts/, so that no partial file ever sits among the fragments), and
before each write the journal keeps the bytes the file had and records what the write may leave in it (for a move,
the plan's bytes, recorded before apply_move runs). An apply that stops part way, by an error, a short write, a
refusal or an interrupt at any point (Ctrl-C, SIGTERM or SIGHUP, unless the signal is ignored when the run starts, as
SIGHUP is under nohup; not kill -9 or a crash, which nothing catches),
puts back each of those files that holds what this run may have left in it,
and nothing else: a file someone else changed during the run is left as it is and named, and a file this run never
wrote is never touched; it says every file is back only once it has checked each one has its bytes from before.
A final check
that runs and fails leaves the regroup in place for its report, with exit status 1. With --whole-vault, each file a
move's plan changes is kept before apply_move writes it, which writes
only the plan's changes and each only while it has the bytes the plan read; a file changed between the plan and the
journal is refused before the move writes anything. The ledger fragment's path is in the journal before the fragment
is made. After the moves, the pages and rows are read again with Autoform's readers: one that still names what moved
by its old path, written after the moves read it, undoes the apply. Read-back cards are not read then: `autoform move`
never rewrites them, and warns that they keep their bytes, which the run reports.

Refusals write nothing: a FOLDER split into parts already, or that is a card, a subject or the roadmap's root, or
whose folder page is not simple (sync_wiki.simple_page); an entry that does not exist, a page or folder without an
article id, or G or a new address that exists or that the move ledger records as left (sync_wiki.retired_addresses);
for nest, a FOLDER that is the not-yet-classified field, where the taxonomy has no level for G, and at a field or
subfield, an entry that is a subfield, a G named as a topic the taxonomy places there, a nest that would split a
placement, or a taxonomy core that is not UTF-8 with line feeds alone (fragments.decode: a carriage return in it,
say), which the graph's data check refuses too; for parts, a folder of at most 20 entries, or a module folder of at
most 120, which generate_wiki leaves whole, or a folder page whose own list holds other lines among its items, which
the part sections would drop; for by-module, a FOLDER that is no topic folder, whose pages come from fewer than two
modules, or whose pages give no module two of them; an empty or multi-line --title; a file of the taxonomy
(graph/taxonomy.json, graph/taxonomy/) or of the links (graph/links/) that is not a regular file or folder (a
symbolic link, say), which a regroup would read or write through, or the legacy layout of either
(scripts/graph/fragments.py), which it no longer writes; for the runs that make the narrowed copy (a dry run, and an
apply without --whole-vault), a file or folder the copy takes that is a symbolic link or is reached through one (a
linked folder of implementation notes, say, an empty one included), which the copy never follows; a BASE the branch
does not contain (merge it first, or pass a --base the branch contains), one against which card_moves.py new-moves
would refuse to start the fragment, a branch that already has a fragment beside it and no --fragment, a --fragment
that is published, that is not the branch's, or that a line of history the branch merged in has (merged_in), or a
commit or tree of the ledger Git cannot read (an origin/main or other main branch that exists but cannot be read
included); and a merge, cherry-pick, revert or rebase in progress in the checkout. A folder that still holds more
than 24 entries once regrouped, or more than 120 for a folder whose navigation is `module`, is warned about.
"""

from __future__ import annotations

import argparse
import contextlib
import json
import os
import re
import secrets
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath
from urllib.parse import unquote, urlsplit

if __package__:
    from . import card_moves
    from . import fragments
    from . import generate_wiki as wiki
    from . import graph_folder
    from . import sync_wiki as sync
else:
    import card_moves
    import fragments
    import generate_wiki as wiki
    import graph_folder
    import sync_wiki as sync

NAVIGATIONS = ("topic", "module", "transparent")
LINK = re.compile(r"\]\(([^()\s]+)\)")
# The first subject's uri of a links row as the sync and Autoform write one, read without parsing the row.
SUBJECT_URI = re.compile(r'^\{"subject": \[\{"type": "generic", "uri": "([^"\\]*)"\}')


class Refused(Exception):
    """A reason the regroup writes nothing."""


# The plan ----------------------------------------------------------------------------------------------------------


@dataclass
class Entry:
    """An entry of the folder that moves: a page `x.md` or a subfolder `x`."""

    name: str
    folder: bool
    title: str
    #: Its item on the folder page, as written, or None when the folder page does not list it.
    item: str | None = None
    #: The new folder it moves to, below the roadmap.
    at: str = ""

    @property
    def page(self) -> str:
        return f"{self.name}/README.md" if self.folder else self.name


@dataclass
class Group:
    """A new folder: its path below the roadmap, its title, navigation and prose, and its children in order."""

    path: str
    title: str
    navigation: str | None
    children: list = field(default_factory=list)
    description: str = ""

    @property
    def slug(self) -> str:
        return PurePosixPath(self.path).name


@dataclass
class Plan:
    mode: str
    folder: str
    base: str
    groups: list[Group]
    #: Each `autoform move`, old and new path below the roadmap, in order.
    moves: list[tuple[str, str]]
    #: The ledger rows, in order.
    ledger: list[dict]
    #: The folder page's new text, and each new folder's page, by path below the roadmap.
    pages: dict[str, str]
    #: The rows of the new folder pages, their ids to give.
    rows: list[dict]
    #: Each page and folder page that moves, old path below the roadmap, new path and article id.
    moved: list[tuple[str, str, str]]
    #: The taxonomy's core's new text (graph/taxonomy.json), or None.
    taxonomy: str | None = None
    notes: list[str] = field(default_factory=list)
    source: Folder | None = None
    #: The core's text the new text was made from: the file must still read so when it is written.
    taxonomy_base: str | None = None
    #: The placements it writes, by module (graph/taxonomy/<module>.json): the bytes the plan read (None for a new
    #: one), which the file must still hold when it is written, and its new value.
    placements: dict[str, tuple[bytes | None, dict]] = field(default_factory=dict)
    #: The commits whose fragments came from elsewhere, besides BASE's (published_commits).
    published: Sources | None = None
    #: For place: each plan line, as planned (see Placing).
    placings: list[Placing] = field(default_factory=list)
    #: For place: the folders below the roadmap that its moves empty, which go with their folder pages and rows.
    emptied: list[str] = field(default_factory=list)
    #: For place: the report of what each plan line does, printed with the plan.
    report: list[str] = field(default_factory=list)
    #: For place: the folder pages it edits or removes outside what the moves carry, below the roadmap, with their bytes
    #: as the plan read them, which the scratch copy must hold too.
    page_bytes: dict[str, bytes] = field(default_factory=dict)
    #: For place: the article ids of the rows of the folder pages it removes.
    drop_rows: list[str] = field(default_factory=list)


@dataclass
class Placing:
    """A line of a place plan: a topic of the not-yet-classified folder, the field or subfield it goes to, under what
    title and folder name, and what it carries."""

    number: int
    #: The topic below the roadmap: a folder (FOLDER/name or FOLDER/part-N/name) or a page (the same, with `.md`).
    topic: str
    to: str
    title: str
    #: Its name where it goes: the folder's, or the page's without `.md`.
    name: str
    folder: bool
    #: The folder it goes into: `to`, or the last part of `to` when `to` is split into parts.
    at: str
    reason: str
    held_ok: bool
    #: The placements it adds, by module, and the held ids among the articles it moves.
    places: dict[str, dict] = field(default_factory=dict)
    held: list[str] = field(default_factory=list)
    pages: int = 0
    folders: int = 0
    #: For a line that says `"across": true`: the subject it goes to.
    across: str | None = None
    #: Out of a field or subfield: the placements of the folder that go with it, by key, as they will read.
    repointed: dict[str, dict] = field(default_factory=dict)
    #: For a line that says `"join": true`: the folder of the topic it goes inside, and that topic's folder key, if
    #: its placements name one (topic_folders).
    joins: str | None = None
    join_folder: str | None = None

    @property
    def page(self) -> str:
        """The topic's own page below the roadmap: its folder page or the page itself."""
        return f"{self.topic}/README.md" if self.folder else self.topic

    @property
    def new(self) -> str:
        """Its own page's new path below the roadmap."""
        return f"{self.at}/{self.name}/README.md" if self.folder else f"{self.at}/{self.name}.md"


def roadmap_id(given: str) -> str:
    """A folder argument as a path below the roadmap, with forward slashes."""
    text = given.strip().rstrip("/")
    for prefix in (f"{wiki.ROADMAP.as_posix()}/", "graph/roadmap/", "blueprint/roadmap/", "roadmap/"):
        if text.startswith(prefix):
            text = text[len(prefix):]
            break
    return PurePosixPath(text).as_posix()


def under(path: str) -> Path:
    return wiki.ROADMAP / path


def joined(*parts: str) -> str:
    return "/".join(part for part in parts if part)


def unescaped(title: str) -> str:
    return title.replace("\\[", "[").replace("\\]", "]")


def heading_of(page: Path) -> str | None:
    try:
        _, body = sync.split_frontmatter(page.read_text(encoding="utf-8"))
    except (OSError, UnicodeError):
        return None
    return sync.page_heading(body)


def row_files() -> dict[str, bytes]:
    """The bytes of each row's own file in the checkout, by its path below the vault: `links/<id[3:5]>/<id>.json`
    (scripts/graph/fragments.py)."""
    tree, folder = sync.links_tree()
    paths = sorted(path for path, kind in tree.entries(f"{folder}/links").items()
                   if kind == "file" and fragments.link_id(path, folder))
    return {path[len(folder) + 1:]: data for path, data in tree.read(paths).items()}


def folder_rows(folder: str, files: dict[str, bytes] | None = None) -> dict[str, dict]:
    """The rows, in the legacy form (fragments.decode_link), about the pages in *folder* and below (every page for ""),
    by page below the roadmap: of *files*, rows' own files by path (row_files), the checkout's by default. Only a row
    whose text names the folder is read; one that cannot be is left to fragments.py check."""
    marker = f"roadmap/{folder}/" if folder else "roadmap/"
    found: dict[str, dict] = {}
    for data in (row_files() if files is None else files).values():
        if marker in unquote(data.decode("utf-8", "replace")):
            try:
                row = fragments.decode_link(data, strict=True)
            except ValueError:
                continue
            if (page := sync.page_key(row)).startswith(marker.removeprefix("roadmap/")):
                found[page] = row
    return found


def taken_ids() -> set[str]:
    """Every article id a row's file is named by or the move ledger names, which no new row takes."""
    tree, folder = sync.links_tree()
    taken = {article for path in tree.entries(f"{folder}/links") if (article := fragments.link_id(path, folder))}
    try:
        files, _ = card_moves.read_ledger(wiki.ROOT / "scripts")
        for _, _, line in card_moves.ledger_rows(files):
            taken.update(sync.ARTICLE_ID.findall(line))
    except FileNotFoundError:
        pass
    return taken


def level(folder: str, taxonomy: dict) -> str:
    """What *folder* is in the taxonomy's hierarchy: "subject", "field", "unplaced" (a subject's not-yet-classified
    folder), "subfield" (at any depth), or "topic" for a topic folder or any folder below one."""
    parts = folder.split("/")
    subject = taxonomy["subjects"].get(parts[0])
    if len(parts) == 1:
        return "subject"
    if subject is None:
        return "topic"
    if parts[1:] == [wiki.UNPLACED["slug"]]:
        return "unplaced"
    if "/".join(parts[1:]) in {path for path, _ in wiki.taxonomy_folders(subject["fields"])}:
        return "field" if len(parts) == 2 else "subfield"
    return "topic"


@dataclass
class Folder:
    """What the regroup reads of the folder: its page, split into frontmatter and body, its entries on disk, its own
    list's items and the rows of everything in it."""

    path: str
    head: str
    body: str
    entries: dict[str, bool]
    items: list[tuple[int, str, re.Match]]
    rows: dict[str, dict]
    #: The page's bytes as read: the version its edit (edited_body, by line numbers) is made from.
    page: bytes = b""

    def entry(self, name: str) -> Entry:
        folder = self.entries[name]
        page = f"{name}/README.md" if folder else name
        found = next(((number, match) for number, href, match in self.items if href == page), None)
        # The item as written: sync_wiki.simple_item matches a copy whose code spans are masked, of the same length.
        line = self.body.split("\n")[found[0]] if found else None
        title = heading_of(under(self.path) / page) or (
            unescaped(line[found[1].start(1):found[1].end(1)]) if found else name.removesuffix(".md"))
        return Entry(name, folder, title, line)

    def ordered(self, names: list[str]) -> list[Entry]:
        """*names* as entries: those the folder page lists in its order, then the others by name."""
        listed = [href.removesuffix("/README.md") for _, href, _ in self.items]
        order = {name: number for number, name in enumerate(listed)}
        return [self.entry(name) for name in sorted(names, key=lambda name: (order.get(name, len(order)), name))]


def read_folder(folder: str, taxonomy: dict) -> Folder:
    readme = under(folder) / "README.md"
    if not folder or folder == ".":
        raise Refused("the roadmap's root is no folder to regroup")
    if not readme.is_file():
        raise Refused(f"{folder}: no folder page (README.md) there")
    if level(folder, taxonomy) == "subject":
        raise Refused(f"{folder}: a subject holds only its fields; the taxonomy, not this script, regroups them")
    if any(sync.PART.fullmatch(name) for name in folder.split("/")):
        raise Refused(f"{folder}: a part of a folder; regroup the folder it splits")
    page = readme.read_bytes()
    text = page.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")
    fields, body = sync.split_frontmatter(text)
    head = text[: len(text) - len(body)]
    entries: dict[str, bool] = {}
    for name in sorted(os.listdir(under(folder))):
        path = under(folder) / name
        if name.startswith(".") or name == "README.md" or path.is_symlink():
            continue
        if path.is_dir() and (path / "README.md").is_file():
            entries[name] = True
        elif path.is_file() and name.endswith(".md"):
            entries[name] = False
    if parts := sorted(name for name in entries if sync.PART.fullmatch(name)):
        raise Refused(f"{folder}: split into parts already ({', '.join(parts)}); regroup the entries of its parts, "
                      "or flatten it first")
    if not sync.simple_page(body.rstrip("\n"), code=True):
        raise Refused(f"{folder}/README.md: not a simple folder page (sync_wiki.simple_page); edit its list by hand")
    lines = body.split("\n")
    items = []
    for number in sorted(sync.own_list(lines)):
        match = sync.simple_item(lines[number], code=True)
        if match and sync.destination(match.group(2)) == "child":
            items.append((number, match.group(2), match))
    rows = folder_rows(folder)
    own = rows.get(f"{folder}/README.md")
    if own and isinstance(own.get("extensions", {}).get(sync.OWN), dict) and "card" in own["extensions"][sync.OWN]:
        raise Refused(f"{folder}: a card, whose statements its editors list; regroup it by hand")
    return Folder(folder, head, body, entries, items, rows, page)


def shared_files_problem() -> str | None:
    """Why the files every regroup may read and write cannot be: those of the links folder (graph/links/, a row's own
    file a row) and of the taxonomy (its core, graph/taxonomy.json, and graph/taxonomy/, a placement's own file a
    module), each judged on the entry itself (os.lstat), must be regular files and folders, and in the fragment layout
    (scripts/graph/fragments.py), the one this writes. A symbolic link would be read or written through."""
    tree, folder = sync.links_tree()
    try:
        layouts = {"links": fragments.links_layout(tree, folder), "taxonomy": fragments.taxonomy_layout(tree, folder)}
    except fragments.LayoutError as error:
        return str(error)
    if old := sorted(kind for kind, layout in layouts.items() if layout == "legacy"):
        return (f"the {' and the '.join(old)} of this checkout are in the layout from before the cutover, which this "
                "no longer writes: each row and placement is a file of its own (scripts/graph/fragments.py)")
    core = f"{folder}/taxonomy.json"
    expected = {f"{folder}/links": ("folder",), f"{folder}/taxonomy": ("folder",), core: ("file",)}
    entries = {path: tree.kind(path) for path in expected}
    for top in (f"{folder}/links", f"{folder}/taxonomy"):
        entries.update(tree.entries(top))
    for path, kind in sorted(entries.items()):
        if kind is not None and kind not in (wanted := expected.get(path, ("file", "folder"))):
            return (f"{path}: not a regular {' or '.join(wanted)} (a symbolic link, say), which this would read or "
                    "write through; make it one first")
    return None


def navigation_of(folder: Folder) -> str | None:
    own = folder.rows.get(f"{folder.path}/README.md")
    extensions = own.get("extensions") if own else None
    value = extensions.get(sync.NAMESPACE, {}).get("navigation") if isinstance(extensions, dict) else None
    return value if isinstance(value, str) else None


# Pages ---------------------------------------------------------------------------------------------------------------


def item_line(child, at: str) -> str:
    """The list item for *child* on the page of the folder *at*: an entry's item as the folder wrote it, with the link
    made relative to *at*, or a new one; a new folder's item."""
    if isinstance(child, Group):
        return f"- [{wiki.link_text(child.title)}]({child.path[len(at) + 1:]}/README.md)"
    href = child.at[len(at) + 1:] if child.at != at else ""
    href = joined(href, child.page)
    if child.item is None:
        return f"- [{wiki.link_text(child.title)}]({href})"
    match = sync.simple_item(child.item, code=True)
    return child.item[: match.start(2)] + href + child.item[match.end(2):]


def list_lines(children: list, at: str, level: str) -> list[str]:
    """A folder page's list for *children*, from the folder *at*: as generate_wiki.render_container writes it, one
    section per part when every child is a transparent part, each heading linking the part and followed by a copy of
    its list; else one item per child, in their order."""
    if children and all(isinstance(child, Group) and child.navigation == "transparent" for child in children):
        lines: list[str] = []
        for part in children:
            heading = f"[{wiki.link_text(part.title)}]({part.path[len(at) + 1:]}/README.md)"
            lines += [f"{level} {heading}", "", *(item_line(child, at) for child in part.children), ""]
        return lines[:-1]
    return [item_line(child, at) for child in children]


def group_page(group: Group) -> str:
    lines = [f"# {group.title}", ""]
    if group.description:
        lines += [group.description, ""]
    lines += list_lines(group.children, group.path, "##")
    return "\n".join(lines) + "\n"


def edited_body(folder: Folder, body: str, groups: list[Group], parts: bool) -> str:
    """The folder page's *body*, as written or as `autoform move` left it, with the moved entries' items taken off
    its own list and the new folders listed: for parts, the whole own list replaced by the part sections; else each
    new folder's item in place of the first item of an entry it receives, or at the end of the own list when the page
    lists none of them. `autoform move` rewrites links in place, so the items are found on the lines the page had."""
    lines = body.rstrip("\n").split("\n")
    tail = body[len(body.rstrip("\n")):]
    if len(lines) != len(folder.body.rstrip("\n").split("\n")):
        raise Refused(f"{folder.path}/README.md: autoform move changed its lines, not only its links")
    items = folder.items
    if parts:
        own = [number for number, _, _ in items]
        if own:
            first, last = own[0], own[-1]
            between = [row for number, row in enumerate(lines[first:last + 1], first) if row.strip()
                       and number not in set(own)]
            if between:
                raise Refused(f"{folder.path}/README.md: its own list holds other lines among its items ({between[0][:80]!r}), "
                              "which the part sections would drop; move them out of the list first")
            headings = [row for row in lines[:first] if sync.HEADING.match(row)]
            depth = len(re.match(" *(#+)", headings[-1]).group(1)) + 1 if headings else 2
        else:
            first = last = None
            depth = 2
        block = list_lines(groups, folder.path, "#" * min(depth, 6))
        if first is None:
            body = lines + ([""] if lines[-1].strip() else []) + block
        else:
            body = lines[:first] + block + lines[last + 1:]
        return "\n".join(body) + (tail or "\n")
    out = list(lines)
    appended: list[str] = []
    for group in groups:
        hrefs = {child.page for _, child in leaves(group)}
        mine = [number for number, href, _ in items if href in hrefs]
        if mine:
            out[mine[0]] = item_line(group, folder.path)
            for number in mine[1:]:
                out[number] = None
        else:
            appended.append(item_line(group, folder.path))
    kept: list[str] = []
    for number, row in enumerate(out):
        if row is not None:
            kept.append(row)
        elif kept and not kept[-1].strip() and (number + 1 >= len(out) or not (out[number + 1] or "x").strip()):
            # A blank line on either side of a removed item, or before one that ended the page, would be left over.
            kept.pop()
    if appended:
        own = [number for number, row in enumerate(kept) if sync.own_page(row)]
        at = own[-1] + 1 if own else len(kept)
        kept[at:at] = appended if own else ([""] if kept and kept[-1].strip() else []) + appended
    kept = without_emptied_headings(lines, kept)
    while kept and not kept[-1].strip():
        kept.pop()
    return "\n".join(kept) + (tail or "\n")


def section_text(rows: list[str], at: int) -> bool:
    """Whether the section the heading at *at* opens holds a line that is not blank, up to the next heading of its level
    or above: exactly the test of sync_wiki.without_empty_headings."""
    level = len(re.match(r"(#{2,6}) ", rows[at]).group(1))
    for row in rows[at + 1:]:
        if re.match(rf"#{{1,{level}}} ", row):
            return False
        if row.strip():
            return True
    return False


def without_emptied_headings(before: list[str], after: list[str]) -> list[str]:
    """*after*, the folder page's lines once edited, without each heading whose section the edit emptied (one that held
    a line in *before* and holds none now) and its blank lines, as the sync's folder_page drops an empty section
    (sync_wiki.without_empty_headings, whose heading and section rules these are). Dropping a subsection's heading can
    empty its parent's section, so this repeats until nothing changes: the result is a fixed point of the sync's rule
    for every section the edit emptied, nested ones included. The edit changes list items alone, so the headings are
    the same, in order."""
    while True:
        headings = [number for number, row in enumerate(before) if re.match(r"(#{2,6}) ", row)]
        now = [number for number, row in enumerate(after) if re.match(r"(#{2,6}) ", row)]
        if len(headings) != len(now):
            return after
        emptied = {(was, at) for was, at in zip(headings, now)
                   if section_text(before, was) and not section_text(after, at)}
        if not emptied:
            return after
        drop_after = {at for _, at in emptied}
        kept: list[str] = []
        dropping = False
        for number, row in enumerate(after):
            if number in drop_after:
                dropping = True
                continue
            if dropping and not row.strip():
                continue
            dropping = False
            kept.append(row)
        drop_before = {was for was, _ in emptied}
        before = [row for number, row in enumerate(before) if number not in drop_before]
        after = kept


# Planning ------------------------------------------------------------------------------------------------------------


def walk_moved(old: str, new: str, folder: bool, rows: dict[str, dict]) -> list[tuple[str, str, str, str]]:
    """Each page and folder that moves with an entry, the entry first, then what it holds, folder by folder:
    (kind, old path, new path, article id), paths below the roadmap; kind "page" or "folder"."""
    def article(page: str) -> str:
        row = rows.get(page)
        if row is None:
            raise Refused(f"{page}: no row, so its move has no ledger row; give it one first (python3 -I "
                          f"scripts/graph/fragments.py new links {fragments.GRAPH}/roadmap/{page})")
        article_id = row.get("id")
        if not (isinstance(article_id, str) and sync.ARTICLE_ID.fullmatch(article_id)):
            raise Refused(f"{page}: its row has no article id, so its move has no ledger row; fix its file as "
                          "`python3 -I scripts/graph/fragments.py check` says")
        return article_id

    if not folder:
        return [("page", old, new, article(old))]
    return [("folder", old, new, article(f"{old}/README.md")), *walk_inside(old, new, article)]


def walk_inside(old: str, new: str, article) -> list[tuple[str, str, str, str]]:
    """What the folder *old* holds that moves to *new* with it, folder by folder: its pages, then its subfolders in
    turn; a folder with no folder page is no article, so what it holds is walked as if the folder above held it."""
    found = []
    base = under(old)
    for name in sorted(os.listdir(base)):
        path = base / name
        if name.startswith(".") or name == "README.md" or path.is_symlink():
            continue
        if path.is_dir():
            if (path / "README.md").is_file():
                found += [("folder", f"{old}/{name}", f"{new}/{name}", article(f"{old}/{name}/README.md")),
                          *walk_inside(f"{old}/{name}", f"{new}/{name}", article)]
            else:
                found += walk_inside(f"{old}/{name}", f"{new}/{name}", article)
        elif name.endswith(".md"):
            found.append(("page", f"{old}/{name}", f"{new}/{name}", article(f"{old}/{name}")))
    return found


def ledger_path(path: str, kind: str) -> str:
    """A path below the roadmap as the ledger names it: an Autoform id, without `.md`, a folder by its folder."""
    if kind == "folder":
        return path.removesuffix("/README.md")
    return path.removesuffix(".md")


def assign(group: Group, entries: list) -> None:
    """Paths for the entries and parts under *group*, as their positions give them."""
    for child in entries:
        if isinstance(child, Group):
            child.path = f"{group.path}/{child.slug}"
            assign(child, child.children)
        else:
            child.at = group.path


def groups_from_chunk(container, at: str) -> list[Group]:
    """generate_wiki.chunk's parts, as new folders below *at*."""
    groups = []
    for part in container.children:
        if isinstance(part, wiki.Container):
            group = Group(f"{at}/{part.slug}", part.title, "transparent")
            group.children = groups_from_chunk(part, group.path) if all(
                isinstance(child, wiki.Container) for child in part.children) else list(part.children)
            groups.append(group)
    return groups


def plan(mode: str, folder_path: str, options: argparse.Namespace) -> Plan:
    if problem := shared_files_problem():
        raise Refused(problem)
    if mode == "place":
        return place_plan(folder_path, options)
    taxonomy = wiki.load_taxonomy()
    folder = read_folder(folder_path, taxonomy)
    kind = level(folder_path, taxonomy)
    notes: list[str] = []
    taxonomy_text = taxonomy_base = None
    placements: dict[str, tuple[bytes | None, dict]] = {}
    if mode == "nest":
        names = []
        for given in options.entries:
            name = given.rstrip("/")
            if name.endswith("/README.md"):
                name = name.removesuffix("/README.md")
            if name not in folder.entries:
                raise Refused(f"{folder_path}/{name}: no page or folder page there")
            if name in names:
                raise Refused(f"{name}: named twice")
            names.append(name)
        if not names:
            raise Refused("nest needs at least one entry")
        if not options.title.strip() or "\n" in options.title or "\r" in options.title:
            raise Refused("--title: the new folder's title, on one line, not empty")
        slug = options.name or wiki.slugify(options.title)
        if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", slug) or slug in wiki.RESERVED_SLUGS or sync.PART.fullmatch(slug):
            raise Refused(f"{slug}: not a folder name for a new folder (words of lowercase letters and digits joined "
                          "by hyphens, not a part's name)")
        if kind == "unplaced":
            raise Refused(f"{folder_path}: the not-yet-classified field holds topics the taxonomy has not placed, so "
                          "it has no subfield to put them in; place their modules in the taxonomy instead")
        description = options.description or ""
        if kind in ("field", "subfield") and not description:
            notes.append("taxonomy: the new subfield has no description (--description); the generator reads an "
                         "empty one as no prose")
        group = Group(f"{folder_path}/{slug}", options.title, options.navigation, description=description)
        group.children = folder.ordered(names)
        groups = [group]
        if kind in ("field", "subfield"):
            taxonomy_base, taxonomy_text, placements = subfield_taxonomy(folder_path, group, folder, taxonomy, notes)
    elif mode == "parts":
        entries = folder.ordered(list(folder.entries))
        if len(entries) <= wiki.MAX_CHILDREN:
            raise Refused(f"{folder_path}: {len(entries)} entries, which generate_wiki leaves in one folder (it splits "
                          f"only more than {wiki.MAX_CHILDREN})")
        module = navigation_of(folder) == "module"
        if module and len(entries) <= wiki.MAX_MODULE_CHILDREN:
            raise Refused(f"{folder_path}: a module folder (navigation module) of {len(entries)} entries, which "
                          f"generate_wiki splits only past {wiki.MAX_MODULE_CHILDREN} (module_page), as autoform audit "
                          "lets a module hold that many")
        ranges = options.part_titles == "ranges" if options.part_titles else module
        container = wiki.chunk("", "", entries, ranges)
        groups = groups_from_chunk(container, folder_path)
        notes.append(f"parts: {len(entries)} entries in {len(groups)} parts of at most {wiki.MAX_CHILDREN}"
                     + (", nested" if any(isinstance(child, Group) for g in groups for child in g.children) else "")
                     + f", titled {'by ranges' if ranges else 'Part N of M'}"
                     + (" (the folder's row has navigation module, as generate_wiki chunks a module page)"
                        if ranges and not options.part_titles else ""))
    elif mode == "by-module":
        if kind != "topic":
            raise Refused(f"{folder_path}: a {kind} of the taxonomy, whose pages are topics; by-module splits a topic "
                          "folder")
        groups = module_groups(folder, notes)
    else:
        raise Refused(f"unknown mode {mode}")

    for group in groups:
        assign(group, group.children)
    moved_entries = [(child, group) for top in groups for group, child in leaves(top)]
    moves = [(f"{folder_path}/{child.page}", f"{group.path}/{child.page}") for child, group in moved_entries]
    rows = folder.rows
    walked = [step for child, group in moved_entries
              for step in walk_moved(f"{folder_path}/{child.name}", f"{group.path}/{child.name}", child.folder, rows)]
    ledger = [{kind_: ledger_path(old, kind_), "to": ledger_path(new, kind_), "article_id": article_id}
              for kind_, old, new, article_id in walked]
    moved = [(old + ("/README.md" if kind_ == "folder" else ""), new + ("/README.md" if kind_ == "folder" else ""),
              article_id) for kind_, old, new, article_id in walked]

    # Every new address must be free: on disk, and in the ledger, whose addresses lead elsewhere for good.
    retired = sync.retired_addresses()
    new_folders = [group for top in groups for group in all_groups(top)]
    for group in new_folders:
        if os.path.lexists(under(group.path)) or os.path.lexists(under(group.path + ".md")):
            raise Refused(f"{group.path}: exists already")
        if group.path in retired:
            raise Refused(f"{group.path}: the move ledger records that address as left; choose another name")
    for _, new, _ in moved:
        address = ledger_path(new, "folder" if new.endswith("/README.md") else "page")
        if address in retired:
            raise Refused(f"{address}: the move ledger records that address as left, so nothing moves into it")

    pages = {f"{folder_path}/README.md": folder.head + edited_body(folder, folder.body, groups, mode == "parts")}
    for group in new_folders:
        pages[f"{group.path}/README.md"] = group_page(group)
    new_rows = []
    for group in new_folders:
        row: dict = {"subject": [{"type": "generic", "uri": f"../roadmap/{group.path}/README.md"}], "id": None}
        if group.navigation:
            row["extensions"] = {sync.NAMESPACE: {"navigation": group.navigation}}
        new_rows.append(row)
    # A folder still above what `autoform audit` reports once regrouped is warned about: more than 24 entries, or more
    # than 120 for a folder whose navigation is `module` (generate_wiki.MAX_MODULE_CHILDREN), which audit lets hold that
    # many.
    top = {old.removesuffix("/README.md").split("/")[folder_path.count("/") + 1] for old, _ in moves
           if old.startswith(f"{folder_path}/")}
    sizes = {folder_path: (len(folder.entries) - len(top) + sum(
        1 for group in groups if PurePosixPath(group.path).parent.as_posix() == folder_path), navigation_of(folder))}
    sizes.update({group.path: (len(group.children), group.navigation) for group in groups})
    for path, (size, navigation) in sizes.items():
        limit = wiki.MAX_MODULE_CHILDREN if navigation == "module" else LARGE
        if size > limit:
            notes.append(f"warning: {path} holds {size} entries once regrouped, more than {limit} (autoform audit "
                         "reports such a folder); regroup it further")
    unlisted = [child.name for child, _ in moved_entries if child.item is None]
    if unlisted:
        notes.append(f"not listed on {folder_path}/README.md, now listed after the listed ones: {', '.join(unlisted)}")
    return Plan(mode, folder_path, options.base_sha, groups, moves, ledger, pages, new_rows, moved, taxonomy_text,
                notes, folder, taxonomy_base, placements)


# Placing topics of a not-yet-classified folder ----------------------------------------------------------------------

#: The keys a line of a place plan may have; the first three are required.
PLACE_KEYS = ("topic", "to", "title", "folder", "reason", "held_ok", "across", "join")
#: What a plan's title may not hold: the characters Markdown or HTML would read in the heading and the list item it
#: becomes (written there as given, with_title), those graph_batch.parse_place refuses in a `Place:` title included, and
#: `~`, which `~~` makes a strikethrough.
TITLE_UNSAFE = frozenset("<>[]{}|`\\@#*_~")
#: An HTML character reference, which the site shows as the character it names.
TITLE_ENTITY = re.compile(r"&(?:#[0-9]+|#[xX][0-9a-fA-F]+|[A-Za-z][A-Za-z0-9]*);")
#: A math span that opens or closes on a space, which the site shows as typed (graph_batch.SPACED_MATH).
SPACED_MATH = re.compile(r"\$(?:\s[^$]*|[^\s$][^$]*\s)\$(?!\d)")


def title_math_problem(title: str) -> str | None:
    """What keeps the math of a plan's title from showing as the site shows math, or None: a `$` that pairs with no
    other, which fails the site's build, `$$`, and a math span that opens or closes on a space. As graph_batch's
    math_findings finds them on a `Place:` title, for a title that can hold no code span, escape or HTML (TITLE_UNSAFE),
    so that every `$` in it is a delimiter."""
    if "$" not in title:
        return None
    if "$$" in title:
        return "it holds `$$`"
    if title.count("$") % 2:
        return "it holds a math delimiter `$` that pairs with no other"
    # Each span by its own pair of delimiters, left to right: a search over the whole title would read the text between
    # two spans as a third.
    marks = [at for at, character in enumerate(title) if character == "$"]
    for opening, closing in zip(marks[::2], marks[1::2]):
        if SPACED_MATH.fullmatch(title[opening:closing + 1]) and not title[closing + 1:closing + 2].isdigit():
            return "it holds a math span that opens or closes on a space, which the site shows as typed"
    return None


def plan_lines(path: str) -> list[tuple[int, dict]]:
    """The lines of a place plan file, JSON Lines, by line number: each an object of PLACE_KEYS; a blank line is none."""
    try:
        text = Path(path).read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as error:
        raise Refused(f"--plan {path}: cannot be read ({error})") from None
    found = []
    for number, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            continue
        try:
            entry = json.loads(line)
        except ValueError:
            raise Refused(f"--plan {path}:{number}: not a JSON object") from None
        if not isinstance(entry, dict):
            raise Refused(f"--plan {path}:{number}: not a JSON object")
        if unknown := sorted(set(entry) - set(PLACE_KEYS)):
            raise Refused(f"--plan {path}:{number}: unknown keys {', '.join(unknown)} (a line has {', '.join(PLACE_KEYS)})")
        for key in PLACE_KEYS[:3]:
            if not isinstance(entry.get(key), str) or not entry[key].strip():
                raise Refused(f"--plan {path}:{number}: {key!r} must be a non-empty string")
        for key in ("folder", "reason"):
            if key in entry and not isinstance(entry[key], str):
                raise Refused(f"--plan {path}:{number}: {key!r} must be a string")
        if "held_ok" in entry and not isinstance(entry["held_ok"], bool):
            raise Refused(f"--plan {path}:{number}: 'held_ok' must be true or false")
        if "across" in entry and not isinstance(entry["across"], bool):
            raise Refused(f"--plan {path}:{number}: 'across' must be true or false")
        if "join" in entry and not isinstance(entry["join"], bool):
            raise Refused(f"--plan {path}:{number}: 'join' must be true or false")
        if "\n" in entry["title"] or "\r" in entry["title"] or len(entry["title"]) > 200:
            raise Refused(f"--plan {path}:{number}: the title must be one line of at most 200 characters")
        if not entry["title"].isprintable() or TITLE_UNSAFE & set(entry["title"]) or "://" in entry["title"]:
            raise Refused(f"--plan {path}:{number}: the title must be printable, free of addresses and of the "
                          f"characters Markdown or HTML would read in its heading, {''.join(sorted(TITLE_UNSAFE))}")
        if TITLE_ENTITY.search(entry["title"]):
            raise Refused(f"--plan {path}:{number}: the title holds an HTML character reference, which the site would "
                          "show as the character it names; write the character itself")
        if problem := title_math_problem(entry["title"]):
            raise Refused(f"--plan {path}:{number}: the title's math would not show as written: {problem}")
        found.append((number, entry))
    if not found:
        raise Refused(f"--plan {path}: no line to place")
    return found


def held_ids(path: str | None) -> set[str]:
    """The article ids of live holds, one a line (blank lines and lines starting with `#` aside), from *path*."""
    if not path:
        return set()
    try:
        lines = Path(path).read_text(encoding="utf-8").splitlines()
    except (OSError, UnicodeDecodeError) as error:
        raise Refused(f"--held {path}: cannot be read ({error})") from None
    found = set()
    for number, line in enumerate(lines, 1):
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        if not sync.ARTICLE_ID.fullmatch(line):
            raise Refused(f"--held {path}:{number}: not an article id (af_ and 24 hexadecimal digits)")
        found.add(line)
    return found


def folder_entries(folder: str) -> dict[str, bool]:
    """The entries of *folder* below the roadmap on disk, as read_folder reads them: each subfolder with a folder page
    (True) and each page (False), by name."""
    entries: dict[str, bool] = {}
    base = under(folder)
    for name in sorted(os.listdir(base)) if base.is_dir() else []:
        path = base / name
        if name.startswith(".") or name == "README.md" or path.is_symlink():
            continue
        if path.is_dir() and (path / "README.md").is_file():
            entries[name] = True
        elif path.is_file() and name.endswith(".md"):
            entries[name] = False
    return entries


def last_part(folder: str) -> str | None:
    """The last part of *folder* below the roadmap, `part-N` with the highest N, when it is split into parts."""
    parts = [name for name, is_folder in folder_entries(folder).items() if is_folder and sync.PART.fullmatch(name)]
    return max(parts, key=lambda name: int(name.split("-")[1])) if parts else None


def placement_writes(placements: dict[str, dict]) -> dict[str, tuple[bytes | None, dict]]:
    """Each of *placements*, by module, as Plan.placements holds it: with the bytes its file (placement_file) holds now,
    None for none, which the file must still hold when it is written."""
    found = {}
    for module, value in sorted(placements.items()):
        path = placement_file(module)
        found[module] = (path.read_bytes() if path.is_file() else None, value)
    return found


def placement_text(value: dict) -> str:
    """A placement's value as the report shows it: in canonical form (fragments.dumps), without its line feed."""
    return fragments.dumps(value).decode("utf-8").removesuffix("\n")


def placement_file(module: str) -> Path:
    """The file of the placement of *module*, below the working tree's graph/taxonomy/ (fragments.placement_path)."""
    if not fragments.MODULE.fullmatch(module):
        raise Refused(f"{module}: no module path of Lean identifiers, which names a placement's file")
    return wiki.PLACEMENTS / f"{module}.json"


def place_plan(folder_path: str, options: argparse.Namespace) -> Plan:
    """The plan of `place`: see the module's docstring."""
    taxonomy = wiki.load_taxonomy()
    kind = level(folder_path, taxonomy)
    if kind not in ("unplaced", "field", "subfield"):
        raise Refused(f"{folder_path}: a {kind}; place moves topics out of a subject's {wiki.UNPLACED['slug']} folder, "
                      "or out of a field or subfield")
    if not (under(folder_path) / "README.md").is_file():
        raise Refused(f"{folder_path}: no folder page (README.md) there")
    subject = folder_path.split("/")[0]
    # The fields and subfields of every subject, with their titles: a line goes into one of its own subject's, or, when
    # it says "across": true, into one of another subject's.
    fields = {f"{name}/{path}": spec["title"] for name, entry in taxonomy["subjects"].items()
              for path, spec in wiki.taxonomy_folders(entry["fields"])}
    lines = plan_lines(options.plan)
    held = held_ids(options.held)
    # Every row's file, read once: FOLDER's rows, and, for a placement that goes with a topic, those of every page it
    # may place.
    files = row_files()
    rows = folder_rows(folder_path, files)
    modules = page_modules(rows)
    placements = taxonomy["placements"]
    retired = sync.retired_addresses()
    notes: list[str] = []
    placings: list[Placing] = []
    seen: dict[str, int] = {}
    titled: dict[tuple[str, str], int] = {}
    existing_titles = {(entry.get("to"), entry.get("title")) for entry in placements.values() if isinstance(entry, dict)}
    # The folders topics name with a placement's `folder` key, by field and title; another topic's is its title's slug.
    try:
        folder_keys = wiki.topic_folders(placements, taxonomy["subjects"])
    except SystemExit as error:
        raise Refused(f"the placements do not hold already: {error}") from None
    for number, entry in lines:
        topic = roadmap_id(entry["topic"]).rstrip("/").removesuffix("/README.md")
        where = f"--plan line {number} ({topic})"
        if any(part in ("", ".", "..") or part.startswith(".") for part in topic.split("/")):
            raise Refused(f"{where}: a topic is named by its path below the roadmap, without '.' or '..'")
        parent = PurePosixPath(topic).parent.as_posix()
        in_part = (PurePosixPath(parent).parent.as_posix() == folder_path
                   and sync.PART.fullmatch(PurePosixPath(parent).name) is not None)
        if parent != folder_path and not in_part:
            raise Refused(f"{where}: not a topic of {folder_path} (right in it, or in one of its parts)")
        name = PurePosixPath(topic).name
        if sync.PART.fullmatch(name):
            raise Refused(f"{where}: a part of the folder, which place never moves whole; name its topics")
        if kind != "unplaced" and level(topic, taxonomy) == "subfield":
            raise Refused(f"{where}: a subfield of {folder_path} in the taxonomy, which place does not move")
        if (under(topic) / "README.md").is_file() and not under(topic).is_symlink():
            is_folder = True
        elif topic.endswith(".md") and under(topic).is_file() and not under(topic).is_symlink():
            is_folder = False
        else:
            raise Refused(f"{where}: no topic folder (with its README.md) or page there")
        if topic in seen:
            raise Refused(f"{where}: placed by line {seen[topic]} already")
        seen[topic] = number
        to = roadmap_id(entry["to"]).rstrip("/")
        target = to.split("/")[0]
        across = entry.get("across", False)
        if target != subject and not across:
            raise Refused(f"{where}: {to} is not in {subject}; place moves a topic within its subject only, unless the "
                          'line says "across": true, as a move to another subject must')
        if across and target == subject:
            raise Refused(f'{where}: it says "across": true, but {to} is in {subject}, the topic\'s own subject')
        if to not in fields:
            raise Refused(f"{where}: {to} is not a field or subfield of {target} in the taxonomy")
        if not (under(to) / "README.md").is_file():
            raise Refused(f"{where}: {to} has no folder page (README.md)")
        title = entry["title"].strip()
        join = entry.get("join", False)
        host = host_key = None
        if wiki.same_title(title, fields[to]):
            raise Refused(f"{where}: {title!r} is the title of {to} itself, whose topic of that title has its pages on "
                          "the field's own page; choose another title")
        if join:
            # It goes inside the topic of that title in `to`, as one of its modules: the folder the generator makes for
            # that topic (its placements' `folder`, else its title's slug) must be there, right in `to`.
            same = sorted({spot["title"] for spot in placements.values()
                           if isinstance(spot, dict) and spot.get("to") == to and isinstance(spot.get("title"), str)
                           and wiki.same_title(spot["title"], title)})
            if not same:
                raise Refused(f'{where}: it says "join": true, but no topic titled {title!r} is placed in {to} to join')
            if len(same) > 1:
                raise Refused(f'{where}: it says "join": true, but {to} places topics titled {", ".join(map(repr, same))}, '
                              "which the title matches alike; name the one to join exactly once")
            title = same[0]
            host_key = folder_keys.get((to, title))
            host = f"{to}/{host_key or wiki.slugify(title)}"
            if not (under(host) / "README.md").is_file() or under(host).is_symlink():
                raise Refused(f"{where}: the topic {title!r} of {to} has no folder page at {host}/README.md to join")
            if entry.get("folder"):
                raise Refused(f'{where}: a line that says "join": true keeps its name inside the topic it joins, so it '
                              'names no "folder"')
        elif (to, title) in existing_titles:
            raise Refused(f"{where}: a topic titled {title!r} is placed in {to} already, which the generator would "
                          'merge this one with; choose another title, or say "join": true to move it inside that '
                          "topic")
        elif (to, title) in titled:
            raise Refused(f"{where}: line {titled[(to, title)]} places a topic of the same title in {to}")
        else:
            titled[(to, title)] = number
        own = name.removesuffix(".md") if not is_folder else name
        given = entry.get("folder")
        new_name = given.strip() if given else own
        if not wiki.FOLDER_NAME.fullmatch(new_name) or new_name in wiki.RESERVED_SLUGS or sync.PART.fullmatch(new_name):
            raise Refused(f"{where}: {new_name!r} is no name for a folder or page there (words of lowercase letters "
                          "and digits joined by hyphens, not a part's name)")
        part = last_part(to)
        at = f"{to}/{part}" if part else to
        if host:
            at = host
        elif part and is_folder and new_name != wiki.slugify(title):
            raise Refused(f"{where}: {to} is split into parts, and a topic in a part takes its title's slug (a placement "
                          f"names only a folder right in its field); give it the folder {wiki.slugify(title)!r}")
        for candidate in (f"{at}/{new_name}", f"{at}/{new_name}.md"):
            if os.path.lexists(under(candidate)):
                raise Refused(f"{where}: {candidate} exists already")
        placing = Placing(number, topic, to, title, new_name, is_folder, at, entry.get("reason", ""),
                          entry.get("held_ok", False), across=target if across else None, joins=host,
                          join_folder=host_key)
        placings.append(placing)
    targets: dict[str, int] = {}
    for placing in placings:
        if placing.new in targets:
            raise Refused(f"--plan lines {targets[placing.new]} and {placing.number}: both go to {placing.new}")
        targets[placing.new] = placing.number

    moves, ledger, moved, report = [], [], [], []
    topic_of: dict[str, Placing] = {}
    for placing in placings:
        new = PurePosixPath(placing.new).parent.as_posix() if placing.folder else placing.new
        moves.append((placing.page, placing.new))
        for kind_, old_path, new_path, article_id in walk_moved(placing.topic, new, placing.folder, rows):
            ledger.append({kind_: ledger_path(old_path, kind_), "to": ledger_path(new_path, kind_),
                           "article_id": article_id})
            suffix = "/README.md" if kind_ == "folder" else ""
            moved.append((old_path + suffix, new_path + suffix, article_id))
            if (address := ledger_path(new_path + suffix, kind_)) in retired:
                raise Refused(f"--plan line {placing.number}: {address}: the move ledger records that address as left, "
                              "so nothing moves into it")
            topic_of[old_path + suffix] = placing
            placing.pages += kind_ == "page"
            placing.folders += kind_ == "folder"
            if article_id in held:
                placing.held.append(article_id)
        if placing.held and not placing.held_ok:
            raise Refused(f"--plan line {placing.number}: it moves held pages ({', '.join(placing.held)}); a line that "
                          'moves a held page says "held_ok": true')

    # Each credited module gets the topic's placement; one with a page that stays in FOLDER, or that two lines move, or
    # that the taxonomy places elsewhere, is refused: a placement places every page of its modules. Out of a field or
    # subfield, a module the taxonomy places in FOLDER keeps its placement, which goes with the topic (repoint).
    by_module: dict[tuple[str, ...], list[str]] = {}
    for page, module in modules.items():
        by_module.setdefault(module, []).append(page)
    new_places: dict[str, dict] = {}
    owner: dict[str, int] = {}
    repoint: dict[str, set[int]] = {}
    for module, pages_ in sorted(by_module.items()):
        moving = {topic_of[page].number for page in pages_ if page in topic_of}
        if not moving:
            continue
        key = "/".join(module)
        lines_ = ", ".join(str(number) for number in sorted(moving))
        if module[0] not in wiki.LIBRARIES:
            raise Refused(f"--plan line {lines_}: {key}: a module of no library of this project (a Mathlib-credited "
                          "page, say), which a placement does not place; place it by hand")
        found = wiki.placement(module, placements)
        if found and (kind == "unplaced" or found[1].get("to") != folder_path):
            raise Refused(f"--plan line {lines_}: {key}: placed already by {found[0]} ({found[1].get('to')}); its pages "
                          f"in {folder_path} are a taxonomy disagreement for an editor")
        if len(moving) > 1:
            raise Refused(f"--plan lines {lines_}: {key}: its pages go to two places, but a placement places all of them")
        if staying := sorted(page for page in pages_ if page not in topic_of):
            raise Refused(f"--plan line {lines_}: {key}: its pages {', '.join(staying[:5])} stay in {folder_path}, but a "
                          "placement places all of them; place their topics too")
        if found:
            repoint.setdefault(found[0], set()).update(moving)
            continue
        placing = next(p for p in placings if p.number in moving)
        place = {"to": placing.to, "title": placing.title}
        if placing.joins:
            if placing.join_folder:
                place["folder"] = placing.join_folder
        elif placing.folder and placing.name != wiki.slugify(placing.title):
            place["folder"] = placing.name
        new_places[key] = place
        placing.places[key] = place
        owner[key] = placing.number
    # A placement that goes with a topic goes whole: every module it places must go with that one line, and so must the
    # other placements of FOLDER of the same title, which the generator lists as the same topic (generate_wiki.
    # topic_folders). Each is given the line's field and title, and the topic's folder name when it is not the title's.
    changed: dict[str, dict] = {}
    for key, numbers in sorted(repoint.items()):
        if len(numbers) > 1:
            raise Refused(f"--plan lines {', '.join(map(str, sorted(numbers)))}: {key}: a placement whose modules' pages "
                          "go to two places, but a placement places all of them")
        placing = next(p for p in placings if p.number in numbers)
        carried = {modules[page] for page, owner_ in topic_of.items() if owner_ is placing and page in modules}
        for module in by_module:
            if (found := wiki.placement(module, placements)) and found[0] == key and module not in carried:
                raise Refused(f"--plan line {placing.number}: {key}: it places {'/'.join(module)} too, whose pages stay in "
                              f"{folder_path} or go elsewhere; place them with the same line")
        title = placements[key].get("title")
        same = sorted(other for other, entry in placements.items()
                      if isinstance(entry, dict) and entry.get("to") == folder_path and entry.get("title") == title)
        for other in same:
            if other in repoint and repoint[other] != numbers:
                raise Refused(f"--plan line {placing.number}: {other} has the title {title!r} in {folder_path} too, but "
                              "goes with another line; the generator lists them as one topic")
            if other not in repoint and any((found := wiki.placement(module, placements)) and found[0] == other
                                            for module in by_module):
                raise Refused(f"--plan line {placing.number}: {other} has the title {title!r} in {folder_path} too, and "
                              "places pages that stay there; the generator lists them as one topic: move them too")
            entry = {**placements[other], "to": placing.to, "title": placing.title}
            entry.pop("folder", None)
            if placing.joins:
                if placing.join_folder:
                    entry["folder"] = placing.join_folder
            elif placing.folder and placing.name != wiki.slugify(placing.title):
                entry["folder"] = placing.name
            changed[other] = entry
            placing.repointed[other] = entry
    # A placement goes with its topic only if every page it places goes with it. A directory's placement, or a module's
    # whose pages sit in other folders too, places pages that FOLDER's rows do not show, so every row is read for them:
    # one this plan leaves where it is refuses the plan.
    if changed:
        others = {page: row for page, row in folder_rows("", files).items() if page not in topic_of}
        outside: dict[str, list[str]] = {}
        for page, module in page_modules(others).items():
            if (found := wiki.placement(module, placements)) and found[0] in changed:
                outside.setdefault(found[0], []).append(page)
        for key in sorted(outside):
            placing = next(p for p in placings if key in p.repointed)
            pages_ = sorted(outside[key])
            raise Refused(f"--plan line {placing.number}: {key}: it places {', '.join(pages_[:5])}"
                          f"{' and more' if len(pages_) > 5 else ''} too, which the plan leaves where they are; a "
                          "placement places all of its pages, so move them with the same line, or give their modules "
                          "placements of their own first")
    # The placements as the generator and the sync read them (generate_wiki.topic_folders): a folder name another topic
    # of the field has or would be numbered to, say, refuses the plan.
    try:
        wiki.topic_folders({**placements, **new_places, **changed}, taxonomy["subjects"])
    except SystemExit as error:
        raise Refused(f"the placements would not hold: {error}") from None

    # Folders the moves empty: a part all of whose entries move, and FOLDER when nothing is left in it.
    moving_entries: dict[str, set[str]] = {}
    for placing in placings:
        topic = PurePosixPath(placing.topic)
        moving_entries.setdefault(topic.parent.as_posix(), set()).add(topic.name)
    emptied = []
    remaining = folder_entries(folder_path)
    for name, is_folder in list(remaining.items()):
        if is_folder and sync.PART.fullmatch(name):
            inside = set(folder_entries(f"{folder_path}/{name}"))
            if inside and inside <= moving_entries.get(f"{folder_path}/{name}", set()):
                emptied.append(f"{folder_path}/{name}")
                del remaining[name]
        elif name in moving_entries.get(folder_path, set()):
            del remaining[name]
    # A field or subfield stays, emptied or not: it is the taxonomy's.
    if not remaining and kind == "unplaced":
        emptied.append(folder_path)
    for folder_ in emptied:
        if f"{folder_}/README.md" not in rows:
            notes.append(f"{folder_}/README.md has no row; it goes with no row to remove")

    for placing in placings:
        size = len(folder_entries(placing.at)) + sum(1 for other in placings if other.at == placing.at)
        goes = PurePosixPath(placing.new).parent.as_posix() if placing.folder else placing.new
        report.append(f"line {placing.number}: {placing.topic} -> {goes}  title {placing.title!r}"
                      + (f"  ({placing.reason})" if placing.reason else ""))
        report.append(f"  moves {placing.pages} pages and {placing.folders} folders"
                      + (" (the topic's own folder included)" if placing.folder else ""))
        if placing.joins:
            report.append(f"  joins the topic {placing.joins}: it goes inside that topic's folder, which lists it, and "
                          "its modules take that topic's placement")
        if placing.across:
            report.append(f"  across: {subject} -> {placing.across}: the {placing.pages + placing.folders} rows keep "
                          "their files and ids, their subjects rewritten")
        for key, place in sorted(placing.places.items()):
            report.append(f"  taxonomy: + {json.dumps(key, ensure_ascii=False)}: {placement_text(place)}")
        for key, place in sorted(placing.repointed.items()):
            report.append(f"  taxonomy: ~ {json.dumps(key, ensure_ascii=False)}: {placement_text(place)}"
                          f" (was {placement_text(placements[key])})")
        if not placing.places and not placing.repointed:
            report.append("  taxonomy: nothing (no page of it credits a declaration of this project)")
        if placing.held:
            report.append(f"  held pages it moves (held_ok): {', '.join(placing.held)}")
            if placing.across:
                report += [f"  held: {article_id}, {subject} -> {placing.across}" for article_id in placing.held]
        report.append(f"  {placing.at}: {size} entries once placed" + (
            f"; warning: more than {LARGE}, which autoform audit reports; regroup it (nest)" if size > LARGE else ""))
    report.append("emptied, and removed with their folder pages and rows: " + (", ".join(emptied) if emptied else "none"))
    if folder_path in emptied:
        report.append(f"  {folder_path}: its item on {subject}/README.md goes too")

    # The folder pages the apply edits besides what the moves carry, read now: the pages that list the topics, those of
    # the folders they go into (and, for a part, of the folder it splits), and the subject's when FOLDER goes.
    pages = {f"{folder_path}/README.md"} | {f"{PurePosixPath(placing.topic).parent.as_posix()}/README.md"
                                            for placing in placings}
    for placing in placings:
        pages |= {f"{placing.at}/README.md", f"{placing.to}/README.md"}
    if folder_path in emptied:
        pages.add(f"{subject}/README.md")
    page_bytes = {relative: under(relative).read_bytes() for relative in sorted(pages)}
    drop_rows = []
    for folder_ in emptied:
        row = rows.get(f"{folder_}/README.md")
        if row is not None:
            article_id = row.get("id")
            if not (isinstance(article_id, str) and sync.ARTICLE_ID.fullmatch(article_id)):
                raise Refused(f"{folder_}/README.md: its row has no article id; fix its file as `python3 -I "
                              "scripts/graph/fragments.py check` says")
            drop_rows.append(article_id)

    plan_ = Plan("place", folder_path, options.base_sha, [], moves, ledger, {}, [], moved, None, notes, None, None,
                 placement_writes({**new_places, **changed}))
    plan_.placings, plan_.emptied, plan_.report = placings, emptied, report
    plan_.page_bytes, plan_.drop_rows = page_bytes, drop_rows
    return plan_


def resolved(page: str, href: str) -> str | None:
    """The path below the roadmap a link on the page *page* leads to, or None for one to elsewhere or unclear."""
    split = urlsplit(href)
    if split.scheme or split.netloc or split.query or split.fragment or not split.path:
        return None
    target = os.path.normpath(os.path.join(PurePosixPath(page).parent.as_posix(), unquote(split.path)))
    return None if target.startswith("..") or os.path.isabs(target) else PurePosixPath(target).as_posix()


def without_items(text: str, page: str, targets: set[str]) -> str:
    """*text*, the folder page *page* below the roadmap, without each list item of one line that links one of
    *targets* (paths below the roadmap) first, and without each heading whose section that empties
    (without_emptied_headings), runs of blank lines made one."""
    _, body = sync.split_frontmatter(text)
    head = text[: len(text) - len(body)]
    lines = body.split("\n")
    kept = [row for row in lines
            if not ((match := sync.simple_item(row, code=True)) and resolved(page, match.group(2)) in targets)]
    if len(kept) == len(lines):
        return text
    edited = "\n".join(without_emptied_headings(lines, kept))
    return head + re.sub(r"\n{3,}", "\n\n", edited).strip("\n") + "\n"


def with_title(text: str, title: str) -> str:
    """*text*, a folder page, with *title* in its first heading of level 1."""
    _, body = sync.split_frontmatter(text)
    head = text[: len(text) - len(body)]
    lines = body.split("\n")
    number = next((number for number, row in enumerate(lines) if re.match(r"# ", row)), None)
    if number is None:
        raise Refused(f"a topic's folder page has no heading of level 1 to give the title {title!r}")
    lines[number] = f"# {title}"
    return head + "\n".join(lines)


def listed_with(text: str, line: str) -> tuple[str, str]:
    """*text*, a folder page, with the item *line* added as the sync adds a new page's (sync_wiki.add_to_listing,
    after its own list's last item), and how: "" or "appended" (not a simple page: at its end), or "unlisted"."""
    with tempfile.TemporaryDirectory(prefix="regroup-list-") as folder:
        readme = Path(folder) / "README.md"
        readme.write_bytes(text.encode("utf-8"))
        how = sync.add_to_listing(readme, line)
        return readme.read_bytes().decode("utf-8"), how


def drop(path: Path, journal: Journal | None, base: bytes | None) -> None:
    """Remove *path*: through the journal in the checkout, only if it still holds *base*; directly in the scratch copy."""
    if journal is not None:
        journal.remove(path, base=base)
    else:
        path.unlink()


def write_place_pages(vault: Path, plan_: Plan, journal: Journal | None = None) -> list[str]:
    """After place's moves, in *vault*: each topic folder's page titled as its line says; each page that listed a topic
    without its item, and without the headings of the sections that empties; each emptied folder's page removed, the
    deepest first, and, when FOLDER goes, its item on its subject's page; each topic listed on the page of the folder
    it went into, after that page's own list's last item (sync_wiki.add_to_listing), and, for a part, the copy of the
    part's list on the page of the folder it splits refreshed (sync_wiki.with_part_lists). The notes for an editor."""
    roadmap = vault / "roadmap"
    notes: list[str] = []

    def current(relative: str) -> bytes:
        return (roadmap / relative).read_bytes()

    def edit(relative: str, change) -> None:
        data = current(relative)
        text = data.decode("utf-8")
        edited = change(text)
        if edited != text:
            put(roadmap / relative, edited.encode("utf-8"), journal, data)

    for placing in plan_.placings:
        # A topic that joins another keeps its own heading, as a module's page inside that topic.
        if placing.folder and not placing.joins:
            edit(placing.new, lambda text, title=placing.title: with_title(text, title))
    gone = {f"{folder}/README.md" for folder in plan_.emptied}
    targets = {placing.new for placing in plan_.placings} | gone
    sources = {f"{plan_.folder}/README.md"} | {f"{PurePosixPath(placing.topic).parent.as_posix()}/README.md"
                                               for placing in plan_.placings}
    for relative in sorted(sources - gone):
        edit(relative, lambda text, page=relative: without_items(text, page, targets))
    for folder in sorted(plan_.emptied, key=lambda path: (-path.count("/"), path)):
        relative = f"{folder}/README.md"
        drop(roadmap / relative, journal, current(relative))
        if folder == plan_.folder:
            subject_page = f"{folder.split('/')[0]}/README.md"
            edit(subject_page, lambda text: without_items(text, subject_page, {relative}))
    for at in dict.fromkeys(placing.at for placing in plan_.placings):
        relative = f"{at}/README.md"

        def listed(text: str, at: str = at, relative: str = relative) -> str:
            for placing in [placing for placing in plan_.placings if placing.at == at]:
                label = (placing.title if placing.folder and not placing.joins
                         else (heading_of(roadmap / placing.new) or placing.name))
                href = f"{placing.name}/README.md" if placing.folder else f"{placing.name}.md"
                text, how = listed_with(text, f"- [{wiki.link_text(label)}]({href})")
                if how == "unlisted":
                    raise Refused(f"{relative}: the sync could not list {href} there (sync_wiki.add_to_listing); list "
                                  "it by hand, or make the page simple")
                if how == "appended":
                    notes.append(f"{relative}: not a simple folder page, so {href}'s item is at its end, for an editor "
                                 "to place")
            return text

        edit(relative, listed)
        to = next(placing.to for placing in plan_.placings if placing.at == at)
        if at != to:
            part = f"{PurePosixPath(at).name}/README.md"

            def refreshed(text: str, to: str = to, part: str = part) -> str:
                text, unrefreshed, dropped = sync.with_part_lists(roadmap / to / "README.md", text, only={part})
                notes.extend(f"{to}/README.md: the copy of {folder}'s list is left for an editor" for folder in unrefreshed)
                notes.extend(f"{to}/README.md: a line of a copy was dropped: {row}" for row in dropped)
                return text

            edit(f"{to}/README.md", refreshed)
    return notes


def drop_rows(plan_: Plan, journal: Journal) -> list[str]:
    """Remove the rows of the folder pages place removed, each its own file (sync_wiki.row_file), from the checkout,
    with a folder of rows that this empties, as fragments.remove_link does; the ids removed."""
    for article_id in plan_.drop_rows:
        path = sync.row_file(article_id)
        if not path.is_file():
            raise RuntimeError(f"the row of a removed folder page was not found: {article_id}")
        journal.remove(path, base=path.read_bytes())
        if not any(path.parent.iterdir()):
            path.parent.rmdir()
    return list(plan_.drop_rows)


def all_groups(group: Group):
    yield group
    for child in group.children:
        if isinstance(child, Group):
            yield from all_groups(child)


def leaves(group: Group):
    """(the new folder, an entry it receives) for each entry under *group*, in order."""
    for child in group.children:
        if isinstance(child, Group):
            yield from leaves(child)
        else:
            yield group, child


def module_groups(folder: Folder, notes: list[str]) -> list[Group]:
    """by-module's new folders: one per module with at least two of the folder's pages, in the order of their first
    page, titled and slugged as generate_wiki titles a module page."""
    from autoform_cli.lean import index_project_names

    names: set[str] = set()
    for name, is_folder in folder.entries.items():
        if is_folder:
            continue
        row = folder.rows.get(f"{folder.path}/{name}")
        if row is None:
            continue
        try:
            owner, credited, _ = sync.page_owner(row)
        except sync.CreditError:
            owner, credited = "none", None
        legacy = sync.legacy_pair(row)
        if owner == "atlas":
            names.add(credited)
        elif legacy:
            names.add(legacy[1].split(".")[-1])
    index = index_project_names(wiki.ROOT, sorted(names)) if names else None
    modules: dict[tuple[str, ...], list[str]] = {}
    left: list[str] = []
    for entry in folder.ordered([name for name, is_folder in folder.entries.items() if not is_folder]):
        row = folder.rows.get(f"{folder.path}/{entry.name}")
        key = None
        if row is not None and index is not None:
            try:
                key = sync.annotation_key(row, index)
            except sync.CreditError:
                key = None
        declaration = index.find(key) if key and index is not None else None
        if declaration is None:
            left.append(entry.name)
            continue
        modules.setdefault(wiki.module_parts(declaration.path), []).append(entry.name)
    if left:
        notes.append(f"by-module: left in {folder.path} (no declaration of this project, or one the Lean index does "
                     f"not resolve): {', '.join(left)}")
    single = [names_[0] for names_ in modules.values() if len(names_) == 1]
    if single:
        notes.append(f"by-module: left in {folder.path}, the only page of its module (generate_wiki.module_pieces "
                     f"keeps such a page as it is): {', '.join(single)}")
    grouped = {module: names_ for module, names_ in modules.items() if len(names_) > 1}
    if len(grouped) + len(single) < 2:
        raise Refused(f"{folder.path}: its pages come from {len(modules)} module(s); by-module splits a folder whose "
                      "pages come from several")
    if not grouped:
        raise Refused(f"{folder.path}: no module has two of its pages, so by-module has no folder to make")
    taken = set(wiki.RESERVED_SLUGS) | {name.removesuffix(".md") for name in folder.entries}
    groups = []
    for module, members in grouped.items():
        source = wiki.module_source(module)
        heading = wiki.module_heading(source.read_text(encoding="utf-8")) if source.is_file() else ""
        title = wiki.page_title(heading) or wiki.topic_title(module[-1])
        base = slug = wiki.slugify(title)
        number = 1
        while slug in taken:
            number += 1
            slug = f"{base}-{number}"
        taken.add(slug)
        group = Group(f"{folder.path}/{slug}", title, "module")
        entries = [folder.entry(name) for name in members]
        if len(entries) > wiki.MAX_MODULE_CHILDREN:
            # As generate_wiki.module_page lays out a module of more than MAX_MODULE_CHILDREN pages: in parts, named
            # by ranges.
            group.children = groups_from_chunk(wiki.chunk(title, slug, entries), group.path)
            notes.append(f"by-module: {'/'.join(module)} -> {slug}/ ({len(members)} pages, in "
                         f"{len(group.children)} parts, as generate_wiki.module_page splits a module past "
                         f"{wiki.MAX_MODULE_CHILDREN})")
        else:
            group.children = entries
            notes.append(f"by-module: {'/'.join(module)} -> {slug}/ ({len(members)} pages)")
        groups.append(group)
    return groups


def subfield_taxonomy(field_path: str, group: Group, folder: Folder, taxonomy: dict,
                      notes: list[str]) -> tuple[str, str, dict[str, tuple[bytes | None, dict]]]:
    """The taxonomy's core (graph/taxonomy.json) as read and with *group* a new last subfield of the field or subfield
    *field_path*, and the placements placed there (placement_writes): every placement of *field_path* that places a
    page it receives (by the module of the declaration the page's row credits) or names a topic folder it receives (by
    the slug of its title, as generate_wiki names a topic folder), with every placement of *field_path* that shares
    one of their titles; refused when one of those also places a page *field_path* keeps, or when the core is not UTF-8
    with line feeds alone (fragments.decode)."""
    subject, slug = field_path.split("/", 1)
    spec = dict(wiki.taxonomy_folders(taxonomy["subjects"][subject]["fields"]))[slug]
    subfields = {sub["slug"] for sub in spec.get("subfields", [])}
    if group.slug in subfields:
        raise Refused(f"{group.path}: the field has that subfield already")
    if nested := sorted(child.name for child in group.children if child.name in subfields):
        raise Refused(f"{field_path}/{nested[0]}: a subfield, which nest does not move; move it in "
                      "graph/taxonomy.json and its folder by hand")
    placements = taxonomy["placements"]
    if clash := sorted(key for key, spot in placements.items()
                       if spot["to"] == field_path and wiki.slugify(spot["title"]) == group.slug):
        raise Refused(f"{group.path}: the folder of the topic {placements[clash[0]]['title']!r} that the taxonomy "
                      f"places in the field ({clash[0]}); choose another name")
    # The placements the nest moves: that of the module of each page it moves, of this project or Mathlib, when the
    # taxonomy places it in the field, whatever its title; that of each topic folder it moves, by the folder's name,
    # which may have no page yet; and, with each, every placement of the field with the same title, since placements
    # sharing a field and a title make one topic folder.
    modules = page_modules(folder.rows)

    def moving(page: str) -> bool:
        return any(page == f"{field_path}/{child.name}" if not child.folder
                   else page.startswith(f"{field_path}/{child.name}/") for child in group.children)

    found: dict[str, set[str]] = {child.name: set() for child in group.children}
    for page, module in modules.items():
        if moving(page) and (spot := wiki.placement(module, placements)) and spot[1]["to"] == field_path:
            found[page[len(field_path) + 1:].split("/", 1)[0]].add(spot[0])
    for child in group.children:
        if child.folder:
            found[child.name].update(key for key, spot in placements.items()
                                     if spot["to"] == field_path and wiki.slugify(spot["title"]) == child.name)
        if not found[child.name]:
            notes.append(f"taxonomy: no placement of the field places what {field_path}/{child.name} holds, so none "
                         "moves with it")
    titles = {placements[key]["title"] for keys in found.values() for key in keys}
    keys = sorted(key for key, spot in placements.items() if spot["to"] == field_path and spot["title"] in titles)
    # A placement places every page of its modules: one that moves must take all of them that the field holds, or the
    # generator and the sync would place the pages left behind in the new subfield too.
    moved_keys = set(keys)
    left = sorted(page for page, module in modules.items()
                  if (spot := wiki.placement(module, placements)) and spot[0] in moved_keys and not moving(page))
    if left:
        named = sorted({wiki.placement(modules[page], placements)[0] for page in left})
        raise Refused(f"{group.path}: the placements this nest moves to the new subfield ({', '.join(named)}) also "
                      f"place pages it leaves in the field: {', '.join(left[:8])}" + (" ..." if len(left) > 8 else "")
                      + "; nest them too, or regroup inside a topic instead")
    # Read as bytes: read_text would turn a carriage return into a line feed, so that the write, made only over the
    # bytes read (Journal.write), would find the file changed at the end of the run and undo it.
    try:
        text = fragments.decode(wiki.TAXONOMY.read_bytes())
    except ValueError as error:
        raise Refused(f"graph/taxonomy.json: {error}; the graph's data files are UTF-8 with line feeds alone, one at "
                      "the end (scripts/graph/fragments.py): fix it first") from None
    moved = placement_writes({key: {**placements[key], "to": group.path} for key in keys})
    if (json.loads(text) != {key: value for key, value in taxonomy.items() if key != "placements"}
            or any(read is None or fragments.placement_value(read) != placements[key]
                   for key, (read, _) in moved.items())):
        raise Refused("the taxonomy changed while this planned; run again")
    edited = with_subfield(text, subject, slug, {"slug": group.slug, "title": group.title,
                                                  "description": group.description})
    notes.append(f"taxonomy: subfield {group.path} added; {len(keys)} placements moved there"
                 + (f" (topics: {', '.join(sorted(titles))})" if titles else ""))
    return text, edited, moved


def page_modules(rows: dict[str, dict]) -> dict[str, tuple[str, ...]]:
    """The Lean module of each page whose row credits a declaration, by page: of this project, by Autoform's source
    index (the module an earlier sync wrote, for such a row); of Mathlib, the module its link names."""
    from autoform_cli.lean import index_project_names

    found: dict[str, tuple[str, ...]] = {}
    credited: dict[str, str] = {}
    for page, row in rows.items():
        try:
            owner, name, module = sync.page_owner(row)
        except sync.CreditError:
            continue
        if owner == "atlas":
            credited[page] = name
        elif owner == "mathlib" and module:
            found[page] = tuple(module.split("."))
        elif legacy := sync.legacy_pair(row):
            found[page] = tuple(legacy[0].split("."))
    if credited:
        index = index_project_names(wiki.ROOT, sorted(set(credited.values())))
        for page, name in credited.items():
            if declaration := index.find(name):
                found[page] = wiki.module_parts(declaration.path)
    return found


def with_subfield(text: str, subject: str, field_slug: str, sub: dict) -> str:
    """*text*, the taxonomy's core (graph/taxonomy.json), with *sub* the last subfield of the subject's field or
    subfield *field_slug* (`field` or `field/subfield/...`), written as the file writes a subfield, one line, the
    subfields of a subfield inside that line; every other line kept."""
    lines = text.split("\n")
    start = lines.index(f"  {json.dumps(subject, ensure_ascii=False)}: {{")
    field, *below = field_slug.split("/")
    prefix = f'    {{"slug": {json.dumps(field, ensure_ascii=False)}, '
    at = next(number for number in range(start, len(lines)) if lines[number].startswith(prefix))
    entry = "     " + json.dumps(sub, ensure_ascii=False)
    row = lines[at]
    if below:
        # A subfield's line holds its own subfields: find it among the field's lines and write it again.
        close = next((number for number in range(at + 1, len(lines)) if lines[number].startswith("    ]}")), at)
        found = None
        for number in range(at + 1, close):
            line = lines[number]
            comma = line.endswith(",")
            try:
                spec = json.loads(line[:-1] if comma else line)
            except ValueError:
                continue
            if isinstance(spec, dict) and spec.get("slug") == below[0]:
                found = number, spec, comma
                break
        if not row.endswith('"subfields": [') or found is None:
            raise Refused(f"graph/taxonomy.json: the subfield {subject}/{field}/{below[0]} is not written one line a "
                          "subfield, so its subfields cannot be added to in place")
        number, spec, comma = found
        holder = spec
        for slug in below[1:]:
            holder = next(child for child in holder.get("subfields", []) if child["slug"] == slug)
        holder.setdefault("subfields", []).append(sub)
        lines[number] = "     " + json.dumps(spec, ensure_ascii=False) + ("," if comma else "")
    elif row.endswith('"subfields": []},') or row.endswith('"subfields": []}'):
        comma = "," if row.endswith(",") else ""
        lines[at:at + 1] = [row[: row.rindex('"subfields": []}')] + '"subfields": [', entry, "    ]}" + comma]
    elif row.endswith('"subfields": ['):
        close = next(number for number in range(at + 1, len(lines)) if lines[number].startswith("    ]}"))
        lines[close - 1] += ","
        lines.insert(close, entry)
    else:
        raise Refused(f"graph/taxonomy.json: the field {subject}/{field_slug} is not written one line a field and "
                      "a subfield, so its subfields cannot be added to in place")
    edited = "\n".join(lines)
    before, after = json.loads(text), json.loads(edited)
    holder = dict(wiki.taxonomy_folders(before["subjects"][subject]["fields"]))[field_slug]
    holder.setdefault("subfields", []).append(sub)
    if before != after:
        raise Refused("graph/taxonomy.json: adding the subfield would change something else")
    return edited


# The scratch copy and autoform move ----------------------------------------------------------------------------------


def autoform_command() -> list[str]:
    return [sys.executable, "-m", "autoform_cli"]


def move_map(plan_: Plan, vault: Path) -> tuple[dict[str, str], list[tuple[str, str]]]:
    """Every file the plan's moves take and where, and every folder they take whole, as absolute paths under *vault*,
    as `autoform move` keys them (autoform_cli.move.plan_move), all the moves at once: the moved pages and folders, and
    what each move carries with them: the article's own annotation files, the annotation folders mirroring a moved
    folder (move._carried) and the implementation notes named by its node id (move._named_by_id).
    What `autoform move` would refuse for one of these, a note at the destination's node id say, is refused here."""
    from autoform_cli import annotation_writer as writer
    from autoform_cli import move

    moves: dict[str, str] = {}
    folders: list[tuple[str, str]] = []
    issues: list[str] = []
    roadmap = vault / "roadmap"
    for old, new in plan_.moves:
        # The entry as named, before anything is resolved: a moved folder and its own page, or a moved page, each judged
        # on the entry itself (os.lstat, through Autoform's own move._entry_kind), as each file inside a moved folder is
        # by move._files. A symbolic link at either is refused here, in every mode, never resolved to what it names.
        lexical = roadmap / old
        expected = ([(lexical.parent, "folder")] if lexical.name == "README.md" else []) + [(lexical, "file")]
        found = len(issues)
        for path, kind in expected:
            if (seen := move._entry_kind(path, vault, issues)) not in (None, kind):
                issues.append(f"{move._name(vault, path)}: a {seen} where a {kind} is moved, which a move cannot carry")
        if len(issues) > found:
            continue
        source, target = move._resolved(str(roadmap / old)), move._resolved(str(roadmap / new))
        folder = None
        mine: dict[str, str] = {}
        if source.name == "README.md":
            folder = (str(source.parent), str(target.parent))
            # Its regular files, as `autoform move` collects them (move._files): a symbolic link or anything else that
            # is no regular file or folder is an issue, which refuses the whole plan, as autoform move refuses it.
            for path in move._files(source.parent, vault, issues):
                mine[str(path)] = str(target.parent / path.relative_to(source.parent))
        else:
            mine[str(source)] = str(target)
        carried, mirrors = move._carried(vault, source, target, folder, issues)
        for page, to in ((Path(old_path), Path(new_path)) for old_path, new_path in mine.items()):
            if page.suffix == ".md":
                paths = (writer.annotation_paths(vault, page), writer.annotation_paths(vault, to))
                carried.update((one, other) for one, other in ((paths[0].own, paths[1].own),
                                                              (paths[0].mathlib, paths[1].mathlib))
                               if os.path.lexists(one))
        named, named_folders = move._named_by_id(vault, move._node_id(source, roadmap),
                                                 move._node_id(target, roadmap), folder is not None, issues)
        carried.update(named)
        moves.update(mine)
        moves.update((str(path), str(to)) for path, to in carried.items())
        folders += ([folder] if folder else []) + list(mirrors) + list(named_folders)
    if issues:
        raise Refused("autoform move would refuse: " + "; ".join(issues[:5]))
    return moves, folders


_SCAN: tuple = ()
#: Whether _scan_page looks only for links still naming what moved (after the moves) rather than all it would report.
_LEFT = False


#: The most entries a folder holds before `autoform audit` reports it (generate_wiki.MAX_CHILDREN's comment).
LARGE = 24

#: What _scan_page answers, before the path, for a page it cannot read.
UNREADABLE = "\0unreadable\0"


def _scan_page(path: str) -> str | None:
    """*path* when `autoform move` would rewrite, keep stale or warn about a link of it for the moves _SCAN holds."""
    from autoform_cli import move
    from autoform_cli.markdown import retarget_links

    moves, folders = _SCAN
    try:
        text = Path(path).read_bytes().decode("utf-8", "surrogateescape")
    except OSError:
        # Unread, so not known to be clean: affected refuses.
        return UNREADABLE + path
    variants: dict[str, str] = {}
    page = Path(path)
    found = retarget_links(text, move._retargeter(page, page, moves, folders, variants))
    if _LEFT:
        return path if (found.text != text or found.stale) else None
    return path if (found.text != text or found.stale or found.uncounted or found.unshown or variants) else None


def _scan_rows(path: str) -> list[int]:
    """The lines of the annotation file *path* that `autoform move` rebases for the moves _SCAN holds, as it reads
    them: one annotation a line, or one a `.json` file, a row's own file say, whose first line is then given. The file
    is read as fragments.Worktree reads one, from the checkout's root one folder at a time and through no symbolic link
    (SymbolicLinkError for one put in its place once Autoform listed it), and as Path.read_text would give it."""
    from autoform_cli import move

    moves, folders = _SCAN
    rebase = move._rebaser(str(Path(path).parent), str(Path(path).parent), moves, folders)
    relative = Path(path).relative_to(wiki.ROOT).as_posix()
    data = fragments.Worktree(wiki.ROOT).read([relative])[relative]
    text = data.decode("utf-8").replace("\r\n", "\n").replace("\r", "\n")
    records = [text] if path.lower().endswith(".json") else sync.records(text)[0]
    return [number for number, row in enumerate(records) if row.strip() and move._rebased(row, rebase) != row]


def affected(plan_: Plan, workers: int | None = None, maps: tuple | None = None,
             left: bool = False) -> tuple[list[str], dict[str, list[int]]]:
    """What `autoform move` rewrites or warns about for the plan's moves, read with Autoform's own readers over the
    files it reads, below the vault: each page or read-back card (autoform_cli.move._pages, _cards) one of whose links
    it would retarget, keep stale or warn about, link destinations read as it reads them (percent-decoded, `./` and
    any other relative spelling, escapes); and each annotation file's rows it would rebase, by line. With *maps*, the
    move map (move_map) computed before the moves, and *left*, after them: each page with a link that still names what
    moved, and each row that still does; read-back cards, which `autoform move` never rewrites, are not read then."""
    import multiprocessing
    from autoform_cli import move

    global _SCAN, _LEFT
    vault = wiki.VAULT
    _SCAN = maps if maps is not None else move_map(plan_, vault)
    _LEFT = left
    # After the moves, only the pages `autoform move` rewrites: read-back cards keep their bytes by design (it warns
    # that they link to what moved), so one that still names an old path is no stale link of this run.
    pages = [str(path) for path in move._pages(vault) + ([] if left else move._cards(vault))]
    files = [str(path) for path in move._annotation_files(vault)]
    workers = workers or max(1, min(16, (os.cpu_count() or 1)))
    if workers > 1 and len(pages) > 2000:
        with multiprocessing.get_context("fork").Pool(workers) as pool:
            hits = [hit for hit in pool.imap_unordered(_scan_page, pages, chunksize=256) if hit]
            lines = dict(zip(files, pool.map(_scan_rows, files)))
    else:
        hits = [hit for hit in map(_scan_page, pages) if hit]
        lines = dict(zip(files, map(_scan_rows, files)))
    unread = sorted(Path(hit.removeprefix(UNREADABLE)).relative_to(vault).as_posix() for hit in hits
                    if hit.startswith(UNREADABLE))
    if unread:
        raise Refused(f"these pages cannot be read, so whether they link to what moves is not known: "
                      f"{', '.join(unread[:10])}" + (" ..." if len(unread) > 10 else ""))
    return (sorted(Path(hit).relative_to(vault).as_posix() for hit in hits),
            {Path(path).relative_to(vault).as_posix(): numbers for path, numbers in lines.items() if numbers})


@dataclass
class Scratch:
    """The narrowed copy: its vault, the files it holds as copied, the stand-in pages, and the rows' own files it
    holds, below the vault."""

    root: Path
    vault: Path
    snapshot: dict[str, bytes]
    stubs: set[str]
    rows: list[str]


def copy_file(data: bytes, found: os.stat_result, target: Path) -> None:
    """Write a file's bytes, *data*, at *target*, with the mode and times of its stat, *found*, as shutil.copy2 copies
    a file."""
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    os.chmod(target, stat.S_IMODE(found.st_mode))
    os.utime(target, ns=(found.st_atime_ns, found.st_mtime_ns))


def build_scratch(plan_: Plan, root: Path) -> Scratch:
    """The narrowed copy of the vault in *root*: see the module's docstring."""
    from autoform_cli import move
    from autoform_cli.graph import IMPLEMENTATION_NOTES_DIR

    vault, real = root / wiki.VAULT.name, wiki.VAULT
    checkout = fragments.Worktree(real.parent)
    pages: set[str] = set()

    def take(relative: str) -> None:
        """Copy a file of the vault, and the folder pages above it. A symbolic link, or anything else that is not a
        regular file, is refused, never followed: the copy would write its target's bytes into the checkout. The file
        is read as fragments.Worktree reads one, from the checkout's root one folder at a time and through no symbolic
        link, so that a link put in its place once its stat was taken is refused too."""
        if relative in pages or not os.path.lexists(real / relative):
            return
        found = os.lstat(real / relative)
        if stat.S_ISDIR(found.st_mode):
            return
        path = f"{real.name}/{relative}"
        try:
            data = checkout.read([path])[path] if stat.S_ISREG(found.st_mode) else None
        except fragments.LayoutError:  # a symbolic link put in its place since, say
            data = None
        if data is None:
            raise Refused(f"{relative}: not a regular file (a symbolic link, say), which the copy will not follow and "
                          "`autoform move` cannot carry")
        pages.add(relative)
        copy_file(data, found, vault / relative)
        parent = PurePosixPath(relative).parent
        while parent.name and parent.as_posix() not in ("roadmap", "."):
            take(f"{parent.as_posix()}/README.md")
            parent = parent.parent

    def take_tree(relative: str) -> None:
        """Copy a file of the vault, or a folder whole but for the symbolic links in it, with take. A root that is a
        symbolic link or is reached through one (move._linked) is refused before anything there is read, an empty
        linked folder and a missing path behind a linked folder included: is_dir and rglob would follow the link."""
        if move._linked(real, real / relative):
            raise Refused(f"{relative}: a symbolic link or reached through one, which the copy will not follow")
        if (real / relative).is_file():
            take(relative)
        elif (real / relative).is_dir():
            for path in sorted((real / relative).rglob("*")):
                if path.is_file() and not path.is_symlink():
                    take(path.relative_to(real).as_posix())

    take("roadmap/README.md")
    take_tree(f"roadmap/{plan_.folder}")
    # The folder pages place edits besides FOLDER's (those of the folders its topics go into, say).
    for relative in plan_.page_bytes:
        take(f"roadmap/{relative}")
    for name in ("atlas.json",):
        take(name)
    take_tree("sources")
    # What `autoform move` carries by the moved articles' node ids (their implementation notes, move._named_by_id) and
    # the annotation folders that mirror a moved folder (move._carried).
    # And what is at the destination's node id, which `autoform move` refuses to move onto.
    for old, new in plan_.moves:
        for path in (old, new):
            node = move._node_id(real / "roadmap" / path, real / "roadmap")
            for relative in (f"{IMPLEMENTATION_NOTES_DIR}/{node}.md", f"{IMPLEMENTATION_NOTES_DIR}/{node}"):
                take_tree(relative)
            if path.endswith("/README.md"):
                for top in ("links", "links/mathlib"):
                    take_tree(f"{top}/roadmap/{PurePosixPath(path).parent.as_posix()}")
    moves, _ = move_map(plan_, real)
    for path in moves:
        if Path(path).is_relative_to(real):
            take(Path(path).relative_to(real).as_posix())
    hits, lines = affected(plan_)
    for relative in hits:
        take(relative)
    # The links folder: its defaults and other files whole, and of the rows' own files those `autoform move` rebases,
    # whose pages join the copy first, then those about a page the copy holds. A symbolic link among them is skipped,
    # as Autoform's loader and move._annotation_files skip one: never read through.
    tree, folder = sync.links_tree()
    for path, kind in sorted(tree.entries(f"{folder}/links").items()):
        if kind == "file" and not fragments.link_id(path, folder):
            take(path[len(folder) + 1:])
    rows = {relative: row_page(data.decode("utf-8", "replace"), PurePosixPath(relative).parent.as_posix())
            for relative, data in row_files().items()}
    for relative, page in rows.items():
        if relative in lines and page is not None:
            take(f"roadmap/{page}")
    chosen = [relative for relative, page in rows.items()
              if relative in lines or (page is not None and f"roadmap/{page}" in pages)]
    for relative in chosen:
        take(relative)
    # A one-line page for each page a copied page links to that the copy lacks, so that every link the graph reads
    # leads to an article, as in the checkout.
    stubs: set[str] = set()
    for relative in sorted(pages):
        if not relative.endswith(".md"):
            continue
        text = (vault / relative).read_text(encoding="utf-8", errors="replace")
        for destination in LINK.findall(text):
            split = urlsplit(destination)
            if split.scheme or split.netloc or not split.path.endswith(".md"):
                continue
            target = os.path.normpath(os.path.join(os.path.dirname(relative), unquote(split.path)))
            if target.startswith("..") or target in pages or target in stubs or not (real / target).is_file():
                continue
            stubs.add(target)
            (vault / target).parent.mkdir(parents=True, exist_ok=True)
            title = heading_of(real / target) or PurePosixPath(target).stem
            (vault / target).write_text(f"# {title}\n", encoding="utf-8")
    snapshot = {path.relative_to(vault).as_posix(): path.read_bytes()
                for path in vault.rglob("*") if path.is_file()}
    return Scratch(root, vault, snapshot, stubs, chosen)


def row_page(line: str, folder: str = "links") -> str | None:
    """The page a row names in its first subject, below the roadmap, as written (not merged with the defaults), or None:
    its references read from *folder*, below the vault (the links folder for a row in the legacy form, a row's own
    file's folder for what that file holds)."""
    if match := SUBJECT_URI.match(line):
        uri = match.group(1)
    else:
        try:
            row = json.loads(line)
        except ValueError:
            return None
        subjects = row.get("subject") if isinstance(row, dict) else None
        uri = subjects[0].get("uri") if isinstance(subjects, list) and subjects and isinstance(subjects[0], dict) else None
    if not isinstance(uri, str):
        return None
    path = os.path.normpath(os.path.join(folder, unquote(urlsplit(uri).path)))
    return path[len("roadmap/"):] if path.startswith("roadmap/") else None


def run_moves(plan_: Plan, cwd: Path, options: argparse.Namespace, log) -> list[dict]:
    """Each of the plan's moves with `autoform move`, in *cwd* (the scratch copy), whose wiki folder (the checkout's,
    graph/ or blueprint/) it moves in: the plans it prints."""
    name = wiki.VAULT.name
    results = []
    extra = [] if options.claims is None else ["--claims", options.claims]
    if options.allow_claimed:
        extra.append("--allow-claimed")
    for number, (old, new) in enumerate(plan_.moves, 1):
        command = autoform_command() + ["move", "--json", *extra, name, f"{name}/roadmap/{old}",
                                        f"{name}/roadmap/{new}"]
        result = subprocess.run(command, cwd=cwd, capture_output=True, text=True)
        if result.returncode != 0:
            raise Refused(f"autoform move {old} {new} refused (exit {result.returncode}): "
                          f"{(result.stderr or result.stdout).strip()}")
        results.append(json.loads(result.stdout))
        log(f"  [{number}/{len(plan_.moves)}] {old} -> {new}")
    return results


def run_moves_journaled(plan_: Plan, options: argparse.Namespace, log, journal: Journal) -> list[dict]:
    """Each of the plan's moves in the checkout itself (--whole-vault), as `autoform move` makes it
    (autoform_cli.__main__._move: move.plan_move, then move.apply_move), in this process, so that every file the move
    writes is known before it is written: apply_move writes exactly the plan's changes, each only if it still has the
    bytes the plan read (annotation_writer.write refuses otherwise). Each of them is kept in the journal first, with
    those bytes; one that changed since the plan read it is refused before anything of the move is written."""
    import hashlib

    from autoform_cli.graph import GraphValidationError
    from autoform_cli.move import CLAIMS, MoveError, apply_move, plan_move

    results = []
    blueprint = wiki.VAULT
    # The folder's page is edited after the moves by line numbers read when the plan was made (edited_body): each move
    # must read it as the plan did, as the run's own moves left it, or the run stops. Place edits pages by what they
    # link, from what the moves left of them, and has no such page.
    readme = (blueprint / "roadmap" / plan_.folder / "README.md").resolve() if plan_.source is not None else None
    expected = plan_.source.page if plan_.source is not None else None
    for number, (old, new) in enumerate(plan_.moves, 1):
        try:
            planned = plan_move(blueprint, str(blueprint / "roadmap" / old), str(blueprint / "roadmap" / new),
                                claims=CLAIMS if options.claims is None else options.claims,
                                allow_claimed=options.allow_claimed)
        except (MoveError, GraphValidationError) as error:
            raise Refused(f"autoform move {old} {new} refused: {'; '.join(error.issues)}") from None
        for path in planned.changes:
            if readme is not None and path.resolve() == readme and planned.expected.get(path) != hashlib.sha256(
                    expected).hexdigest():
                raise Changed(readme)
        absorbing = set()
        for path, data in planned.changes.items():
            # Kept as it was before the run (an earlier move of the run may have written it already), then checked as
            # it is now against what the plan read; and, before apply_move writes anything, what it will leave in it,
            # so that a stop right after apply_move, before this loop's next line, still finds it.
            known, last = journal.last(path)
            journal.keep(path)
            now = path.read_bytes() if path.is_file() else None
            if (hashlib.sha256(now).hexdigest() if now is not None else None) != planned.expected.get(path):
                raise Refused(f"autoform move {old} {new}: {path} changed after the move read it; run again")
            if known and now != last:
                # The move builds on a change someone else made since this run last knew the file.
                absorbing.add(path)
        # What the journal records for this move, so that a refusal can take it back.
        earlier = {path: list(journal.wrote.get(path, ())) for path in planned.changes}
        made = len(journal.made)
        for path, data in planned.changes.items():
            if data is not None:
                journal.parents(path)
            journal.mark(path, data)
        # Marked before apply_move runs, as its contents are, and taken back on a clean refusal.
        absorbing -= journal.absorbed
        journal.absorbed |= absorbing
        try:
            done = apply_move(planned)
        except MoveError as error:
            if not error.left:
                journal.absorbed -= absorbing
                # Autoform refused the move and put back all it had written ("nothing moved"): its contents are no
                # writes of this run, so the journal forgets them, and the folders it would have made. When it could
                # not put back a file (error.left), it may keep a new copy of it: all the move's contents stay, as for
                # an interrupted move, and the rollback restores or names each of its files.
                for path, states in earlier.items():
                    if states:
                        journal.wrote[path] = states
                    else:
                        journal.wrote.pop(path, None)
                del journal.made[made:]
            left = f"; autoform move could not restore {', '.join(error.left)}" if error.left else ""
            raise Refused(f"autoform move {old} {new} stopped: {'; '.join(error.issues)}{left}") from None
        for path, data in planned.changes.items():
            if path.resolve() == readme:
                expected = data
        if done.interrupted:
            raise KeyboardInterrupt
        results.append(json.loads(planned.to_json(dry_run=False)))
        log(f"  [{number}/{len(plan_.moves)}] {old} -> {new}")
    return results


def put(path: Path, data: bytes, journal: Journal | None, base: bytes | None) -> None:
    """Write *path*: through the journal in the checkout, only if it still holds *base*, the version *data* was made
    from (None: no file); directly in the scratch copy (no journal)."""
    if journal is not None:
        journal.write(path, data, base=base)
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)


def fix_subjects(vault: Path, plan_: Plan, journal: Journal | None = None) -> list[str]:
    """Rewrite the first subject of each moved page's row, its own file (fragments.link_name), that does not name the
    page's new path, keeping every other part of the row; the pages fixed."""
    fixed = []
    for _, new, article_id in plan_.moved:
        path = vault / "links" / fragments.link_name(article_id)
        if not path.is_file():
            continue  # moved_rows_problems names it
        base = path.read_bytes()
        row = fragments.decode_link(base, strict=True)
        if row_page(fragments.legacy_text(row)) == new:
            continue
        row["subject"][0]["uri"] = f"../roadmap/{new}"
        put(path, fragments.link_bytes(row)[1], journal, base)
        fixed.append(new)
    return fixed


def placeholders(vault: Path, plan_: Plan, journal: Journal | None = None) -> None:
    """Each new folder's page, its title alone, written before the moves so that each moves into a folder article."""
    for relative, text in plan_.pages.items():
        if relative != f"{plan_.folder}/README.md":
            put(vault / "roadmap" / relative, (text.split("\n", 1)[0] + "\n").encode("utf-8"), journal, None)


def write_pages(vault: Path, plan_: Plan, folder: Folder, journal: Journal | None = None) -> None:
    """The new folders' pages, and the folder's page edited from what `autoform move` left of it."""
    readme = vault / "roadmap" / plan_.folder / "README.md"
    read = readme.read_bytes()
    if journal is not None:
        # The edit applies line numbers read when the plan was made: the page must be the one the plan read, as this
        # run's moves left it (in the scratch copy, the copy was checked to hold the page the plan read).
        known, last = journal.last(journal.find(readme))
        if read != (last if known else folder.page):
            raise Changed(readme)
    text = read.decode("utf-8")
    _, body = sync.split_frontmatter(text)
    plan_.pages[f"{plan_.folder}/README.md"] = text[: len(text) - len(body)] + edited_body(
        folder, body, plan_.groups, plan_.mode == "parts")
    for relative, text in plan_.pages.items():
        path = vault / "roadmap" / relative
        # The folder's page is edited from what it held just now; a new folder's page was this run's (its stand-in, as
        # the moves left it): the last bytes the journal has this run leave in it.
        last = journal.wrote.get(path) if journal is not None else None
        put(path, text.encode("utf-8"), journal, read if relative == f"{plan_.folder}/README.md" else
            (last[-1] if last else None))


def changes_of(scratch: Scratch) -> tuple[dict[str, bytes], list[str]]:
    """The files the moves and the pages wrote in the copy, and those they removed, below the vault; stubs aside."""
    now = {path.relative_to(scratch.vault).as_posix(): path.read_bytes()
           for path in scratch.vault.rglob("*") if path.is_file()}
    written = {path: data for path, data in now.items()
               if scratch.snapshot.get(path) != data and path not in scratch.stubs}
    removed = sorted(path for path in scratch.snapshot if path not in now and path not in scratch.stubs)
    if touched := sorted(path for path in scratch.stubs if scratch.snapshot.get(path) != now.get(path)):
        raise Refused(f"autoform move changed pages the copy holds only as stand-ins: {', '.join(touched)}; run with "
                      "--whole-vault")
    return written, removed


def unstage(temporary: str) -> None:
    try:
        os.unlink(temporary)
    except FileNotFoundError:
        pass


def staging_folder(path: Path) -> Path:
    """Where a write of *path* is staged: its own folder, on the same file system, but for a file of the move ledger's
    scripts/card-moves.d, whose every entry the ledger's readers take for a fragment, staged in scripts/ instead."""
    ledger = wiki.ROOT / card_moves.FRAGMENTS
    return path.parent.parent if os.path.realpath(path.parent) == os.path.realpath(ledger) else path.parent


def stage(path: Path, data: bytes, mode: int | None = None) -> str:
    """*data*, complete and synced, in a temporary file on *path*'s file system (staging_folder), with *path*'s mode,
    or *mode*, or the umask's default for a new file, for os.replace to put at *path* whole: *path* then holds its old
    bytes or all the new ones, never part of them."""
    if mode is None:
        try:
            mode = stat.S_IMODE(os.stat(path).st_mode)
        except FileNotFoundError:
            umask = os.umask(0)
            os.umask(umask)
            mode = 0o666 & ~umask
    descriptor, temporary = tempfile.mkstemp(dir=staging_folder(path), prefix=f".{path.name}.", suffix=".partial")
    try:
        with os.fdopen(descriptor, "wb") as handle:
            handle.write(data)
            handle.flush()
            os.fsync(handle.fileno())
        os.chmod(temporary, stat.S_IMODE(mode))
    except BaseException:
        unstage(temporary)
        raise
    return temporary


class Changed(Refused):
    """A file the apply was about to write or remove no longer holds the version the plan read: someone else changed it
    during the run."""

    def __init__(self, path: Path) -> None:
        self.path = path
        try:
            shown = path.relative_to(wiki.ROOT)
        except ValueError:
            shown = path
        super().__init__(f"{shown}: changed during the run, after this read it; it is left as it is, and nothing is "
                         "written over it; run again")


class Journal:
    """Every file the apply writes in the checkout: the bytes it had before the run (None for no file), and every
    content this run may leave in it (None for no file), recorded before the write that leaves it, so that a stop at any
    point, an error, a short write or an interrupt included, finds each. A rollback (undo) puts back each file holding
    one of those, or its before bytes already, and leaves any other as it is, named: someone else changed it. A file
    this run never wrote is never touched. Every write of the run is staged whole (stage), then installed with
    os.replace."""

    def __init__(self) -> None:
        self.saved: dict[Path, tuple[bytes | None, int | None]] = {}
        #: For each file this run writes, every content it may leave in it, None for no file.
        self.wrote: dict[Path, list[bytes | None]] = {}
        self.made: list[Path] = []
        #: Each file a move of the run copies a file to, resolved, to the file it copies (move_map).
        self.copies: dict[Path, Path] = {}
        #: Each file a write of this run was made from a version holding someone else's change (not its bytes from
        #: before the run, nor what this run last left in it): never put back whole, which would undo that change.
        self.absorbed: set[Path] = set()

    def last(self, path: Path) -> tuple[bool, bytes | None]:
        """Whether the journal knows *path*, and what it holds as this run last knew it: what this run last left in it,
        or its bytes from before the run."""
        if self.wrote.get(path):
            return True, self.wrote[path][-1]
        if path in self.saved:
            return True, self.saved[path][0]
        return False, None

    def find(self, path: Path) -> Path:
        """The journal's own name for *path* (apply_move names files resolved), or *path*."""
        resolved = path.resolve()
        return next((known for known in self.saved if known.resolve() == resolved), path)

    def keep(self, path: Path) -> None:
        if path not in self.saved:
            if path.is_file():
                self.saved[path] = (path.read_bytes(), os.stat(path).st_mode)
            else:
                self.saved[path] = (None, None)

    def mark(self, path: Path, *states: bytes | None) -> None:
        """Before a write by someone this run calls (apply_move, say): its before bytes kept, and *states*, what that
        write may leave in it, recorded."""
        self.keep(path)
        self.wrote.setdefault(path, []).extend(states)

    def folder(self, path: Path) -> None:
        missing = []
        while not path.exists():
            missing.append(path)
            path = path.parent
        for folder in reversed(missing):
            folder.mkdir()
            self.made.append(folder)

    def parents(self, path: Path) -> None:
        """The folders above *path* that are not there yet, which a write by someone else will make: undo removes them
        once empty."""
        missing = []
        folder = path.parent
        while not folder.exists():
            missing.append(folder)
            folder = folder.parent
        self.made += [folder for folder in reversed(missing) if folder not in self.made]

    def write(self, path: Path, data: bytes, mode: int | None = None, *, base: bytes | None) -> None:
        """Write *data* at *path*, whole, only if *path* still holds *base*, the version the data was made from (None:
        no file): otherwise nothing is written and Changed is raised, for the apply to stop and roll back."""
        self.folder(path.parent)
        temporary = stage(path, data, mode)
        try:
            self._act(path, data, base, lambda: os.replace(temporary, path))
        finally:
            unstage(temporary)

    def remove(self, path: Path, *, base: bytes | None) -> None:
        """Remove *path* only if it still holds *base*, the version the plan read; otherwise raise Changed."""
        self._act(path, None, base, lambda: path.unlink() if base is not None else None)

    def _act(self, path: Path, data: bytes | None, base: bytes | None, act) -> None:
        known, last = self.last(path)
        # Decided before acting, like what the write may leave in the file: whether it is made from a version holding
        # someone else's change, so that a stop right after the write still finds the file marked.
        absorbing = known and base != last and path not in self.absorbed
        self.mark(path, data)
        if absorbing:
            self.absorbed.add(path)
        # Read, compare, act, with nothing in between: the file is written or removed only if it still holds the version
        # the plan read. A save landing after this read and before the os.replace or unlink, a window of two statements,
        # is not seen: POSIX has no compare-and-replace on a path, so the window cannot be closed, only kept this small.
        now = path.read_bytes() if path.is_file() else None
        if now != base:
            self.wrote[path].pop()
            if not self.wrote[path]:
                del self.wrote[path]
            if absorbing:
                self.absorbed.discard(path)
            raise Changed(path)
        act()

    def undo(self) -> tuple[list[str], list[str], list[str]]:
        """Put back, whole, each file this run wrote that holds what this run may have left in it, and remove the
        folders made once empty; then check that each of them has its before bytes. A file that may be the only copy
        left of another file's bytes from before the run is put back only once that file has them again: a moved
        file's new copy (copies) while its old path does not hold its bytes from before, or a file holding exactly the
        bytes from before of a file that does not; otherwise it is kept. What is not back, the files someone else changed
        during the run, which are left as they are, and the copies kept."""
        left, changed, kept = [], [], []
        written = {path for path in self.saved if path in self.wrote}

        def now_of(path: Path) -> bytes | None:
            return path.read_bytes() if path.is_file() else None

        def back(path: Path) -> bool:
            return now_of(path) == self.saved[path][0]

        def originals(path: Path, now: bytes | None) -> list[Path]:
            """The files whose bytes from before *path* may be the only copy of."""
            found = [other for other in written if other != path and now is not None and self.saved[other][0] == now]
            source = self.copies.get(path.resolve())
            return found + [other for other in written if source is not None and other != path
                            and other.resolve() == source and other not in found]

        def settle(path: Path) -> str:
            """Judge *path* on its live bytes and, when it holds what this run left in it and is no other file's only
            copy, put it back: "same", "changed", "waiting", "error" or "done". Nothing is judged on bytes read earlier:
            every step that removes or replaces a file reads it again just before."""
            data, mode = self.saved[path]
            while True:
                try:
                    now = now_of(path)
                    if now == data:
                        return "same"
                    if now not in self.wrote[path]:
                        return "changed"
                    if path in self.absorbed:
                        # What this run wrote here holds someone else's change made during the run: putting back the
                        # bytes from before would undo it, so the file is left as it is, and named.
                        return "changed"
                    if any(not back(other) for other in originals(path, now)):
                        return "waiting"
                    if data is not None:
                        path.parent.mkdir(parents=True, exist_ok=True)
                    staged = stage(path, data, mode) if data is not None else None
                except OSError as error:
                    left.append(f"{path}: {error}")
                    return "error"
                try:
                    # Read, compare, act, with nothing in between: the bytes judged above are read again, and the file
                    # is removed or replaced (os.replace of the staged copy) only if it still holds them. A save landing
                    # after this read and before the unlink or replace, a window of two statements, is not seen: POSIX
                    # has no compare-and-replace on a path, so the window cannot be closed, only kept this small.
                    if now_of(path) != now:
                        continue
                    if staged is None:
                        path.unlink()
                    else:
                        os.replace(staged, path)
                        staged = None
                except OSError as error:
                    left.append(f"{path}: {error}")
                    return "error"
                finally:
                    if staged is not None:
                        unstage(staged)
                return "done"

        waiting = []
        for path in reversed(list(self.saved)):
            if path in self.wrote and (state := settle(path)) in ("changed", "waiting"):
                (changed.append(str(path)) if state == "changed" else waiting.append(path))
        # Then each file that may be another's only copy, judged again on its live bytes each time, once each of those
        # others has its bytes from before again.
        while waiting:
            states = {path: settle(path) for path in waiting}
            changed += [str(path) for path, state in states.items() if state == "changed"]
            still = [path for path, state in states.items() if state == "waiting"]
            if len(still) == len(waiting):
                break
            waiting = still
        for path in waiting:
            now = now_of(path)
            for other in originals(path, now):
                if not back(other):
                    state = "holds someone else's version" if other.exists() else "is gone"
                    kept.append(f"original of {other} kept at {path}; {other} {state}")
        for folder in reversed(self.made):
            try:
                folder.rmdir()
            except OSError:
                pass
        # A full restore is said only of a checked one: each file this run wrote, but those someone else changed and
        # the copies kept, has its before bytes.
        named = {entry.split(": ", 1)[0] for entry in left} | set(changed) | {str(path) for path in waiting}
        for path, (data, _) in self.saved.items():
            if path in self.wrote and str(path) not in named:
                now = path.read_bytes() if path.is_file() else None
                if now != data:
                    left.append(f"{path}: not back to its bytes before the run")
        return left, changed, kept


def copy_back(scratch: Scratch, written: dict[str, bytes], removed: list[str], journal: Journal) -> None:
    """Write the copy's changes into the checkout, each file whole, a row's own file among them, over a file that must
    still read as it was copied; anything else is an error, and the journal puts back what was written."""
    real = wiki.VAULT
    # Before anything is written: each file the copy changed or removed must read in the checkout as it was copied, and
    # each file it made must not be there, so that nothing the copy did not hold is ever written over.
    for relative in sorted(set(written) | set(removed)):
        target = real / relative
        if relative in scratch.snapshot:
            if not target.is_file() or target.read_bytes() != scratch.snapshot[relative]:
                raise RuntimeError(f"{relative}: changed in the checkout while the copy moved it; nothing is copied back")
        elif os.path.lexists(target):
            raise RuntimeError(f"{relative}: the copy's moves made it, but the checkout has one already, which they "
                               "would write over; nothing is copied back")
    for relative, data in sorted(written.items()):
        source = scratch.vault / relative
        # Each file only if it still holds what was copied (or is still absent): checked again just before each write,
        # since a save may land while the files before it are written.
        journal.write(real / relative, data, os.stat(source).st_mode, base=scratch.snapshot.get(relative))
    for relative in removed:
        journal.remove(real / relative, base=scratch.snapshot[relative])
    # Folders the moves emptied go, as `autoform move` removes them.
    for relative in sorted({str(PurePosixPath(path).parent) for path in removed}, key=lambda path: -path.count("/")):
        folder = real / relative
        while folder != real and folder.is_dir() and not any(folder.iterdir()):
            folder.rmdir()
            folder = folder.parent


# Applying ------------------------------------------------------------------------------------------------------------


def git(*arguments: str) -> str:
    return subprocess.run(["git", *arguments], cwd=wiki.ROOT, capture_output=True, text=True, check=True).stdout


def on_base(ledger: list[dict], base: str, folder: str, fragment_rows: list[tuple[str, dict]]) -> list[dict]:
    """The rows of *ledger* whose old address the commit *base* has, as a page or a folder page below the roadmap's
    folder *folder* (read from Git's tree alone), or that a move of the branch's own fragments (of *fragment_rows*,
    those of fragments *base* lacks) moved there: a page or folder page the branch added since *base* never had an old
    address, so no row moves it (the ledger check finds nothing there to move). *fragment_rows* are fragment_rows()'s,
    each a valid row; a card's or statement's retirement moves nothing. A commit or tree Git cannot read is its error
    (graph_folder.FolderError, subprocess.CalledProcessError, Unreadable), never taken for an absence."""
    roadmap = f"{graph_folder.at(base, wiki.ROOT)}/{graph_folder.ROADMAP}"
    listed = set(git("ls-tree", "-r", "-z", "--name-only", base, "--", f"{roadmap}/{folder}/").split("\0"))
    published = fragment_names(base, f"--base {base}")
    moved_in = {(kind, row["to"]) for path, row in fragment_rows if PurePosixPath(path).name not in published
                and (kind := card_moves.row_kind(row)) in ("page", "folder")}

    def had(row: dict) -> bool:
        kind = "folder" if "folder" in row else "page"
        return (f"{roadmap}/{row[kind]}{'/README.md' if kind == 'folder' else '.md'}" in listed
                or (kind, row[kind]) in moved_in)

    return [row for row in ledger if had(row)]


def stale_base(name: str, sha: str) -> str | None:
    """Why the commit *sha* (given as *name*) is no base for this branch: it is not in HEAD's history."""
    if subprocess.run(["git", "merge-base", "--is-ancestor", sha, "HEAD"], cwd=wiki.ROOT,
                      capture_output=True).returncode == 0:
        return None
    return (f"--base {name} ({sha[:12]}) is not in this branch's history: merge {name} into the branch first, or pass "
            "a --base the branch contains")


class Unreadable(Exception):
    """A commit or tree Git cannot read, where the ledger's ownership needs it: never taken for an absence."""


def fragment_names(commit: str, label: str) -> set[str]:
    """The names in scripts/card-moves.d at *commit* (called *label* in a refusal), read from Git's trees alone. None
    when that tree has no such folder, a confirmed absence (`git ls-tree COMMIT -- scripts/card-moves.d/` lists nothing
    and succeeds); a commit or tree Git cannot read raises Unreadable."""
    try:
        listed = git("ls-tree", "-z", "--name-only", commit, "--", f"{card_moves.FRAGMENTS}/")
    except subprocess.CalledProcessError as error:
        reason = (error.stderr or "").strip().splitlines()
        raise Unreadable(f"{label} ({commit[:12]}): its {card_moves.FRAGMENTS} cannot be read from Git"
                         + (f" ({reason[-1]})" if reason else "")) from None
    return {PurePosixPath(path).name for path in listed.split("\0") if path}


@dataclass(frozen=True)
class Sources:
    """Where a fragment may have come from other than this branch (published_commits): *origin*, origin/main's commit,
    or None when there is no such ref; *commits*, every such commit, with its name, origin/main's included; *unknown*,
    the remotes the checkout knows that have no main branch, whose publications cannot be read."""
    origin: str | None
    commits: tuple[tuple[str, str], ...]
    unknown: tuple[str, ...] = ()

    def unknown_problem(self, what: str) -> str | None:
        """Why whether *what* is published cannot be told: a remote with no main branch; None when every remote has
        one."""
        if not self.unknown:
            return None
        names = ", ".join(self.unknown)
        return (f"remote{'s' if len(self.unknown) > 1 else ''} {names} "
                f"{'have' if len(self.unknown) > 1 else 'has'} no main branch: cannot tell whether {what} is published")


def readable(commit: str, label: str) -> str:
    """*commit*, once Git has read it as a commit (`git cat-file -e`); one it cannot read raises Unreadable."""
    if subprocess.run(["git", "cat-file", "-e", f"{commit}^{{commit}}"], cwd=wiki.ROOT,
                      capture_output=True).returncode != 0:
        raise Unreadable(f"{label} ({commit[:12]}): its commit cannot be read from Git")
    return commit


def ref_commit(ref: str, label: str) -> str | None:
    """The commit the ref *ref* (a full ref name) names. None when there is no such ref: `git rev-parse --verify
    --quiet` reads the ref alone and finds none (`git show-ref --verify` would not do: it fails alike on a ref whose
    object is missing). A ref that exists but whose commit Git cannot read (`git cat-file -e`) raises Unreadable,
    never taken for an absent one."""
    found = subprocess.run(["git", "rev-parse", "--verify", "--quiet", ref], cwd=wiki.ROOT, capture_output=True,
                           text=True)
    if found.returncode != 0 or not found.stdout.strip():
        return None
    return readable(found.stdout.strip(), label)


#: The files Git keeps while a merge, cherry-pick, revert or rebase is in progress: each a commit id per line (two or
#: more in MERGE_HEAD for an octopus merge), or a folder.
OPERATION_FILES = (("MERGE_HEAD", "a merge"), ("CHERRY_PICK_HEAD", "a cherry-pick"), ("REVERT_HEAD", "a revert"),
                   ("REBASE_HEAD", "a rebase"))
OPERATION_FOLDERS = (("rebase-merge", "a rebase"), ("rebase-apply", "a rebase or git am"),
                     ("sequencer", "a cherry-pick or revert"))


def git_path(name: str) -> Path:
    """The path of *name* in the checkout's Git folder (`git rev-parse --git-path`), its worktree's own included."""
    return wiki.ROOT / git("rev-parse", "--git-path", name).strip()


def operation_heads() -> list[tuple[str, str]]:
    """Every commit id in MERGE_HEAD, CHERRY_PICK_HEAD, REVERT_HEAD and REBASE_HEAD, each line of each read, with its
    name; one Git cannot read raises Unreadable."""
    found = []
    for name, _ in OPERATION_FILES:
        try:
            lines = git_path(name).read_text(encoding="utf-8").splitlines()
        except FileNotFoundError:
            continue
        for number, line in enumerate(lines, 1):
            if words := line.split():
                label = name if number == 1 else f"{name} (line {number})"
                found.append((label, readable(words[0], label)))
    return found


def remote_names() -> list[str]:
    """Every remote the checkout knows: those configured (`git remote`), and, for remote-tracking refs no configured
    remote holds (refs made by hand, say), the first component of their names below refs/remotes/."""
    configured = [name for name in git("remote").splitlines() if name]
    names = dict.fromkeys(configured)
    for ref in git("for-each-ref", "--format=%(refname)", "refs/remotes/").splitlines():
        rest = ref.removeprefix("refs/remotes/")
        if rest and not any(rest.startswith(f"{name}/") for name in configured):
            names.setdefault(rest.split("/", 1)[0])
    return list(names)


def published_commits() -> Sources:
    """The commits whose fragments are published, besides BASE's: `<remote>/main` for every remote the checkout knows
    (remote_names), whatever --base says and however it is spelt, whichever branch the checkout tracks; and every
    commit of MERGE_HEAD (an octopus merge's included), CHERRY_PICK_HEAD, REVERT_HEAD and REBASE_HEAD. A topic branch,
    the pull request's own pushed one included, is none of them. A remote with no main branch is listed as unknown:
    what it publishes cannot be told, so adding to a fragment refuses while it is there (ledger_target). A ref that
    does not exist is skipped; one that exists but that Git cannot read raises Unreadable."""
    origin = ref_commit("refs/remotes/origin/main", "origin/main")
    commits: list[tuple[str, str]] = [("origin/main", origin)] if origin else []
    unknown: list[str] = []
    for remote in remote_names():
        main = origin if remote == "origin" else ref_commit(f"refs/remotes/{remote}/main", f"{remote}/main")
        if not main:
            unknown.append(remote)
        elif remote != "origin":
            commits.append((f"{remote}/main", main))
    return Sources(origin, tuple(commits) + tuple(operation_heads()), tuple(unknown))


def operation_in_progress() -> str | None:
    """Why no regroup may run now: a merge, cherry-pick, revert or rebase in progress in the checkout, whose staged
    files, fragments included, are not yet this branch's. Told from the presence of Git's own files for them
    (`git rev-parse --git-path`), whatever they hold."""
    for name, what in OPERATION_FILES + OPERATION_FOLDERS:
        if os.path.lexists(git_path(name)):
            return f"{what} is in progress ({name}): finish or abort it first"
    return None


def new_fragments(base: str, fragments: int | None) -> list[str]:
    """The fragments of the checkout's scripts/card-moves.d (``fragments``, a descriptor; None for a missing folder)
    that the commit *base* does not have, as card_moves.py check --base BASE counts them."""
    if fragments is None:
        return []
    at_base = fragment_names(base, f"--base {base}")
    return sorted(name for name in os.listdir(fragments) if name not in at_base)


def merged_in(name: str, base: str) -> tuple[str, str] | None:
    """The newest merge on HEAD's first-parent line since the commit *base* that has the fragment *name* in one of its
    other parents, and that parent; None when there is none. The fragment is then on a line of history the branch
    merged in, whichever commit added it: main's, when the branch merges a newer main while origin/main lags (main
    takes in each pull request's fragment by such a merge), the branch's own once main has merged it and the branch
    merges that main back, or one that `git pull` merged from the branch's pushed copy or a co-author's branch.
    Rebasing onto such a line instead (`git pull --rebase`) leaves no such merge, so the fragment can be named. This
    reads the local history alone, not what main has published since origin/main was fetched. A commit or tree Git
    cannot read raises Unreadable."""
    try:
        merges = git("rev-list", "--first-parent", "--min-parents=2", "--parents", "HEAD", f"^{base}").splitlines()
    except subprocess.CalledProcessError as error:
        reason = (error.stderr or "").strip().splitlines()
        raise Unreadable(f"HEAD ({base[:12]}..HEAD): its merges cannot be read from Git"
                         + (f" ({reason[-1]})" if reason else "")) from None
    for merge, _, *others in (line.split() for line in merges):
        for parent in others:
            if name in fragment_names(parent, f"a parent of the merge {merge[:12]}"):
                return merge, parent
    return None


def ledger_target(base: str, published: Sources, named: str | None = None,
                  shown: str | None = None) -> tuple[str | None, str | None]:
    """Where this run's ledger rows go, and why they can go nowhere, or None. Read without writing anything.

    A run writes its own new fragment; it adds to an existing one only when the editor names it (*named*, --fragment
    NAME). One fragment holds a pull request's rows (docs/graph/rules.md), so a run without --fragment refuses, naming
    them, while the checkout holds a fragment that *base* lacks and that none of the *published* commits
    (published_commits: the main branches and any operation in progress) has; those commits only spare a refusal for
    fragments a main branch or an operation brought in, and never pick a fragment to write to. While a remote has no
    main branch, whether such a fragment is published cannot be told, and the refusal says so. A named fragment must
    be one of the checkout's that *base* lacks, that origin/main (which must exist) and every other published commit
    lack, that no line of history the branch merged in has (merged_in: main's, merged while origin/main lags, say),
    and the branch's only such fragment, with no remote lacking a main branch. A commit or tree this needs that Git
    cannot read refuses, naming it. *shown* names BASE in a refusal (--base as given)."""
    shown = shown or base
    if problem := card_moves.checkout_problem():
        return None, f"the ledger fragment cannot be made: {problem}"
    try:
        scripts, fragments = card_moves.ledger_folders(make=False)
    except card_moves.FolderRefused as refused:
        return None, f"the ledger fragment cannot be made: {refused}"
    try:
        def listed(names: list[str]) -> str:
            return ", ".join(f"{card_moves.FRAGMENTS}/{name}" for name in names)

        new = new_fragments(base, fragments)
        elsewhere = set().union(*(fragment_names(commit, label) for label, commit in published.commits))
        own = [name for name in new if name not in elsewhere]
        if named is None:
            if own and (problem := published.unknown_problem(listed(own))):
                return None, (f"{problem}: fetch its main branch, or pass a --base that has "
                              f"{'it' if len(own) == 1 else 'them'}")
            if own:
                return None, (f"the branch already has fragments that {shown} lacks: {listed(own)}. One fragment holds "
                              "a pull request's rows (docs/graph/rules.md), and a run writes a new one only while there "
                              "is none: pass --fragment NAME to add the rows to the branch's own, or, if they came "
                              "from main, fetch origin/main first, or pass a --base that has them")
            return None, None
        if problem := card_moves.name_problem(named):
            return None, f"--fragment {named}: {problem}"
        if published.origin is None:
            return None, (f"--fragment {named}: there is no origin/main here, so that it is not a fragment main "
                          "published cannot be checked: fetch origin/main first")
        if problem := published.unknown_problem(named):
            return None, f"--fragment {named}: {problem}: fetch its main branch first"
        if named not in new:
            return None, (f"--fragment {named}: not a fragment of this checkout that {shown} lacks "
                          f"({'its base has it' if named in fragment_names(base, '--base') else 'no such fragment'})")
        if holders := [label for label, commit in published.commits if named in fragment_names(commit, label)]:
            return None, f"--fragment {named}: a fragment {', '.join(holders)} has, published, which is never edited"
        if came := merged_in(named, base):
            return None, (f"--fragment {named}: the merge {came[0][:12]} merged in {came[1][:12]}, which has it: "
                          "it may be a fragment main has published since origin/main was last fetched, which is never "
                          "edited: fetch origin/main first; or, if `git pull` made that merge from the branch's pushed "
                          "copy or a co-author's branch, rebase onto that line instead (git pull --rebase), which "
                          "leaves no such merge")
        if others := [name for name in own if name != named]:
            return None, (f"--fragment {named}: the branch also has fragments that {shown} lacks ({listed(others)}); "
                          "one fragment holds a pull request's rows")
        if not stat.S_ISREG(os.stat(named, dir_fd=fragments, follow_symlinks=False).st_mode):
            return None, f"{card_moves.FRAGMENTS}/{named}: not a regular file"
        return named, None
    except Unreadable as unreadable:
        return None, f"{unreadable}; whose fragments are whose cannot be told"
    finally:
        os.close(scripts)
        if fragments is not None:
            os.close(fragments)


def write_fragment(slug: str, base: str, rows: list[dict], journal: Journal, named: str | None = None,
                   shown: str | None = None) -> Path:
    """The ledger rows *rows*, in the checkout card_moves binds to (card_moves.checkout_problem), its scripts/ and
    scripts/card-moves.d opened without following a link (card_moves.ledger_folders). The selection is made again
    here, just before writing, on what Git holds now (ledger_target, published_commits): an operation begun during
    the run, or a source that now has the named fragment, refuses, and the run rolls back.
    - appended, through the journal, to the fragment *named* (--fragment);
    - otherwise in a new fragment, made as `card_moves.py new-moves SLUG --base BASE` makes one
      (card_moves.made_fragment): named by card_moves.fresh_name, written whole to a temporary file in scripts/, synced,
      then given its name in scripts/card-moves.d with os.link, which never takes a name already there. No partial
      file ever sits in scripts/card-moves.d, whose every entry the ledger's readers take for a fragment.
    Either way the fragment is in the journal before it is written, so that a stop at any point puts it back."""
    text = "".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows).encode("utf-8")
    if named is not None and (problem := operation_in_progress()):
        raise Refused(f"--fragment {named}: {problem}")
    try:
        published = published_commits()
    except Unreadable as unreadable:
        raise Refused(f"{unreadable}; whose fragments are whose cannot be told") from None
    name, problem = ledger_target(base, published, named, shown)
    if problem:
        raise Refused(problem)
    folder = wiki.ROOT / card_moves.FRAGMENTS
    if name is not None:
        path = folder / name
        current = path.read_bytes()
        joined = current + (b"\n" if current and not current.endswith(b"\n") else b"") + text
        journal.write(path, joined, base=current)
        return path
    if not os.path.lexists(folder):
        journal.parents(folder / "x")
    try:
        scripts, fragments = card_moves.ledger_folders(make=True)
    except card_moves.FolderRefused as refused:
        raise Refused(f"the ledger fragment cannot be made: {refused}") from None
    try:
        name, problem = card_moves.fresh_name(slug, fragments, base)
        if problem:
            raise Refused(f"card_moves.py new-moves would refuse: {problem}")
        path = folder / name
        journal.mark(path, text)
        temporary = f".{name}.{secrets.token_hex(6)}.partial"
        descriptor = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644, dir_fd=scripts)
        try:
            with os.fdopen(descriptor, "wb") as handle:
                handle.write(text)
                handle.flush()
                os.fsync(handle.fileno())
            try:
                os.link(temporary, name, src_dir_fd=scripts, dst_dir_fd=fragments, follow_symlinks=False)
            except FileExistsError:
                del journal.saved[path], journal.wrote[path]
                raise Refused(f"{card_moves.FRAGMENTS}/{name} is there already; run again in a second") from None
        finally:
            try:
                os.unlink(temporary, dir_fd=scripts)
            except FileNotFoundError:
                pass
        return path
    finally:
        os.close(scripts)
        os.close(fragments)


def moved_rows_problems(plan_: Plan) -> list[str]:
    """Each moved page or folder page whose row, its own file (sync_wiki.row_file), is gone, holds another id, or is not
    read by the sync as about its new path. The file is read as the sync reads it (fragments.Worktree), through no
    symbolic link."""
    problems = []
    tree, folder = sync.links_tree()
    for _, new, article_id in plan_.moved:
        path = f"{folder}/links/{fragments.link_name(article_id)}"
        try:
            row = fragments.decode_link(tree.read([path])[path], strict=True)
        except fragments.SymbolicLinkError:
            problems.append(f"{new}: the file of its row ({article_id}) is a symbolic link, which the sync refuses")
            continue
        except (OSError, ValueError):
            problems.append(f"{new}: its row ({article_id}) is gone")
            continue
        if row.get("id") != article_id:
            problems.append(f"{new}: the file of its row ({article_id}) holds the id {row.get('id')}")
        elif (page := sync.page_key(row)) != new:
            problems.append(f"{new}: its row ({article_id}) names {page}")
    return problems


def insert_new_rows(plan_: Plan, journal: Journal) -> list[dict]:
    """Give each new folder page's row a fresh article id and write it, a file of its own (fragments.link_bytes),
    through the journal; the rows."""
    taken = taken_ids()
    for row in plan_.rows:
        row["id"] = sync.new_article_id(taken)
        name, data = fragments.link_bytes(row)
        journal.write(sync.LINKS / name, data, base=None)
    return plan_.rows


def base_problem(slug: str, base: str, published: Sources, named: str | None = None,
                 shown: str | None = None) -> str | None:
    """Why this run's ledger rows could not be written against *base*, read before anything is written: why
    card_moves.py new-moves would refuse to start a fragment (card_moves.fresh_name, which writes nothing: a base whose
    move ledger cannot be read in full, say), or why they could go neither to a fragment of the branch nor to a new
    one (ledger_target: an unnamed committed fragment, say)."""
    _, problem = card_moves.fresh_name(slug, None, base)
    if problem:
        return f"card_moves.py new-moves would refuse: {problem}"
    return ledger_target(base, published, named, shown)[1]


def check_base(base: str, published: Sources) -> str:
    """The commit the final ledger check compares with: the newest commit of origin/main this branch holds (their merge
    base) when BASE is in its history, as CI compares a pull request with main; else BASE. Fragments that main merged
    after an older BASE are then the base's, as they are: counted new beside BASE, two of them that touch one address
    would fail the check's guard against each other, whatever this run wrote."""
    if published.origin is None:
        return base
    try:
        newest = git("merge-base", "HEAD", published.origin).strip()
    except subprocess.CalledProcessError:
        return base
    if newest and subprocess.run(["git", "merge-base", "--is-ancestor", base, newest], cwd=wiki.ROOT,
                                 capture_output=True).returncode == 0:
        return newest
    return base


def main_base(published: Sources) -> str:
    """The commit whose pages have an old address: the newest commit of origin/main this branch holds (their merge
    base), as CI's page check compares a pull request with main, whether BASE is older or newer (a branch stacked on
    another unmerged one, given that one as BASE). No origin/main, or no merge base Git can find (a shallow clone, say),
    raises Unreadable: never BASE, HEAD or another remote's main in its place, whose pages may be the branch's own or
    stale."""
    if published.origin is None:
        raise Unreadable("there is no origin/main here: fetch origin/main first")
    try:
        found = git("merge-base", "HEAD", published.origin).strip()
    except subprocess.CalledProcessError:
        found = ""
    if not found:
        raise Unreadable(f"origin/main ({published.origin[:12]}) and HEAD have no merge base Git can find here (a "
                         "shallow clone?): fetch their history first")
    return found


def fragment_rows() -> tuple[list[tuple[str, dict]], list[str]]:
    """Every row of the checkout's fragments (scripts/card-moves.d, not the frozen file), each with its file's path,
    once each is a ledger row as card_moves.check reads a row alone; and, by file and line, what is not: not JSON, not
    an object of non-empty strings, not one of the four kinds (card_moves.ROW_KEYS), or an id that is no article id or
    an address that is no path below roadmap/; with what card_moves.read_ledger finds wrong with the files. Read before
    anything is planned or written, so that such a row refuses the run with nothing written; the rows are the ones
    on_base then reads, so that what it takes for a move is a valid row. A checkout without the frozen file has no
    ledger to read here."""
    try:
        files, found = card_moves.read_ledger(wiki.ROOT / "scripts")
    except FileNotFoundError:
        return [], []
    rows = []
    for path, data in files:
        if path == card_moves.FROZEN:
            continue
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError:
            found.append(f"{path}: not UTF-8")
            continue
        for number, line in enumerate(text.splitlines(), 1):
            if not line.strip():
                continue
            where = f"{path} line {number}"
            try:
                row = json.loads(line)
            except ValueError:
                found.append(f"{where}: not JSON")
                continue
            kind = card_moves.row_kind(row) if isinstance(row, dict) else None
            if kind is None or not all(isinstance(value, str) and value for value in row.values()):
                found.append(f"{where}: no row of the ledger (an object of non-empty strings, with the keys of a "
                             "move or a retirement)")
                continue
            move = kind in ("page", "folder")
            ids = ("article_id",) if move else (kind, "replaced_by")
            addresses = (kind, "to") if move else ("folder" if kind == "card" else "page",)
            if not (all(card_moves.ARTICLE_ID.fullmatch(row[key]) for key in ids)
                    and all(card_moves.valid_address(row[key]) for key in addresses)):
                found.append(f"{where}: an id that is no article id, or an address that is no path below roadmap/")
                continue
            rows.append((path, row))
    return rows, found


def run_checks(base: str, log) -> list[tuple[str, int, str]]:
    found = []
    scripts = wiki.ROOT / "scripts" / "graph"
    commands = [
        ("card_moves.py check", [sys.executable, str(scripts / "card_moves.py"), "check", "--base", base]),
        # The rows' and placements' own files, as the run left them: canonical bytes, each where its id or module
        # puts it.
        ("fragments.py check", [sys.executable, "-I", str(scripts / "fragments.py"), "check"]),
        ("autoform check", autoform_command() + ["check", wiki.VAULT.name, "--lean-root", "."]),
    ]
    for name, command in commands:
        result = subprocess.run(command, cwd=wiki.ROOT, capture_output=True, text=True)
        output = (result.stdout + result.stderr).strip()
        found.append((name, result.returncode, output))
        log(f"{name}: exit {result.returncode}")
        for line in output.splitlines():
            log(f"  {line}")
    return found


def describe(plan_: Plan, log) -> None:
    log(f"regroup {plan_.mode} {plan_.folder} (base {plan_.base})")
    log("new folders:")
    for top in plan_.groups:
        for group in all_groups(top):
            log(f"  + {group.path}/  {group.title!r}" + (f"  navigation: {group.navigation}" if group.navigation else "")
                + f"  ({sum(1 for _ in leaves(group))} entries)")
    log(f"moves ({len(plan_.moves)}, each with autoform move, in order):")
    for old, new in plan_.moves:
        log(f"  {old} -> {new}")
    log(f"ledger rows ({len(plan_.ledger)}):")
    for row in plan_.ledger:
        log(f"  {json.dumps(row, ensure_ascii=False)}")
    log("new rows (ids given when written):")
    for row in plan_.rows:
        log(f"  {json.dumps(row, ensure_ascii=False)}")
    for relative, text in plan_.pages.items():
        log(f"page {relative}:")
        for line in text.rstrip("\n").split("\n"):
            log(f"  | {line}")
    if plan_.taxonomy is not None:
        import difflib

        log("graph/taxonomy.json:")
        for line in difflib.unified_diff(plan_.taxonomy_base.split("\n"), plan_.taxonomy.split("\n"), lineterm="", n=0):
            if not line.startswith(("---", "+++", "@@")):
                log(f"  {line[:1]} {line[1:]}")
    for module, (read, value) in plan_.placements.items():
        log(f"graph/taxonomy/{module}.json: {'+' if read is None else '~'} {placement_text(value)}")
    for note in plan_.notes:
        log(f"note: {note}")
    if plan_.mode == "place":
        log("place:")
        for line in plan_.report:
            log(f"  {line}")


def _stop(signum: int, frame) -> None:
    """SIGTERM or SIGHUP in the run's own process: stop it as Ctrl-C does. A process forked from it (a worker of the
    scan's multiprocessing pool, which the pool ends with SIGTERM) inherits this handler, and ends as the signal's
    default would, never running any of the run's code."""
    if os.getpid() != getattr(_stop, "owner", os.getpid()):
        signal.signal(signum, signal.SIG_DFL)
        os.kill(os.getpid(), signum)
        return
    raise KeyboardInterrupt(signal.Signals(signum).name)


@contextlib.contextmanager
def _held():
    """While the rollback runs, SIGINT, SIGTERM and SIGHUP are held off (noted, not acted on), so that a second stop
    never cuts it short; the handlers are put back after."""
    held: list[int] = []
    # A signal ignored when the run started (SIGHUP under nohup, say) stays ignored.
    signums = [signum for signum in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)
               if signal.getsignal(signum) is not signal.SIG_IGN]
    before = {signum: signal.signal(signum, lambda number, frame: held.append(number)) for signum in signums}
    try:
        yield held
    finally:
        for signum, handler in before.items():
            signal.signal(signum, handler)


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description="Move entries of a wiki folder into a new folder below it.",
                                     formatter_class=argparse.RawDescriptionHelpFormatter, epilog=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("folder")
    common.add_argument("--dry-run", action="store_true", help="write nothing in the checkout")
    common.add_argument("--plan-only", action="store_true", help="print the plan; run no autoform move")
    common.add_argument("--slug", help="the ledger fragment's slug (default regroup-MODE-FOLDER)")
    common.add_argument("--base", default="origin/main",
                        help="the commit the ledger and its check compare with (default origin/main, as new-moves)")
    common.add_argument("--fragment", metavar="NAME",
                        help="add the rows to this fragment of the branch (a name in scripts/card-moves.d that --base "
                             "and every remote's main branch lack, and that no line of history the branch merged in "
                             "has: fetch origin/main first, and pull with --rebase); without it, the run writes a new "
                             "fragment, and refuses while the branch already has one")
    common.add_argument("--skip-checks", action="store_true")
    common.add_argument("--whole-vault", action="store_true", help="run autoform move on the checkout itself")
    common.add_argument("--claims", metavar="DIR_OR_URL",
                        help="passed to autoform move: where claims-public.json.gz is")
    common.add_argument("--allow-claimed", action="store_true", help="passed to autoform move")
    common.add_argument("--keep-scratch", action="store_true")
    nest = sub.add_parser("nest", parents=[common])
    nest.add_argument("entries", nargs="+")
    nest.add_argument("--title", required=True)
    nest.add_argument("--name")
    nest.add_argument("--description")
    nest.add_argument("--navigation", choices=NAVIGATIONS)
    parts = sub.add_parser("parts", parents=[common])
    parts.add_argument("--part-titles", choices=("numbered", "ranges"))
    sub.add_parser("by-module", parents=[common])
    place = sub.add_parser("place", parents=[common])
    place.add_argument("--plan", required=True, metavar="FILE",
                       help="the reviewed plan: JSON Lines, one topic of FOLDER a line (see the module's docstring)")
    place.add_argument("--held", metavar="FILE", help="the article ids of live holds, one a line")
    options = parser.parse_args(argv)
    # The moves run in the scratch copy, so a folder of claims is read from here.
    if options.claims is not None and not re.match(r"https?://", options.claims):
        options.claims = os.path.abspath(options.claims)

    def log(line: str) -> None:
        print(line, flush=True)

    # The regroup moves the wiki's pages: a checkout whose folder cannot be told, or whose files and commit are in two
    # layouts, stops here before anything is written (graph_folder.consistent).
    try:
        graph_folder.consistent(wiki.ROOT)
    except graph_folder.FolderError as error:
        print(f"error: {error} (nothing written)", file=sys.stderr)
        return 2

    try:
        options.base_sha = git("rev-parse", "--verify", f"{options.base}^{{commit}}").strip()
    except subprocess.CalledProcessError:
        print(f"error: --base {options.base}: no commit", file=sys.stderr)
        return 2
    # The ledger check compares with BASE, which must be in the branch: one the branch has not merged makes the check
    # fail on fragments the branch never had, and the fragments the branch lacks are the base's, not the branch's own.
    if problem := stale_base(options.base, options.base_sha):
        print(f"error: {problem} (nothing written)", file=sys.stderr)
        return 1
    # A merge, cherry-pick, revert or rebase in progress stages files, fragments included, that are not yet the
    # branch's: no regroup runs then.
    if problem := operation_in_progress():
        print(f"error: {problem} (nothing written)", file=sys.stderr)
        return 1
    # The fragments' rows are read whole first: a malformed one refuses the run before anything is planned.
    rows_read, problems = fragment_rows()
    if problems:
        print(f"error: the ledger cannot be read: {'; '.join(problems[:10])} (nothing written)", file=sys.stderr)
        return 1
    folder = roadmap_id(options.folder)
    try:
        plan_ = plan(options.mode, folder, options)
    except Refused as refused:
        print(f"error: {refused} (nothing written)", file=sys.stderr)
        return 1
    describe(plan_, log)
    # The planning checks every mode runs, --plan-only and dry runs included: what `autoform move` would refuse for what
    # the moves carry, a note at a destination node id say, decided without moving anything.
    try:
        planned_map = move_map(plan_, wiki.VAULT)
    except Refused as refused:
        print(f"error: {refused} (nothing written)", file=sys.stderr)
        return 1
    slug = options.slug or f"regroup-{options.mode}-{wiki.slugify(PurePosixPath(folder).name)}"
    if not card_moves.SLUG.fullmatch(slug):
        print(f"error: --slug {slug}: lowercase letters, digits and hyphens", file=sys.stderr)
        return 2
    try:
        plan_.published = published_commits()
    except Unreadable as unreadable:
        print(f"error: {unreadable}; whose fragments are whose cannot be told (nothing written)", file=sys.stderr)
        return 1
    if problem := base_problem(slug, plan_.base, plan_.published, options.fragment, options.base):
        print(f"error: {problem} (nothing written)", file=sys.stderr)
        return 1
    if plan_.mode == "nest":
        # Only what main has, or the branch's own fragments moved, moves in the ledger: a page or folder page the
        # branch added has no old address.
        try:
            kept = on_base(plan_.ledger, main_base(plan_.published), folder, rows_read)
        except (graph_folder.FolderError, subprocess.CalledProcessError, Unreadable, OSError, ValueError) as error:
            print(f"error: which moved pages main has, the only ones with an old address, cannot be told: {error} "
                  "(nothing written)", file=sys.stderr)
            return 1
        if left_out := [row for row in plan_.ledger if row not in kept]:
            log(f"ledger: {len(left_out)} of the rows left out, for what the branch added, which has no old address: "
                + ", ".join(row.get("page") or row["folder"] for row in left_out))
        plan_.ledger = kept
    target, _ = ledger_target(plan_.base, plan_.published, options.fragment, options.base)
    where = f"the fragment named by --fragment, {card_moves.FRAGMENTS}/{target}," if target else "a new fragment"
    log(f"ledger: the rows go to {where} (new beside {options.base})")
    if options.plan_only:
        return 0
    scratch_root = Path(tempfile.mkdtemp(prefix="regroup-"))
    journal = Journal()
    journal.copies = {Path(new).resolve(): Path(old).resolve() for old, new in planned_map[0].items()}
    writing = False
    #: For place, the notes its page edits leave for an editor.
    notes: list[str] = []
    # SIGTERM and SIGHUP (a closed terminal, `timeout`) stop the run as Ctrl-C does, so that an apply stopped part way
    # is rolled back; the handlers there before are put back when the run ends. One ignored when the run starts (SIGHUP
    # under nohup, say) stays ignored. kill -9 and a crash are not caught.
    _stop.owner = os.getpid()
    handlers = {signum: signal.signal(signum, _stop) for signum in (signal.SIGTERM, signal.SIGHUP)
                if signal.getsignal(signum) is not signal.SIG_IGN}
    try:
        if options.whole_vault and options.dry_run:
            log("dry run with --whole-vault: the moves are simulated in the narrowed copy, as without it, after the "
                "same planning checks; only an apply moves in the checkout itself")
        if options.whole_vault and not options.dry_run:
            writing = True
            placeholders(wiki.VAULT, plan_, journal)
            log("autoform move, on the checkout, in this process (autoform_cli.move.plan_move and apply_move):")
            results = run_moves_journaled(plan_, options, log, journal)
            if plan_.mode == "place":
                notes = write_place_pages(wiki.VAULT, plan_, journal)
            else:
                write_pages(wiki.VAULT, plan_, plan_.source, journal)
            fixed = fix_subjects(wiki.VAULT, plan_, journal)
        else:
            log("building the narrowed copy of the vault")
            scratch = build_scratch(plan_, scratch_root)
            if plan_.source is not None and scratch.snapshot.get(f"roadmap/{plan_.folder}/README.md") != plan_.source.page:
                # The folder's page is edited by line numbers read when the plan was made.
                raise Changed(wiki.VAULT / "roadmap" / plan_.folder / "README.md")
            for relative, data in plan_.page_bytes.items():
                # Place's pages: as the plan read them, so that what it reported is what it edits.
                if scratch.snapshot.get(f"roadmap/{relative}") != data:
                    raise Changed(wiki.VAULT / "roadmap" / relative)
            log(f"  {len(scratch.snapshot)} files, {len(scratch.stubs)} stand-in pages, {len(scratch.rows)} rows")
            placeholders(scratch.vault, plan_)
            log("autoform move, in the copy:")
            results = run_moves(plan_, scratch.root, options, log)
            if plan_.mode == "place":
                with sync.relocated(vault=scratch.vault):
                    notes = write_place_pages(scratch.vault, plan_)
            else:
                write_pages(scratch.vault, plan_, plan_.source)
            with sync.relocated(vault=scratch.vault):
                fixed = fix_subjects(scratch.vault, plan_)
            written, removed = changes_of(scratch)
            moved_away = {f"roadmap/{old}" for old, _ in plan_.moves}
            others = sorted(path for path in written if not path.startswith(f"roadmap/{folder}/")
                            and path not in moved_away)
            log(f"autoform and the pages write {len(written)} files and remove {len(removed)}; outside the folder: "
                + (", ".join(others) if others else "none"))
        warnings = sorted({warning for result in results for warning in result.get("warnings", [])})
        claims = sorted({str(result.get("claims")) for result in results})
        log(f"autoform move: {len(results)} moves; claims {', '.join(claims) or 'none'}")
        for warning in warnings:
            log(f"  warning: {warning}")
        log(f"subjects autoform move left and this rewrote: {len(fixed)}" + (f" ({', '.join(fixed[:5])}...)" if fixed else ""))
        for note in notes:
            log(f"note: {note}")
        if options.dry_run:
            log("dry run: nothing written in the checkout")
            return 0
        writing = True
        if not options.whole_vault:
            copy_back(scratch, written, removed, journal)
        rows = insert_new_rows(plan_, journal)
        for row in rows:
            log(f"row: {json.dumps(row, ensure_ascii=False)}")
        if plan_.drop_rows:
            gone = drop_rows(plan_, journal)
            log(f"rows of the removed folder pages, removed: {', '.join(gone)}")
        if problems := moved_rows_problems(plan_):
            raise RuntimeError("rows left behind: " + "; ".join(problems[:10]))
        log(f"rows: the {len(plan_.moved)} moved pages' rows name their new paths, ids and files kept")
        # A link or row naming what moved by its old path, written after the moves read the pages (an editor's, say),
        # is one no move rewrote: the apply is undone rather than left with it.
        pages_left, rows_left = affected(plan_, maps=planned_map, left=True)
        if pages_left or rows_left:
            named = pages_left[:5] + [f"{path} (rows)" for path in sorted(rows_left)[:5]]
            raise Refused("after the moves, these still name what moved by its old path, written after the moves "
                          f"read them: {', '.join(named)}; run again")
        log("links: no page or row names what moved by its old path")
        # Only over what the plan read: a taxonomy changed since (another field's description, say) refuses.
        if plan_.taxonomy is not None:
            journal.write(wiki.TAXONOMY, plan_.taxonomy.encode("utf-8"), base=plan_.taxonomy_base.encode("utf-8"))
            log("wrote graph/taxonomy.json")
        for module, (read, value) in plan_.placements.items():
            journal.write(placement_file(module), fragments.placement_bytes(module, value), base=read)
        if plan_.placements:
            log(f"wrote {len(plan_.placements)} placements in graph/taxonomy/")
        fragment = write_fragment(slug, plan_.base, plan_.ledger, journal, options.fragment, options.base) \
            if plan_.ledger else None
        log(f"wrote {fragment.relative_to(wiki.ROOT)} ({len(plan_.ledger)} rows)" if fragment else
            "ledger: no rows, as every page and folder page moved is one the branch added; no fragment written")
        if options.skip_checks:
            writing = False
            return 0
        # The rollback stays armed through the checks: an interrupt or error while they run undoes the apply. A check
        # that runs and fails leaves the regroup in place for its report to be read, and exits 1.
        against = check_base(plan_.base, plan_.published)
        if against != plan_.base:
            log(f"the ledger check compares with {against}, the newest commit of origin/main this branch holds "
                f"(--base {options.base} is older)")
        failed = [name for name, code, _ in run_checks(against, log) if code != 0]
        writing = False
        return 1 if failed else 0
    except BaseException as error:
        if not writing:
            if isinstance(error, Refused):
                print(f"error: {error} (nothing written in the checkout)", file=sys.stderr)
                return 1
            raise
        # Stopped part way, by an error, a refusal or an interrupt: put back exactly the files this run wrote, as the
        # journal kept them, and nothing else.
        with _held():
            left, changed, kept = journal.undo()
        if not left and not changed and not kept:
            state = "every file this run wrote is as it was before the run"
        else:
            state = "the other files this run wrote are as they were before the run"
            if changed:
                state = ("these files changed during the run by someone else and were not restored: "
                         + ", ".join(changed[:10]) + "; " + state)
            if kept:
                state = "; ".join(kept[:10]) + "; " + state
            if left:
                state = "these files this run wrote could not be put back: " + "; ".join(left[:5]) + "; " + state
        notes = "".join(f"; {note}" for note in getattr(error, "__notes__", ()))
        print(f"error: stopped part way ({type(error).__name__}: {error}{notes}); {state}", file=sys.stderr)
        if isinstance(error, Refused):
            return 1
        raise
    finally:
        for signum, handler in handlers.items():
            signal.signal(signum, handler)
        if options.keep_scratch:
            log(f"scratch kept: {scratch_root}")
        else:
            shutil.rmtree(scratch_root, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
