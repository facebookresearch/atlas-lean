#!/usr/bin/env python3
"""Regroup a folder of the wiki: move some of its entries into a new folder below it, with everything a move needs.

    python scripts/regroup_folder.py nest FOLDER ENTRY... --title TITLE [--name SLUG] [--description TEXT]
                                                         [--navigation topic|module|transparent]
    python scripts/regroup_folder.py parts FOLDER [--part-titles numbered|ranges]
    python scripts/regroup_folder.py by-module FOLDER

    common options: --dry-run | --plan-only, --slug SLUG, --base REVISION, --skip-checks, --whole-vault,
                    --claim-repo REPO, --worker-id ID, --keep-scratch

FOLDER is a folder below blueprint/roadmap/, given from the repository's root (`blueprint/roadmap/A/b`) or from the
roadmap (`A/b`); an ENTRY is one of its pages (`x.md`) or subfolders (`x` or `x/`).

The primitive moves entries of FOLDER into a new folder G inside it (docs/BLUEPRINT.md, "Moving a page"):

- it writes G/README.md, titled, and G's row in the subject's links file (blueprint/links/<Subject>.jsonl), with a
  fresh article id (sync_wiki.new_article_id) and, when the mode gives one, `extensions["org.autoform"]["navigation"]`;
- it moves each entry into G with `autoform move`, one entry at a time, so that every link and annotation naming it is
  rewritten and its `article_id` kept; a folder entry moves whole;
- it checks that each moved page's and folder page's row names its new path, keeping its id, and rewrites a subject
  `autoform move` left (it rewrites them itself at the pinned Autoform);
- it writes the move ledger's rows, one per moved page and per moved folder, every page and folder inside a moved
  folder included, as docs/cards.md "Move ledger" asks (a folder row moves the folder alone), in a new fragment made
  as `card_moves.py new-moves SLUG` makes one, or, with --fragment NAME, added to that fragment of the branch, which
  BASE (origin/main by default, as `card_moves.py new-moves`) and every remote's main branch must lack: `<remote>/main`
  for every remote the checkout knows, whatever BASE says (a pull request's own pushed topic branch is no
  publication); a remote without a main branch makes adding to a fragment refuse. One fragment holds a pull request's rows (docs/BLUEPRINT.md), so a run
  without --fragment refuses while the branch already has a fragment BASE lacks (one that a main branch or an
  operation in progress brought in excepted); the choice is made again just before the fragment is written;
- it takes the moved entries off FOLDER's own list, listing G there in place of the first of them, and lists them on
  G's page in the order FOLDER listed them, each item as FOLDER wrote it but for its link; an entry FOLDER does not
  list comes after them, by name, titled by its page's heading; a section of FOLDER's page that this leaves empty
  loses its heading, as the sync drops an empty section (sync_wiki.without_empty_headings);
- when FOLDER is a field of scripts/taxonomy.json, G is a new subfield: nest adds it to the field's subfields, with
  --description as its description, and gives the subfield as their place to the placements of the field that place
  a page it moves (found from the module of the declaration the page's row credits) or name a topic folder it moves,
  and to every placement of the field sharing their titles, so that the generator and the sync place those modules
  there; a placement places every page of its modules, so a nest that would move one while the field keeps a page it
  places is refused, naming those pages: nest them too;
- after it writes, it runs `card_moves.py check --base BASE` and `autoform check blueprint --lean-root .` (the
  latter as CI runs it, from a checkout without v1/ and Atlas/) and reports both, unless --skip-checks; the ledger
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

--dry-run writes nothing in the checkout: it prints the new folders, each move and the ledger rows, and runs every
`autoform move` in a scratch copy, so that a move Autoform refuses shows; --plan-only prints the plan alone. Both run
the planning checks an apply runs first: what `autoform move` would refuse for what the moves carry (a symbolic link
in a moved folder, say), the fragment's slug, and where the ledger rows can go against BASE.

`autoform move` reads and rewrites the whole vault on every move, which takes minutes on the full wiki. So each move
runs in a scratch copy of the vault narrowed to what the moves can touch, chosen with Autoform's own readers for all
the moves at once (autoform_cli.move): FOLDER with all it holds; what the moves carry, the implementation notes and
read-back cards named by a moved article's node id and the annotation folders mirroring a moved folder, and what is
at their destinations; every page and read-back card one of whose links `autoform move` would retarget, keep stale or
warn about, a link to a carried note or card included (move._pages, move._cards, move._retargeter, which read a
destination percent-decoded, with its escapes and in any relative spelling); every annotation row it would rebase
(move._rebaser) and the page of each; the roadmap's root page and the folder pages above what the copy holds, the
sources, `blueprint/atlas.json`, and a one-line page for each page those pages link to.
The files Autoform writes there are copied back, and each links row it rewrote over the checkout's row with its id,
which must still read as it was copied. Each move checks the claim board `autoform move` reads in the checkout, its
origin, unless --claim-repo names another. --whole-vault moves in the checkout itself instead, for a small checkout or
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
for nest, a FOLDER that is a subfield or the not-yet-classified field, where the taxonomy has no level for G, and at a
field, an entry that is a subfield, a G named as a topic the taxonomy places there, or a nest that would split a
placement; for parts, a folder of at most 20 entries, or a module folder of at most 120, which generate_wiki leaves
whole, or a folder page whose own list holds other lines among its items, which the part sections would drop; for
by-module, a FOLDER that is no topic folder, or whose pages give no module two of them; an empty or multi-line
--title; a scripts/taxonomy.json or blueprint/links/*.jsonl that is not a regular file (a symbolic link, say), which a
regroup would read through and rewrite whole; a BASE the branch does not contain (merge it first, or pass a --base the
branch contains), one against which card_moves.py new-moves would refuse to start the fragment, a branch that already
has a fragment beside it and no --fragment, a --fragment that is published or not the branch's, or a commit or tree
of the ledger Git cannot read (an origin/main or other main branch that exists but cannot be read included); and a merge,
cherry-pick, revert or rebase in progress in the checkout. A folder that still holds more than 24 entries once
regrouped, or more than 120 for a folder whose navigation is `module`, is warned about.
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
    from . import generate_wiki as wiki
    from . import graph_files
    from . import sync_wiki as sync
else:
    import card_moves
    import generate_wiki as wiki
    import graph_files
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
    #: scripts/taxonomy.json's new text, or None.
    taxonomy: str | None = None
    notes: list[str] = field(default_factory=list)
    source: Folder | None = None
    #: scripts/taxonomy.json's text the new text was made from: the file must still read so when it is written.
    taxonomy_base: str | None = None
    #: The module sidecars whose placement moves (graph_files), by path from the repository's root: each one's new
    #: bytes and the bytes they were made from, which the file must still hold when it is written.
    sidecars: dict[str, tuple[bytes, bytes]] = field(default_factory=dict)
    #: The commits whose fragments came from elsewhere, besides BASE's (published_commits).
    published: Sources | None = None


def roadmap_id(given: str) -> str:
    """A folder argument as a path below the roadmap, with forward slashes."""
    text = given.strip().rstrip("/")
    for prefix in (f"{wiki.ROADMAP.as_posix()}/", "blueprint/roadmap/", "roadmap/"):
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


def folder_rows(folder: str) -> dict[str, tuple[int, dict]]:
    """The rows about the pages in *folder* and below, by page below the roadmap, each with its line number in its
    file, in today's frame (sync_wiki.framed): those of the subject's links file of today's layout, and those of the
    per-record layout's files of *folder* and of the folders below it (graph_files)."""
    page = f"{graph_files.ROADMAP}/{folder}/README.md"
    subject, own = (sync.links_path(name) for name in (graph_files.subject_file(page), graph_files.links_file(page)))
    found: dict[str, tuple[int, dict]] = {}
    marker = f"roadmap/{folder}/"
    for path in sync.links_paths():
        if (path != subject and not path.is_relative_to(own.parent)) or not path.is_file():
            continue
        lines, _ = sync.records(path.read_text(encoding="utf-8"))
        for number, line in enumerate(lines):
            if marker not in unquote(line) or not line.strip():
                continue
            row = sync.framed(json.loads(line), path)
            found[sync.page_key(row)] = (number, row)
    return found


def taken_ids() -> set[str]:
    """Every article id the links files and the move ledger name, which no new row takes."""
    taken: set[str] = set()
    for path in sync.links_paths():
        taken.update(sync.ARTICLE_ID.findall(path.read_text(encoding="utf-8")))
    try:
        files, _ = card_moves.read_ledger(wiki.ROOT / "scripts")
        for _, _, line in card_moves.ledger_rows(files):
            taken.update(sync.ARTICLE_ID.findall(line))
    except FileNotFoundError:
        pass
    return taken


def level(folder: str, taxonomy: dict) -> str:
    """What *folder* is in the taxonomy's hierarchy: "subject", "field", "unplaced" (a subject's not-yet-classified
    folder), "subfield", or "topic" for a topic folder or any folder below one."""
    parts = folder.split("/")
    subject = taxonomy["subjects"].get(parts[0])
    if len(parts) == 1:
        return "subject"
    if subject is None:
        return "topic"
    fields = {spec["slug"]: spec for spec in subject["fields"]}
    if len(parts) == 2:
        if parts[1] == wiki.UNPLACED["slug"]:
            return "unplaced"
        return "field" if parts[1] in fields else "topic"
    if len(parts) == 3 and parts[1] in fields and parts[2] in {sub["slug"] for sub in fields[parts[1]]["subfields"]}:
        return "subfield"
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
    rows: dict[str, tuple[int, dict]]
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
    if own and isinstance(own[1].get("extensions", {}).get(sync.OWN), dict) and "card" in own[1]["extensions"][sync.OWN]:
        raise Refused(f"{folder}: a card, whose statements its editors list; regroup it by hand")
    return Folder(folder, head, body, entries, items, rows, page)


def shared_files_problem() -> str | None:
    """Why the files every regroup may read and rewrite whole cannot be: scripts/taxonomy.json and the links files of
    both layouts (the subjects' blueprint/links/*.jsonl, and blueprint/links/roadmap/**/README.jsonl), each judged on
    the entry itself (os.lstat), must be regular files, and the folders of the per-record layout regular folders. One
    that is a symbolic link would be read through and replaced by a regular file holding its target's bytes. And the
    rows must read as one set (sync_wiki.links_rows): none that both layouts hold, or out of its folder's file."""
    found = [wiki.ROOT / "scripts" / "taxonomy.json"]
    if sync.LINKS.is_dir() and not sync.LINKS.is_symlink():
        # Both layouts' links files (graph_files.links_files lists them of any kind), and any link among the per-record
        # layout's folders, which they would be read through.
        roadmap = f"{graph_files.LINKS}/roadmap"
        found += [sync.links_path(name) for name, regular in sync.links_source().files(graph_files.LINKS).items()
                  if graph_files.ROWS.fullmatch(name)
                  or not regular and (name == roadmap or name.startswith(roadmap + "/"))]
    elif os.path.lexists(sync.LINKS):
        found.append(sync.LINKS)
    for path in found:
        try:
            mode = os.lstat(path).st_mode
        except FileNotFoundError:
            continue
        expected = stat.S_ISDIR if path == sync.LINKS else stat.S_ISREG
        if not expected(mode):
            return (f"{path.relative_to(wiki.ROOT)}: not a regular {'folder' if path == sync.LINKS else 'file'} (a "
                    "symbolic link, say), which this would read through and rewrite whole; make it one first")
    try:
        sync.links_rows()
    except graph_files.LayoutError as error:
        return str(error)
    return None


def navigation_of(folder: Folder) -> str | None:
    own = folder.rows.get(f"{folder.path}/README.md")
    extensions = own[1].get("extensions") if own else None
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


def walk_moved(old: str, new: str, folder: bool, rows: dict[str, tuple[int, dict]]) -> list[tuple[str, str, str, str]]:
    """Each page and folder that moves with an entry, the entry first, then what it holds, folder by folder:
    (kind, old path, new path, article id), paths below the roadmap; kind "page" or "folder"."""
    def article(page: str) -> str:
        row = rows.get(page)
        article_id = row[1].get("id") if row else None
        if not (isinstance(article_id, str) and sync.ARTICLE_ID.fullmatch(article_id)):
            raise Refused(f"{page}: {'no row' if row is None else 'its row has no article id'} in "
                          f"{sync.links_file(under(page)).relative_to(wiki.ROOT)}, so its move has no ledger row; "
                          "give it one (sync_wiki.py ids) first")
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
    taxonomy = wiki.load_taxonomy()
    folder = read_folder(folder_path, taxonomy)
    kind = level(folder_path, taxonomy)
    notes: list[str] = []
    taxonomy_text = taxonomy_base = None
    sidecars: dict[str, tuple[bytes, bytes]] = {}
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
        if kind == "subfield":
            raise Refused(f"{folder_path}: a subfield, below which the taxonomy has no level for a new folder of "
                          "topics; nest them in a field's new subfield, or regroup their pages inside a topic")
        description = options.description or ""
        if kind == "field" and not description:
            notes.append("taxonomy: the new subfield has no description (--description); the generator reads an "
                         "empty one as no prose")
        group = Group(f"{folder_path}/{slug}", options.title, options.navigation, description=description)
        group.children = folder.ordered(names)
        groups = [group]
        if kind == "field":
            taxonomy_base, taxonomy_text, sidecars = subfield_taxonomy(folder_path, group, folder, taxonomy, notes)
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
                notes, folder, taxonomy_base, sidecars=sidecars)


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
            owner, credited, _ = sync.page_owner(row[1])
        except sync.CreditError:
            owner, credited = "none", None
        legacy = sync.legacy_pair(row[1])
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
                key = sync.annotation_key(row[1], index)
            except sync.CreditError:
                key = None
        declaration = index.find(key) if key and index is not None else None
        if declaration is None:
            left.append(entry.name)
            continue
        modules.setdefault(Path(declaration.path).with_suffix("").parts, []).append(entry.name)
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
        source = (wiki.ROOT / Path(*module)).with_suffix(".lean")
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
                      notes: list[str]) -> tuple[str, str, dict[str, tuple[bytes, bytes]]]:
    """scripts/taxonomy.json with *group* a new last subfield of the field *field_path*, and placed there every
    placement of the field that places a page it receives (by the module of the declaration the page's row credits) or
    names a topic folder it receives (by the slug of its title, as generate_wiki names a topic folder), with every
    placement of the field that shares one of their titles; refused when one of those also places a page the field
    keeps. A placement a module's sidecar holds (graph_files) moves there: the sidecars that change come with their
    new bytes and those they were made from."""
    subject, slug = field_path.split("/")
    spec = next(spec for spec in taxonomy["subjects"][subject]["fields"] if spec["slug"] == slug)
    subfields = {sub["slug"] for sub in spec["subfields"]}
    if group.slug in subfields:
        raise Refused(f"{group.path}: the field has that subfield already")
    if nested := sorted(child.name for child in group.children if child.name in subfields):
        raise Refused(f"{field_path}/{nested[0]}: a subfield, which the taxonomy cannot nest in another")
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
    text = (wiki.ROOT / "scripts" / "taxonomy.json").read_text(encoding="utf-8")
    source = graph_files.beside(wiki.ROOT / "scripts" / "taxonomy.json", graph_files.TAXONOMY)
    try:
        found = graph_files.placements(source)
    except graph_files.LayoutError as error:
        raise Refused(f"the placements cannot be read: {error}") from None
    if graph_files.with_sidecars(json.loads(text), source) != taxonomy:
        raise Refused("scripts/taxonomy.json changed while this planned; run again")
    edited = with_subfield(text, subject, slug, {"slug": group.slug, "title": group.title,
                                                  "description": group.description})
    edited = with_places(edited, {key: {**placements[key], "to": group.path} for key in keys
                                  if found.where[key] == graph_files.TAXONOMY})
    sidecars = {}
    for key in keys:
        if (path := found.where[key]) == graph_files.TAXONOMY:
            continue
        if not stat.S_ISREG(os.lstat(wiki.ROOT / path).st_mode):
            raise Refused(f"{path}: not a regular file (a symbolic link, say), which this would read through and "
                          "rewrite whole; make it one first")
        base = (wiki.ROOT / path).read_bytes()
        sidecars[path] = (graph_files.sidecar_written(found.sidecars[key], "placement",
                                                      {**placements[key], "to": group.path}), base)
    notes.append(f"taxonomy: subfield {group.path} added; {len(keys)} placements moved there"
                 + (f" (topics: {', '.join(sorted(titles))})" if titles else ""))
    return text, edited, sidecars


def page_modules(rows: dict[str, tuple[int, dict]]) -> dict[str, tuple[str, ...]]:
    """The Lean module of each page whose row credits a declaration, by page: of this project, by Autoform's source
    index (the module an earlier sync wrote, for such a row); of Mathlib, the module its link names."""
    from autoform_cli.lean import index_project_names

    found: dict[str, tuple[str, ...]] = {}
    credited: dict[str, str] = {}
    for page, (_, row) in rows.items():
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
                found[page] = Path(declaration.path).with_suffix("").parts
    return found


def with_subfield(text: str, subject: str, field_slug: str, sub: dict) -> str:
    """*text*, scripts/taxonomy.json, with *sub* the last subfield of the subject's field, written as the file writes a
    subfield, one line; every other line kept."""
    lines = text.split("\n")
    start = lines.index(f"  {json.dumps(subject, ensure_ascii=False)}: {{")
    prefix = f'    {{"slug": {json.dumps(field_slug, ensure_ascii=False)}, '
    at = next(number for number in range(start, len(lines)) if lines[number].startswith(prefix))
    entry = "     " + json.dumps(sub, ensure_ascii=False)
    row = lines[at]
    if row.endswith('"subfields": []},') or row.endswith('"subfields": []}'):
        comma = "," if row.endswith(",") else ""
        lines[at:at + 1] = [row[: row.rindex('"subfields": []}')] + '"subfields": [', entry, "    ]}" + comma]
    elif row.endswith('"subfields": ['):
        close = next(number for number in range(at + 1, len(lines)) if lines[number].startswith("    ]}"))
        lines[close - 1] += ","
        lines.insert(close, entry)
    else:
        raise Refused(f"scripts/taxonomy.json: the field {subject}/{field_slug} is not written one line a field and "
                      "a subfield, so its subfields cannot be added to in place")
    edited = "\n".join(lines)
    before, after = json.loads(text), json.loads(edited)
    for spec in before["subjects"][subject]["fields"]:
        if spec["slug"] == field_slug:
            spec["subfields"].append(sub)
    if before != after:
        raise Refused("scripts/taxonomy.json: adding the subfield would change something else")
    return edited


def with_places(text: str, changed: dict[str, dict]) -> str:
    """*text*, scripts/taxonomy.json, with the placements *changed* given their new values in place, each on its
    line; every other line kept."""
    lines = text.split("\n")
    left = dict(changed)
    for number, row in enumerate(lines):
        if not left or not row.startswith('  "'):
            continue
        comma = row.endswith(",")
        try:
            entry = json.loads("{" + (row[:-1] if comma else row) + "}")
        except ValueError:
            continue
        if len(entry) != 1:
            continue
        key = next(iter(entry))
        if key in left and isinstance(entry[key], dict) and "to" in entry[key]:
            lines[number] = f"  {json.dumps(key, ensure_ascii=False)}: {json.dumps(left.pop(key), ensure_ascii=False)}" + (
                "," if comma else "")
    if left:
        raise Refused(f"scripts/taxonomy.json: placements not written one line each: {', '.join(sorted(left))}")
    edited = "\n".join(lines)
    before, after = json.loads(text), json.loads(edited)
    before["placements"].update(changed)
    if before != after:
        raise Refused("scripts/taxonomy.json: moving the placements would change something else")
    return edited


# The scratch copy and autoform move ----------------------------------------------------------------------------------


def autoform_command() -> list[str]:
    return [sys.executable, "-m", "autoform_cli"]


def move_map(plan_: Plan, vault: Path) -> tuple[dict[str, str], list[tuple[str, str]]]:
    """Every file the plan's moves take and where, and every folder they take whole, as absolute paths under *vault*,
    as `autoform move` keys them (autoform_cli.move.plan_move), all the moves at once: the moved pages and folders, and
    what each move carries with them: the article's own annotation files, the annotation folders mirroring a moved
    folder (move._carried) and the implementation notes and read-back cards named by its node id (move._named_by_id).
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
    """The lines of the annotation file *path* that `autoform move` rebases for the moves _SCAN holds."""
    from autoform_cli import move

    moves, folders = _SCAN
    rebase = move._rebaser(str(Path(path).parent), str(Path(path).parent), moves, folders)
    records, _ = sync.records(Path(path).read_text(encoding="utf-8"))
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
    issues: list[str] = []
    files = [str(path) for path in move._annotation_files(vault, issues) if path.name.lower().endswith(".jsonl")]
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
    """The narrowed copy: its vault, the files it holds as copied, the stand-in pages, and for each links file the
    rows it holds, as copied."""

    root: Path
    vault: Path
    snapshot: dict[str, bytes]
    stubs: set[str]
    rows: dict[str, list[str]]


def copy_file(source: Path, target: Path) -> None:
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(source, target)


def build_scratch(plan_: Plan, root: Path) -> Scratch:
    """The narrowed copy of the vault in *root*: see the module's docstring."""
    from autoform_cli import move
    from autoform_cli.graph import IMPLEMENTATION_NOTES_DIR
    from autoform_cli.readback import READBACKS_DIR

    vault, real = root / "blueprint", wiki.VAULT
    pages: set[str] = set()

    def take(relative: str) -> None:
        """Copy a file of the vault, and the folder pages above it. A symbolic link, or anything else that is not a
        regular file, is refused, never followed: the copy would write its target's bytes into the checkout."""
        if relative in pages or not os.path.lexists(real / relative):
            return
        if not stat.S_ISREG(os.lstat(real / relative).st_mode):
            if stat.S_ISDIR(os.lstat(real / relative).st_mode):
                return
            raise Refused(f"{relative}: not a regular file (a symbolic link, say), which the copy will not follow and "
                          "`autoform move` cannot carry")
        pages.add(relative)
        copy_file(real / relative, vault / relative)
        parent = PurePosixPath(relative).parent
        while parent.name and parent.as_posix() not in ("roadmap", "."):
            take(f"{parent.as_posix()}/README.md")
            parent = parent.parent

    def take_tree(relative: str) -> None:
        if (real / relative).is_file():
            take(relative)
        elif (real / relative).is_dir():
            for path in sorted((real / relative).rglob("*")):
                if path.is_file() and not path.is_symlink():
                    take(path.relative_to(real).as_posix())

    take("roadmap/README.md")
    take_tree(f"roadmap/{plan_.folder}")
    for name in ("atlas.json",):
        take(name)
    take_tree("sources")
    # What `autoform move` carries by the moved articles' node ids (their implementation notes and read-back cards,
    # move._named_by_id) and the annotation folders that mirror a moved folder (move._carried).
    # And what is at the destination's node id, which `autoform move` refuses to move onto.
    for old, new in plan_.moves:
        for path in (old, new):
            node = move._node_id(real / "roadmap" / path, real / "roadmap")
            for relative in (f"{IMPLEMENTATION_NOTES_DIR}/{node}.md", f"{IMPLEMENTATION_NOTES_DIR}/{node}",
                             f"{READBACKS_DIR}/{node}"):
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
    # The links files: their defaults and other files whole, and of their rows those `autoform move` rebases and those
    # about a page the copy holds, whose page joins the copy.
    links = real / "links"
    chosen: dict[str, list[str]] = {}
    for path in sorted(links.rglob("*")) if links.is_dir() else []:
        relative = path.relative_to(real).as_posix()
        # A symbolic link among the annotation files is skipped, as Autoform's loader and move._annotation_files skip
        # one: never read through.
        if path.is_symlink() or not path.is_file() or relative in pages:
            continue
        if not path.name.endswith(".jsonl"):
            take(relative)
            continue
        records, _ = sync.records(path.read_text(encoding="utf-8"))
        rebased = set(lines.get(relative, ()))
        picked = []
        for number, line in enumerate(records):
            if not line.strip():
                continue
            page = row_page(line, f"blueprint/{relative}")
            if number in rebased or (page is not None and f"roadmap/{page}" in pages):
                picked.append(line)
                if page is not None:
                    take(f"roadmap/{page}")
        chosen[relative] = picked
    for relative, picked in chosen.items():
        (vault / relative).parent.mkdir(parents=True, exist_ok=True)
        (vault / relative).write_text("".join(line + "\n" for line in picked), encoding="utf-8")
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


def row_page(line: str, file: str | None = None) -> str | None:
    """The page a row of the links file *file* (from the repository's root; None for one of today's layout) names in
    its first subject, below the roadmap, as written (not merged with the defaults) and read in today's frame
    (graph_files.canonical), or None."""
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
    try:
        uri = graph_files.canonical({"subject": [{"uri": uri}]}, file)["subject"][0]["uri"]
    except graph_files.LayoutError:
        return None
    path = os.path.normpath(os.path.join("links", unquote(urlsplit(uri).path)))
    return path[len("roadmap/"):] if path.startswith("roadmap/") else None


def claim_board() -> str | None:
    """The claim board `autoform move` reads in the checkout (autoform_cli.move._claims): its origin's first URL, a
    relative one read from the top of the working tree; None when the checkout has no origin, where it checks none."""
    from autoform_cli.claims import _repository_is_remote

    result = subprocess.run(["git", "remote", "get-url", "origin"], cwd=wiki.ROOT, capture_output=True, text=True,
                            env={**os.environ, "LC_ALL": "C"})
    reason = result.stderr.strip()
    if result.returncode > 0 and ("No such remote" in reason or "not a git repository" in reason):
        return None
    repo = result.stdout.strip()
    if result.returncode != 0 or not repo:
        raise Refused(f"the origin remote could not be read, so claims cannot be checked: {reason or result.returncode}")
    if not _repository_is_remote(repo):
        repo = os.path.join(git("rev-parse", "--show-toplevel").strip(), os.path.expanduser(repo))
    return repo


def run_moves(plan_: Plan, cwd: Path, options: argparse.Namespace, log, repo: str | None = None) -> list[dict]:
    """Each of the plan's moves with `autoform move`, in *cwd* (the scratch copy), whose blueprint/ it moves in: the
    plans it prints. *repo*, or --claim-repo, is the claim board it checks each move against."""
    results = []
    extra = []
    if options.claim_repo or repo:
        extra += ["--repo", options.claim_repo or repo]
    if options.worker_id:
        extra += ["--worker-id", options.worker_id]
    for number, (old, new) in enumerate(plan_.moves, 1):
        command = autoform_command() + ["move", "--json", *extra, "blueprint", f"blueprint/roadmap/{old}",
                                        f"blueprint/roadmap/{new}"]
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
    from autoform_cli.move import MoveError, apply_move, plan_move

    results = []
    blueprint = wiki.VAULT
    # The folder's page is edited after the moves by line numbers read when the plan was made (edited_body): each move
    # must read it as the plan did, as the run's own moves left it, or the run stops.
    readme = (blueprint / "roadmap" / plan_.folder / "README.md").resolve()
    expected = plan_.source.page
    for number, (old, new) in enumerate(plan_.moves, 1):
        try:
            planned = plan_move(blueprint, str(blueprint / "roadmap" / old), str(blueprint / "roadmap" / new),
                                repo=options.claim_repo, worker_id=options.worker_id, dry_run=False)
        except (MoveError, GraphValidationError) as error:
            raise Refused(f"autoform move {old} {new} refused: {'; '.join(error.issues)}") from None
        for path in planned.changes:
            if path.resolve() == readme and planned.expected.get(path) != hashlib.sha256(expected).hexdigest():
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
    """Rewrite the first subject of each moved page's row, found by its id, that does not name the page's new path,
    keeping every other part of the row; the pages fixed."""
    fixed = []
    ids = {article_id: (old, new) for old, new, article_id in plan_.moved}
    for path in sync.links_paths(vault / "links"):
        # Each row read and written in its file's frame (graph_files).
        name = sync.links_name(path, vault / "links")
        base = path.read_bytes()
        records, ends = sync.records(base.decode("utf-8"))
        changed = False
        for number, line in enumerate(records):
            if not line.strip():
                continue
            match = sync.ARTICLE_ID.search(line)
            if not match:
                continue
            row = graph_files.canonical(json.loads(line), name)
            if row.get("id") not in ids:
                continue
            old, new = ids[row["id"]]
            if row_page(line, name) == new:
                continue
            row["subject"][0]["uri"] = f"../roadmap/{new}"
            records[number] = graph_files.row_text(row, name)
            changed = True
            fixed.append(new)
        if changed:
            put(path, "".join(line + end for line, end in zip(records, ends)).encode("utf-8"), journal, base)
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


def row_id(line: str) -> str | None:
    try:
        row = json.loads(line)
    except ValueError:
        return None
    value = row.get("id") if isinstance(row, dict) else None
    return value if isinstance(value, str) else None


def copy_back(scratch: Scratch, written: dict[str, bytes], removed: list[str], journal: Journal) -> None:
    """Write the copy's changes into the checkout: files whole, a links file's rows each over the one row of the
    checkout's file that has its id (or, for a row with none, its text), which must still read as it was copied;
    anything else is an error, and the journal puts back what was written."""
    real = wiki.VAULT
    # Before anything is written: each file the copy changed or removed must read in the checkout as it was copied, and
    # each file it made must not be there, so that nothing the copy did not hold is ever written over.
    for relative in sorted(set(written) | set(removed)):
        if relative in scratch.rows:
            continue
        target = real / relative
        if relative in scratch.snapshot:
            if not target.is_file() or target.read_bytes() != scratch.snapshot[relative]:
                raise RuntimeError(f"{relative}: changed in the checkout while the copy moved it; nothing is copied back")
        elif os.path.lexists(target):
            raise RuntimeError(f"{relative}: the copy's moves made it, but the checkout has one already, which they "
                               "would write over; nothing is copied back")
    for relative, data in sorted(written.items()):
        if relative in scratch.rows:
            before = scratch.rows[relative]
            after = [line for line in sync.records(data.decode("utf-8"))[0] if line.strip()]
            if len(after) != len(before):
                raise RuntimeError(f"{relative}: autoform move added or removed rows in the copy; none is copied back")
            current = (real / relative).read_bytes()
            records, ends = sync.records(current.decode("utf-8"))
            for old, new in zip(before, after):
                if old == new:
                    continue
                article = row_id(old)
                if article is not None:
                    found = [number for number, line in enumerate(records) if article in line and row_id(line) == article]
                else:
                    found = [number for number, line in enumerate(records) if line == old]
                if len(found) != 1:
                    raise RuntimeError(f"{relative}: {len(found)} rows with the id {article} in the checkout, where the "
                                       "copy's moves rewrote one; nothing is copied back" if article else
                                       f"{relative}: {len(found)} rows reading as a row the copy's moves rewrote")
                if records[found[0]] != old:
                    raise RuntimeError(f"{relative}: the row {article} changed in the checkout while the copy moved it; "
                                       "nothing is copied back")
                records[found[0]] = new
            journal.write(real / relative, "".join(line + end for line, end in zip(records, ends)).encode("utf-8"),
                          base=current)
            continue
        source = scratch.vault / relative
        # Each file only if it still holds what was copied (or is still absent): checked again just before each write,
        # since a save may land while the files before it are written.
        journal.write(real / relative, data, os.stat(source).st_mode, base=scratch.snapshot.get(relative))
    for relative in removed:
        if relative in scratch.rows:
            raise RuntimeError(f"{relative}: autoform move removed a links file in the copy")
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


def ledger_target(base: str, published: Sources, named: str | None = None,
                  shown: str | None = None) -> tuple[str | None, str | None]:
    """Where this run's ledger rows go, and why they can go nowhere, or None. Read without writing anything.

    A run writes its own new fragment; it adds to an existing one only when the editor names it (*named*, --fragment
    NAME). One fragment holds a pull request's rows (docs/BLUEPRINT.md), so a run without --fragment refuses, naming
    them, while the checkout holds a fragment that *base* lacks and that none of the *published* commits
    (published_commits: the main branches and any operation in progress) has; those commits only spare a refusal for
    fragments a main branch or an operation brought in, and never pick a fragment to write to. While a remote has no
    main branch, whether such a fragment is published cannot be told, and the refusal says so. A named fragment must
    be one of the checkout's that *base* lacks, that origin/main (which must exist) and every other published commit
    lack, and the branch's only such fragment, with no remote lacking a main branch. A
    commit or tree this needs that Git cannot read refuses, naming it. *shown* names BASE in a refusal (--base as
    given)."""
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
                              "a pull request's rows (docs/BLUEPRINT.md), and a run writes a new one only while there "
                              "is none: pass --fragment NAME to add the rows to the branch's own, or, if they came "
                              "from main, pass a --base that has them")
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
    """Each moved page or folder page whose row, found by its id, the sync does not read as about its new path."""
    found: dict[str, str] = {}
    wanted = {article_id: new for _, new, article_id in plan_.moved}
    for path in sync.links_paths():
        for line in sync.records(path.read_text(encoding="utf-8"))[0]:
            match = sync.ARTICLE_ID.search(line) if line.strip() else None
            if match and match.group() in wanted:
                row = sync.framed(json.loads(line), path)
                if row.get("id") in wanted:
                    found[row["id"]] = sync.page_key(row)
    return [f"{new}: its row ({article_id}) " + (f"names {found[article_id]}" if article_id in found else "is gone")
            for article_id, new in wanted.items() if found.get(article_id) != new]


def insert_new_rows(plan_: Plan, journal: Journal) -> list[dict]:
    taken = taken_ids()
    by_file: dict[Path, list[dict]] = {}
    for row in plan_.rows:
        row["id"] = sync.new_article_id(taken)
        page = row["subject"][0]["uri"].removeprefix("../roadmap/")
        by_file.setdefault(sync.links_file(under(page)), []).append(row)
    for path, rows in by_file.items():
        # As sync_wiki.insert_rows writes them, through the journal, in the file's frame.
        base = path.read_bytes() if path.exists() else None
        journal.write(path, sync.inserted(base.decode("utf-8") if base is not None else "", rows,
                                          sync.frame_name(path)).encode("utf-8"), base=base)
    return plan_.rows


def place_rows(journal: Journal) -> list[str]:
    """Move each per-record row the moves left in another folder's file than its page's, as `autoform move` leaves the
    row of a page it moves alone, to its page's folder file (graph_files.placed_rows), through the journal; the links
    files written or removed, by path from the repository's root."""
    written = graph_files.placed_rows(sync.links_source())
    for name, data in sorted(written.items()):
        path = sync.links_path(name)
        base = path.read_bytes() if path.exists() else None
        if data is None:
            journal.remove(path, base=base)
        else:
            journal.write(path, data, base=base)
    return sorted(written)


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


def run_checks(base: str, log) -> list[tuple[str, int, str]]:
    found = []
    commands = [
        ("card_moves.py check", [sys.executable, str(wiki.ROOT / "scripts" / "card_moves.py"), "check", "--base", base]),
        ("autoform check", autoform_command() + ["check", "blueprint", "--lean-root", "."]),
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

        before = (wiki.ROOT / "scripts" / "taxonomy.json").read_text(encoding="utf-8").split("\n")
        log("scripts/taxonomy.json:")
        for line in difflib.unified_diff(before, plan_.taxonomy.split("\n"), lineterm="", n=0):
            if not line.startswith(("---", "+++", "@@")):
                log(f"  {line[:1]} {line[1:]}")
    for path, (data, base) in sorted(plan_.sidecars.items()):
        import difflib  # noqa: F811 (as for the taxonomy's lines above)

        log(f"{path}:")
        for line in difflib.unified_diff(base.decode("utf-8").split("\n"), data.decode("utf-8").split("\n"),
                                         lineterm="", n=0):
            if not line.startswith(("---", "+++", "@@")):
                log(f"  {line[:1]} {line[1:]}")
    for note in plan_.notes:
        log(f"note: {note}")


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
                             "and every remote's main branch lack); without it, the run writes a new fragment, and "
                             "refuses while the branch already has one")
    common.add_argument("--skip-checks", action="store_true")
    common.add_argument("--whole-vault", action="store_true", help="run autoform move on the checkout itself")
    common.add_argument("--claim-repo", help="passed to autoform move as --repo")
    common.add_argument("--worker-id", help="passed to autoform move")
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
    options = parser.parse_args(argv)

    def log(line: str) -> None:
        print(line, flush=True)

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
    target, _ = ledger_target(plan_.base, plan_.published, options.fragment, options.base)
    where = f"the fragment named by --fragment, {card_moves.FRAGMENTS}/{target}," if target else "a new fragment"
    log(f"ledger: the rows go to {where} (new beside {options.base})")
    if options.plan_only:
        return 0
    scratch_root = Path(tempfile.mkdtemp(prefix="regroup-"))
    journal = Journal()
    journal.copies = {Path(new).resolve(): Path(old).resolve() for old, new in planned_map[0].items()}
    writing = False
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
            write_pages(wiki.VAULT, plan_, plan_.source, journal)
            fixed = fix_subjects(wiki.VAULT, plan_, journal)
        else:
            repo = claim_board() if not options.claim_repo else None
            log("building the narrowed copy of the vault")
            scratch = build_scratch(plan_, scratch_root)
            if scratch.snapshot.get(f"roadmap/{plan_.folder}/README.md") != plan_.source.page:
                # The folder's page is edited by line numbers read when the plan was made.
                raise Changed(wiki.VAULT / "roadmap" / plan_.folder / "README.md")
            log(f"  {len(scratch.snapshot)} files, {len(scratch.stubs)} stand-in pages, "
                f"{sum(len(rows) for rows in scratch.rows.values())} rows")
            placeholders(scratch.vault, plan_)
            log("autoform move, in the copy" + (f", claims read from {repo}:" if repo or options.claim_repo else ":"))
            results = run_moves(plan_, scratch.root, options, log, repo)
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
        if options.dry_run:
            log("dry run: nothing written in the checkout")
            return 0
        writing = True
        if not options.whole_vault:
            copy_back(scratch, written, removed, journal)
        rows = insert_new_rows(plan_, journal)
        for row in rows:
            log(f"row: {json.dumps(row, ensure_ascii=False)}")
        if placed := place_rows(journal):
            log(f"rows placed in their pages' folder files: {', '.join(placed)}")
        if problems := moved_rows_problems(plan_):
            raise RuntimeError("rows left behind: " + "; ".join(problems[:10]))
        log(f"rows: the {len(plan_.moved)} moved pages' rows name their new paths, ids kept")
        # A link or row naming what moved by its old path, written after the moves read the pages (an editor's, say),
        # is one no move rewrote: the apply is undone rather than left with it.
        pages_left, rows_left = affected(plan_, maps=planned_map, left=True)
        if pages_left or rows_left:
            named = pages_left[:5] + [f"{path} (rows)" for path in sorted(rows_left)[:5]]
            raise Refused("after the moves, these still name what moved by its old path, written after the moves "
                          f"read them: {', '.join(named)}; run again")
        log("links: no page or row names what moved by its old path")
        if plan_.taxonomy is not None:
            # Only over the text the plan edited: a taxonomy changed since (another field's description, say) refuses.
            journal.write(wiki.ROOT / "scripts" / "taxonomy.json", plan_.taxonomy.encode("utf-8"),
                          base=plan_.taxonomy_base.encode("utf-8"))
            log("wrote scripts/taxonomy.json")
        for path, (data, base) in sorted(plan_.sidecars.items()):
            journal.write(wiki.ROOT / path, data, base=base)
            log(f"wrote {path}")
        fragment = write_fragment(slug, plan_.base, plan_.ledger, journal, options.fragment, options.base)
        log(f"wrote {fragment.relative_to(wiki.ROOT)} ({len(plan_.ledger)} rows)")
        if options.skip_checks:
            writing = False
            return 0
        if any((wiki.ROOT / name).exists() for name in ("v1", "Atlas")):
            log("note: v1/ or Atlas/ is checked out; CI runs autoform check without them")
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
