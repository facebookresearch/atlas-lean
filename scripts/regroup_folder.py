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
- it writes the move-ledger fragment (`card_moves.py new-moves SLUG` starts it), with one row per moved page and per
  moved folder, every page and folder inside a moved folder included, as docs/cards.md "Move ledger" asks: a folder
  row moves the folder alone;
- it takes the moved entries off FOLDER's own list, listing G there in place of the first of them, and lists them on
  G's page in the order FOLDER listed them, each item as FOLDER wrote it but for its link; an entry FOLDER does not
  list comes after them, by name, titled by its page's heading;
- when FOLDER is a field of scripts/taxonomy.json, G is a new subfield: nest adds it to the field's subfields, with
  --description as its description, and gives every placement of a topic it moves the subfield as its place, so that
  the generator and the sync place the topic's modules there;
- after it writes, it runs `card_moves.py check --base BASE` and `autoform check blueprint --lean-root .` (the
  latter as CI runs it, from a checkout without v1/ and Atlas/) and reports both, unless --skip-checks.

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
  else the humanized module name, slugged), with navigation `module`; a module with one page keeps it in FOLDER, as
  generate_wiki.module_pieces does, and so do subfolders, planned pages and Mathlib-credited pages. The module of a
  page is that of the declaration its row credits (sync_wiki.annotation_key), found by Autoform's Lean source index.

--dry-run writes nothing in the checkout: it prints the new folders, each move and the ledger rows, and runs every
`autoform move` in a scratch copy, so that a move Autoform refuses shows; --plan-only prints the plan alone.

`autoform move` reads and rewrites the whole vault on every move, which takes minutes on the full wiki. So each move
runs in a scratch copy of the vault narrowed to what the moves can touch: FOLDER with all it holds, the roadmap's root
page and the folder pages above FOLDER, every page and annotation row that spells the name of an entry that moves
(found with grep), the page of each such row, the sources, `blueprint/atlas.json` and a one-line page for each page
those pages link to; the files Autoform writes there are then copied back, and each links file's rows by line. A link
or row that names an entry other than by its name, encoded say, is not copied there and keeps its old target:
`autoform check` reports such a link if it is a dependency. --whole-vault runs `autoform move` on the checkout itself
instead, for a small checkout or to compare.

Refusals write nothing: a FOLDER split into parts already, or that is a card, a subject or the roadmap's root, or
whose folder page is not simple (sync_wiki.simple_page); an entry that does not exist, a page or folder without an
article id, or G or a new address that exists or that the move ledger records as left (sync_wiki.retired_addresses);
for nest, a FOLDER that is a subfield or the not-yet-classified field, where the taxonomy has no level for G, and at a
field, an entry that is a subfield or a G named as a topic the taxonomy places there; for parts, a folder of at most
20 entries, or a module folder of at most 120, which generate_wiki leaves whole; for by-module, a FOLDER that is no
topic folder, or whose pages give no module two of them.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path, PurePosixPath
from urllib.parse import unquote, urlsplit

if __package__:
    from . import card_moves
    from . import generate_wiki as wiki
    from . import sync_wiki as sync
else:
    import card_moves
    import generate_wiki as wiki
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
    """The rows of the subject's links file about the pages in *folder* and below, by page below the roadmap, each with
    its line number."""
    path = sync.links_file(under(folder) / "README.md")
    found: dict[str, tuple[int, dict]] = {}
    if not path.is_file():
        return found
    marker = f"roadmap/{folder}/"
    lines, _ = sync.records(path.read_text(encoding="utf-8"))
    for number, line in enumerate(lines):
        if marker not in unquote(line) or not line.strip():
            continue
        row = json.loads(line)
        found[sync.page_key(row)] = (number, row)
    return found


def taken_ids() -> set[str]:
    """Every article id the links files and the move ledger name, which no new row takes."""
    taken: set[str] = set()
    for path in sorted(sync.LINKS.glob("*.jsonl")):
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

    def entry(self, name: str) -> Entry:
        folder = self.entries[name]
        page = f"{name}/README.md" if folder else name
        item = next((match for _, href, match in self.items if href == page), None)
        title = heading_of(under(self.path) / page) or (unescaped(item.group(1)) if item else name.removesuffix(".md"))
        return Entry(name, folder, title, item.group(0) if item else None)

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
    text = readme.read_text(encoding="utf-8")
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
    return Folder(folder, head, body, entries, items, rows)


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
            between = [row for row in lines[first:last + 1] if row.strip() and not sync.simple_item(row, code=True)]
            if between:
                raise Refused(f"{folder.path}/README.md: its own list runs over other lines ({between[0][:60]!r}); "
                              "split it by hand or nest a few entries instead")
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
    while kept and not kept[-1].strip():
        kept.pop()
    return "\n".join(kept) + (tail or "\n")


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
    found = [("folder", old, new, article(f"{old}/README.md"))]
    base = under(old)
    for name in sorted(os.listdir(base)):
        path = base / name
        if name.startswith(".") or name == "README.md" or path.is_symlink():
            continue
        if path.is_dir():
            if (path / "README.md").is_file():
                found += walk_moved(f"{old}/{name}", f"{new}/{name}", True, rows)
            else:
                # A folder with no folder page is no article: only its pages move as articles.
                for page in sorted(path.rglob("*.md")):
                    relative = page.relative_to(base).as_posix()
                    found.append(("page", f"{old}/{relative}", f"{new}/{relative}", article(f"{old}/{relative}")))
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
    taxonomy = wiki.load_taxonomy()
    folder = read_folder(folder_path, taxonomy)
    kind = level(folder_path, taxonomy)
    notes: list[str] = []
    taxonomy_text = None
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
            notes.append(f"taxonomy: the new subfield has no description (--description); the generator reads an "
                         "empty one as no prose")
        group = Group(f"{folder_path}/{slug}", options.title, options.navigation, description=description)
        group.children = folder.ordered(names)
        groups = [group]
        if kind == "field":
            taxonomy_text = subfield_taxonomy(folder_path, group, folder, taxonomy, notes)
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
    unlisted = [child.name for child, _ in moved_entries if child.item is None]
    if unlisted:
        notes.append(f"not listed on {folder_path}/README.md, now listed after the listed ones: {', '.join(unlisted)}")
    return Plan(mode, folder_path, options.base_sha, groups, moves, ledger, pages, new_rows, moved, taxonomy_text,
                notes, folder)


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

    keys: dict[str, str | None] = {}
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
        group.children = [folder.entry(name) for name in members]
        groups.append(group)
        notes.append(f"by-module: {'/'.join(module)} -> {slug}/ ({len(members)} pages)")
    return groups


def subfield_taxonomy(field_path: str, group: Group, folder: Folder, taxonomy: dict, notes: list[str]) -> str:
    """scripts/taxonomy.json with *group* a new last subfield of the field *field_path*, and every placement of a
    topic it receives placed there: a folder's topic by its title's slug (as generate_wiki names a topic folder), a
    page's by the module of the declaration its row credits."""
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
    keys: list[str] = []
    titles: set[str] = set()
    for child in group.children:
        if child.folder:
            found = [key for key, spot in placements.items()
                     if spot["to"] == field_path and wiki.slugify(spot["title"]) == child.name]
        else:
            found = []
            row = folder.rows.get(f"{field_path}/{child.name}")
            module = page_module(row[1]) if row else None
            spot = wiki.placement(module, placements) if module else None
            if spot and spot[1]["to"] == field_path:
                found = [key for key, other in placements.items()
                         if other["to"] == field_path and other["title"] == spot[1]["title"]]
        if not found:
            notes.append(f"taxonomy: no placement places {field_path}/{child.name}, so none moves with it")
        keys += [key for key in found if key not in keys]
        titles.update(placements[key]["title"] for key in found)
    text = (wiki.ROOT / "scripts" / "taxonomy.json").read_text(encoding="utf-8")
    edited = with_subfield(text, subject, slug, {"slug": group.slug, "title": group.title,
                                                  "description": group.description})
    edited = with_places(edited, {key: {**placements[key], "to": group.path} for key in keys})
    notes.append(f"taxonomy: subfield {group.path} added; {len(keys)} placements moved there"
                 + (f" (topics: {', '.join(sorted(titles))})" if titles else ""))
    return edited


def page_module(row: dict) -> tuple[str, ...] | None:
    """The Lean module of the declaration of this project a row credits, by Autoform's source index."""
    from autoform_cli.lean import index_project_names

    try:
        owner, name, _ = sync.page_owner(row)
    except sync.CreditError:
        return None
    legacy = sync.legacy_pair(row)
    if legacy:
        return tuple(legacy[0].split("."))
    if owner != "atlas":
        return None
    declaration = index_project_names(wiki.ROOT, [name]).find(name)
    return Path(declaration.path).with_suffix("").parts if declaration else None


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


def entry_patterns(plan_: Plan) -> list[str]:
    """What a link or a row naming a moved entry spells: its file name, or its folder's name before a slash, a closing
    parenthesis or a fragment."""
    patterns = []
    for old, _ in plan_.moves:
        name = PurePosixPath(old).name
        if name == "README.md":
            folder = PurePosixPath(old).parent.name
            patterns += [f"{folder}/", f"{folder})", f"{folder}#"]
        else:
            patterns.append(name)
    return sorted(set(patterns))


def grep_files(patterns: list[str], root: Path, exclude: list[str]) -> list[Path]:
    """The Markdown files below *root* that hold one of *patterns*, but those in its folders *exclude* names."""
    tops = sorted(name for name in os.listdir(root) if name not in exclude and not name.startswith("."))
    if not patterns or not tops:
        return []
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", suffix=".txt", delete=False) as handle:
        handle.write("\n".join(patterns) + "\n")
        listing = handle.name
    try:
        command = ["grep", "-rlF", "--include=*.md", "-f", listing, "--", *tops]
        result = subprocess.run(command, cwd=root, capture_output=True, text=True)
    finally:
        os.unlink(listing)
    if result.returncode not in (0, 1):
        raise RuntimeError(f"grep failed: {result.stderr.strip()}")
    return [root / line for line in result.stdout.splitlines()]


@dataclass
class Scratch:
    """The narrowed copy: its vault, the files it holds as copied, the stubs, and for each links file the line of
    the checkout's file each of its lines is."""

    root: Path
    vault: Path
    snapshot: dict[str, bytes]
    stubs: set[str]
    lines: dict[str, list[int]]


def copy_file(source: Path, target: Path) -> None:
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(source, target)


def build_scratch(plan_: Plan, root: Path) -> Scratch:
    """The narrowed copy of the vault in *root*: see the module's docstring."""
    vault, real = root / "blueprint", wiki.VAULT
    pages: set[str] = set()

    def take(relative: str) -> None:
        """Copy a file of the vault, and the folder pages above it."""
        if relative in pages or not (real / relative).is_file():
            return
        pages.add(relative)
        copy_file(real / relative, vault / relative)
        parent = PurePosixPath(relative).parent
        while parent.name and parent.as_posix() not in ("roadmap", "."):
            take(f"{parent.as_posix()}/README.md")
            parent = parent.parent

    take("roadmap/README.md")
    folder = f"roadmap/{plan_.folder}"
    take(f"{folder}/README.md")
    for path in sorted((real / folder).rglob("*")):
        if path.is_file() and not path.is_symlink():
            take(path.relative_to(real).as_posix())
    for name in ("atlas.json",):
        if (real / name).is_file():
            take(name)
    if (real / "sources").is_dir():
        for path in sorted((real / "sources").rglob("*")):
            if path.is_file():
                take(path.relative_to(real).as_posix())
    patterns = entry_patterns(plan_)
    for path in grep_files(patterns, real, ["links", ".git"]):
        take(path.relative_to(real).as_posix())
    # The links files: their defaults whole, and of their rows those about a page the copy holds or spelling a name
    # that moves, whose page joins the copy.
    finder = re.compile("|".join(re.escape(pattern) for pattern in patterns)) if patterns else None
    lines_of: dict[str, list[int]] = {}
    links = real / "links"
    chosen: dict[str, list[tuple[int, str]]] = {}
    for path in sorted(links.rglob("*")) if links.is_dir() else []:
        relative = path.relative_to(real).as_posix()
        if not path.is_file():
            continue
        if not path.name.endswith(".jsonl"):
            copy_file(path, vault / relative)
            continue
        records, _ = sync.records(path.read_text(encoding="utf-8"))
        picked = []
        for number, line in enumerate(records):
            if not line.strip():
                continue
            spelled = finder is not None and finder.search(line) is not None
            page = row_page(line)
            if spelled or (page is not None and f"roadmap/{page}" in pages):
                picked.append((number, line))
                if page is not None:
                    take(f"roadmap/{page}")
        chosen[relative] = picked
    for relative, picked in chosen.items():
        (vault / relative).parent.mkdir(parents=True, exist_ok=True)
        (vault / relative).write_text("".join(line + "\n" for _, line in picked), encoding="utf-8")
        lines_of[relative] = [number for number, _ in picked]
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
    return Scratch(root, vault, snapshot, stubs, lines_of)


def row_page(line: str) -> str | None:
    """The page a links file's row names in its first subject, below the roadmap, as written (not merged with the
    defaults), or None."""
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
    path = os.path.normpath(os.path.join("links", unquote(urlsplit(uri).path)))
    return path[len("roadmap/"):] if path.startswith("roadmap/") else None


def run_moves(plan_: Plan, cwd: Path, options: argparse.Namespace, log) -> list[dict]:
    """Each of the plan's moves with `autoform move`, in *cwd*, whose blueprint/ it moves in: the plans it prints."""
    results = []
    extra = []
    if options.claim_repo:
        extra += ["--repo", options.claim_repo]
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


def fix_subjects(vault: Path, plan_: Plan) -> list[str]:
    """Rewrite the first subject of each moved page's row, found by its id, that does not name the page's new path,
    keeping every other part of the row; the pages fixed."""
    fixed = []
    ids = {article_id: (old, new) for old, new, article_id in plan_.moved}
    for path in sorted((vault / "links").glob("*.jsonl")):
        text = path.read_text(encoding="utf-8")
        records, ends = sync.records(text)
        changed = False
        for number, line in enumerate(records):
            if not line.strip():
                continue
            match = sync.ARTICLE_ID.search(line)
            if not match:
                continue
            row = json.loads(line)
            if row.get("id") not in ids:
                continue
            old, new = ids[row["id"]]
            if row_page(line) == new:
                continue
            row["subject"][0]["uri"] = f"../roadmap/{new}"
            records[number] = json.dumps(row, ensure_ascii=False)
            changed = True
            fixed.append(new)
        if changed:
            path.write_text("".join(line + end for line, end in zip(records, ends)), encoding="utf-8")
    return fixed


def placeholders(vault: Path, plan_: Plan) -> None:
    """Each new folder's page, its title alone, written before the moves so that each moves into a folder article."""
    for relative, text in plan_.pages.items():
        if relative != f"{plan_.folder}/README.md":
            path = vault / "roadmap" / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text.split("\n", 1)[0] + "\n", encoding="utf-8")


def write_pages(vault: Path, plan_: Plan, folder: Folder) -> None:
    """The new folders' pages, and the folder's page edited from what `autoform move` left of it."""
    readme = vault / "roadmap" / plan_.folder / "README.md"
    text = readme.read_text(encoding="utf-8")
    _, body = sync.split_frontmatter(text)
    plan_.pages[f"{plan_.folder}/README.md"] = text[: len(text) - len(body)] + edited_body(
        folder, body, plan_.groups, plan_.mode == "parts")
    for relative, text in plan_.pages.items():
        path = vault / "roadmap" / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")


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


def copy_back(scratch: Scratch, written: dict[str, bytes], removed: list[str]) -> None:
    """Write the copy's changes into the checkout: pages whole, a links file's rows on the lines they came from."""
    real = wiki.VAULT
    for relative, data in sorted(written.items()):
        if relative in scratch.lines:
            ours = (real / relative).read_text(encoding="utf-8")
            records, ends = sync.records(ours)
            changed, _ = sync.records(data.decode("utf-8"))
            numbers = scratch.lines[relative]
            changed = [line for line in changed if line.strip()]
            if len(changed) != len(numbers):
                raise RuntimeError(f"{relative}: autoform move added or removed rows; they cannot be copied back")
            for number, line in zip(numbers, changed):
                records[number] = line
            (real / relative).write_text("".join(line + end for line, end in zip(records, ends)), encoding="utf-8")
            continue
        target = real / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        source = scratch.vault / relative
        shutil.copy2(source, target)
    for relative in removed:
        if relative in scratch.lines:
            raise RuntimeError(f"{relative}: autoform move removed a links file")
        target = real / relative
        if target.exists():
            target.unlink()
        parent = target.parent
        while parent != real and parent.is_dir() and not any(parent.iterdir()):
            parent.rmdir()
            parent = parent.parent


# Applying ------------------------------------------------------------------------------------------------------------


def git(*arguments: str) -> str:
    return subprocess.run(["git", *arguments], cwd=wiki.ROOT, capture_output=True, text=True, check=True).stdout


def start_fragment(slug: str, base: str) -> Path:
    result = subprocess.run([sys.executable, str(wiki.ROOT / "scripts" / "card_moves.py"), "new-moves", slug,
                             "--base", base], cwd=wiki.ROOT, capture_output=True, text=True)
    if result.returncode != 0:
        raise Refused(f"card_moves.py new-moves refused: {result.stderr.strip()}")
    return wiki.ROOT / result.stdout.split(":", 1)[0].strip()


def moved_rows_problems(plan_: Plan) -> list[str]:
    """Each moved page or folder page whose row, found by its id, the sync does not read as about its new path."""
    found: dict[str, str] = {}
    wanted = {article_id: new for _, new, article_id in plan_.moved}
    for path in sorted(sync.LINKS.glob("*.jsonl")):
        for line in sync.records(path.read_text(encoding="utf-8"))[0]:
            match = sync.ARTICLE_ID.search(line) if line.strip() else None
            if match and match.group() in wanted:
                row = json.loads(line)
                if row.get("id") in wanted:
                    found[row["id"]] = sync.page_key(row)
    return [f"{new}: its row ({article_id}) " + (f"names {found[article_id]}" if article_id in found else "is gone")
            for article_id, new in wanted.items() if found.get(article_id) != new]


def insert_new_rows(plan_: Plan) -> list[dict]:
    taken = taken_ids()
    by_file: dict[Path, list[dict]] = {}
    for row in plan_.rows:
        row["id"] = sync.new_article_id(taken)
        page = row["subject"][0]["uri"].removeprefix("../roadmap/")
        by_file.setdefault(sync.links_file(under(page)), []).append(row)
    for path, rows in by_file.items():
        sync.insert_rows(path, rows)
    return plan_.rows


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
    for note in plan_.notes:
        log(f"note: {note}")


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description="Move entries of a wiki folder into a new folder below it.",
                                     formatter_class=argparse.RawDescriptionHelpFormatter, epilog=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    common = argparse.ArgumentParser(add_help=False)
    common.add_argument("folder")
    common.add_argument("--dry-run", action="store_true", help="write nothing in the checkout")
    common.add_argument("--plan-only", action="store_true", help="print the plan; run no autoform move")
    common.add_argument("--slug", help="the ledger fragment's slug (default regroup-MODE-FOLDER)")
    common.add_argument("--base", default="HEAD", help="the commit the checks compare with (default HEAD)")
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
    folder = roadmap_id(options.folder)
    try:
        plan_ = plan(options.mode, folder, options)
    except Refused as refused:
        print(f"error: {refused} (nothing written)", file=sys.stderr)
        return 1
    describe(plan_, log)
    if options.plan_only:
        return 0
    slug = options.slug or f"regroup-{options.mode}-{wiki.slugify(PurePosixPath(folder).name)}"
    if not card_moves.SLUG.fullmatch(slug):
        print(f"error: --slug {slug}: lowercase letters, digits and hyphens", file=sys.stderr)
        return 2
    scratch_root = Path(tempfile.mkdtemp(prefix="regroup-"))
    writing = options.whole_vault and not options.dry_run
    try:
        if options.whole_vault:
            if options.dry_run:
                log("dry run with --whole-vault: the moves are not simulated")
                return 0
            placeholders(wiki.VAULT, plan_)
            log("autoform move, on the checkout:")
            results = run_moves(plan_, wiki.ROOT, options, log)
            write_pages(wiki.VAULT, plan_, plan_.source)
            fixed = fix_subjects(wiki.VAULT, plan_)
        else:
            log("building the narrowed copy of the vault")
            scratch = build_scratch(plan_, scratch_root)
            log(f"  {len(scratch.snapshot)} files, {len(scratch.stubs)} stand-in pages, "
                f"{sum(len(lines) for lines in scratch.lines.values())} rows")
            placeholders(scratch.vault, plan_)
            log("autoform move, in the copy:")
            results = run_moves(plan_, scratch.root, options, log)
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
            copy_back(scratch, written, removed)
        rows = insert_new_rows(plan_)
        for row in rows:
            log(f"row: {json.dumps(row, ensure_ascii=False)}")
        if problems := moved_rows_problems(plan_):
            raise RuntimeError("rows left behind: " + "; ".join(problems[:10]))
        log(f"rows: the {len(plan_.moved)} moved pages' rows name their new paths, ids kept")
        if plan_.taxonomy is not None:
            (wiki.ROOT / "scripts" / "taxonomy.json").write_text(plan_.taxonomy, encoding="utf-8")
            log("wrote scripts/taxonomy.json")
        fragment = start_fragment(slug, plan_.base)
        with open(fragment, "a", encoding="utf-8") as handle:
            for row in plan_.ledger:
                handle.write(json.dumps(row, ensure_ascii=False) + "\n")
        log(f"wrote {fragment.relative_to(wiki.ROOT)} ({len(plan_.ledger)} rows)")
        if options.skip_checks:
            return 0
        if any((wiki.ROOT / name).exists() for name in ("v1", "Atlas")):
            log("note: v1/ or Atlas/ is checked out; CI runs autoform check without them")
        failed = [name for name, code, _ in run_checks(plan_.base, log) if code != 0]
        return 1 if failed else 0
    except Refused as refused:
        print(f"error: {refused}" + (" (the checkout is partly written: git status shows what this run wrote)"
                                     if writing else " (nothing written in the checkout)"), file=sys.stderr)
        return 1
    except Exception:
        if writing:
            print("error: stopped part way; the checkout is partly written: git status shows what this run wrote",
                  file=sys.stderr)
        raise
    finally:
        if options.keep_scratch:
            log(f"scratch kept: {scratch_root}")
        else:
            shutil.rmtree(scratch_root, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
