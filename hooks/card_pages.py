"""Show each card on its folder page, and keep the addresses the card move ledger retired.

Cards (docs/cards.md) are derived in the wiki job itself: after lean-facts and before render,
`scripts/cards.py rollup` writes build/cards.json from the job's own checkout and extraction, and writes nothing
when the strict check finds an error; and `scripts/cards.py moves` checks the move ledger on its own, the frozen
scripts/card-moves.jsonl and the fragments of scripts/card-moves.d/ read as one logical ledger, and writes
build/card-moves.json, its receipt, and nothing when the ledger is invalid.

The hook keeps the moved addresses only with that receipt: an `atlas-card-moves/v3` receipt of the commit being
built (the checkout's HEAD) whose digests are those of the ledger's files the hook reads (ledger_files: the frozen
file must exist, and every fragment be well formed) and of the links folder as it is now, which shows the receipt
refers to the current inputs (it does not vouch for its contents: the job that makes it is trusted), and only when
every address resolves to a page the site publishes, a retired card's folder or statement's page that is gone
leading to the folder or page the receipt gives its last replacement. Card data needs no part of that, nor the moved
addresses card data: the hook shows card data only when build/cards.json is an `atlas-cards/v1` rollup of the commit
being built, well formed, naming only pages the site publishes and agreeing with itself where it restates itself
(statuses and their rows, counts and their lists, clusters and `uses`), only with the moved addresses, and only when
its cards are, folder for folder, the receipt's complete list. So no card data of another revision, and no part of a
rollup, is ever shown, and a card error never costs a moved address. When the hook shows neither, or has nothing to
show, and for a site source without render's search index, which is no rendered wiki, the site is, byte for byte,
the site without this hook.

Neither failure fails the build, and neither is silent: the build log says what is not shown and why, at INFO since
`mkdocs build --strict` fails on a warning, and under GitHub Actions so do a workflow annotation and a line of the
job summary.

The hook adds:

- with card data, on each card's folder page, before its first section, a block with the card's kind, importance
  and level, the status of its main statement, the progress of its other statements, the statements it presents
  from elsewhere, and each of its derived edges with the statements that witness it: the cards it uses and the
  cards that use it, the cards its main statement needs and the cards whose main statement needs it, each with its
  walk, and the cluster of mutually reachable cards it belongs to, with one cycle among them. It is HTML a reader
  without JavaScript reads as it is, with the witnesses in collapsed `<details>`;
- the redirects of the move ledger, all from one resolution of its history (history()), in which a folder row
  moves the folder alone and each page or folder inside it that moved has its own row, for every shape an old
  address had. A statement's old route was its box on its folder's page or a page of its own, and the ledger
  does not say which, so every moved statement keeps both: on its old folder page, if that still exists, an
  element with its old anchor holding a plain link to where it went, and a script that follows that link; and a
  notice page at `<old address>.html`. A retired statement's addresses lead, by both routes, to the statement page
  or folder page that replaces it; a statement that replaces it in place keeps only the route it does not have
  itself, its old page of its own if it is boxed, its old box if it has a page of its own, and no route ever
  redirects to itself. At the address of a folder that is gone, a notice page with a plain link to
  where the folder went and an element for each old anchor of its statements; at the old explorer page of a
  folder that is gone, a notice like the ones render writes for live folders, and at that of a folder whose folder
  page holds nothing below it any more, which keeps its own page, a notice leading to that page; and
  `javascripts/atlas-card-moves.js`, a table of every old address and where it leads, which the pages an old
  explorer link `#node=<old address>` can reach load first, and which rewrites that selection before the explorer
  starts. An old anchor that an element of its old page has now, such as a section heading, stays that
  element's, and the build log says so;
- theme/stylesheets/atlas-cards.css, linked from every page when there is a block or an old anchor to style.
"""

from __future__ import annotations

import hashlib
import html
import json
import logging
import os
import posixpath
import re
import stat
import subprocess
from collections import Counter, defaultdict
from collections.abc import Callable
from dataclasses import dataclass, field
from datetime import datetime
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import quote, unquote, urlsplit

log = logging.getLogger("mkdocs.hooks.card_pages")

# Relative to the folder of mkdocs.yml.
DATA = "build/cards.json"
LEDGER = "scripts/card-moves.jsonl"
# The move ledger's fragments, one per change, read after the frozen file (docs/cards.md#move-ledger).
FRAGMENTS = "scripts/card-moves.d"
# ASCII digits only: a stamp of other digits would sort after every ASCII one.
FRAGMENT_NAME = re.compile(r"([0-9]{8}T[0-9]{6}Z)-[a-z0-9][a-z0-9-]*\.jsonl")
STAMP = "%Y%m%dT%H%M%SZ"
# The receipt of `scripts/cards.py moves`, and the links folder whose digest it records, with its defaults file.
RECEIPT = "build/card-moves.json"
RECEIPT_SCHEMA = "atlas-card-moves/v3"
RECEIPT_KEYS = {"schema", "commit", "ledger_sha256", "annotations_sha256", "cards", "cards_complete", "replacements"}
LINKS = "blueprint/links"
LINKS_DEFAULTS = "_defaults.json"
# The checkout's roadmap, where render reads each folder's `published` setting, and the values of that setting that
# leave a folder out of the site, as Autoform reads them (autoform_cli/graph.py, _FALSE).
ROADMAP = "blueprint/roadmap"
UNPUBLISHED = frozenset({"false", "no"})
SHA256 = re.compile(r"[0-9a-f]{64}")
# In the site source: render's search index, which gives every published page's route and title.
INDEX = "dependencies/index.json"
INDEX_SCHEMA = "autoform-dag-search/v1"
STYLE = "stylesheets/atlas-cards.css"
SCRIPT = "javascripts/atlas-card-moves.js"
SCHEMA = "atlas-cards/v1"
ROOT = "roadmap"
ARTICLE_ID = re.compile(r"af_[0-9a-f]{24}")
COMMIT = re.compile(r"[0-9a-f]{40}")
KINDS = {"concept": "Concept card", "result": "Result card"}
IMPORTANCE = ("landmark", "key", "supporting")
LEVELS = ("undergraduate", "graduate", "research")
# A statement's status as docs/cards.md gives it: the first marker that applies, then Autoform's state.
LABELS = {
    "stale": "stale",
    "held": "held",
    "not_ready": "not ready",
    "page_only": "page only",
    "mathlib": "in Mathlib",
    "fully_proved": "fully proved",
    "proved": "proved (not fully)",
    "defined": "defined",
    "conditional": "conditionally proved",
    "can_prove": "ready to prove",
    "stated": "stated, proof blocked",
    "can_state": "ready to state",
    "planned": "blocked, not ready to state",
}
# How a dependency is known, shown beside a witness that Lean did not compile between two ATLAS declarations.
ORIGINS = {
    "compiled": None,
    "planned": ("planned", "A prerequisite a planned page names"),
    "bridge": ("bridge", "From an ATLAS declaration to a Mathlib one"),
    "mathlib": ("Mathlib", "Between two Mathlib declarations"),
}
EDGE_KINDS = ("statement", "proof")
# Autoform's state keys a credited statement shows, after the markers; any other is shown as `planned`.
STATES = ("mathlib", "fully_proved", "proved", "defined", "conditional", "can_prove", "stated", "can_state", "planned")
CREDITS = ("atlas", "mathlib", "none")
# The rollup's accounting of the dependencies out of the cards' statements (docs/cards.md#derived-data).
ACCOUNTING = ("internal", "card_to_card", "to_unassigned", "to_subject_without_cards", "to_folder")

# On an old folder page: follow the link of the element the address's fragment names, when it is a moved one.
FOLLOW = ('(function(){var h=location.hash.slice(1),e;try{h=decodeURIComponent(h)}catch(x){}'
          'e=h&&document.getElementById(h);e=e&&e.classList.contains("atlas-moved")&&e.querySelector("a[href]");'
          'if(e)location.replace(e.href)})();')


class CardDataError(ValueError):
    """Card data the site cannot show as it is, so it shows none of it, or moved addresses it cannot keep as they
    are, so it keeps none of them."""


def need(condition: object, reason: str) -> None:
    if not condition:
        raise CardDataError(reason)


@dataclass(frozen=True)
class Node:
    """A page render publishes, as its search index gives it: a statement or a folder, the document it is in,
    from the site's root, its anchor there, and its title as the site shows it."""

    folder: bool
    path: str
    fragment: str
    title: str


@dataclass
class Site:
    """Everything the hook adds to one build: what goes into which page, by the page's published path, and the
    files it writes, by their path in the site source."""

    blocks: dict[str, str] = field(default_factory=dict)
    anchors: dict[str, list[tuple[str, str]]] = field(default_factory=dict)
    head: dict[str, str] = field(default_factory=dict)
    files: dict[str, str] = field(default_factory=dict)
    cards: int = 0
    addresses: int = 0
    # Old anchors an element of their old page has now: found while the pages are built.
    collisions: list[str] = field(default_factory=list)

    def empty(self) -> bool:
        return not (self.blocks or self.anchors or self.head or self.files)


def title_html(entry: dict) -> str:
    """A title as the site shows it: the index's text, code and formula parts when it has them, else its text,
    with Markdown code spans as code."""
    reading = entry.get("reading_title")
    if reading is not None:
        need(isinstance(reading, dict) and reading.get("format") == "inline-parts-v1"
             and isinstance(reading.get("parts"), list), "a title's parts are not inline-parts-v1")
        shown = []
        for part in reading["parts"]:
            need(isinstance(part, list) and len(part) == 2 and all(isinstance(value, str) for value in part),
                 "a title part is not a kind and a text")
            kind, value = part
            need(kind in ("text", "code", "math"), f"a title part has the kind {kind!r}")
            text = html.escape(value, quote=False)
            shown.append(text if kind == "text" else f"<code>{text}</code>" if kind == "code"
                         else f'<span class="arithmatex">{text}</span>')
        return "".join(shown)
    need(isinstance(entry.get("title"), str), "an index entry has no title")
    return code_spans(entry["title"])


def code_spans(text: str) -> str:
    """``text`` as HTML, a run of backticks and the next run of the same length around code, as Markdown reads
    a code span."""
    shown, at = [], 0
    for opening in re.finditer(r"`+", text):
        if opening.start() < at:
            continue
        closing = re.compile(rf"(?<!`){opening.group()}(?!`)").search(text, opening.end())
        if closing is None:
            continue
        code = text[opening.end():closing.start()]
        if code.strip() and code.startswith(" ") and code.endswith(" "):
            code = code[1:-1]
        shown += [html.escape(text[at:opening.start()], quote=False), f"<code>{html.escape(code, quote=False)}</code>"]
        at = closing.end()
    return "".join(shown) + html.escape(text[at:], quote=False)


def read_index(payload: object) -> dict[str, dict]:
    """Render's search index, by node id: each entry with the published document and anchor its route names."""
    need(isinstance(payload, dict) and payload.get("schema") == INDEX_SCHEMA and isinstance(payload.get("nodes"), list),
         f"render's search index is not {INDEX_SCHEMA}")
    entries = {}
    for entry in payload["nodes"]:
        need(isinstance(entry, dict) and isinstance(entry.get("id"), str) and entry.get("kind") in ("node", "scope")
             and isinstance(entry.get("route"), str), "an index entry has no id, kind or route")
        location, _, fragment = entry["route"].partition("#")
        path = posixpath.normpath(posixpath.join(posixpath.dirname(INDEX), unquote(location)))
        need(not urlsplit(location).scheme and not location.startswith("/") and path.endswith(".html")
             and not path.startswith("../"), f"the route of {entry['id']} leaves the site")
        entries[entry["id"]] = {**entry, "path": path, "fragment": unquote(fragment)}
    return entries


class Pages:
    """The pages render publishes, as the index names them, with their titles read when first asked for."""

    def __init__(self, entries: dict[str, dict]):
        self.entries = entries
        self.nodes: dict[str, Node] = {}

    def leaf(self, node_id: object) -> bool:
        """Whether render publishes ``node_id`` as a statement: a node of the index, but a folder's own page."""
        return (isinstance(node_id, str) and node_id in self.entries and self.entries[node_id]["kind"] == "node"
                and not self.folder_page(node_id))

    def folder(self, node_id: object) -> bool:
        """Whether render publishes ``node_id`` as a folder of the explorer, a scope."""
        return isinstance(node_id, str) and node_id in self.entries and self.entries[node_id]["kind"] == "scope"

    def folder_page(self, node_id: object) -> bool:
        """Whether render publishes the folder ``node_id``'s own page: as a scope, or, for a folder whose folder page
        holds nothing below it, plain or transparent, as a node whose route is that page (`<folder>/index.html`)."""
        if not isinstance(node_id, str) or node_id not in self.entries:
            return False
        entry = self.entries[node_id]
        return entry["kind"] == "scope" or (entry["kind"] == "node" and entry["path"] == f"{ROOT}/{node_id}/index.html")

    def __getitem__(self, node_id: str) -> Node:
        if node_id not in self.nodes:
            entry = self.entries[node_id]
            self.nodes[node_id] = Node(entry["kind"] == "scope", entry["path"], entry["fragment"], title_html(entry))
        return self.nodes[node_id]


def href(page: str, node: Node) -> str:
    """A link from the published document ``page`` to ``node``."""
    target = "" if node.path == page else quote(posixpath.relpath(node.path, posixpath.dirname(page)), safe="/")
    if node.fragment:
        return f"{target}#{quote(node.fragment, safe='')}"
    return target or quote(posixpath.basename(page), safe="/")


def attribute(value: str) -> str:
    return html.escape(value, quote=True)


def plural(count: int, one: str, many: str | None = None) -> str:
    return f"{count} {one if count == 1 else many or one + 's'}"


def check_steps(steps: object, pages: Pages, what: str) -> list[dict]:
    """A list of typed dependencies between published statements: witnesses, or the steps of a walk."""
    need(isinstance(steps, list) and steps, f"{what} has no dependencies")
    for step in steps:
        need(isinstance(step, dict) and pages.leaf(step.get("source")) and pages.leaf(step.get("target"))
             and step.get("kind") in EDGE_KINDS and step.get("origin") in ORIGINS,
             f"{what} has a dependency that is not a typed edge between published statements")
    return steps


def bucket(row: dict) -> str:
    """A statement's status as docs/cards.md gives it, from its row of the rollup's `pages` table: the first marker
    that applies, then Autoform's state."""
    for marker, holds in (("stale", row["stale"]), ("held", row["held"]), ("not_ready", row["not_ready"]),
                          ("page_only", row["credit"] == "none" and row.get("kind") is None)):
        if holds:
            return marker
    return row["state"] if row["state"] in STATES else "planned"


def components(cards, uses: set[tuple[str, str]]) -> list[list[str]]:
    """The strongly connected parts of ``uses`` with two cards or more, each sorted, in sorted order."""
    successors: dict[str, set[str]] = defaultdict(set)
    for source, target in uses:
        successors[source].add(target)
    reach = {}
    for card in cards:
        seen, frontier = set(), [card]
        while frontier:
            for target in successors[frontier.pop()]:
                if target not in seen:
                    seen.add(target)
                    frontier.append(target)
        reach[card] = seen
    parts = {tuple(sorted({card} | {other for other in reach[card] if card in reach[other]})) for card in cards}
    return sorted(list(part) for part in parts if len(part) > 1)


def check_data(data: object, pages: Pages) -> dict[str, dict]:
    """The cards of a rollup, by id, once every part the site shows is well formed, names a card it holds or a page
    render publishes, and agrees with the parts that restate it: each status with the statement's row in the `pages`
    table, each count with what it counts, and the clusters with the strongly connected parts of `uses`. A
    CardDataError otherwise."""
    need(isinstance(data, dict) and data.get("schema") == SCHEMA, f"the card data is not {SCHEMA}")
    for key in ("cards", "uses", "needs", "clusters"):
        need(isinstance(data.get(key), list), f"the card data has no `{key}` list")
    table = data.get("pages")
    need(isinstance(table, dict), "the card data has no `pages` table")

    def row(node_id: str) -> dict:
        found = table.get(node_id)
        need(isinstance(found, dict) and found.get("credit") in CREDITS
             and all(isinstance(found.get(key), bool) for key in ("held", "not_ready", "stale"))
             and all(found.get(key) is None or isinstance(found.get(key), str) for key in ("state", "kind")),
             f"{node_id} has no well-formed row in the `pages` table")
        return found

    cards: dict[str, dict] = {}
    home: dict[str, str] = {}
    for card in data["cards"]:
        need(isinstance(card, dict) and isinstance(card.get("id"), str) and ARTICLE_ID.fullmatch(card["id"]),
             "a card has no id")
        where = card["id"]
        need(where not in cards, f"{where} is listed twice")
        need(pages.folder(card.get("folder")), f"{where}: its folder is no folder page the site publishes")
        need(card.get("kind") in KINDS and card.get("importance") in IMPORTANCE and card.get("level") in LEVELS,
             f"{where}: its kind, importance or level is unknown")
        main = card.get("main")
        need(isinstance(main, dict) and main.get("headline") in LABELS, f"{where}: its main statement has no status")
        members = card.get("pages")
        need(isinstance(members, list) and members and all(pages.leaf(member) for member in members)
             and len(set(members)) == len(members), f"{where}: its statements are not published statement pages")
        need(all(member.rsplit("/", 1)[0] == card["folder"] for member in members),
             f"{where}: a statement is not a page of its folder")
        need(main.get("page") in members, f"{where}: its main statement is not one of its statements")
        supports = card.get("supports", [])
        need(isinstance(supports, list) and all(pages.leaf(other) for other in supports),
             f"{where}: it presents a page that is no published statement")
        supporting = card.get("supporting")
        need(isinstance(supporting, dict) and all(isinstance(supporting.get(key), int) and supporting[key] >= 0
                                                  for key in ("total", *LABELS))
             and sum(supporting[key] for key in LABELS) == supporting["total"] == len(members) - 1,
             f"{where}: the progress of its supporting statements does not add up")
        # The statuses restate the `pages` table: the main statement's headline and markers, and the progress of
        # the other statements.
        own = row(main["page"])
        need(all(main.get(key) == own[key] for key in ("credit", "held", "not_ready", "stale", "state"))
             and main["headline"] == bucket(own), f"{where}: its main statement's status is not its row's")
        counted = Counter(bucket(row(member)) for member in members if member != main["page"])
        need(all(supporting[key] == counted.get(key, 0) for key in LABELS),
             f"{where}: the progress of its supporting statements is not their rows'")
        for other in supports:
            row(other)
        cards[where] = card
        for member in members:
            need(member not in home, f"{member} is a statement of two cards")
            need(row(member).get("card") == where, f"{member}: its row names another card")
            home[member] = where
    joined: dict[str, set] = {"uses": set(), "needs": set()}
    for edge in data["uses"]:
        need(isinstance(edge, dict) and edge.get("from") in cards and edge.get("to") in cards
             and edge["from"] != edge["to"] and (edge["from"], edge["to"]) not in joined["uses"],
             "a `uses` edge does not join two cards, or is listed twice")
        joined["uses"].add((edge["from"], edge["to"]))
        witnesses = check_steps(edge.get("witnesses"), pages, f"the `uses` edge {edge['from']} -> {edge['to']}")
        need(all(home.get(step["source"]) == edge["from"] and home.get(step["target"]) == edge["to"]
                 for step in witnesses), f"a witness of {edge['from']} -> {edge['to']} joins other cards")
        need(all(edge.get(kind) == sum(step["kind"] == kind for step in witnesses) for kind in EDGE_KINDS)
             and edge.get("origins") == dict(Counter(step["origin"] for step in witnesses))
             and len({(step["source"], step["target"], step["kind"]) for step in witnesses}) == len(witnesses),
             f"the counts of {edge['from']} -> {edge['to']} are not its witnesses'")
        for step in witnesses:
            row(step["source"]), row(step["target"])
    mains = {card["main"]["page"] for card in cards.values()}
    for edge in data["needs"]:
        need(isinstance(edge, dict) and edge.get("from") in cards and edge.get("to") in cards
             and edge["from"] != edge["to"] and (edge["from"], edge["to"]) not in joined["needs"]
             and edge.get("phase") in EDGE_KINDS, "a `needs` edge does not join two cards, or is listed twice")
        joined["needs"].add((edge["from"], edge["to"]))
        key = "statement_walk" if edge["phase"] == "statement" else "walk"
        steps = check_steps(edge.get(key), pages, f"the `needs` edge {edge['from']} -> {edge['to']}")
        need(steps[0]["source"] == cards[edge["from"]]["main"]["page"]
             and steps[-1]["target"] == cards[edge["to"]]["main"]["page"]
             and all(one["target"] == two["source"] for one, two in zip(steps, steps[1:]))
             and not any(step["target"] in mains for step in steps[:-1]),
             f"the walk of {edge['from']} -> {edge['to']} is not a walk between their main statements through "
             "statements that head no card")
        for step in steps:
            row(step["source"]), row(step["target"])
        # A statement walk has statement steps only; a proof walk exists only when there is none, so it has a
        # proof step.
        kinds = {step["kind"] for step in steps}
        need(kinds == {"statement"} if edge["phase"] == "statement" else "proof" in kinds,
             f"the walk of {edge['from']} -> {edge['to']} does not have the steps its phase says")
    clustered: set[str] = set()
    for cluster in data["clusters"]:
        need(isinstance(cluster, dict) and isinstance(cluster.get("cards"), list) and len(cluster["cards"]) > 1
             and all(card in cards and card not in clustered for card in cluster["cards"]),
             "a cluster does not hold two cards or more, or shares one with another cluster")
        clustered.update(cluster["cards"])
        cycle = cluster.get("example_cycle")
        need(isinstance(cycle, list) and len(cycle) > 2 and cycle[0] == cycle[-1]
             and all(card in cluster["cards"] for card in cycle)
             and all(pair in joined["uses"] for pair in zip(cycle, cycle[1:])),
             "an example cycle is not a closed walk of `uses` edges inside its cluster")
        inner = sorted([source, target] for source, target in joined["uses"]
                       if source in cluster["cards"] and target in cluster["cards"])
        need(sorted(map(list, cluster.get("edges") or [])) == inner,
             "a cluster's edges are not the `uses` edges between its cards")
    need(sorted(sorted(cluster["cards"]) for cluster in data["clusters"]) == components(cards, joined["uses"]),
         "the clusters are not the strongly connected parts of `uses`")
    # A statement's row names its card only if the card holds it.
    need(all(entry.get("card") is None or home.get(node_id) == entry.get("card")
             for node_id, entry in table.items() if isinstance(entry, dict)),
         "a row of the `pages` table names a card that does not hold its statement")
    # The counts restate the lists, and the accounting of the cards' dependencies adds up to its witnesses.
    unassigned = data.get("unassigned", [])
    need(isinstance(unassigned, list) and all(isinstance(entry, dict) and isinstance(entry.get("pages"), list)
                                              for entry in unassigned), "the card data's `unassigned` is malformed")
    counts = data.get("counts")
    expected = {"cards": len(cards), "pages": len(home), "uses": len(data["uses"]), "needs": len(data["needs"]),
                "clusters": len(data["clusters"]), "unassigned": sum(len(entry["pages"]) for entry in unassigned)}
    need(isinstance(counts, dict) and all(counts.get(key) == value for key, value in expected.items()),
         "the card data's counts are not those of its lists")
    accounting = data.get("edges")
    need(isinstance(accounting, dict) and all(isinstance(accounting.get(key, 0), int) for key in (*ACCOUNTING, "total"))
         and accounting.get("total", 0) == sum(accounting.get(key, 0) for key in ACCOUNTING)
         and accounting.get("card_to_card", 0) == sum(len(edge["witnesses"]) for edge in data["uses"]),
         "the card data's accounting of dependencies does not add up to its witnesses")
    return cards


@dataclass
class Ledger:
    """The logical move ledger (ledger_files, read_ledger): its rows in order, each ("page", old, new), ("folder", old,
    new), ("card", card, folder, replaced_by) or ("statement", statement, page, replaced_by); each retired card's last
    address and replacement; and each retired statement's."""

    rows: list[tuple[str, ...]] = field(default_factory=list)
    retired: dict[str, tuple[str, str]] = field(default_factory=dict)
    statements: dict[str, tuple[str, str]] = field(default_factory=dict)


def valid_address(value: object) -> bool:
    """A page's or folder's node id: a relative path below roadmap/, without `.md`, `.` or `..` parts; the predicate
    scripts/cards.py's valid_address applies to the ledger's rows and to the cards its receipt lists."""
    return (isinstance(value, str) and bool(value) and not value.startswith("/") and not value.endswith(".md")
            and all(part and part not in (".", "..") for part in value.split("/")))


def ledger_files(root: Path) -> list[tuple[str, bytes]]:
    """The move ledger's files in the checkout ``root``, each read once, in its logical order, by path in the
    repository: the frozen scripts/card-moves.jsonl, which must be a regular file, then each fragment of
    scripts/card-moves.d/ in byte order of name, a missing or empty folder holding none. Every entry of that folder is
    a regular file named <YYYYMMDDTHHMMSSZ>-<slug>.jsonl, its stamp a real UTC time, holding UTF-8 with at least one
    row; anything else is a CardDataError, as is a missing frozen file (no empty ledger). scripts/card_moves.py reads
    the ledger the same way, and a test holds the two to one result."""
    frozen = root / LEDGER
    try:
        found = os.lstat(frozen)
    except FileNotFoundError as error:
        raise CardDataError(f"there is no {LEDGER}") from error
    need(stat.S_ISREG(found.st_mode), f"{LEDGER}: no regular file")
    files = [(LEDGER, frozen.read_bytes())]
    folder = root / FRAGMENTS
    try:
        found = os.lstat(folder)
    except FileNotFoundError:
        return files
    need(stat.S_ISDIR(found.st_mode), f"{FRAGMENTS} is no folder")
    for name in sorted(os.listdir(folder), key=os.fsencode):
        path = f"{FRAGMENTS}/{name}"
        match = FRAGMENT_NAME.fullmatch(name)
        need(match is not None, f"{path}: not a fragment; a fragment is a file named <YYYYMMDDTHHMMSSZ>-<slug>.jsonl")
        try:
            datetime.strptime(match.group(1), STAMP)
        except ValueError as error:
            raise CardDataError(f"{path}: not a fragment; {match.group(1)} is no UTC time") from error
        need(stat.S_ISREG(os.lstat(folder / name).st_mode), f"{path}: no regular file")
        data = (folder / name).read_bytes()
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError as error:
            raise CardDataError(f"{path}: not UTF-8") from error
        need(any(line.strip() for line in text.splitlines()), f"{path}: no row; a fragment holds at least one")
        files.append((path, data))
    return files


def ledger_digest(files: list[tuple[str, bytes]]) -> str:
    """The digest of the ledger's files as read (ledger_files), as `scripts/cards.py moves` records it in an
    `atlas-card-moves/v3` receipt (card_moves.digest there): sha256 over each file, in logical order, as its path in
    the repository, a NUL, its length in bytes in decimal, a NUL and its bytes."""
    digest = hashlib.sha256()
    for path, data in files:
        digest.update(path.encode() + b"\0" + str(len(data)).encode() + b"\0" + data)
    return digest.hexdigest()


def read_ledger(parts: str | list[tuple[str, str]]) -> Ledger:
    """The rows of the logical ledger ``parts``, each file's path and text in its logical order (a text alone is the
    frozen file's), each file read on its own, line by line, and each row named by its file and line. A page or folder
    address moves once, an article moves into an address once, and a card or a statement is retired once; a folder may
    be the last address of several retired cards, and a page of several retired statements, each replaced in place by
    the next, in the ledger's order (docs/cards.md#move-ledger), but an address is never both moved and retired, or a
    card's and a statement's: an address has one owner, as scripts/cards.py's check_moves requires."""
    ledger = Ledger()
    moved: set[tuple[str, str]] = set()
    # Each article moved into each address, by kind: two such moves would make its history branch.
    arrived: set[tuple[str, str, str]] = set()
    claims: dict[str, dict[str, list[tuple[str, str]]]] = {"card": defaultdict(list), "statement": defaultdict(list)}
    lines = [(path, number, line) for path, text in ([(LEDGER, parts)] if isinstance(parts, str) else parts)
             for number, line in enumerate(text.splitlines(), 1)]
    for path, number, line in lines:
        if not line.strip():
            continue
        try:
            row = json.loads(line)
        except json.JSONDecodeError as error:
            raise CardDataError(f"{path}:{number}: not JSON") from error
        need(isinstance(row, dict), f"{path}:{number}: not an object")
        kind = next((kind for kind in ("page", "folder") if set(row) == {kind, "to", "article_id"}), None)
        if kind is not None:
            need(valid_address(row[kind]) and valid_address(row["to"]) and (kind, row[kind]) not in moved
                 and isinstance(row["article_id"], str), f"{path}:{number}: a malformed or repeated {kind} row")
            need((kind, row["article_id"], row["to"]) not in arrived,
                 f"{path}:{number}: {row['article_id']} moves into {row['to']} a second time; an article moves into "
                 "an address once")
            moved.add((kind, row[kind]))
            arrived.add((kind, row["article_id"], row["to"]))
            ledger.rows.append((kind, row[kind], row["to"]))
        elif set(row) == {"statement", "page", "replaced_by"}:
            need(all(isinstance(row[key], str) and ARTICLE_ID.fullmatch(row[key])
                     for key in ("statement", "replaced_by")) and valid_address(row["page"])
                 and row["statement"] not in ledger.statements and row["statement"] not in ledger.retired,
                 f"{path}:{number}: a malformed statement retirement row, or a repeated one")
            ledger.statements[row["statement"]] = (row["page"], row["replaced_by"])
            ledger.rows.append(("statement", row["statement"], row["page"], row["replaced_by"]))
            claims["statement"][row["page"]].append((row["statement"], row["replaced_by"]))
        else:
            need(set(row) == {"card", "folder", "replaced_by"} and valid_address(row["folder"])
                 and isinstance(row["card"], str) and isinstance(row["replaced_by"], str)
                 and row["card"] not in ledger.retired and row["card"] not in ledger.statements,
                 f"{path}:{number}: not a page, folder or retirement row, or a repeated one")
            ledger.retired[row["card"]] = (row["folder"], row["replaced_by"])
            ledger.rows.append(("card", row["card"], row["folder"], row["replaced_by"]))
            claims["card"][row["folder"]].append((row["card"], row["replaced_by"]))
    addresses = {address for _, address in moved}
    folders = {folder for folder, _ in ledger.retired.values()}
    for statement, (page, _) in sorted(ledger.statements.items()):
        need(page not in addresses and page not in folders, f"{LEDGER}: {page} is the last address of the retired "
             f"statement {statement}, and moved or was a retired card's too; an address has one owner")
    for kind, at_address in claims.items():
        for address, found in sorted(at_address.items()):
            for (one, successor), (two, _) in zip(found, found[1:]):
                need(successor == two, f"{LEDGER}: {address} is the last address of the retired {kind} {one}, replaced "
                     f"by {successor}, and of {two}; an address has one owner, so each retirement there is replaced in "
                     "place by the next")
    return ledger


def parent(address: str) -> str:
    return address.rsplit("/", 1)[0] if "/" in address else ROOT


def ancestors(address: str):
    """The folders above ``address``, nearest first, the roadmap's own last."""
    while address != ROOT:
        address = parent(address)
        yield address


def published_setting(text: str) -> str | None:
    """A folder page's `published` setting, read from its text as Autoform reads it (autoform_cli/graph.py,
    _parse_frontmatter, _unquote_scalar and _normalize_value): in the frontmatter, the lines between a first line `---`
    and the next line `---`, the first `published: <value>` line whose value, without quotes around it, is true, yes,
    false or no in any case, folded; or None."""
    lines = text.splitlines()
    if not lines or lines[0].strip() != "---":
        return None
    end = next((number for number in range(1, len(lines)) if lines[number].strip() == "---"), None)
    for line in lines[1:end] if end is not None else ():
        key, colon, value = line.strip().partition(":")
        value = value.strip()
        if len(value) >= 2 and value[0] == value[-1] and value[0] in "\"'":
            value = value[1:-1]
        if colon and key.strip() == "published" and value.casefold() in {"true", "yes", *UNPUBLISHED}:
            return value.casefold()
    return None


def unpublished_folders(roadmap: Path) -> Callable[[str], bool]:
    """Whether render leaves a folder out of the site: whether its folder page, or the folder page of a folder above
    it below the roadmap, in the checkout's roadmap ``roadmap``, says `published: false` (published_setting), as
    Autoform reads the setting (autoform_cli/graph.py, unpublished_content): in each regular folder page below the
    roadmap, never the roadmap's own, and none in a hidden directory, which render does not read."""
    said: dict[str, bool] = {}

    def says(folder: str) -> bool:
        if folder not in said:
            path = roadmap / folder / "README.md"
            try:
                text = path.read_text(encoding="utf-8") if stat.S_ISREG(os.lstat(path).st_mode) else ""
            except (OSError, UnicodeError):
                text = ""
            said[folder] = (not any(part.startswith(".") for part in folder.split("/"))
                            and published_setting(text) in UNPUBLISHED)
        return said[folder]

    return lambda folder: any(says(above) for above in (folder, *ancestors(folder)) if above != ROOT)


def history(ledger: Ledger, pages: Pages, replacements: dict[str, tuple[str, str]],
            served: frozenset[str] = frozenset(),
            unpublished: Callable[[str], bool] = lambda folder: False) -> dict[tuple[str, str], str]:
    """Every address the ledger's history gave a statement page or a folder and the site no longer publishes, by
    kind (`page` or `folder`) and address, with the published statement or folder it leads to now.

    The rows are replayed backwards from the pages the site publishes, so that every address is followed through
    every row after it, in order. Each page or folder row puts its old address in the place of its new one. A folder
    row moves the folder alone: each page and folder inside it that moved has its own row
    (docs/cards.md#move-ledger), so no address is inferred from what a folder holds, and a page added to a folder
    after it moved gets no old address. A retired card's folder that is gone leads to the folder of the live card
    its replacements end at, and a retired statement's page that is gone to the live statement page or folder page
    its replacements end at, through any retirement on the way, as scripts/cards.py follows them; ``replacements``
    gives each of those, by id, with its kind and node (the receipt's). A folder that held a moved address and is
    gone with no row of its own leads where its nearest enclosing folder led at that point, an inferred fallback.

    The replay keeps two things apart: what held each folder address at each point of the history, a binding, and
    the route each old folder address keeps. What a folder row or a card's retirement says is a folder's route, and
    no fallback replaces it, whatever their order; a fallback is the route of a folder no row speaks of, the one taken
    first in the history. A fallback is bound to the binding it was taken from, the folder that held the address
    above it at that point, which a row may say later in the replay: a card's retirement says it of the folder the
    card was, which no folder row moves in or out (an address has one owner), so the fallback in place at the card's
    folder becomes what the retirement says, and every fallback bound to it, at any depth, follows. A folder row
    changes what holds its two addresses: a fallback below them bound after the change keeps what it was bound to,
    and holds its folder no longer before the change, where the folder is bound again, when needed, to what held the
    address then (release). So a fallback never follows a later or earlier holder of its parent's path. An address the
    rows lead to no published page or folder is an error. A retired statement's address that holds its replacement, a
    statement in place, is kept too, leading to itself: redirects() keeps only the route the replacement does not
    have itself; held by another article, it is an error.

    A folder whose own page render publishes is there at every point of the replay: a scope, and a folder whose
    folder page holds nothing below it, such as one left when everything below it moved away, which render indexes as
    a node at its own page (Pages.folder_page), plain or transparent; and so is a folder of ``served``, whose folder
    page the site source has, so that MkDocs serves it, though render's index does not list it. Each keeps its own
    address, so no route is inferred or kept for it, and its page is never written over. A folder of either of the last
    two kinds, a page-only folder, holds its own address but not those above it: the search for the gone folders above
    an address a row leaves goes on past it (enclosed), so that a gone folder keeps a route though a page-only folder
    is left below it. What is bound to a page-only folder that render indexes leads to its page, which the notices
    link to and the explorer selects; what is bound to one of ``served``, which the explorer cannot select, leads where
    the nearest folder above it whose page render publishes leads, an explorer fallback. A retired card's or
    statement's final replacement may be a folder whose own page render publishes either way; one render publishes no
    page for, of any kind, is an error.

    A folder render leaves out of the site now, as its folder page or one above it says `published: false`
    (``unpublished``), takes no fallback route: a row of an address below it shows where that address went, not that
    the folder had a public page, so the rows below it give it no notice, no old explorer page and no explorer rewrite.
    It is still bound like any gone folder, so the folders below it are bound through it and the search for the gone
    folders above it goes on: a published one above it keeps its fallback. What a folder row or a card's retirement
    says of a folder is its route still, the ledger naming that address, and the moved and retired statements below it
    keep their own routes, which their rows record: content-free compatibility a row asks for, not evidence the folder
    was published, which never leads into a folder render leaves out. A move whose new address render leaves out, that
    no later row moves on, and a retirement whose final replacement render leaves out, are errors, so that no route
    leads to an unpublished destination. A change that unpublishes a folder whose addresses the site served is the
    check's to refuse (scripts/cards.py, unpublished_since_base): this hook only reads the tree it builds."""
    where = {("page", node_id): node_id for node_id in pages.entries if pages.leaf(node_id)}
    found: dict[tuple[str, str], str] = {}
    # The last addresses of retired statements, which may hold their replacement in place.
    retired_pages: set[str] = set()
    # Every binding of a folder address, by number: a published folder, what a row said, or a fallback, each with the
    # binding it was taken from, or what it leads to.
    bindings: list[tuple[int | None, str | None]] = []

    def bind(source: int | None = None, endpoint: str | None = None) -> int:
        bindings.append((source, endpoint))
        return len(bindings) - 1

    def resolve(number: int) -> str:
        while bindings[number][1] is None:
            number = bindings[number][0]
        return bindings[number][1]

    # The binding that holds each folder address at this point of the replay, the folders it holds by a fallback, and
    # the bindings that are fallbacks.
    holding = {node_id: bind(endpoint=node_id) for node_id in pages.entries if pages.folder_page(node_id)}
    # The bindings of the page-only folders: each holds its own address, and the search for gone folders above an
    # address goes on past it (enclosed). A folder of ``served`` is bound, shallowest first, to what holds the nearest
    # folder above it, so that what is bound to it leads to a page the explorer can select.
    page_only = {number for node_id, number in holding.items() if not pages.folder(node_id)}
    for folder in sorted(served - holding.keys(), key=lambda folder: (folder.count("/"), folder)):
        above = next((above for above in ancestors(folder) if above in holding), None)
        if above is not None:
            holding[folder] = bind(holding[above])
            page_only.add(holding[folder])
    inferred: set[str] = set()
    fallbacks: set[int] = set()
    # The binding that gives each old folder address its route, and the folders whose route a row said.
    route: dict[str, int] = {}
    claimed: set[str] = set()

    def replacement(what: str, article: str) -> str:
        """The node a retired card's or statement's replacements end at: a card's through retired cards, to a
        published folder; a statement's through any retirement, to a published statement page or folder."""
        through = ledger.retired if what == "card" else {**ledger.retired, **ledger.statements}
        seen = {article}
        while article in through:
            article = through[article][1]
            need(article not in seen, f"{LEDGER}: the replacements of a retired {what} go round")
            seen.add(article)
        need(article in replacements, f"{LEDGER}: a retired {what}'s replacements end at {article}, which {RECEIPT} "
             "does not list")
        kind, node = replacements[article]
        need((kind == "folder" or what == "statement")
             and (pages.leaf(node) if kind == "page" else pages.folder_page(node)),
             f"{LEDGER}: a retired {what}'s replacements end at {article}, whose {kind} {node} the site does not "
             "publish")
        return node

    def enclosed(address: str) -> None:
        """The folders that held ``address`` at this point: one that is gone is bound to the nearest one above it that
        is not, a fallback, farthest first, so that each is bound to the one above it; the first fallback of a folder
        whose route no row said is its route, until an earlier one. A page-only folder binds the gone folders below
        it, and the search goes on above it."""
        missing = []
        for above in ancestors(address):
            if above in holding:
                source = holding[above]
                for folder in reversed(missing):
                    source = holding[folder] = bind(source)
                    fallbacks.add(source)
                    inferred.add(folder)
                    if folder not in claimed and not unpublished(folder):
                        route[folder] = source
                if holding[above] not in page_only:
                    return
                missing = []
                continue
            missing.append(above)
        raise CardDataError(f"{LEDGER}: {address} is in no published folder")

    def release(folder: str) -> None:
        """What holds ``folder`` changes at this point, as a folder row moves a folder into it or out of it: every gone
        folder below that a fallback resting on its binding holds, directly or through other fallbacks, is held by
        nothing from here, so that what held its parent before is found again when needed. A folder a row said, or one
        the site has, is no fallback and stops it; routes taken stay."""
        number = holding.get(folder)
        for below in sorted(other for other in inferred if other.startswith(f"{folder}/")):
            source = holding[below]
            while source in fallbacks and source != number:
                source = bindings[source][0]
            if source == number:
                del holding[below]
                inferred.discard(below)

    def say(folder: str, number: int) -> None:
        """What a row says of ``folder``: binding ``number`` holds it at this point and is its route."""
        holding[folder] = route[folder] = number
        claimed.add(folder)
        inferred.discard(folder)

    for row in reversed(ledger.rows):
        if row[0] == "page":
            _, old, new = row
            need(("page", new) in where, f"{LEDGER}: the page {old} leads to {new}, which is no published statement")
            where[("page", old)] = found[("page", old)] = where.pop(("page", new))
            enclosed(old)
        elif row[0] == "folder":
            # A folder row moves the folder alone: each page and folder inside it that moved has its own row, and a
            # page added to the folder later has none, so it gets no old address. Undone, the folder's arrival leaves
            # its new address to whatever held it before.
            _, old, new = row
            # Bound by a fallback only, a folder render leaves out is no destination: the row would lead into it.
            need(new in holding and (new in claimed or not unpublished(new)),
                 f"{LEDGER}: the folder {old} leads to {new}, which is no published folder")
            release(new)
            inferred.discard(new)
            arrival = holding.pop(new)
            if old in holding:
                release(old)
            say(old, bind(arrival))
            enclosed(old)
        elif row[0] == "card":
            # A retired card's folder leads to its replacement unless what a later row said, the card's replacement in
            # place among them, is in place there; a fallback is not, and becomes the replacement, with every fallback
            # bound to it.
            _, card, folder, _ = row
            if folder in inferred:
                bindings[holding[folder]] = (None, replacement("card", card))
                fallbacks.discard(holding[folder])
                say(folder, holding[folder])
            elif folder not in holding:
                say(folder, bind(endpoint=replacement("card", card)))
            enclosed(folder)
        else:
            # A statement retired at its last address: both routes it may have had, its box on its folder's page and
            # a page of its own, lead to its final replacement, a statement page or a folder page; unless that lives
            # at the address itself, as a statement.
            _, statement, page, _ = row
            successor = replacement("statement", statement)
            # A statement live at the address at this point is the replacement, in place, or another article's.
            need(where.get(("page", page), successor) == successor,
                 f"{LEDGER}: the last address {page} of the retired statement {statement} is another article's")
            where[("page", page)] = found[("page", page)] = successor
            retired_pages.add(page)
            enclosed(page)
    for page in sorted(retired_pages):
        need(not pages.leaf(page) or found[("page", page)] == page,
             f"{LEDGER}: the last address {page} of a retired statement is another article's")
    found.update({("folder", folder): resolve(number) for folder, number in route.items()})
    return {key: endpoint for key, endpoint in found.items()
            if not (pages.leaf(key[1]) if key[0] == "page" else pages.folder_page(key[1]) or key[1] in served)
            or (key[0] == "page" and key[1] in retired_pages)}


def walk_phrase(steps: list[dict]) -> str:
    """How a walk between two main statements goes, read from its steps."""
    return "through a proof" if any(step["kind"] == "proof" for step in steps) else "through statements"


def walk_html(page: str, pages: Pages, step: dict) -> str:
    """One typed dependency: which statement uses which, in its statement or in its proof, and how it is known
    when Lean did not compile it between two ATLAS declarations."""
    source, target = pages[step["source"]], pages[step["target"]]
    origin = ORIGINS[step["origin"]]
    known = "" if origin is None else (f' <span class="atlas-card-origin" title="{attribute(origin[1])}">'
                                       f"{origin[0]}</span>")
    return (f'<a href="{attribute(href(page, source))}">{source.title}</a> uses '
            f'<a href="{attribute(href(page, target))}">{target.title}</a> in its {step["kind"]}{known}')


class Cards:
    """The block each card's folder page shows."""

    def __init__(self, data: dict, cards: dict[str, dict], pages: Pages):
        self.cards, self.pages = cards, pages
        self.edges: dict[tuple[str, str], list[tuple[str, dict]]] = defaultdict(list)
        for key, other, relation in (("uses", "to", "uses"), ("uses", "from", "used by"), ("needs", "to", "needs"),
                                     ("needs", "from", "needed by")):
            for edge in data[key]:
                self.edges[(edge["from" if other == "to" else "to"], relation)].append((edge[other], edge))
        self.uses = {(edge["from"], edge["to"]): edge for edge in data["uses"]}
        self.cluster = {card: cluster for cluster in data["clusters"] for card in cluster["cards"]}

    def page(self, card: str) -> str:
        return self.pages[self.cards[card]["folder"]].path

    def card_link(self, page: str, card: str) -> str:
        folder = self.pages[self.cards[card]["folder"]]
        return f'<a href="{attribute(href(page, folder))}">{folder.title}</a>'

    def link(self, page: str, node_id: str) -> str:
        node = self.pages[node_id]
        return f'<a href="{attribute(href(page, node))}">{node.title}</a>'

    def steps(self, page: str, steps: list[dict], tag: str = "ul") -> str:
        items = "".join(f"<li>{walk_html(page, self.pages, step)}</li>" for step in steps)
        return f"<{tag}>{items}</{tag}>"

    def relation(self, page: str, card: str, relation: str) -> str:
        """The cards ``card`` has ``relation`` to, each a collapsed list of the dependencies that witness it."""
        found = sorted(self.edges[(card, relation)], key=lambda pair: pair[0])
        if not found:
            return ""
        items = []
        for other, edge in found:
            if relation in ("uses", "used by"):
                about = ", ".join(plural(edge[kind], f"{kind} use") for kind in EDGE_KINDS if edge[kind])
                witnesses = self.steps(page, edge["witnesses"])
            else:
                walk = edge["statement_walk" if edge["phase"] == "statement" else "walk"]
                about, witnesses = walk_phrase(walk), self.steps(page, walk, "ol")
            items.append(f"<details><summary>{self.card_link(page, other)} · {about}</summary>{witnesses}</details>")
        return f"<dt>{relation.capitalize()}</dt><dd>{''.join(items)}</dd>"

    def block(self, card_id: str) -> str:
        card = self.cards[card_id]
        page = self.page(card_id)
        main = card["main"]
        headline = main["headline"]
        parts = [
            f'<p class="atlas-card-facts"><strong>{KINDS[card["kind"]]}</strong> · importance: {card["importance"]} '
            f'· level: {card["level"]}</p>',
            f'<p>Main statement: {self.link(page, main["page"])}: <span class="atlas-card-state '
            f'atlas-card-{headline}">{LABELS[headline]}</span></p>',
        ]
        supporting = card["supporting"]
        if supporting["total"]:
            buckets = ", ".join(f"{supporting[key]} {LABELS[key]}" for key in LABELS if supporting[key])
            parts.append(f"<p>{plural(supporting['total'], 'supporting statement')}: {buckets}</p>")
        else:
            parts.append("<p>No supporting statement.</p>")
        if card.get("supports"):
            presented = ", ".join(self.link(page, other) for other in card["supports"])
            parts.append(f"<p>Also presents: {presented}</p>")
        edges = "".join(self.relation(page, card_id, relation)
                        for relation in ("uses", "used by", "needs", "needed by"))
        cluster = self.cluster.get(card_id)
        if cluster is not None:
            cycle = cluster["example_cycle"]
            members = ", ".join(self.card_link(page, member) for member in cluster["cards"])
            walk = " → ".join(self.card_link(page, member) for member in cycle)
            steps = "".join(f"<li>{self.card_link(page, one)} uses {self.card_link(page, two)}:"
                            f"{self.steps(page, self.uses[(one, two)]['witnesses'])}</li>"
                            for one, two in zip(cycle, cycle[1:]))
            # A cluster is a strongly connected part of `uses`: each of its cards reaches every other one, though
            # no single cycle need pass through them all; its example cycle is one cycle among them.
            edges += (f"<dt>In a mutually reachable group of {len(cluster['cards'])} cards</dt><dd><p>Each of these "
                      f"cards uses every other one, directly or through cards of the group: {members}. One cycle "
                      f"among them: {walk}.</p><details><summary>The dependencies of this cycle</summary><ul>{steps}"
                      "</ul></details></dd>")
        parts.append(f'<dl class="atlas-card-edges">{edges}</dl>' if edges else
                     "<p>No other card uses this one, and this one uses no other card.</p>")
        return f'<div class="atlas-card">{"".join(parts)}</div>'


def moved_element(slug: str, page: str, target: Node) -> str:
    return (f'<p class="atlas-moved" id="{attribute(slug)}">This statement moved: '
            f'<a href="{attribute(href(page, target))}">{target.title}</a>.</p>')


def notice(page: str, target: str, elements: list[str]) -> str:
    """A notice page at a retired address, in the form of render's own notices for old explorer pages, which
    trim_pages publishes as a bare document: a plain link to ``target``, and an element for each old anchor. Its
    script follows the link of the element the address's fragment names, or else the plain link with the
    fragment when ``target`` has none; without elements, a refresh does the same for a reader without
    JavaScript."""
    script = ('(function(){var h=location.hash.slice(1),e,to;try{h=decodeURIComponent(h)}catch(x){}'
              'e=h&&document.getElementById(h);e=e&&e.classList.contains("atlas-moved")&&e.querySelector("a[href]");'
              f'to=new URL(e?e.getAttribute("href"):{json.dumps(target)},location.href);'
              'if(!e&&!to.hash)to.hash=location.hash;location.replace(to.href)})();')
    lines = ["---", "title: This page moved", "search:", "  exclude: true", "hide:", "  - navigation", "  - toc", "---",
             "", "# This page moved", "", '<div class="bp-moved">',
             f'<div class="bp-dag-viewer" data-page-href="{attribute(target)}" hidden></div>',
             f'<p><a href="{attribute(target)}">Continue to the mathematical page</a></p>', *elements,
             f"<script>{script}</script>"]
    if not elements:
        lines.append(f'<noscript><meta http-equiv="refresh" content="0; url={attribute(target)}"></noscript>')
    return "\n".join([*lines, "</div>"]) + "\n"


def source_path(path: str) -> str:
    """The site source file a published document comes from."""
    return path[:-len("index.html")] + "README.md" if path.endswith("/index.html") else path[:-len(".html")] + ".md"


def moves_script(moves: dict[str, str]) -> str:
    """The explorer's rewrite: ``moves`` maps every old address the ledger's history gave a statement or a folder to
    the one it leads to now, as history() resolves it."""
    table = json.dumps(moves, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return (
        "/* Written by hooks/card_pages.py from scripts/card-moves.jsonl. An explorer link #node=<old address> is\n"
        "   rewritten to where the address leads before the explorer starts. */\n"
        '(function () {\n  "use strict";\n'
        f"  var moves = {table}, own = Object.prototype.hasOwnProperty;\n"
        '  var hash = new URLSearchParams(location.hash.slice(1)), node = hash.get("node");\n'
        "  if (node === null) return;\n"
        "  var kind = /^(?:scope|boundary):/.exec(node), lead = kind ? kind[0] : \"\", at = node.slice(lead.length);\n"
        "  if (!own.call(moves, at)) return;\n"
        '  hash.set("node", lead + moves[at]);\n'
        '  history.replaceState(history.state, "", "#" + hash.toString());\n'
        "})();\n"
    )


def left_address(row: tuple[str, ...]) -> str:
    """The address a row of the ledger leaves: a move's old address, a retirement's last one."""
    return row[1] if row[0] in ("page", "folder") else row[2]


def served_folders(ledger: Ledger, pages: Pages, served_page: Callable[[str], bool]) -> frozenset[str]:
    """The folders the history can ask about, one a row names or one above an address a row names, whose folder page
    the site source has (``served_page``, from a folder's address) though render publishes no page of its own for it
    (Pages.folder_page)."""
    candidates: set[str] = set()
    for row in ledger.rows:
        for address in (row[1:3] if row[0] in ("page", "folder") else row[2:3]):
            if row[0] in ("folder", "card"):
                candidates.add(address)
            candidates.update(ancestors(address))
    return frozenset(folder for folder in candidates
                     if folder != ROOT and not pages.folder_page(folder) and served_page(folder))


def routes(ledger: Ledger, pages: Pages, replacements: dict[str, tuple[str, str]],
           served_page: Callable[[str], bool], unpublished: Callable[[str], bool] = lambda folder: False,
           ) -> tuple[dict[tuple[str, str], str], frozenset[str]]:
    """history() of the ledger, with the folders of served_folders and the folders render leaves out
    (``unpublished``), and the former: what redirects() keeps, and what scripts/cards.py's check of a change says of
    an emptied folder whose folder page it removes."""
    served = served_folders(ledger, pages, served_page)
    return history(ledger, pages, replacements, served, unpublished), served


def redirects(site: Site, ledger: Ledger, pages: Pages, replacements: dict[str, tuple[str, str]], docs: Path,
              unpublished: Callable[[str], bool] = lambda folder: False) -> None:
    """The redirects of the move ledger, added to ``site``, all from one resolution of its history (routes), with the
    live article each retirement ends at from ``replacements``. A folder whose folder page the site source ``docs``
    has is there (history()), and its page, which MkDocs publishes from that source, is never written over: it takes
    the old anchors of the statements that left it. A page-only folder, whose folder page holds nothing below it any
    more, has no explorer page of its own; its old explorer page, if the site source has none, leads to its page, which
    loads the explorer's rewrite table as the pages of the folders above an old address do. No explorer link is
    rewritten for an address render publishes now, whatever holds it. A folder render leaves out of the site
    (``unpublished``) takes no fallback route (history()), and a row whose old address lies in such a folder is no
    evidence that a page-only folder above it had an explorer page, so it gives none an old explorer page."""
    found, served = routes(ledger, pages, replacements,
                           lambda folder: (docs / ROOT / folder / "README.md").is_file(), unpublished)
    # A statement's old route was its box on its folder's page or a page of its own, by whether it had a
    # declaration kind then; the ledger does not say which, and a statement credited or uncredited since has another
    # route now. So every old address of a statement keeps both: its old anchor and a notice at `<address>.html`.
    # A route the endpoint has itself is never redirected: a retired statement replaced in place by a statement keeps
    # only the route form its replacement does not have, the old page of its own of a boxed replacement, or the old box
    # of one on a page of its own.
    leaves_in: dict[str, list[tuple[str, str]]] = defaultdict(list)
    for (kind, address), endpoint in sorted(found.items()):
        if kind != "page":
            continue
        folder, slug = parent(address), address.rsplit("/", 1)[-1]
        target = pages[endpoint]
        leaves_in[folder].append((slug, endpoint))
        page = f"{ROOT}/{address}.html"
        if target.path != page:
            site.files[source_path(page)] = notice(page, href(page, target), [])
        folder_page = (pages[folder].path if pages.folder_page(folder)
                       else f"{ROOT}/{folder}/index.html" if folder in served else None)
        if folder_page is not None and (target.path, target.fragment) != (folder_page, slug):
            site.anchors.setdefault(folder_page, []).append((slug, moved_element(slug, folder_page, target)))
    # A folder that is gone: a notice with an element for each old anchor of its statements, and its old explorer
    # page, as render writes those of the live folders.
    for (kind, folder), endpoint in sorted(found.items()):
        if kind != "folder":
            continue
        page = f"{ROOT}/{folder}/index.html"
        elements = [moved_element(slug, page, pages[target]) for slug, target in sorted(leaves_in[folder])]
        site.files[source_path(page)] = notice(page, href(page, pages[endpoint]), elements)
        scope = f"dependencies/scopes/{folder}.md"
        if not (docs / scope).exists():
            explorer = f"dependencies/scopes/{folder}.html"
            site.files[scope] = notice(explorer, href(explorer, pages[endpoint]), [])
    # A page-only folder above an address a row leaves held what left it, so render wrote its explorer page then, and
    # writes none now: that old address leads to the folder's own page, the document that survives. An address in a
    # folder render leaves out made no folder above it a scope, so its row gives none an old explorer page.
    for folder in sorted({above for row in ledger.rows if not unpublished(left_address(row))
                          for above in ancestors(left_address(row))}):
        if folder == ROOT or pages.folder(folder) or not (pages.folder_page(folder) or folder in served):
            continue
        scope = f"dependencies/scopes/{folder}.md"
        if not (docs / scope).exists():
            explorer = f"dependencies/scopes/{folder}.html"
            target = pages[folder] if pages.folder_page(folder) else Node(True, f"{ROOT}/{folder}/index.html", "", "")
            site.files[scope] = notice(explorer, href(explorer, target), [])
    # An explorer link names a node: one that leads to its own node needs no rewrite, and one naming a node render
    # publishes now, whatever holds that address, is that node's and is never rewritten.
    rewritten = {key: endpoint for key, endpoint in found.items() if key[1] != endpoint and key[1] not in pages.entries}
    if rewritten:
        # A statement and a folder beside it with its name share one node, and the statement's way is kept.
        table = {address: endpoint for (kind, address), endpoint in sorted(rewritten.items()) if kind == "folder"}
        table.update({address: endpoint for (kind, address), endpoint in sorted(rewritten.items()) if kind == "page"})
        site.files[SCRIPT] = moves_script(table)
        # The pages an old explorer link reaches: the own page of each folder above each old address, a scope's or a
        # page-only folder's (render's notices for old explorer pages lead to the one, this hook's to the other), and
        # where each folder that is gone leads.
        landing = {pages[endpoint].path for (kind, _), endpoint in rewritten.items() if kind == "folder"}
        for _, address in rewritten:
            landing.update(pages[folder].path if pages.folder_page(folder) else f"{ROOT}/{folder}/index.html"
                           for folder in ancestors(address) if pages.folder_page(folder) or folder in served)
        for page in sorted(landing):
            source = posixpath.relpath(SCRIPT, posixpath.dirname(page))
            site.head[page] = f'<script src="{attribute(quote(source, safe="/"))}"></script>'
    for path in [*site.files, STYLE]:
        need(not (docs / path).exists(), f"the site source already has {path}")
    site.addresses = len(found)


def card_blocks(data: object, pages: Pages) -> tuple[Site, dict[str, str]]:
    """A site with the block of each card of the rollup ``data``, and the folder of each card, by id; a CardDataError
    when the rollup cannot be shown as it is."""
    cards = check_data(data, pages)
    site = Site(cards=len(cards))
    shown = Cards(data, cards, pages)
    for card_id in sorted(cards):
        site.blocks[shown.page(card_id)] = shown.block(card_id)
    return site, {card_id: card["folder"] for card_id, card in cards.items()}


def agree(folders: dict[str, str], listed: dict[str, str], complete: bool) -> None:
    """Card data is shown only if its cards are, folder for folder, the ones the ledger check lists, and it lists
    them all; a CardDataError otherwise."""
    need(complete, f"{RECEIPT} lists only the cards with an article id no other article has, not all of them")
    for card in sorted(folders.keys() | listed.keys()):
        need(card in folders, f"the rollup has no card {card}, which {RECEIPT} places at {listed.get(card)}")
        need(card in listed, f"the rollup has a card {card}, which {RECEIPT} does not list")
        need(folders[card] == listed[card],
             f"the rollup places {card} at {folders[card]}, but {RECEIPT} places it at {listed[card]}")


def build(data: object, index: object, ledger_text: str | list[tuple[str, str]], docs: Path,
          listed: dict[str, str] | None = None, replacements: dict[str, tuple[str, str]] | None = None) -> Site:
    """What the hook adds for a rollup ``data``, given render's search index, the move ledger (its frozen file's text,
    or each file's path and text in logical order), the cards the ledger check lists, all of them (by default, the
    rollup's), and the replacements it gives retirements (by default, those cards' folders); a CardDataError when any
    part of it cannot be shown as it is."""
    pages = Pages(read_index(index))
    site, folders = card_blocks(data, pages)
    listed = folders if listed is None else listed
    agree(folders, listed, True)
    if replacements is None:
        replacements = {card: ("folder", folder) for card, folder in listed.items()}
    redirects(site, read_ledger(ledger_text), pages, replacements, docs)
    return site


def head_commit(root: Path) -> str | None:
    try:
        commit = subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"], check=True, capture_output=True,
                                text=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None
    return commit if COMMIT.fullmatch(commit) else None


def read_json(path: Path, name: str) -> object:
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except ValueError as error:  # not UTF-8, or not JSON
        raise CardDataError(f"{name} is not JSON: {error}") from error


def card_data(root: Path) -> object:
    """build/cards.json, read, when it is the rollup of the commit being built; a CardDataError otherwise."""
    need((root / DATA).is_file(), f"there is no {DATA} (the rollup writes none when the strict check fails)")
    data = read_json(root / DATA, DATA)
    commit = head_commit(root)
    need(commit is not None and isinstance(data, dict) and data.get("commit") == commit,
         f"{DATA} is not the rollup of the commit being built")
    return data


def links_digest(links: Path) -> str:
    """The digest of the links folder ``links`` as `scripts/cards.py moves` records it (links_digest there), from the
    files, unparsed: sha256 over every `*.jsonl` file and the defaults file, in sorted order of name, each as its
    name, a NUL, its length in bytes (`-` for a defaults file that is no regular file), a NUL and its bytes."""
    files: dict[str, bytes | None] = {path.name: path.read_bytes() for path in sorted(links.glob("*.jsonl"))}
    try:
        found = os.lstat(links / LINKS_DEFAULTS)
    except FileNotFoundError:
        pass
    except OSError:
        files[LINKS_DEFAULTS] = None
    else:
        files[LINKS_DEFAULTS] = (links / LINKS_DEFAULTS).read_bytes() if stat.S_ISREG(found.st_mode) else None
    digest = hashlib.sha256()
    for name in sorted(files):
        data = files[name]
        digest.update(os.fsencode(name) + b"\0" + (b"-" if data is None else str(len(data)).encode()) + b"\0"
                      + (data or b""))
    return digest.hexdigest()


def read_receipt(root: Path, ledger: list[tuple[str, bytes]]) -> tuple[dict[str, str], bool,
                                                                       dict[str, tuple[str, str]]]:
    """The cards the ledger check lists, by id, with their folders, whether it lists them all, and the live article
    each retirement ends at, by id, with its kind and node, from its receipt,
    build/card-moves.json, when that is a well-formed `atlas-card-moves/v3` receipt of the commit being built, of
    ``ledger``, the move ledger's files as read (ledger_files), and of the links folder as it is now; a
    CardDataError otherwise. The digests show that the receipt refers to the current inputs, not that its contents
    are right: the job that makes it is trusted."""
    path = root / RECEIPT
    need(path.is_file(), f"there is no {RECEIPT} (the ledger check writes none when the ledger is invalid)")
    receipt = read_json(path, RECEIPT)
    need(isinstance(receipt, dict) and set(receipt) == RECEIPT_KEYS and receipt["schema"] == RECEIPT_SCHEMA,
         f"{RECEIPT} is not a receipt of {RECEIPT_SCHEMA}")
    commit = head_commit(root)
    need(commit is not None and receipt["commit"] == commit, f"{RECEIPT} is not the ledger check of the commit being "
         "built")
    need(isinstance(receipt["ledger_sha256"], str) and SHA256.fullmatch(receipt["ledger_sha256"])
         and receipt["ledger_sha256"] == ledger_digest(ledger),
         f"{RECEIPT} is the check of another move ledger than the one being built")
    need(isinstance(receipt["annotations_sha256"], str) and SHA256.fullmatch(receipt["annotations_sha256"])
         and receipt["annotations_sha256"] == links_digest(root / LINKS),
         f"{RECEIPT} is the check of other annotations than {LINKS}/ as it is now")
    cards = receipt["cards"]
    need(isinstance(cards, dict) and all(isinstance(card, str) and ARTICLE_ID.fullmatch(card) and valid_address(folder)
                                         for card, folder in cards.items())
         and len(set(cards.values())) == len(cards) and isinstance(receipt["cards_complete"], bool),
         f"{RECEIPT}'s cards are not a list of card ids and their folders, one card a folder")
    replacements = receipt["replacements"]
    need(isinstance(replacements, dict)
         and all(isinstance(article, str) and ARTICLE_ID.fullmatch(article) and isinstance(found, dict)
                 and set(found) == {"kind", "node"} and found["kind"] in ("page", "folder")
                 and valid_address(found["node"])
                 for article, found in replacements.items())
         and len({found["node"] for found in replacements.values()}) == len(replacements),
         f"{RECEIPT}'s replacements are not a list of article ids and their pages or folders, one article an address")
    return cards, receipt["cards_complete"], {article: (found["kind"], found["node"])
                                              for article, found in replacements.items()}


def cause(error: Exception) -> str:
    return str(error) if isinstance(error, CardDataError) else f"{type(error).__name__}: {error}"


def assemble(root: Path, docs: Path) -> tuple[Site, str | None, str | None]:
    """What the hook adds to the site source ``docs`` of the checkout ``root``, with why it shows no card data, if it
    does not, and why it keeps no moved address, if it does not. The moved addresses need the ledger check's receipt,
    and no card data; card data needs the moved addresses, and the receipt's complete list of cards to be its own."""
    try:
        pages = Pages(read_index(read_json(docs / INDEX, INDEX)))
    except Exception as error:  # noqa: BLE001 - nothing here fails the build: the site then has nothing added
        return Site(), cause(error), cause(error)
    try:
        shown, folders = card_blocks(card_data(root), pages)
        unshown = None
    except Exception as error:  # noqa: BLE001 - card data never fails the build: the site then shows none
        shown, folders, unshown = None, None, cause(error)
    try:
        # Read once: the bytes the receipt's digest is checked against are the ledger the site serves. A missing
        # frozen file is no empty ledger.
        ledger = ledger_files(root)
        listed, complete, replacements = read_receipt(root, ledger)
        site = Site()
        redirects(site, read_ledger([(path, data.decode("utf-8")) for path, data in ledger]), pages, replacements,
                  docs, unpublished_folders(root / ROADMAP))
    except Exception as error:  # noqa: BLE001 - nor do the moved addresses: the site then keeps none
        return Site(), unshown or cause(error), cause(error)
    if shown is not None:
        try:
            agree(folders, listed, complete)
        except CardDataError as error:
            return site, cause(error), None
        site.blocks, site.cards = shown.blocks, shown.cards
    return site, unshown, None


def workflow_text(value: str, in_property: bool = False) -> str:
    """``value`` as a GitHub Actions workflow command carries it: `%`, CR and LF escaped, and in a property `:` and
    `,` too."""
    value = value.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    return value.replace(":", "%3A").replace(",", "%2C") if in_property else value


def report(level: str, title: str, reason: str, said: str | None = None) -> None:
    """Say that a part of the site is not shown, and why: in the build log at INFO, since `mkdocs build --strict`
    fails on a warning of MkDocs' loggers, and under GitHub Actions, so that it is seen, as a workflow annotation of
    ``level`` (printed, so no log record) and a line of the job summary."""
    log.info("%s: %s", said or title, reason)
    if os.environ.get("GITHUB_ACTIONS") != "true":
        return
    try:
        print(f"::{level} title={workflow_text(title, True)}::{workflow_text(reason)}", flush=True)
        summary = os.environ.get("GITHUB_STEP_SUMMARY")
        if summary:
            with open(summary, "a", encoding="utf-8") as file:
                file.write(f"- **{title}**: {html.escape(' '.join(reason.split()), quote=False)}\n")
    except (OSError, ValueError) as error:
        log.info("Not reported to GitHub Actions: %s", error)


class Reading(HTMLParser):
    """Where a page's reading (render's `div.bp-reading-source`) has its first section heading, and where it
    ends."""

    def __init__(self, text: str):
        super().__init__(convert_charrefs=False)
        self.starts = [0, *(match.end() for match in re.finditer("\n", text))]
        self.depth = 0
        self.first_h2: int | None = None
        self.end: int | None = None
        self.feed(text)
        self.close()

    def at(self) -> int:
        line, column = self.getpos()
        return self.starts[line - 1] + column

    def handle_starttag(self, tag, attrs):
        if self.end is not None:
            return
        if self.depth:
            if tag == "div":
                self.depth += 1
            elif tag == "h2" and self.first_h2 is None:
                self.first_h2 = self.at()
        elif tag == "div" and "bp-reading-source" in (dict(attrs).get("class") or "").split():
            self.depth = 1

    def handle_endtag(self, tag):
        if self.depth and tag == "div":
            self.depth -= 1
            if not self.depth:
                self.end = self.at()


def reading(text: str) -> Reading | None:
    """The reading of a page, or None when it cannot be read: the hook then appends what it adds."""
    try:
        return Reading(text)
    except Exception:  # noqa: BLE001 - a page the parser cannot read still gets its card data, at its end
        return None


def insert(text: str, at: int | None, added: str) -> str:
    return text + added if at is None else text[:at] + added + text[at:]


_site: Site | None = None


def on_config(config):
    global _site
    _site = None
    root = Path(config.config_file_path).resolve().parent
    docs = Path(config.docs_dir)
    if not (docs / INDEX).is_file():
        # Render always writes its search index: a site source without one, such as a test's built with this
        # configuration, is no rendered wiki, and has no card to show and no moved address to keep.
        log.info("No %s in the site source, so no rendered wiki: no card shown, no moved address kept", INDEX)
        return config
    site, unshown, unkept = assemble(root, docs)
    if unshown is not None:
        report("warning", "Card data not shown",
               unshown if unkept is not None else f"{unshown}; moved addresses are still kept")
    if unkept is not None:
        report("error", "Moved addresses not kept", unkept, said="Moved addresses NOT kept")
    if site.empty():
        if unshown is None:
            log.info("Card data with no card and no moved address: the site is as without card data")
        return config
    _site = site
    # The block and the old anchors need the stylesheet; every page links it, as the explorer moves between pages
    # without reloading their heads.
    if site.blocks or site.anchors:
        config.extra_css.append(STYLE)
    log.info("Card pages: %s shown, %s kept", plural(site.cards, "card"),
             plural(site.addresses, "retired address", "retired addresses"))
    return config


def on_files(files, *, config):
    if _site is None:
        return files
    from mkdocs.structure.files import File

    for path, content in sorted(_site.files.items()):
        files.append(File.generated(config, path, content=content))
    return files


def on_page_content(html_text, *, page, config, files):
    if _site is None:
        return html_text
    path = page.file.dest_uri
    if path in _site.blocks:
        # Before the page's first section, after its opening: in its reading, which the explorer shows.
        found = reading(html_text)
        at = None if found is None else found.first_h2 if found.first_h2 is not None else found.end
        html_text = insert(html_text, at, _site.blocks[path])
    if path in _site.anchors:
        ids = set(re.findall(r'\sid="([^"]*)"', html_text))
        elements = []
        for slug, element in sorted(_site.anchors[path]):
            if slug in ids:
                # The old address is ambiguous: an element of the page has the id now, such as a section heading.
                # The page's own element keeps it, and the build log says so.
                log.info("Card moves: %s#%s now names an element of that page, which keeps it; the statement that "
                         "left keeps its other old routes", path, slug)
                _site.collisions.append(f"{path}#{slug}")
                continue
            elements.append(element)
        if elements:
            found = reading(html_text)
            html_text = insert(html_text, None if found is None else found.end,
                               f'<div class="atlas-moved-list">{"".join(elements)}<script>{FOLLOW}</script></div>')
    return html_text


def on_post_page(output, *, page, config):
    if _site is None or page.file.dest_uri not in _site.head:
        return output
    return output.replace("</head>", f"{_site.head[page.file.dest_uri]}</head>", 1)
