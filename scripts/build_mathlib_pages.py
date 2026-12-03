#!/usr/bin/env python3
"""Pages for Mathlib's declarations, built from the Mathlib layer of the dependency graph.

    python scripts/build_mathlib_pages.py build [--strict-links] [--report REPORT.json] [--offline-replay]
        SITE GRAPH OUT
    python scripts/build_mathlib_pages.py check [--report REPORT.json] [--offline-replay] SITE GRAPH OUT
    python scripts/build_mathlib_pages.py moves (--base REV | --at COMMIT) (--graph GRAPH | --modules LIST)
        [--write SLUG [--now YYYYMMDDTHHMMSSZ]]
    python scripts/build_mathlib_pages.py check-moves --base REV (--graph GRAPH | --modules LIST)

`build` reads a built site (the `site` directory the wiki job builds) and the `mathlib-graph` artifact of the same
ATLAS revision (docs/mathlib-layer.md), and writes OUT: the same site plus one page per Mathlib module under
`mathlib/`, grouped by the topics of scripts/taxonomy.json, with the site's links to Mathlib declarations pointed
at those pages and each statement box listing the Mathlib declarations its Lean statement and proof use. `check`
verifies OUT against SITE: every file of SITE is in OUT, unchanged apart from the links and additions `build`
makes, and every link `build` writes resolves to the declaration it names. docs/mathlib-pages.md describes the
pages and the link scheme.

Module pages never move; index pages move when the taxonomy changes. The record of scripts/mathlib-moves.d says where
some of them went: `build` writes a notice at each route of a verified row that no page holds, the receipt of its
notices next to OUT (OUT.notices.json), and its report (OUT.report.json), which names that receipt by its SHA-256;
`check` holds OUT's notices to that receipt, requires the report to tell the receipt's decisions, reconciles the
receipt's rows with the record as it reads it and, on a pull request that changes the record, checks its new rows. Both
refuse a graph of another commit than the checkout's, unless --offline-replay, outside CI, which certifies nothing.
`moves` proposes rows for the index routes a change removes and writes them to a new fragment; `check-moves` judges the
head commit's new rows as a pull request's check does, for a pull request whose site CI did not build (a change to the
record builds it, and its Mathlib pages job judges the new rows against the base): with --graph a verification of
record (exit 0, 1, or 4 when the record cannot be established), with --modules advice (exit 3)
(docs/mathlib-pages.md#moved-index-pages).

The pages' chrome (header, navigation, footer) comes from MkDocs with the site's own theme: MkDocs renders a
placeholder page for each Mathlib page and the declarations are put in afterwards, since MkDocs would take hours
over the declarations themselves. Nothing this script writes is committed.
"""

from __future__ import annotations

import argparse
import collections
import functools
import gzip
import hashlib
import html
import importlib.util
import inspect
import io
import json
import math
import os
import posixpath
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import time
import xml.etree.ElementTree as etree
import zipfile
from collections.abc import Collection, Iterable
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from pathlib import Path
from types import ModuleType, SimpleNamespace
from urllib.parse import quote, unquote_to_bytes, urlsplit

sys.path.insert(0, str(Path(__file__).resolve().parent))
# The fragments' rules (docs/cards.md), and Git's object format and blob ids, as the card move ledger reads them.
from card_moves import blob_id, content_problem, name_problem, object_format  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
TAXONOMY = ROOT / "scripts" / "taxonomy.json"
STYLESHEET = ROOT / "scripts" / "mathlib_pages.css"
SECTION = "mathlib"
STYLESHEET_PATH = "stylesheets/mathlib.css"
SEARCH_INDEX = "search/search_index.json"
MATHLIB_GIT = "https://github.com/leanprover-community/mathlib4"
DOCS_FIND = "https://leanprover-community.github.io/mathlib4_docs/find/?pattern="
# How many users a declaration lists, and how many Mathlib declarations a statement box lists per kind; the
# counts beside them always cover all of them.
USERS_SHOWN = 20
ATLAS_SHOWN = 20
CARD_SHOWN = 40
# A declaration's anchor is its name. Every other id on a Mathlib page starts with "_", which no node's name does:
# docs/mathlib-layer.md drops names with a part that starts with "_".
SLOT = '<div class="_ml-slot"></div>'

DOCS_HREF = re.compile(r"https://leanprover-community\.github\.io/mathlib4_docs/find/\?pattern=([^#]*)#doc")
SOURCE_HREF = re.compile(re.escape(MATHLIB_GIT) + r"/blob/[0-9a-f]{40}/[^#]+\.lean#L[1-9][0-9]*")
A_TAG = re.compile(r"<a\s[^>]*>")
ATTRIBUTE = re.compile(r'\s([^\s"\'>/=]+)(?:="([^"]*)")?')
CARD_TAG = re.compile(r'<div class="bp-thmwrapper[ "][^>]*>')
DIV_TOKEN = re.compile(r"<div\b|</div>")
DETAILS = re.compile(r'<details class="bp-dependencies">(.*?)</details>', re.DOTALL)
META_MATHLIB = re.compile(r'<span class="bp-key">Mathlib</span><span class="bp-value">(<code>([^<]*)</code>)')
HEADING = re.compile(r'<h[1-6]\b[^>]*>')
READING_SOURCE = re.compile(r'<div class="bp-reading-source" data-autoform-node-id="([^"]*)"')
# Autoform's split of a `lean:` value into declaration names (lean.declaration_names).
DECLARATION_NAME = re.compile(r"(?:«[^»]*(?:»|$)|[^\s,«])+")
LEAN_BLOCK = re.compile(r'<pre class="bp-lean">.*?</pre>', re.DOTALL)
HOME_ANCHOR = '<div class="bp-hero-coverage">'


def jsonl(path: Path):
    with gzip.open(path, "rt", encoding="utf-8") as handle:
        for line in handle:
            yield json.loads(line)


def slugify(text: str, limit: int = 48) -> str:
    """The folder name scripts/generate_wiki.py gives a topic of this title."""
    slug = re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")
    return slug[:limit].rstrip("-") or "untitled"


def fragment(name: str) -> str:
    return quote(name, safe="")


def esc(text: str) -> str:
    return html.escape(text, quote=True)


def relative(target: str, source: str) -> str:
    """The relative URL of the site path `target` from the page at the site path `source`."""
    return posixpath.relpath(target, posixpath.dirname(source) or ".")


def decoded(percent: str) -> str | None:
    try:
        return unquote_to_bytes(percent).decode("utf-8", "strict")
    except UnicodeDecodeError:
        return None


def count(n: int, noun: str) -> str:
    return f"{n:,} {noun}{'' if n == 1 else 's'}"


def nav_text(text: str) -> str:
    """A title as the link text of a SUMMARY.md entry, which literate-nav reads as Markdown and the theme writes
    as HTML. The title's own `&`, `<` and `>` become character references, so that none of it reads as markup, and
    so do its brackets, which Python-Markdown would otherwise take, `]:` say, for a reference definition before it
    reads a backslash."""
    text = text.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace("[", "&#91;")
    return re.sub(r"([\\`*_#!|$])", r"\\\1", text.replace("]", "&#93;"))


# ---------------------------------------------------------------------------------------------------------------
# Inputs


@dataclass
class Graph:
    """The Mathlib layer: nodes, their topics, statement and proof edges, and ATLAS's bridge edges."""

    rev: str
    atlas_commit: str
    names: list[str]
    index: dict[str, int]
    module: list[str]
    kind: list[str]
    name_line: list[int]
    doc: list[str]
    signature: list[str]
    instance: list[bool]
    topic: list[tuple[str, str] | None]
    outside: dict[str, str]
    statement: list[list[int]]
    proof: list[list[int]]
    users: list[list[tuple[int, str]]]
    bridge: dict[str, tuple[list[int], list[int]]]
    bridge_users: list[list[tuple[str, str]]]

    def source(self, i: int) -> str:
        """The address of the line of the declaration's name at the pinned revision."""
        return f"{MATHLIB_GIT}/blob/{self.rev}/{self.module[i].replace('.', '/')}.lean#L{self.name_line[i]}"


def load_graph(directory: Path) -> Graph:
    versions = json.loads((directory / "stats.json").read_text(encoding="utf-8"))["versions"]
    rev, atlas_commit = versions.get("mathlib_rev") or "", versions.get("atlas_commit") or ""
    for value in (rev, atlas_commit):
        if not re.fullmatch(r"[0-9a-f]{40}", value):
            raise SystemExit(f"{directory}/stats.json: revision {value!r} is not a full commit")
    names, module, kind, name_line, doc, signature = [], [], [], [], [], []
    for row in jsonl(directory / "nodes.jsonl.gz"):
        names.append(row["name"])
        module.append(row["module"])
        kind.append(row["kind"])
        name_line.append(int(row["name_line"]))
        doc.append(row.get("doc") or "")
        signature.append(row.get("signature") or "")
    index = {name: i for i, name in enumerate(names)}
    if len(index) != len(names):
        raise SystemExit(f"{directory}/nodes.jsonl.gz: names are not unique")
    size = len(names)
    topic: list[tuple[str, str] | None] = [None] * size
    outside: dict[str, str] = {}
    for row in jsonl(directory / "topics.jsonl.gz"):
        i = index[row["name"]]
        if row.get("to"):
            topic[i] = (row["to"], row["title"])
        else:
            outside[module[i]] = row.get("exclude") or "not placed in the taxonomy"
    statement: list[set[int]] = [set() for _ in range(size)]
    proof: list[set[int]] = [set() for _ in range(size)]
    for row in jsonl(directory / "edges.jsonl.gz"):
        (statement if row["kind"] == "statement" else proof)[index[row["source"]]].add(index[row["target"]])
    users: list[list[tuple[int, str]]] = [[] for _ in range(size)]
    for source in range(size):
        for target in statement[source]:
            users[target].append((source, "statement"))
        for target in proof[source] - statement[source]:
            users[target].append((source, "proof"))
    bridge_sets: dict[str, tuple[set[int], set[int]]] = {}
    for row in jsonl(directory / "bridge-edges.jsonl.gz"):
        entry = bridge_sets.setdefault(row["source"], (set(), set()))
        entry[0 if row["kind"] == "statement" else 1].add(index[row["target"]])

    def by_name(targets):
        return sorted(targets, key=lambda i: names[i])

    bridge = {article: (by_name(s), by_name(p - s)) for article, (s, p) in sorted(bridge_sets.items())}
    bridge_users: list[list[tuple[str, str]]] = [[] for _ in range(size)]
    for article, (s, p) in bridge.items():
        for target in s:
            bridge_users[target].append((article, "statement"))
        for target in p:
            bridge_users[target].append((article, "proof"))
    return Graph(
        rev=rev,
        atlas_commit=atlas_commit,
        names=names,
        index=index,
        module=module,
        kind=kind,
        name_line=name_line,
        doc=doc,
        signature=signature,
        instance=[k == "instance" for k in kind],
        topic=topic,
        outside=outside,
        statement=[by_name(s) for s in statement],
        proof=[by_name(p - s) for s, p in zip(statement, proof)],
        users=users,
        bridge=bridge,
        bridge_users=bridge_users,
    )


@dataclass
class Article:
    id: str
    lean: list[str]
    path: str
    anchor: str  # empty for an article that is its own page
    title: str
    status: str

    def href(self, here: str) -> str:
        return relative(self.path, here) + (f"#{self.anchor}" if self.anchor else "")


@dataclass
class Site:
    """What the built site publishes about ATLAS, from its publication manifest and the explorer's catalog: the
    revision; the folders whose pages the site has; and the articles whose statement box the site has exactly once
    where the catalog says, on the route's page with the route's anchor as its heading, by id and by Lean name."""

    commit: str
    articles: dict[str, Article]
    by_lean: dict[str, list[Article]]
    scopes: dict[str, tuple[str, str]]
    pages: list[str]
    unpublished: int


def boxes(page: str):
    """Each statement box of a page: its start, its end, its article id and the id of its own statement heading, the
    box's first heading (None when that is not a statement heading with an id)."""
    for start, end, node_id in statement_boxes(page):
        heading = HEADING.search(page, start, end)
        attrs = attributes(heading.group()) if heading else {}
        own = "bp-thmheading" in attrs.get("class", "").split() and "id" in attrs
        yield start, end, node_id, attrs["id"] if own else None


def read_site(site: Path) -> Site:
    publication = json.loads((site / "publication.json").read_text(encoding="utf-8"))
    catalog = json.loads((site / "dependencies" / "index.json").read_text(encoding="utf-8"))
    pages = sorted(path.relative_to(site).as_posix() for path in site.rglob("*.html"))
    published = set(pages)
    found: dict[str, collections.Counter] = {}
    ids: dict[str, collections.Counter] = {}
    articles: dict[str, Article] = {}
    by_lean: dict[str, list[Article]] = collections.defaultdict(list)
    scopes: dict[str, tuple[str, str]] = {}
    unpublished = 0
    for node in catalog["nodes"]:
        target = urlsplit(node["route"])
        path = posixpath.normpath(posixpath.join("dependencies", target.path))
        if path not in published:
            unpublished += node["kind"] != "scope"
            continue
        if node["kind"] == "scope":
            scopes[node["id"]] = (path, node["title"])
            continue
        if path not in found:
            page = (site / path).read_text(encoding="utf-8")
            found[path] = collections.Counter((node_id, anchor) for _, _, node_id, anchor in boxes(page))
            # An article that is its own page: its route has no anchor.
            found[path].update((node_id, "") for node_id in READING_SOURCE.findall(page))
            ids[path] = collections.Counter(html.unescape(x) for x in IDS.findall(page))
        # The route's anchor must be the box's own heading and no other element's id.
        if found[path][(node["id"], target.fragment)] != 1 or (target.fragment and ids[path][target.fragment] != 1):
            unpublished += 1
            continue
        names = DECLARATION_NAME.findall(node.get("lean") or "")
        article = Article(node["id"], names, path, target.fragment, node["title"], node["status"])
        articles[article.id] = article
        for name in dict.fromkeys(names):
            by_lean[name].append(article)
    return Site(publication.get("git_ref") or "", articles, dict(by_lean), scopes, pages, unpublished)


def canonical(info: Site, path: str, node_id: str, anchor: str | None) -> Article | None:
    """The article of a statement box when the box is that article's published one."""
    article = info.articles.get(node_id)
    if article is None or not article.anchor or (article.path, article.anchor) != (path, anchor):
        return None
    return article


def article_uses(graph: Graph, article: Article) -> tuple[list[int], list[int]]:
    """The Mathlib declarations an article's Lean names use in their statements, and only in their proofs."""
    statement: dict[int, None] = {}
    proof: dict[int, None] = {}
    for name in article.lean:
        uses = graph.bridge.get(name, ((), ()))
        statement.update(dict.fromkeys(uses[0]))
        proof.update(dict.fromkeys(uses[1]))
    ordered = sorted(statement, key=lambda i: graph.names[i])
    return ordered, sorted((i for i in proof if i not in statement), key=lambda i: graph.names[i])


def taxonomy_tree(taxonomy: dict) -> tuple[dict[str, str], dict[str, str], list[str], dict[str, set[str]]]:
    """Titles and descriptions of subjects, fields and subfields by path, their order, and each field's subfield
    folder names."""
    titles: dict[str, str] = {}
    descriptions: dict[str, str] = {}
    order: list[str] = []
    subfields: dict[str, set[str]] = collections.defaultdict(set)
    for subject, spec in taxonomy["subjects"].items():
        titles[subject], descriptions[subject] = spec["title"], spec.get("description", "")
        order.append(subject)
        for item in spec.get("fields", []):
            path = f"{subject}/{item['slug']}"
            titles[path], descriptions[path] = item["title"], item.get("description", "")
            order.append(path)
            subfields[subject].add(item["slug"])
            for sub in item.get("subfields", []):
                subpath = f"{path}/{sub['slug']}"
                titles[subpath], descriptions[subpath] = sub["title"], sub.get("description", "")
                order.append(subpath)
                subfields[path].add(sub["slug"])
    return titles, descriptions, order, subfields


# ---------------------------------------------------------------------------------------------------------------
# The page plan


@dataclass
class Page:
    path: str  # site path of the HTML file
    title: str  # the page's title and heading
    nav: str  # its entry in the navigation
    kind: str  # home, group (subject, field or subfield), topic, module or outside
    modules: list[str] = field(default_factory=list)
    children: list["Page"] = field(default_factory=list)
    taxonomy: str = ""  # a group's path in the taxonomy
    topic: tuple[str, str] | None = None


@dataclass
class Plan:
    home: Page
    pages: list[Page]
    page_of_module: dict[str, Page]
    members: dict[str, list[int]]


def module_path(module: str) -> str:
    return f"{SECTION}/{module.removeprefix('Mathlib.')}.html"


def plan_pages(graph: Graph, hosted: set[int], taxonomy: dict, reserved: Collection[str] = frozenset()) -> Plan:
    """One page per module with hosted declarations; one per topic with several such modules, else the module's
    page stands for its topic; one per subject, field and subfield; modules outside the taxonomy on their own.
    ``reserved``: the routes the record of moved index pages holds (MoveRecord), topics' and groups' alike, which no
    topic takes; a scope still has its page at its path. A topic's folder is its natural slug, unless a folder of its
    scope, a recorded route or a topic before it in order has it; then the next of -2, -3, ... that none of these and
    no other topic's natural slug has, so that no topic takes a route its owner keeps. The record's tools call a
    commit's own plan_pages, with ``reserved`` when that version takes it, so its name stays."""
    titles, _, order, subfields = taxonomy_tree(taxonomy)
    members: dict[str, list[int]] = collections.defaultdict(list)
    for i in sorted(hosted, key=lambda i: (graph.module[i], graph.name_line[i], graph.names[i])):
        members[graph.module[i]].append(i)
    topic_modules: dict[tuple[str, str], list[str]] = collections.defaultdict(list)
    outside_modules: list[str] = []
    for module in sorted(members):
        topics = {graph.topic[i] for i in members[module]}
        if len(topics) != 1:
            raise SystemExit(f"{module}: its declarations have different topics")
        (topic,) = topics
        (outside_modules if topic is None else topic_modules[topic]).append(module)
    home = Page(f"{SECTION}/index.html", "Mathlib", "Mathlib", "home")
    pages = [home]
    page_of_module: dict[str, Page] = {}
    groups: dict[str, Page] = {}

    def group(path: str) -> Page:
        if path not in groups:
            parent = group(path.rsplit("/", 1)[0]) if "/" in path else home
            title = titles.get(path, path)
            groups[path] = Page(f"{SECTION}/{path}/index.html", title, title, "group", taxonomy=path)
            parent.children.append(groups[path])
            pages.append(groups[path])
        return groups[path]

    def add_module(parent: Page, module: str, title: str, topic) -> None:
        page = Page(module_path(module), title, title, "module", [module], topic=topic)
        parent.children.append(page)
        pages.append(page)
        page_of_module[module] = page

    rank = {path: n for n, path in enumerate(order)}
    for to in sorted({to for to, _ in topic_modules}, key=lambda to: (rank.get(to, len(rank)), to)):
        container = group(to)
        topics = sorted((t for t in topic_modules if t[0] == to), key=lambda t: (t[1].casefold(), t[1]))
        own = [topic for topic in topics if len(topic_modules[topic]) > 1]
        folders = set(subfields.get(to, ()))
        slugs: dict[tuple[str, str], str] = {}
        for topic in own:
            slug = slugify(topic[1])
            if slug not in folders and f"{to}/{slug}" not in reserved and slug not in slugs.values():
                slugs[topic] = slug
        taken = folders | set(slugs.values())
        for topic in own:
            if topic not in slugs:
                number = 2
                while (slug := f"{slugify(topic[1])}-{number}") in taken or f"{to}/{slug}" in reserved:
                    number += 1
                slugs[topic] = slug
                taken.add(slug)
        for topic in topics:
            modules = topic_modules[topic]
            if len(modules) == 1:
                add_module(container, modules[0], topic[1], topic)
                continue
            page = Page(f"{SECTION}/{to}/{slugs[topic]}/index.html", topic[1], topic[1], "topic", modules, topic=topic)
            container.children.append(page)
            pages.append(page)
            for module in modules:
                add_module(page, module, module, topic)
    if outside_modules:
        page = Page(f"{SECTION}/outside/index.html", "Modules outside the taxonomy", "Outside the taxonomy",
                    "outside", outside_modules)
        home.children.append(page)
        pages.append(page)
        for module in outside_modules:
            add_module(page, module, module, None)
    for page in pages:
        page.children.sort(key=lambda c: (c.kind != "group", rank.get(c.taxonomy, len(rank)) * (c.kind == "group")))
    if len({page.path for page in pages}) != len(pages):
        raise SystemExit("two Mathlib pages have the same path")
    return Plan(home, pages, page_of_module, dict(members))


# ---------------------------------------------------------------------------------------------------------------
# Content


class Docstrings:
    """Docstrings as HTML: Markdown with code blocks and formulas as the site writes them, no raw HTML, links kept
    only to http, https and mailto addresses, and a name in code that is a declaration with a page linked to it."""

    def __init__(self, resolve):
        import markdown
        from markdown.extensions import Extension
        from markdown.treeprocessors import Treeprocessor

        class Clean(Treeprocessor):
            def run(self, root):
                for element in list(root.iter()):
                    if element.tag == "a" and urlsplit(element.get("href", "")).scheme.lower() not in {
                        "http", "https", "mailto"
                    }:
                        element.tag = "span"
                        element.attrib.clear()
                    elif element.tag == "img":
                        alt = element.get("alt", "")
                        element.tag = "span"
                        element.attrib.clear()
                        element.text = alt
                    elif element.tag == "code" and element.text and len(element) == 0:
                        href = resolve(element.text.strip())
                        if href:
                            link = etree.SubElement(element, "a", {"href": href})
                            link.text, element.text = element.text, None
                return root

        class NoHtml(Extension):
            def extendMarkdown(self, md):
                md.preprocessors.deregister("html_block")
                md.inlinePatterns.deregister("html")
                md.treeprocessors.register(Clean(md), "mathlib-clean", 0)

        self.markdown = markdown.Markdown(
            extensions=["fenced_code", "tables", "pymdownx.arithmatex", NoHtml()],
            extension_configs={"pymdownx.arithmatex": {"generic": True}},
        )

    def __call__(self, text: str) -> str:
        self.markdown.reset()
        return self.markdown.convert(text)


@dataclass
class Context:
    graph: Graph
    site: Site
    plan: Plan
    hosted: set[int]
    credits: dict[int, list[Article]]
    atlas_topics: dict[tuple[str, str], tuple[str, str]]
    here: str = ""

    def page_of(self, i: int) -> str | None:
        return self.plan.page_of_module[self.graph.module[i]].path if i in self.hosted else None

    def href(self, i: int, here: str | None = None) -> str | None:
        here = self.here if here is None else here
        page = self.page_of(i)
        if page is None:
            return None
        anchor = "#" + fragment(self.graph.names[i])
        return anchor if page == here else relative(page, here) + anchor

    def link(self, i: int, here: str | None = None) -> str:
        """The address of a declaration: its page, or its pinned source line when this build has no page for it."""
        return self.href(i, here) or self.graph.source(i)

    def ref(self, i: int) -> str:
        return f'<a href="{esc(self.link(i))}">{esc(self.graph.names[i])}</a>'


def render_declaration(ctx: Context, i: int, docs: Docstrings) -> str:
    graph = ctx.graph
    name = graph.names[i]
    signature = graph.signature[i]
    if signature.startswith(name):
        signature = signature[len(name):].lstrip()
    parts = [
        f'<div class="ml-decl" id="{esc(name)}">',
        f'<p class="ml-head"><span class="ml-kind">{esc(graph.kind[i])}</span> '
        f'<a class="ml-name" href="#{esc(fragment(name))}">{esc(name)}</a> '
        f'<a class="ml-src" href="{esc(graph.source(i))}">source</a></p>',
    ]
    if signature:
        parts.append(f'<pre class="ml-sig"><code>{esc(signature)}</code></pre>')
    if graph.doc[i]:
        parts.append(f'<div class="ml-doc">{docs(graph.doc[i])}</div>')
    for label, targets in (("Statement uses", graph.statement[i]), ("Proof uses", graph.proof[i])):
        if not targets:
            continue
        text = ", ".join(ctx.ref(t) for t in targets if not graph.instance[t])
        instances = [f"<code>{esc(graph.names[t])}</code>" for t in targets if graph.instance[t]]
        if instances:
            text += ("; " if text else "") + f'<span class="ml-inst">instances: {", ".join(instances)}</span>'
        parts.append(f'<p class="ml-uses"><b>{label}</b> {text}</p>')
    users = graph.users[i]
    if users:
        ordered = sorted(users, key=lambda u: (u[1] != "statement", graph.instance[u[0]], -len(graph.users[u[0]]),
                                               graph.names[u[0]]))
        in_statements = sum(1 for _, kind in users if kind == "statement")
        tally = [count(in_statements, "statement")] if in_statements else []
        tally += [count(len(users) - in_statements, "proof")] if len(users) > in_statements else []
        more = len(users) - USERS_SHOWN
        text = ", ".join(ctx.ref(u) for u, _ in ordered[:USERS_SHOWN]) + (f" and {more:,} more" if more > 0 else "")
        parts.append(f'<p class="ml-used"><b>Used by</b> {", ".join(tally)}: {text}</p>')
    kinds: dict[str, str] = {}
    for name, kind in graph.bridge_users[i]:
        for article in ctx.site.by_lean.get(name, ()):
            if kinds.get(article.id) != "statement":
                kinds[article.id] = kind
    if kinds:
        articles = sorted(((ctx.site.articles[a], kind) for a, kind in kinds.items()),
                          key=lambda x: (x[1] != "statement", x[0].title.casefold(), x[0].id))
        in_statements = sum(1 for _, kind in articles if kind == "statement")
        tally = [count(in_statements, "statement")] if in_statements else []
        tally += [count(len(articles) - in_statements, "proof")] if len(articles) > in_statements else []
        more = len(articles) - ATLAS_SHOWN
        text = ", ".join(f'<a href="{esc(a.href(ctx.here))}">{esc(a.title)}</a>' for a, _ in articles[:ATLAS_SHOWN])
        parts.append(f'<p class="ml-atlas"><b>Used in ATLAS by</b> {", ".join(tally)}: {text}'
                     + (f" and {more:,} more" if more > 0 else "") + "</p>")
    credited = ctx.credits.get(i)
    if credited:
        text = ", ".join(f'<a href="{esc(a.href(ctx.here))}">{esc(a.title)}</a>' for a in credited)
        parts.append(f'<p class="ml-credit"><b>Stated in ATLAS as</b> {text}</p>')
    parts.append("</div>")
    return "".join(parts)


def atlas_line(ctx: Context, found: tuple[str, str] | None) -> str:
    if not found:
        return ""
    href = relative(found[0], ctx.here)
    return f'<p class="ml-meta">In the ATLAS roadmap: <a href="{esc(href)}">{esc(found[1])}</a></p>'


def render_module(ctx: Context, page: Page, docs: Docstrings) -> str:
    graph = ctx.graph
    module = page.modules[0]
    indices = ctx.plan.members[module]
    source = f"{MATHLIB_GIT}/blob/{graph.rev}/{module.replace('.', '/')}.lean"
    meta = [f"Module <code>{esc(module)}</code>", f'<a href="{esc(source)}">source</a>',
            count(len(indices), "declaration")]
    if module in graph.outside:
        meta.append(f"outside the taxonomy: {esc(graph.outside[module])}")
    parts = [f'<p class="ml-meta">{" · ".join(meta)}</p>', atlas_line(ctx, ctx.atlas_topics.get(page.topic))]
    parts.extend(render_declaration(ctx, i, docs) for i in indices)
    return "".join(parts)


def render_index(ctx: Context, page: Page, descriptions: dict[str, str], below: dict[str, list[str]]) -> str:
    parts = []
    if page.kind == "home":
        parts.append(
            "<p>Every Mathlib declaration a mathematician could cite, at the revision of Mathlib this project builds "
            "against: its statement, its documentation, the declarations its statement and its proof use, the "
            "declarations that use it, and the ATLAS statements that use it. Pages follow the topics of the ATLAS "
            "roadmap, one page per Mathlib module.</p>"
        )
        parts.append(
            f'<p class="ml-meta">Mathlib <a href="{esc(MATHLIB_GIT)}/tree/{esc(ctx.graph.rev)}">'
            f"<code>{esc(ctx.graph.rev[:12])}</code></a> · {count(len(ctx.hosted), 'declaration')} · "
            f"{count(len(ctx.plan.members), 'module')}</p>"
        )
    elif page.kind == "group":
        if descriptions.get(page.taxonomy):
            parts.append(f"<p>{esc(descriptions[page.taxonomy])}</p>")
        parts.append(atlas_line(ctx, ctx.site.scopes.get(page.taxonomy)))
    elif page.kind == "topic":
        parts.append(atlas_line(ctx, ctx.atlas_topics.get(page.topic)))
    items = []
    for child in page.children:
        modules = below[child.path]
        size = sum(len(ctx.plan.members[m]) for m in modules)
        counts = count(size, "declaration")
        if child.kind != "module":
            counts = f"{count(len(modules), 'module')}, {counts}"
        reason = f" ({esc(ctx.graph.outside.get(child.modules[0], ''))})" if page.kind == "outside" else ""
        items.append(f'<li><a href="{esc(relative(child.path, ctx.here))}">{esc(child.nav)}</a> '
                     f'<span class="ml-count">{counts}</span>{reason}</li>')
    if items:
        parts.append(f'<ul class="ml-list">{"".join(items)}</ul>')
    return "".join(parts)


def modules_below(plan: Plan) -> dict[str, list[str]]:
    below: dict[str, list[str]] = {}

    def walk(page: Page) -> list[str]:
        found = dict.fromkeys(page.modules if page.kind == "module" else [])
        for child in page.children:
            found.update(dict.fromkeys(walk(child)))
        below[page.path] = list(found)
        return below[page.path]

    walk(plan.home)
    return below


# ---------------------------------------------------------------------------------------------------------------
# Chrome: MkDocs renders a placeholder for every page with the site's theme


def summary_markdown(plan: Plan) -> str:
    lines = ["- [Home](index.md)"]

    def emit(page: Page, depth: int) -> None:
        lines.append("    " * depth + f"- [{nav_text(page.nav)}]({page.path[: -len('.html')]}.md)")
        for child in page.children:
            emit(child, depth + 1)

    emit(plan.home, 0)
    return "\n".join(lines) + "\n"


def render_chrome(plan: Plan, work: Path, mkdocs: list[str]) -> tuple[dict[str, str], list[dict]]:
    import yaml  # MkDocs' own YAML library, which reads the stubs' front matter

    docs, built = work / "docs", work / "site"
    docs.mkdir(parents=True)
    (docs / "index.md").write_text("Home\n", encoding="utf-8")
    for page in plan.pages:
        stub = docs / f"{page.path[: -len('.html')]}.md"
        stub.parent.mkdir(parents=True, exist_ok=True)
        # The theme writes the title into the page's head and header as HTML, so its `&`, `<` and `>` go in
        # escaped; other titles, the ones with an apostrophe say, read as before. YAML writes it, escaping what
        # YAML cannot hold as such, a control character say, which would leave the front matter unread.
        front = yaml.safe_dump({"title": html.escape(page.title, quote=False)}, allow_unicode=True, width=2**31)
        stub.write_text(f"---\n{front}---\n\n"
                        f'<h1 id="_title">{esc(page.title)}</h1>\n\n{SLOT}\n', encoding="utf-8")
    (docs / "SUMMARY.md").write_text(summary_markdown(plan), encoding="utf-8")
    config = work / "mkdocs.yml"
    config.write_text("\n".join([
        f"INHERIT: {json.dumps(str(ROOT / 'mkdocs.yml'))}",
        f"docs_dir: {json.dumps(str(docs))}",
        f"site_dir: {json.dumps(str(built))}",
        "theme:",
        "  name: material",
        f"  custom_dir: {json.dumps(str(ROOT / 'theme'))}",
        "hooks:",
        f"  - {json.dumps(str(ROOT / 'hooks' / 'title_only_search.py'))}",
        f"  - {json.dumps(str(ROOT / 'hooks' / 'trim_pages.py'))}",
        "extra_css:",
        "  - stylesheets/blueprint.css",
        f"  - {STYLESHEET_PATH}",
        "",
    ]), encoding="utf-8")
    subprocess.run([*mkdocs, "build", "--strict", "--quiet", "--config-file", str(config)], check=True)
    pages: dict[str, str] = {}
    for page in plan.pages:
        text = (built / page.path).read_text(encoding="utf-8")
        if text.count(SLOT) != 1:
            raise SystemExit(f"{page.path}: the theme did not keep the page's placeholder exactly once")
        pages[page.path] = text
    index = json.loads((built / SEARCH_INDEX).read_text(encoding="utf-8"))
    return pages, [doc for doc in index["docs"] if doc["location"].startswith(f"{SECTION}/")]


# ---------------------------------------------------------------------------------------------------------------
# The ATLAS pages: links to Mathlib declarations, and the declarations each statement box uses


def docs_href(name: str) -> str:
    """The address Autoform gives a constant's page in Mathlib's documentation."""
    return DOCS_FIND + quote(name, safe=".") + "#doc"


def raw_href(tag: str) -> str:
    """A start tag's href as written, entities and all."""
    match = re.search(r'\shref="([^"]*)"', tag)
    return match.group(1) if match else ""


def attributes(tag: str) -> dict[str, str]:
    return {key: html.unescape(value or "") for key, value in ATTRIBUTE.findall(tag[2:-1])}


def with_href(tag: str, href: str, marker: str) -> str:
    """The start tag `tag` with its href replaced and marked, so that `check` can restore it."""
    start = tag.index(' href="') + len(' href="')
    end = tag.index('"', start)
    return f'{tag[:start]}{esc(href)}{tag[end:-1]} data-ml="{marker}">'


def card_end(page: str, start: int) -> int:
    """The end of the statement box whose start tag is at `start`."""
    depth = 0
    for token in DIV_TOKEN.finditer(page, start):
        depth += 1 if token.group() == "<div" else -1
        if depth == 0:
            return token.end()
    raise ValueError("a statement box is not closed")


def statement_boxes(page: str):
    """Each statement box of a page: its start, its end and its article id."""
    at = 0
    for match in CARD_TAG.finditer(page):
        if match.start() < at:
            continue
        at = card_end(page, match.start())
        yield match.start(), at, attributes(match.group()).get("data-autoform-node-id", "")


class Enricher:
    def __init__(self, ctx: Context):
        self.ctx = ctx
        self.report: collections.Counter = collections.Counter()
        self.problems: list[str] = []

    def links(self, page: str, path: str) -> str:
        """Article source links anywhere, and Autoform's documentation links in its Lean blocks, pointed at the
        Mathlib pages; only links spelled exactly as their scheme writes them, so that `check` can restore them."""
        graph = self.ctx.graph
        if 'data-ml="' in page and any(" data-ml=" in tag.group() for tag in A_TAG.finditer(page)):
            raise SystemExit(f"{path}: the site already has a link marked as a Mathlib page link")

        def source(match: re.Match) -> str:
            tag = match.group()
            href = raw_href(tag)
            if not href.startswith(MATHLIB_GIT + "/blob/"):
                return tag
            attrs = attributes(tag)
            if "title" not in attrs or not SOURCE_HREF.fullmatch(html.unescape(href)):
                return tag
            i = graph.index.get(attrs["title"])
            if i is None or href != esc(graph.source(i)):
                self.problems.append(f"{path}: a Mathlib source link titled {attrs['title']!r} is not that "
                                     "declaration's source link at the pinned revision")
                self.report["source links that do not match their title"] += 1
                return tag
            target = self.ctx.href(i, path)
            self.report["source links " + ("to Mathlib pages" if target else "left as written")] += 1
            return with_href(tag, target, "a") if target else tag

        def documentation(match: re.Match) -> str:
            tag = match.group()
            if attributes(tag).get("class") != "bp-lean-doc":
                return tag
            docs = DOCS_HREF.fullmatch(raw_href(tag))
            name = decoded(docs.group(1)) if docs else None
            i = graph.index.get(name) if name is not None else None
            if i is None or raw_href(tag) != esc(docs_href(graph.names[i])):
                return tag
            target = self.ctx.href(i, path)
            self.report["documentation links " + ("to Mathlib pages" if target else "left as written")] += 1
            return with_href(tag, target, "d") if target else tag

        page = A_TAG.sub(source, page) if MATHLIB_GIT + "/blob/" in page else page
        if "mathlib4_docs" not in page:
            return page
        return LEAN_BLOCK.sub(lambda block: A_TAG.sub(documentation, block.group()), page)

    def card(self, card: str, article: Article, path: str) -> str:
        graph = self.ctx.graph
        if article.status == "mathlib":
            meta = META_MATHLIB.search(card)
            i = graph.index.get(html.unescape(meta.group(2))) if meta else None
            if i is None:
                self.problems.append(f"{path}#{article.anchor}: the article's credited Mathlib declaration "
                                     f"{html.unescape(meta.group(2)) if meta else '(none)'} is not a Mathlib node")
            else:
                linked = f'<a href="{esc(self.ctx.link(i, path))}" data-ml="c">{meta.group(1)}</a>'
                card = card[: meta.start(1)] + linked + card[meta.end(1):]
                self.report["credited declarations linked"] += 1
        uses = article_uses(graph, article)
        if not uses[0] and not uses[1]:
            return card
        rows, total = [], 0
        for label, targets in (("Mathlib, statement", uses[0]), ("Mathlib, proof", uses[1])):
            listed = [t for t in targets if not graph.instance[t]]
            total += len(listed)
            if not listed:
                continue
            more = len(listed) - CARD_SHOWN
            # Autoform's status class for Mathlib gives each name the legend's "in mathlib" mark.
            text = " ".join(f'<a class="bp-ref bp-ref-mathlib" href="{esc(self.ctx.link(t, path))}">'
                            f"{esc(graph.names[t])}</a>" for t in listed[:CARD_SHOWN])
            text += f" and {more:,} more" if more > 0 else ""
            rows.append(f'<div class="bp-row ml-row"><span class="bp-key">{label}</span>'
                        f'<span class="bp-value">{text}</span></div>')
        if not rows:
            return card
        self.report["statement boxes listing Mathlib uses"] += 1
        details = DETAILS.search(card)
        if details:
            body = details.group(1)
            close, summary_end = body.rindex("</div>"), body.index("</summary>")
            body = (body[:summary_end] + f'<span class="ml-sum"> · Mathlib {total:,}</span>' + body[summary_end:close]
                    + "".join(rows) + body[close:])
            return card[: details.start(1)] + body + card[details.end(1):]
        close = card.rindex("</div>")
        return (card[:close] + f'<details class="bp-dependencies ml-added"><summary>Mathlib {total:,}</summary>'
                f'<div class="bp-dependency-body">{"".join(rows)}</div></details>' + card[close:])

    def cards(self, page: str, path: str) -> str:
        out, at = [], 0
        for start, end, node_id, anchor in boxes(page):
            article = canonical(self.ctx.site, path, node_id, anchor)
            out += [page[at:start], self.card(page[start:end], article, path) if article else page[start:end]]
            at = end
        return "".join(out) + page[at:]

    def home(self, page: str) -> str:
        at = page.find(HOME_ANCHOR)
        if at < 0:
            self.problems.append("index.html: no place for the link to the Mathlib pages")
            return page
        end = page.index("</div>", at) + len("</div>")
        entry = ('<div class="bp-hero-coverage ml-entry"><span class="bp-hero-coverage-counts">'
                 f"{count(len(self.ctx.hosted), 'Mathlib declaration')} by topic</span> "
                 '<span class="bp-hero-coverage-links">'
                 f'<a class="bp-hero-coverage-link" href="{SECTION}/index.html">Mathlib pages</a></span></div>')
        return page[:end] + entry + page[end:]

    def page(self, page: str, path: str) -> str:
        page = self.links(page, path)
        if "bp-thmwrapper" in page:
            page = self.cards(page, path)
        return self.home(page) if path == "index.html" else page


def scan_credits(site: Path, info: Site, graph: Graph) -> dict[int, list[Article]]:
    """Declarations that published articles credit: the article's status is `mathlib` in the catalog, and the name is
    the first Mathlib name of that same article's statement box."""
    credits: dict[int, list[Article]] = collections.defaultdict(list)
    for path in sorted({a.path for a in info.articles.values() if a.status == "mathlib"}):
        page = (site / path).read_text(encoding="utf-8")
        for start, end, node_id, anchor in boxes(page):
            article = canonical(info, path, node_id, anchor)
            meta = META_MATHLIB.search(page, start, end) if article and article.status == "mathlib" else None
            i = graph.index.get(html.unescape(meta.group(2))) if meta else None
            if i is not None:
                credits[i].append(article)
    return dict(credits)


def atlas_topic_pages(info: Site, plan: Plan) -> dict[tuple[str, str], tuple[str, str]]:
    """The ATLAS folder of each topic, when the roadmap has one: the topic's folder name, maybe numbered, with the
    topic's title."""
    found = {}
    for page in plan.pages:
        if page.topic is None or page.topic in found:
            continue
        to, title = page.topic
        base = f"{to}/{slugify(title)}"
        for candidate in [base, *(f"{base}-{n}" for n in range(2, 10))]:
            scope = info.scopes.get(candidate)
            if scope and scope[1].casefold() == title.casefold():
                found[page.topic] = scope
                break
    return found


# ---------------------------------------------------------------------------------------------------------------
# Moved index pages (docs/mathlib-pages.md#moved-index-pages)
#
# Module pages never move. Index pages do, when the taxonomy changes: the root, a scope's group page (a scope with a
# module) and a topic's page (a topic with at least two modules). The record of scripts/mathlib-moves.d, one fragment
# per change, says where some of them went; a notice stands at each route of a verified row that no page holds. A row is
# judged where it was introduced, against plans of commits recomputed on the run's graph, and never against today's
# taxonomy. Only a verified row is honoured: a row whose plans cannot be recomputed on the run's graph, or whose
# judgement needs what the run cannot read, proves nothing and keeps only a weak reservation, which never moves a live
# page.


MOVES = "scripts/mathlib-moves.d"
# The commit that added the Mathlib pages: no index page existed before it, so no row's commit precedes it. It is also
# the floor of the history the record reads, fixed here: no commit reachable from it has a scripts/mathlib-moves.d (the
# record came later), so main's first-parent chain from it holds the first entry of every path the record ever had. A
# later commit where the folder merely happens to be absent would not do: a path used and removed before it was still
# used. Whatever needs that history, a pull request's new fragments or main's rows, needs the chain established from
# the tip down to this commit.
PAGES_SINCE = "ec55a0d979f8dbcf57878526b29adf4f1870b827"
# What the Mathlib graph is computed from, as the Mathlib layer job keys its cache: a commit's plan is recomputed on the
# run's graph only when these inputs are the run's. The `mathlib` entry of lake-manifest.json is compared as a value,
# these files byte for byte.
MANIFEST = "lake-manifest.json"
UNIVERSE_FILES = ("lean-toolchain", "scripts/dump_mathlib_dependencies.lean", "scripts/extract_mathlib_graph.py",
                  "scripts/extract_v2_lean_dependencies.py")
PLANNER = "scripts/build_mathlib_pages.py"
TAXONOMY_FILE = "scripts/taxonomy.json"
ROW_FIELDS = ("index", "existed_at", "kind", "title", "modules", "to")
SUBJECT_PART = re.compile(r"[A-Z][A-Za-z0-9]*")
FOLDER_PART = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")
MODULE_NAME = re.compile(r"Mathlib(?:\.[^\s./]+)+")
FULL_COMMIT = re.compile(r"[0-9a-f]{40}")
TITLE_LIMIT = 200
# The rules of the card move ledger's fragment writer (scripts/card_moves.py) that this record's writer mirrors; a test
# holds them equal.
AHEAD = 3600
STAMP = "%Y%m%dT%H%M%SZ"
SLUG = re.compile(r"[a-z0-9][a-z0-9-]*")
# Git's modes of a regular file.
REGULAR = ("100644", "100755")
# Every notice holds this element, and no page does.
NOTICE = '<div class="ml-moved"'
# The record the build and the check read: this checkout's. Tests point it at a checkout of their own.
RECORD_ROOT = ROOT
# How long one git command may take: a fetch that hangs leaves the record unjudged, never the site unbuilt.
GIT_TIMEOUT = 600
# How long the git commands that read main's history for one judgement (History) may take in all, whatever each one's
# own limit: once it is spent, what remains unread leaves rows unresolved (docs/mathlib-pages.md#limits).
HISTORY_BUDGET = 900
# The receipt of the notices a build writes, next to OUT and outside it (OUT.notices.json): check holds OUT to it.
RECEIPT_SUFFIX = ".notices.json"
RECEIPT_SCHEMA = "atlas-mathlib-notices/1"
# The build's report, next to OUT too (OUT.report.json), which names the receipt by its SHA-256: check takes the receipt
# only when it is the one this report names (check --report gives another copy of the report).
REPORT_SUFFIX = ".report.json"
# A row's states, as Verdict.state names them.
STATES = ("verified", "refused", "stored", "unresolved")
SHA256 = re.compile(r"[0-9a-f]{64}")
# The exit statuses of check-moves (and of check, on a pull request that changes the record): a verification of record
# that passes, a refusal or a run that certifies nothing, a usage error, the result of a module list, which is advisory
# whatever its rows give, and a record that cannot be established here, which is neither a pass nor a refusal.
CERTIFIED, REFUSED, USAGE, ADVISORY, UNRESOLVED = 0, 1, 2, 3, 4
# How check reports what leaves a pull request's record unresolved: such lines alone give UNRESOLVED.
NOT_CERTIFIED = "not certified: "


@dataclass
class RecordTree:
    """The record's folder as one commit or the working tree has it: its fragments, by path in the repository, in
    byte order of name; why each other entry is no fragment, by path (MOVES itself when it is no folder); and the
    identity of every entry, whatever it holds, as Git's mode, type and object id, by path: what a change must leave
    as it is."""

    files: list[tuple[str, bytes]] = field(default_factory=list)
    problems: dict[str, str] = field(default_factory=dict)
    entries: dict[str, tuple[str, str, str]] = field(default_factory=dict)

    def messages(self) -> list[str]:
        """What is wrong with the folder, as card_moves.read_fragments says it."""
        if MOVES in self.problems:
            return [f"{MOVES} {self.problems[MOVES]}"]
        return [f"{path}: {problem}" for path, problem in sorted(self.problems.items(),
                                                                key=lambda item: os.fsencode(item[0]))]


def occupant(mode: str, kind: str) -> str:
    """What an entry of the record's folder is, in words."""
    if kind == "tree":
        return "a folder"
    if kind == "commit":
        return "a submodule"
    return "a link" if mode == "120000" else "a file"


def tree_id(path: Path, form: str) -> str:
    """Git's id of the tree of the folder ``path``, as `git add` would record it."""
    entries = []
    for name in os.listdir(path):
        mode, kind, oid = fs_identity(path / name, form)
        if kind == "other":
            continue
        raw = os.fsencode(name)
        entries.append((raw + b"/" if kind == "tree" else raw, mode.lstrip("0").encode(), raw, oid))
    body = b"".join(mode + b" " + raw + b"\0" + bytes.fromhex(oid) for _, mode, raw, oid in sorted(entries))
    return hashlib.new(form, b"tree %d\0" % len(body) + body).hexdigest()


def fs_identity(path: Path, form: str) -> tuple[str, str, str]:
    """The identity Git gives the entry ``path`` of the working tree: its mode, type and object id. A folder holding
    a `.git` is a checked-out submodule, whose identity is its commit, as Git records it."""
    found = os.lstat(path)
    if stat.S_ISLNK(found.st_mode):
        return "120000", "blob", blob_id(os.fsencode(os.readlink(path)), form)
    if stat.S_ISREG(found.st_mode):
        return ("100755" if found.st_mode & stat.S_IXUSR else "100644"), "blob", blob_id(path.read_bytes(), form)
    if stat.S_ISDIR(found.st_mode):
        if os.path.lexists(path / ".git"):
            head = git_run(path, "rev-parse", "--verify", "--quiet", "HEAD")
            return "160000", "commit", head.stdout.decode().strip() if head.returncode == 0 else ""
        return "040000", "tree", tree_id(path, form)
    return "", "other", ""


def index_tree_id(leaves: list[tuple[str, str, str]], form: str) -> str:
    """Git's id of the tree that index entries ``leaves`` (each its path below the tree, mode and object id) make."""
    direct: list[tuple[bytes, bytes, str]] = []
    below: dict[str, list[tuple[str, str, str]]] = collections.defaultdict(list)
    for path, mode, oid in leaves:
        name, _, rest = path.partition("/")
        if rest:
            below[name].append((rest, mode, oid))
        else:
            direct.append((os.fsencode(name), mode.encode(), oid))
    direct += [(os.fsencode(name), b"40000", index_tree_id(sub, form)) for name, sub in below.items()]
    direct.sort(key=lambda entry: entry[0] + (b"/" if entry[1] == b"40000" else b""))
    body = b"".join(mode + b" " + raw + b"\0" + bytes.fromhex(oid) for raw, mode, oid in direct)
    return hashlib.new(form, b"tree %d\0" % len(body) + body).hexdigest()


def index_view(repo: Path, form: str) -> tuple[dict[str, tuple[str, str, str]], set[str]] | None:
    """What the index of the work tree ``repo`` holds of the record's folder: the identity of each entry in it (a
    folder's from the entries below it), or of the folder itself when it is a file, by path; and the entries the work
    tree has otherwise than the index (changed, removed, conflicted, untracked or ignored). Git, which reads a
    submodule it has not checked out as unchanged, says which. None when ``repo`` is no Git work tree's top or its
    index cannot be read."""
    prefix = git_run(repo, "rev-parse", "--show-prefix")
    if prefix.returncode != 0 or prefix.stdout.strip():
        return None
    staged = git_run(repo, "ls-files", "--stage", "-z", "--", MOVES)
    status = git_run(repo, "--no-optional-locks", "status", "--porcelain=v1", "-z", "--no-renames",
                     "--untracked-files=all", "--ignored=matching", "--", MOVES)
    if staged.returncode != 0 or status.returncode != 0:
        return None

    def entry_of(path: str) -> str | None:
        if path == MOVES:
            return MOVES
        if path.startswith(f"{MOVES}/"):
            return f"{MOVES}/{path[len(MOVES) + 1:].split('/', 1)[0]}"
        return None

    identities: dict[str, tuple[str, str, str]] = {}
    folders: dict[str, list[tuple[str, str, str]]] = collections.defaultdict(list)
    differs: set[str] = set()
    for line in filter(None, staged.stdout.split(b"\0")):
        head, _, raw = line.partition(b"\t")
        mode, oid, number = head.decode().split()
        path = os.fsdecode(raw)
        entry = entry_of(path)
        if entry is None:
            continue
        if number != "0":
            differs.add(entry)
        if path == entry:
            identities[entry] = (mode, {"160000": "commit"}.get(mode, "blob"), oid)
        else:
            folders[entry].append((path[len(entry) + 1:], mode, oid))
    for entry, leaves in folders.items():
        identities.setdefault(entry, ("040000", "tree", index_tree_id(leaves, form)))
    for line in filter(None, status.stdout.split(b"\0")):
        code, path = line[:2].decode(errors="replace"), os.fsdecode(line[3:])
        entry = entry_of(path)
        if entry is not None and (code[1] != " " or code in ("??", "!!") or "U" in code):
            differs.add(entry)
    return identities, differs


def scan_move_folder(folder: Path, repo: Path | None = None) -> RecordTree:
    """``folder``, a scripts/mathlib-moves.d of the working tree, read as read_move_fragments reads it, with the
    identity of every entry in the object format of ``repo``: when ``folder`` is the record of the work tree
    ``repo``, an entry the work tree has as the index has it takes the index's identity (a submodule Git has not
    checked out is its commit, not an empty folder), and any other the work tree's."""
    try:
        found = os.lstat(folder)
    except FileNotFoundError:
        return RecordTree()
    form = object_format(repo if repo is not None else folder.parent)
    view = index_view(repo, form) if repo is not None and folder == repo / MOVES else None
    identities, differs = view if view is not None else ({}, set())

    def identity(path: str, where: Path) -> tuple[str, str, str]:
        if path in identities and path not in differs:
            return identities[path]
        return fs_identity(where, form)

    if not stat.S_ISDIR(found.st_mode):
        return RecordTree([], {MOVES: "is no folder"}, {MOVES: identity(MOVES, folder)})
    tree = RecordTree()
    for name in sorted(os.listdir(folder), key=os.fsencode):
        path = f"{MOVES}/{name}"
        tree.entries[path] = identity(path, folder / name)
        problem = name_problem(name)
        if problem is None and not stat.S_ISREG(os.lstat(folder / name).st_mode):
            problem = "no regular file"
        if problem is None:
            data = (folder / name).read_bytes()
            problem = content_problem(data)
        if problem is None:
            tree.files.append((path, data))
        else:
            tree.problems[path] = problem
    return tree


def read_move_fragments(folder: Path) -> tuple[list[tuple[str, bytes]], list[str]]:
    """The fragments in ``folder`` (a scripts/mathlib-moves.d), each read once, in byte order of name, by path in the
    repository, and what is wrong with the folder, as card_moves.read_fragments reads scripts/card-moves.d, with its
    rules for names and contents (a test holds the two to one result on one corpus): an entry that is no fragment is
    left out and named; a missing folder holds none."""
    tree = scan_move_folder(folder)
    return tree.files, tree.messages()


@dataclass(frozen=True)
class MoveRow:
    """A row of the record: an index route that moved (``index``, below mathlib/, "" for the root), a commit of main
    where it existed, its owner there (kind, title and sorted modules) and where it went, a route or a module whose
    page stands for it."""

    path: str
    number: int
    index: str
    existed_at: str
    kind: str
    title: str
    modules: tuple[str, ...]
    to: str

    @property
    def where(self) -> str:
        return f"{self.path}:{self.number}"


def route_problem(route: object) -> str | None:
    """Why ``route`` is no index route: "" or 1 to 4 components below mathlib/, the first a subject's name, each other
    a folder name as slugify writes one, maybe numbered; so never `outside`, `.`, `..` or an empty component."""
    if not isinstance(route, str):
        return "not a string"
    parts = route.split("/")
    if route and (len(parts) > 4 or not SUBJECT_PART.fullmatch(parts[0])
                  or not all(FOLDER_PART.fullmatch(part) for part in parts[1:])):
        return (f"{route!r} is no index route: \"\" or 1 to 4 components, the first [A-Z][A-Za-z0-9]*, the others "
                "[a-z0-9]+(-[a-z0-9]+)*")
    return None


def row_problem(row: object) -> str | None:
    """Why a line's JSON value is no row of the record."""
    if not isinstance(row, dict) or set(row) != set(ROW_FIELDS):
        return "expected an object with exactly the keys " + ", ".join(ROW_FIELDS)
    if problem := route_problem(row["index"]):
        return f"index: {problem}"
    if not isinstance(row["existed_at"], str) or not FULL_COMMIT.fullmatch(row["existed_at"]):
        return "existed_at: not a full commit, 40 lowercase hexadecimal digits"
    if row["kind"] not in ("topic", "group"):
        return 'kind: "topic" or "group"'
    if not isinstance(row["title"], str) or not row["title"] or len(row["title"]) > TITLE_LIMIT:
        return f"title: a string of 1 to {TITLE_LIMIT} characters"
    modules = row["modules"]
    if (not isinstance(modules, list) or not modules or modules != sorted(set(modules))
            or not all(isinstance(module, str) and MODULE_NAME.fullmatch(module) for module in modules)):
        return "modules: Mathlib module names, sorted, each once, at least one"
    if not (isinstance(row["to"], str) and MODULE_NAME.fullmatch(row["to"])) and route_problem(row["to"]):
        return f"to: neither a Mathlib module nor an index route ({route_problem(row['to'])})"
    return None


def parse_rows(files: list[tuple[str, bytes]]) -> tuple[list[MoveRow], list[str]]:
    """The rows of fragments, in order, each named by its file and line, and the lines that are no row."""
    rows: list[MoveRow] = []
    problems: list[str] = []
    for path, data in files:
        for number, line in enumerate(data.decode("utf-8").splitlines(), 1):
            if not line.strip():
                continue
            try:
                row = json.loads(line)
            except json.JSONDecodeError:
                problems.append(f"{path}:{number}: not JSON")
                continue
            if problem := row_problem(row):
                problems.append(f"{path}:{number}: {problem}")
                continue
            rows.append(MoveRow(path, number, row["index"], row["existed_at"], row["kind"], row["title"],
                                tuple(row["modules"]), row["to"]))
    return rows, problems


@dataclass(frozen=True)
class Owner:
    """What holds an index route in a plan: a topic's page, or a group's (the root's too), with its title and the
    modules below it, sorted."""

    kind: str
    title: str
    modules: tuple[str, ...]


def route_of(path: str) -> str:
    """The route of an index page from its site path, mathlib/<route>/index.html; "" for mathlib/index.html."""
    return path[len(SECTION) + 1: -len("index.html")].rstrip("/")


def route_path(route: str) -> str:
    return f"{SECTION}/{route}/index.html" if route else f"{SECTION}/index.html"


def owners(plan) -> dict[str, Owner]:
    """The index routes of a plan, each with its owner. Any version's plan_pages makes such a plan: this reads only its
    pages' paths, kinds, titles, modules and children. The page of the modules outside the taxonomy has no route."""
    below = modules_below(plan)
    return {route_of(page.path): Owner("topic" if page.kind == "topic" else "group", page.title,
                                       tuple(sorted(below[page.path])))
            for page in plan.pages if page.kind in ("home", "group", "topic")}


def module_topics(modules: list[str], taxonomy: bytes) -> list[tuple[str, str] | None]:
    """Each module's topic in ``taxonomy``, as the Mathlib layer's join gives it (extract_mathlib_graph.py join): its
    own key's placement, else its nearest placed directory's; None when it is excluded or unplaced. A taxonomy the join
    refuses is a ValueError."""
    import extract_mathlib_graph as layer

    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "taxonomy.json"
        path.write_bytes(taxonomy)
        try:
            placements = layer.load_placements([path])
        except SystemExit as error:
            raise ValueError(f"the join refuses the taxonomy: {error}") from None
    topics: list[tuple[str, str] | None] = []
    for module in modules:
        found = layer.resolve(layer.module_key(module), placements)
        topics.append((found[1]["to"], found[1]["title"]) if found and "to" in found[1] else None)
    return topics


PLANNERS: dict[str, ModuleType] = {}


def planner(source: bytes) -> ModuleType:
    """A version of this file, loaded once by its bytes; this module itself for its own bytes. Only versions from
    commits of main, whose code was reviewed, and the checkout's own are loaded: a row's commit is read only once it is
    found on main's first-parent chain."""
    key = hashlib.sha256(source).hexdigest()
    if key not in PLANNERS:
        if hashlib.sha256(Path(__file__).read_bytes()).hexdigest() == key:
            PLANNERS[key] = sys.modules[__name__]
        else:
            # Registered before it runs: its dataclasses look their module up by name.
            name = f"_mathlib_planner_{key[:16]}"
            with tempfile.TemporaryDirectory() as work:
                file = Path(work) / "build_mathlib_pages.py"
                file.write_bytes(source)
                spec = importlib.util.spec_from_file_location(name, file)
                module = importlib.util.module_from_spec(spec)
                sys.modules[name] = module
                try:
                    spec.loader.exec_module(module)
                except BaseException:
                    del sys.modules[name]
                    raise
            PLANNERS[key] = module
    return PLANNERS[key]


def plan_index(source: bytes, taxonomy: bytes, modules: list[str], reserved: Collection[str]) -> dict[str, Owner]:
    """The index routes of the plan that the version ``source`` of this file makes of ``taxonomy`` and the modules
    ``modules``, one node each, joined to the taxonomy as the layer joins it, with the recorded routes ``reserved`` (a
    version older than the record takes none, and had none to take); a plan that cannot be made is a ValueError."""
    try:
        version = planner(source)
        tree = json.loads(taxonomy)
        graph = SimpleNamespace(names=modules, module=modules, name_line=[0] * len(modules),
                                topic=module_topics(modules, taxonomy))
        hosted = set(range(len(modules)))
        if "reserved" in inspect.signature(version.plan_pages).parameters:
            plan = version.plan_pages(graph, hosted, tree, reserved=frozenset(reserved))
        else:
            plan = version.plan_pages(graph, hosted, tree)
        return owners(plan)
    except (Exception, SystemExit) as error:
        raise ValueError(f"no plan: {error}") from None


class Unavailable(Exception):
    """What a run cannot read: a commit, a tree, a blob or main's history. It proves nothing about a row."""


UNIVERSE_NAMES = ("the mathlib entry of lake-manifest.json", *UNIVERSE_FILES)


def universe(read) -> tuple | None:
    """The universe inputs ``read`` gives (a path in the repository to its bytes, None when absent; it may raise
    Unavailable): the `mathlib` entry of lake-manifest.json, then the digest of each of UNIVERSE_FILES. None when any of
    them is absent or unreadable: such a universe is unknown, and equal to no other."""
    data = read(MANIFEST)
    if data is None:
        return None
    try:
        entry = next(package for package in json.loads(data)["packages"] if package.get("name") == "mathlib")
    except (ValueError, KeyError, TypeError, AttributeError, StopIteration):
        return None
    digests = []
    for path in UNIVERSE_FILES:
        data = read(path)
        if data is None:
            return None
        digests.append(hashlib.sha256(data).hexdigest())
    return (json.dumps(entry, sort_keys=True), *digests)


def differences(one: tuple, two: tuple) -> str:
    """The inputs in which two known universes differ."""
    return ", ".join(name for name, a, b in zip(UNIVERSE_NAMES, one, two) if a != b)


def universe_pin(found: tuple) -> str | None:
    """The Mathlib revision a known universe pins."""
    rev = json.loads(found[0]).get("rev")
    return rev if isinstance(rev, str) else None


# The status of a git command that could not run, did not finish in time or was refused for want of budget: unlike
# git's own 1, which some commands give as an answer (merge-base --is-ancestor: no), it answers nothing.
NOT_RUN = -1


def git_run(repo: Path, *arguments: str, timeout: float | None = None) -> subprocess.CompletedProcess:
    """A git command run in ``repo``, within ``timeout`` seconds, GIT_TIMEOUT by default; one that cannot run or does
    not finish in time has the status NOT_RUN."""
    try:
        return subprocess.run(["git", "-C", str(repo), *arguments], capture_output=True,
                              timeout=GIT_TIMEOUT if timeout is None else timeout)
    except (OSError, subprocess.TimeoutExpired) as error:
        return subprocess.CompletedProcess(arguments, NOT_RUN, b"", str(error).encode())


class History:
    """main's first-parent chain from ``tip`` back to PAGES_SINCE (``since``), and the files of its commits, read from
    the repository ``repo``. A shallow checkout, as CI's is, reads first what it holds (CI's merge commit with its
    parents), and fetches only what it lacks from `origin`, which needs no token: a commit by its id; then, when the
    chain is needed and does not reach ``since``, main's whole history without blobs, Git fetching a blob it lacks when
    it is read. No date bounds that fetch: Git stops a walk bounded by a date at any commit a merged branch with an
    older commit forked from, however recent, so the chain such a fetch gives may stop short. A complete checkout
    fetches nothing. Each command is bounded by GIT_TIMEOUT and all of them together by HISTORY_BUDGET: a chain they
    do not establish is unresolved, never shorter. ``problem`` says why there is no tip, and ``chain_problem()`` why
    there is no chain. What cannot be read raises Unavailable, never an empty result: a path is absent only from a tree
    that was read."""

    def __init__(self, repo: Path, tip: str, since: str | None = None):
        self.repo, self.since = repo, since or PAGES_SINCE
        self.spent, self.exhausted = 0.0, False
        # The commits resolved so far: a revision once resolved is never read again, so a budget spent later cannot
        # turn a commit already found into one that is not there.
        self.known: dict[str, str] = {}
        self.shallow = self.git("rev-parse", "--is-shallow-repository").stdout.strip() == b"true"
        self.problem: str | None = None
        self.tip = self.commit(tip)
        if self.tip is None:
            self.problem = self.why(f"{tip} is no commit Git can read here")
        self.chain: list[str] = []
        self.position: dict[str, int] = {}
        self._chain_problem: str | None = None
        self._walked = False

    def git(self, *arguments: str) -> subprocess.CompletedProcess:
        """A git command, within what is left of HISTORY_BUDGET, the time all of this history's commands may take
        together: once it is spent, a command fails unrun."""
        left = HISTORY_BUDGET - self.spent
        if left <= 0:
            self.exhausted = True
            return subprocess.CompletedProcess(arguments, NOT_RUN, b"", b"the history budget is spent")
        started = time.monotonic()
        found = git_run(self.repo, *arguments, timeout=min(GIT_TIMEOUT, left))
        self.spent += time.monotonic() - started
        self.exhausted = self.exhausted or (found.returncode != 0 and self.spent >= HISTORY_BUDGET)
        return found

    def why(self, problem: str) -> str:
        """``problem``, saying so when the budget is spent."""
        return (f"{problem} (the {HISTORY_BUDGET:g} s that reading main's history may take in all are spent)"
                if self.exhausted else problem)

    def fetch(self, *arguments: str) -> None:
        """Fetch from `origin`, without tags."""
        self.git("fetch", "--quiet", "--no-tags", *arguments)

    def commit(self, revision: str) -> str | None:
        """The full id of ``revision``, as the checkout holds it; a full id a shallow checkout lacks is fetched, without
        blobs. None when it cannot be found, which ``exhausted`` tells apart from a lookup the budget refused."""
        if revision in self.known:
            return self.known[revision]
        for attempt in (0, 1):
            found = self.git("rev-parse", "--verify", "--quiet", f"{revision}^{{commit}}")
            if found.returncode == 0:
                self.known[revision] = found.stdout.decode().strip()
                return self.known[revision]
            if attempt or not FULL_COMMIT.fullmatch(revision) or not self.shallow:
                return None
            self.fetch("--depth=1", "--filter=blob:none", "origin", revision)
        return None

    def walk(self) -> None:
        if self._walked or self.tip is None:
            return
        self._walked = True
        for attempt in (0, 1):
            listing = self.git("rev-list", "--first-parent", self.tip, "--").stdout.decode().split()
            if self.since in listing:
                self.chain = listing[: listing.index(self.since) + 1][::-1]
                self.position = {commit: n for n, commit in enumerate(self.chain)}
                return
            if attempt or not self.shallow:
                break
            self.fetch("--filter=blob:none", "--unshallow", "origin", self.tip)
        self._chain_problem = self.why(f"{self.since[:12]}, where the Mathlib pages start, is not on the first-parent "
                                       f"chain of {self.tip[:12]} as this checkout has it")

    def chain_problem(self) -> str | None:
        self.walk()
        return self.problem or self._chain_problem

    def at(self, commit: str) -> int | None:
        """The position of ``commit`` on the chain, 0 for PAGES_SINCE; None off it."""
        self.walk()
        return self.position.get(commit)

    def entries(self, treeish: str, *paths: str) -> list[tuple[str, str, str, str]]:
        """What `git ls-tree` lists: mode, type, object id and name; nothing for an absent path."""
        listing = self.git("ls-tree", "-z", treeish, "--", *paths)
        if listing.returncode != 0:
            raise Unavailable(self.why(f"the tree of {treeish[:12]} cannot be read here"))
        found = []
        for entry in filter(None, listing.stdout.split(b"\0")):
            head, _, name = entry.partition(b"\t")
            mode, kind, oid = head.decode().split()
            found.append((mode, kind, oid, os.fsdecode(name)))
        return found

    def blob(self, oid: str, what: str) -> bytes:
        found = self.git("cat-file", "blob", oid)
        if found.returncode != 0:
            raise Unavailable(self.why(f"{what} cannot be read here"))
        return found.stdout

    def read(self, commit: str, path: str) -> bytes | None:
        """The bytes of the file ``path`` at ``commit``; None when it is no regular file there."""
        found = [entry for entry in self.entries(commit, path) if entry[3] == path]
        if not found or found[0][1] != "blob" or found[0][0] not in REGULAR:
            return None
        return self.blob(found[0][2], f"{path} at {commit[:12]}")

    @functools.cached_property
    def form(self) -> str:
        """The repository's object format."""
        return object_format(self.repo)

    def inventory(self, commit: str) -> dict[str, tuple[str, str, str]]:
        """The identity (mode, type and object id) of every entry of the record's folder at ``commit``, whatever it
        holds, by path; of the folder itself when it is no folder."""
        for mode, kind, oid, path in self.entries(commit, MOVES):
            if path == MOVES:
                if kind != "tree":
                    return {MOVES: (mode, kind, oid)}
                return {f"{MOVES}/{name}": (mode_in, kind_in, oid_in)
                        for mode_in, kind_in, oid_in, name in self.entries(oid)}
        return {}

    def scan(self, commit: str) -> RecordTree:
        """The record's folder at ``commit``, read as scan_move_folder reads one of the working tree, from Git's
        trees."""
        entries = self.inventory(commit)
        if MOVES in entries:
            return RecordTree([], {MOVES: "is no folder"}, entries)
        tree = RecordTree(entries=entries)
        for path in sorted(entries, key=os.fsencode):
            mode, kind, oid = entries[path]
            problem = name_problem(path.rsplit("/", 1)[1])
            if problem is None and not (kind == "blob" and mode in REGULAR):
                problem = "no regular file"
            data = self.blob(oid, f"{path} at {commit[:12]}") if problem is None else b""
            problem = problem or content_problem(data)
            if problem is None:
                tree.files.append((path, data))
            else:
                tree.problems[path] = problem
        return tree

    def fragments(self, commit: str) -> tuple[list[tuple[str, bytes]], list[str]]:
        """The record's fragments at ``commit`` and what is wrong with its folder, as read_move_fragments reads a
        folder, from Git's trees."""
        tree = self.scan(commit)
        return tree.files, tree.messages()

    def introductions(self) -> dict[str, tuple[str, tuple[str, str, str]]]:
        """Where each path of the record's folder is first occupied on the chain, from PAGES_SINCE to the tip, by any
        kind of entry (a file, a folder, a link, a submodule), and by what: that commit, and the entry's mode, type and
        object id. A path is occupied from its first entry on, whatever came after, and a folder seen only through a
        path below it is a folder there. Every mode reads paths this one way."""
        if self.chain_problem():
            raise Unavailable(self.chain_problem())
        first: dict[str, tuple[int, str, tuple[str, str, str]]] = {}

        def occupy(path: str, commit: str, identity: tuple[str, str, str]) -> None:
            position = self.position[commit]
            known = first.get(path)
            if known is None or position < known[0] or (position == known[0] and not known[2][2]):
                first[path] = (position, commit, identity)

        for path, identity in self.inventory(self.since).items():
            if path != MOVES:
                occupy(path, self.since, identity)
        listing = self.git("log", "--first-parent", "--diff-merges=first-parent", "-r", "-t", "--raw", "--no-renames",
                           "--no-abbrev", "-z", "--format=commit %H", f"{self.since}..{self.tip}", "--", MOVES)
        if listing.returncode != 0:
            raise Unavailable(self.why(f"main's history from {self.since[:12]} to {self.tip[:12]} cannot be read here"))
        tokens = iter(listing.stdout.split(b"\0"))
        commit = ""
        for token in tokens:
            token = token.lstrip(b"\n")
            if token.startswith(b"commit "):
                commit = token[len(b"commit "):].decode()
            elif token.startswith(b":"):
                path = os.fsdecode(next(tokens, b""))
                fields = token[1:].decode().split()
                if len(fields) < 5 or commit not in self.position or not path.startswith(f"{MOVES}/"):
                    continue
                mode, oid = fields[1], fields[3]
                if set(mode) == {"0"}:
                    continue  # gone there: what was there came earlier
                name, _, below = path[len(MOVES) + 1:].partition("/")
                if below:
                    occupy(f"{MOVES}/{name}", commit, ("040000", "tree", ""))
                else:
                    occupy(path, commit, (mode, {"040000": "tree", "160000": "commit"}.get(mode, "blob"), oid))
        return {path: (commit, identity) for path, (_, commit, identity) in first.items()}

    def is_ancestor(self, ancestor: str, descendant: str) -> bool | None:
        """Whether ``ancestor`` is an ancestor of ``descendant``, or itself; None when that cannot be read, as when the
        command did not run (NOT_RUN)."""
        found = self.git("merge-base", "--is-ancestor", ancestor, descendant)
        return {0: True, 1: False}.get(found.returncode)


@dataclass
class Snapshot:
    """What a plan is made from at a commit, or in the checkout's working tree: the version of this file, the taxonomy
    and the universe inputs; and why it cannot be read, if it cannot."""

    label: str
    commit: str | None
    planner: bytes | None
    taxonomy: bytes | None
    universe: tuple | None
    problem: str | None = None


@dataclass
class Verdict:
    """How a run takes a row (docs/mathlib-pages.md#judging-rows), in one of four states. Verified: its witness, its
    introducing commit and the run share universe inputs, and it passes there; only such a row is honoured, with a
    notice where no page holds its route and a strong reservation. Refused: a check fails where its plans can be
    recomputed, or its witness and its introducing commit have other universe inputs, so that it could never have been
    verified where it was introduced; it has nothing. Stored: its witness and its introducing commit share universe
    inputs that are provably not the run's, so that its plans cannot be recomputed on the run's graph. Unresolved: what
    its judgement needs cannot be read. A stored or unresolved row proves nothing: it keeps only a weak reservation,
    which never moves a live page (MoveRecord.admission), and it never verifies, reserves against or duplicates another
    row. Also: where it was judged and how, whether its target shared no module with it there, whether it is a second
    verified row for one topic route, which makes that route's notice plain, whether it is new (a pull request's), where
    its fragment was introduced on main, and why."""

    row: MoveRow
    honoured: bool = False
    judged_at: str = ""
    how: str = ""
    plain: bool = False
    duplicate: bool = False
    new: bool = False
    position: int | None = None
    reason: str = ""
    unresolved: bool = False
    stored: bool = False

    @property
    def state(self) -> str:
        return ("verified" if self.honoured else "stored" if self.stored else "unresolved" if self.unresolved
                else "refused")

    @property
    def weak(self) -> bool:
        """Whether the row keeps a weak reservation: it is stored or unresolved."""
        return not self.honoured and (self.stored or self.unresolved)


@dataclass(frozen=True)
class Notice:
    """The notice at a recorded route that no page holds: whether it redirects, the live page it leads to, by site path,
    that page's title, and why it is plain."""

    index: str
    kind: str
    automatic: bool
    target: str
    title: str
    reason: str = ""


@dataclass
class Admission:
    """The live plan and what it reserves (MoveRecord.admission): the plan, its index routes with their owners, the
    routes it reserves (the strong ones and the weak ones admitted), the weak routes admitted, the weak routes turned
    away with why, and what the admission warns of."""

    plan: object
    routes: dict[str, Owner]
    reserved: frozenset[str]
    admitted: frozenset[str] = frozenset()
    turned_away: dict[str, str] = field(default_factory=dict)
    warnings: list[str] = field(default_factory=list)


def resolve(verdicts: list[Verdict], at, live: dict[str, Owner],
            hosted: Collection[str]) -> tuple[dict[str, Notice], list[str]]:
    """The notice of each verified route of ``verdicts`` that no page holds, ``live`` being the index routes of the
    site's plan, ``hosted`` the modules with a page and ``at`` a commit's position on main's chain, and what the
    resolution warns of. From the route's row, the targets are followed through their own verified rows to a live
    page: a stored, unresolved or refused row is no hop. The notice redirects there only when that page shares a
    module with what the route held. A repeated route, an ambiguous row, a target that cannot be verified or no live
    end gives a plain notice that leads to the nearest live index enclosing the last route reached."""
    rows: dict[str, list[MoveRow]] = collections.defaultdict(list)
    for verdict in verdicts:
        if verdict.honoured:
            rows[verdict.row.index].append(verdict.row)
    warnings: list[str] = []
    found: dict[str, Notice] = {}

    def fallback(route: str, kind: str, last: str, problem: str) -> None:
        parts = last.split("/") if last else []
        for end in range(len(parts) - 1, -1, -1):
            enclosing = "/".join(parts[:end])
            if enclosing in live:
                warnings.append(f"{route}: {problem}; its notice is plain and leads to {enclosing or 'the root'}")
                found[route] = Notice(route, kind, False, route_path(enclosing), live[enclosing].title, problem)
                return
        warnings.append(f"{route}: {problem}, and no live index encloses it: it has no notice")

    for route in sorted(rows):
        if route in live:
            held = live[route]
            for row in rows[route]:
                if (held.kind, held.title) != (row.kind, row.title):
                    warnings.append(f"{route or 'the root'} keeps the page of the {held.kind} {held.title!r}; "
                                    f"{row.where} records the {row.kind} {row.title!r}")
            continue
        chosen, problem = pick(route, rows, at)
        kind = (chosen or rows[route][0]).kind
        if chosen is None:
            fallback(route, kind, route, problem)
            continue
        seen, row, end = [route], chosen, None
        while end is None:
            if MODULE_NAME.fullmatch(row.to):
                if row.to not in hosted:
                    problem = f"its target {row.to} has no page"
                    break
                end = (module_path(row.to), row.to, (row.to,))
            elif row.to in live:
                end = (route_path(row.to), live[row.to].title, live[row.to].modules)
            elif row.to in seen:
                problem = f"its targets go round at {row.to or 'the root'}"
                seen.append(row.to)
                break
            else:
                following, problem = pick(row.to, rows, at)
                seen.append(row.to)
                if following is None:
                    problem = f"its target {problem}"
                    break
                row = following
        if end is None:
            fallback(route, kind, seen[-1], problem)
            continue
        automatic = bool(set(end[2]) & set(chosen.modules))
        found[route] = Notice(route, kind, automatic, end[0], end[1],
                              "" if automatic else f"{end[0]} shares no module with what {route} held")
    return found, warnings


def admit(verdicts: list[Verdict], make, routes_of) -> Admission:
    """The live plan, P, of rows judged as ``verdicts``. P1, the plan with the strong reservations alone (the verified
    rows' routes), is made first and kept as it is. A weak route (a stored or unresolved row's) is admitted only when no
    index page of P1 holds it; one that a page holds is turned away, with a warning, as honouring it could move a live
    page. P is the plan with the strong and the admitted weak reservations, and its index routes, each with its owner,
    must be P1's: otherwise every weak reservation is dropped and P is P1, with a warning. ``make`` makes a plan from
    reservations and ``routes_of`` gives a plan's index routes with their owners."""
    strong = frozenset(v.row.index for v in verdicts if v.honoured)
    first = make(strong)
    first_routes = routes_of(first)
    holders: dict[str, list[Verdict]] = collections.defaultdict(list)
    for verdict in verdicts:
        if verdict.weak and verdict.row.index not in strong:
            holders[verdict.row.index].append(verdict)
    if not holders:
        return Admission(first, first_routes, strong)
    turned_away: dict[str, str] = {}
    warnings: list[str] = []
    for route, holding in sorted(holders.items()):
        if route in first_routes:
            held = first_routes[route]
            turned_away[route] = (f"the {held.kind} {held.title!r} holds it in the plan with the verified rows' "
                                  "reservations alone: honouring it could move a live page")
            rows = ", ".join(f"{verdict.row.where} ({verdict.state})" for verdict in holding)
            warnings.append(f"{route or 'the root'}, weakly reserved by {rows}: {turned_away[route]}; not honoured")
    admitted = frozenset(holders) - set(turned_away)
    if not admitted:
        return Admission(first, first_routes, strong, frozenset(), turned_away, warnings)
    try:
        plan = make(strong | admitted)
        routes = routes_of(plan)
    except Exception as error:  # noqa: BLE001  the record never fails the build
        plan, routes = None, f"no plan: {error!r}"
    if routes != first_routes:
        why = "admitting them would change the live plan's index routes or their owners"
        warnings.append(f"the weak reservations of {', '.join(sorted(route or 'the root' for route in admitted))}: "
                        f"{why}; every weak reservation is dropped")
        turned_away.update({route: why for route in admitted})
        return Admission(first, first_routes, strong, frozenset(), turned_away, warnings)
    return Admission(plan, routes, strong | admitted, admitted, turned_away, warnings)


def pick(route: str, rows: dict[str, list[MoveRow]], at) -> tuple[MoveRow | None, str]:
    """The row that says where ``route`` went, of the verified ``rows`` by route: its one topic row, or its group row
    whose commit comes latest on main's first-parent chain (``at`` gives a commit's position); or why there is none."""
    found = rows.get(route, [])
    name = route or "the root"
    if not found:
        return None, f"{name} is neither live nor recorded"
    if {row.kind for row in found} == {"topic"}:
        return (found[0], "") if len(found) == 1 else (None, f"{name} has {len(found)} verified rows")
    if {row.kind for row in found} != {"group"}:
        return None, f"{name} has rows of both kinds"
    if len(found) == 1:
        return found[0], ""
    positions = [at(row.existed_at) for row in found]
    if None in positions:
        return None, f"{name} has several rows whose order on main is not known"
    if positions.count(max(positions)) > 1:
        return None, f"{name} has two rows at one commit, {found[positions.index(max(positions))].existed_at[:12]}"
    return found[positions.index(max(positions))], ""


class MoveRecord:
    """The record of ``checkout``'s scripts/mathlib-moves.d judged for one run, on the modules of the run's graph:

    - each fragment main has (at ``base``, else at HEAD) at its introducing commit, the first of main's first-parent
      chain that has it, as it was there, against the reservations of the verified rows introduced before it: there a
      failure is a warning, and the row is not honoured;
    - each new fragment, one main does not have, at the head (``head``, a commit whose tree is read, else the working
      tree), against the reservations of main's verified rows: when strict, a failure is an error.

    ``strict`` is True for check-moves and False on main. A pull request's build and check give None: strict when the
    change touches the record, adding, editing or removing anything under it, or when that cannot be told (``touched``
    is then None); otherwise main's rows are judged as on main, with warnings alone.

    Each row is judged on its own, against the plan of its commit and P0, the plan of its judging commit with the
    reservations of the verified rows introduced before its fragment, and gets one of four states (Verdict). The run's
    universe is that of the graph's producer commit (``producer``, its Mathlib pin ``pin`` checked against that commit's
    manifest), else the head's. A row whose judgement needs what cannot be read is unresolved, and so is every row
    judged after it, as the reservations it is judged against are then unknown, unless what decides it does not depend
    on them. ``errors`` fail the check; ``warnings`` fail nothing, and the record never fails the build."""

    def __init__(self, modules: Iterable[str], checkout: Path | None = None, base: str | None = None,
                 strict: bool | None = False, head: str | None = None, producer: str | None = None,
                 pin: str | None = None):
        self.modules = sorted(set(modules))
        self.module_set = set(self.modules)
        self.checkout = RECORD_ROOT if checkout is None else checkout
        self.base, self.strict, self.producer, self.pin = base, strict, producer, pin
        self.verdicts: list[Verdict] = []
        self.errors: list[str] = []
        self.warnings: list[str] = []
        # What the judgement needs and cannot establish, as (whether it is main's record, why); and from where on main's
        # chain (-1: everywhere; inf: the new rows) rows are judged against reservations that are therefore unknown.
        self.unresolved: list[tuple[bool, str]] = []
        self.unknown: list[tuple[float, str]] = []
        # The new fragments, the ones main's record does not have; and whether that could be established.
        self.fresh: list[tuple[str, bytes]] = []
        self.fresh_known = False
        # Whether the head's record differs from main's at the base: None when that cannot be told.
        self.touched: bool | None = None
        self.history: History | None = None
        self.plans: dict[tuple, dict[str, Owner] | str] = {}
        self.snapshots: dict[str, Snapshot] = {}
        self.universe: tuple | None = None
        self.universe_problem: str | None = None
        self.universe_inconsistent = False
        # The graph's producer as a full commit, once read (run_universe).
        self.producer_commit: str | None = None
        self.head = self.snapshot(head)
        # The head's record folder: its fragments, and every entry's identity, whatever it holds.
        self.head_tree = RecordTree()
        try:
            self.head_tree = (scan_move_folder(self.checkout / MOVES, self.checkout) if head is None
                              else self.main.scan(head))
        except (Unavailable, OSError) as error:
            self.strict = True if self.strict is None else self.strict
            self.unresolve(f"the record cannot be read: {error}", True, -1)
            return
        if self.head_tree.entries or base is not None:
            try:
                self.universe = self.run_universe()
                self.judge(self.head_tree.files, self.head_tree.messages())
            except Exception as error:  # noqa: BLE001  the record never fails the build; the check says why
                self.strict = True if self.strict is None else self.strict
                for verdict in self.verdicts:
                    verdict.honoured, verdict.stored, verdict.unresolved = False, False, True
                    verdict.reason = f"the record cannot be judged: {error!r}"
                self.unresolve(f"the record cannot be judged: {error!r}", True, -1)
        # A pull request whose record is empty on both sides, and read on both, does not touch it.
        self.strict = False if self.strict is None else self.strict

    @property
    def prior_unresolved(self) -> bool:
        """Whether something main's record holds could not be established."""
        return any(prior for prior, _ in self.unresolved)

    def complain(self, message: str) -> None:
        """A problem that is established: an error when strict, a warning otherwise."""
        (self.errors if self.strict else self.warnings).append(message)

    def unresolve(self, reason: str, prior: bool, position: float) -> None:
        """What cannot be established: it proves nothing, so it is never taken for absent. The rows judged at or after
        ``position`` on main's chain (-1 for all, inf for the new rows) are judged against reservations that are
        unknown, and get no authority."""
        self.unresolved.append((prior, reason))
        self.unknown.append((position, reason))
        self.warnings.append(f"unresolved: {reason}")

    def blocked(self, position: float) -> str | None:
        """Why rows judged at ``position`` depend on what is unresolved, if they do."""
        return next((reason for at, reason in self.unknown if at <= position), None)

    @property
    def main(self) -> History:
        """main's history: from ``base``, else from HEAD."""
        if self.history is None:
            self.history = History(self.checkout, self.base or "HEAD")
        return self.history

    # What the rows are judged against

    def snapshot(self, commit: str | None) -> Snapshot:
        key = commit or ""
        if key not in self.snapshots:
            if commit is None:
                def read(path: str) -> bytes | None:
                    file = self.checkout / path
                    return file.read_bytes() if file.is_file() else None
            else:
                def read(path: str) -> bytes | None:
                    return self.main.read(commit, path)
            label = commit or "the checkout"
            try:
                self.snapshots[key] = Snapshot(label, commit, read(PLANNER), read(TAXONOMY_FILE), universe(read))
            except (Unavailable, OSError) as error:
                self.snapshots[key] = Snapshot(label, commit, None, None, None, str(error))
        return self.snapshots[key]

    def run_universe(self) -> tuple | None:
        """The universe of the run's graph: its producer's, once that commit is read and its manifest pins the graph's
        Mathlib; the head's when no producer is given, as a module list is taken to be. None, with why, when it cannot
        be established."""
        if self.producer is None:
            if self.head.universe is None:
                self.universe_problem = f"the universe inputs of {self.head.label[:12]} cannot all be read"
            return self.head.universe
        commit = self.main.commit(self.producer) if FULL_COMMIT.fullmatch(self.producer) else None
        self.producer_commit = commit
        if commit is None:
            self.universe_problem = (f"the graph's producer commit {self.producer or '(none)'} cannot be read here: "
                                     "the graph's universe is unknown")
            return None
        found = self.snapshot(commit)
        if found.universe is None:
            self.universe_problem = (f"the universe inputs of the graph's producer {commit[:12]} cannot all be read: "
                                     "the graph's universe is unknown")
            return None
        if self.pin is not None and universe_pin(found.universe) != self.pin:
            self.universe_problem = (f"the graph's Mathlib pin {self.pin or '(none)'} is not the one its producer "
                                     f"{commit[:12]} pins, {universe_pin(found.universe)}: the graph is inconsistent")
            self.universe_inconsistent = True
            return None
        return found.universe

    def plan(self, snapshot: Snapshot, reserved: Collection[str]) -> dict[str, Owner] | str:
        """The index routes of ``snapshot``'s plan with the recorded routes ``reserved``, or why there is none."""
        if snapshot.problem:
            return f"{snapshot.label[:12]}: {snapshot.problem}"
        if snapshot.planner is None or snapshot.taxonomy is None:
            return f"{snapshot.label[:12]} has no {PLANNER} or no {TAXONOMY_FILE}"
        key = (hashlib.sha256(snapshot.planner).hexdigest(), hashlib.sha256(snapshot.taxonomy).hexdigest(),
               tuple(sorted(reserved)))
        if key not in self.plans:
            try:
                self.plans[key] = plan_index(snapshot.planner, snapshot.taxonomy, self.modules, reserved)
            except ValueError as error:
                self.plans[key] = f"{snapshot.label[:12]}: {error}"
        return self.plans[key]

    @property
    def reserved_topics(self) -> frozenset[str]:
        """The topic routes the verified rows hold: no topic takes them again, and a second row for one is a
        duplicate."""
        return frozenset(v.row.index for v in self.verdicts if v.honoured and v.row.kind == "topic")

    @property
    def reserved(self) -> frozenset[str]:
        """The strong reservations: the routes the verified rows hold, topics' and groups' alike, which no topic takes
        (plan_pages)."""
        return frozenset(v.row.index for v in self.verdicts if v.honoured)

    @property
    def weak(self) -> frozenset[str]:
        """The routes of the stored and unresolved rows that no verified row holds: weak reservations, which the live
        plan admits only where they move no page (admission)."""
        return frozenset(v.row.index for v in self.verdicts if v.weak) - self.reserved

    @property
    def reserved_on_main(self) -> frozenset[str]:
        """The routes the verified rows of main's fragments hold, the base's strong reservations: every such row was
        introduced on main's chain at or before the base, so they are known without reading that chain."""
        return frozenset(v.row.index for v in self.verdicts if v.honoured and v.position is not None)

    def reserved_at(self, position: int | None) -> frozenset[str]:
        """The routes of the verified rows of main's fragments introduced at or before ``position``."""
        return frozenset(v.row.index for v in self.verdicts if v.honoured and v.position is not None
                         and position is not None and v.position <= position)

    def at(self, commit: str) -> int | None:
        return self.history.at(commit) if self.history is not None else None

    def admission(self, make=None, routes_of=None) -> Admission:
        """The live plan with this record's reservations (admit); ``make`` makes a plan from reservations, by default
        the head's on the run's modules, and ``routes_of`` gives a plan's index routes with their owners."""
        if make is None:
            def make(reserved: Collection[str]) -> dict[str, Owner] | str:
                return self.plan(self.head, reserved)
        if routes_of is None:
            def routes_of(found) -> dict[str, Owner]:
                return found if isinstance(found, dict) else {}
        return admit(self.verdicts, make, routes_of)

    # Judging

    def leave_unresolved(self, files: list[tuple[str, bytes]], reason: str, new: bool) -> None:
        """No authority, and no refusal either, for the rows of ``files``: what their judgement needs cannot be read."""
        rows, _ = parse_rows(files)
        self.verdicts += [Verdict(row, judged_at="nowhere", new=new, reason=reason, unresolved=True) for row in rows]

    def judge(self, files: list[tuple[str, bytes]], problems: list[str]) -> None:
        """The record's rows judged: main's fragments at their introduction, the first commit of main's chain that
        has their path, as its first entry was there; the head's new ones at the head. Every entry of main's record at
        the base stays as it is, by its identity (path, mode, type and object id), whatever it holds; a new fragment is
        a path main's record never had, by any kind of entry, at any point of its chain. Main's history is read only
        when there is a fragment, at the base or at the head: from the base, as the checkout holds it (CI's merge commit
        with its parents), else fetched."""
        history = self.main
        published: list[tuple[str, bytes]] | None = None
        if history.problem:
            unread = f"{history.problem}: main's record cannot be read"
        else:
            tip = history.tip
            try:
                published, broken = history.fragments(tip)
                before = history.inventory(tip)
            except Unavailable as error:
                published, unread = None, f"main's record at {tip[:12]} cannot be read: {error}"
        after = self.head_tree.entries
        # Whether the change touches the record: what cannot be told is taken as touching it, never as unrelated.
        self.touched = None if published is None else before != after
        if self.strict is None:
            self.strict = self.touched is not False
        if self.universe is None:
            # A graph proved inconsistent is an error; one whose universe cannot be read leaves every row unresolved.
            why = f"{self.universe_problem or 'the run universe is unknown'}: no row can be recomputed"
            self.complain(why) if self.universe_inconsistent else self.unresolve(why, True, -1)
        if published is None:
            # Which fragments are new, and whether a malformed entry is main's or new, cannot be told: never as if
            # main had none.
            for problem in problems:
                self.unresolve(f"{problem} (whether main's record has it cannot be told)", False, math.inf)
            self.unresolve(unread, True, -1)
            self.leave_unresolved(files, unread, self.strict)
            return
        # Every entry main's record has stays as it is, by its identity, whatever it holds: one that holds no fragment
        # introduced no row there, and none can be introduced through it later.
        for path in sorted(before, key=os.fsencode):
            if path not in after:
                self.complain(f"{path}, an entry of main's record at {tip[:12]}, is gone; a published entry is never "
                              "deleted, renamed or made another kind of file, even one that holds no fragment")
            elif after[path] != before[path]:
                self.complain(f"{path}, an entry of main's record at {tip[:12]}, changed; a published entry is never "
                              "edited, even one that holds no fragment: put new rows in a new fragment")
        # A malformed entry main's record has, as it has it, is main's: a warning. One the change adds or changes is
        # the change's: an error.
        for path, problem in sorted(self.head_tree.problems.items(), key=lambda item: os.fsencode(item[0])):
            if before.get(path) != after.get(path):
                self.complain(f"{MOVES} {problem}" if path == MOVES else f"{path}: {problem}")
        for problem in broken:
            self.warnings.append(f"the record at {tip[:12]}: {problem}")
        # Which paths main's record has ever had, and the first entry of each, down to PAGES_SINCE, the floor: one rule
        # for a pull request and for main. What cannot be established leaves the rows unresolved, and which fragments
        # are new unknown.
        candidates = [(path, data) for path, data in files if path not in before]
        try:
            occupied = history.introductions() if published or candidates else {}
        except Unavailable as error:
            self.unresolve(f"{error}: which paths main's record has had cannot be established", True, -1)
            self.leave_unresolved(published, str(error), False)
            self.leave_unresolved(candidates, str(error), self.strict)
            return
        # A new fragment is a path main's record never had, by any kind of entry, even one gone since.
        for path, data in candidates:
            if path in occupied:
                commit, (mode, kind, _) = occupied[path]
                self.complain(f"{path}: main's record had this path at {commit[:12]}, {occupant(mode, kind)}, so it is "
                              "no new fragment; a path main's record ever had is never used again, even once removed: "
                              "put new rows in a new fragment, under a new name")
            else:
                self.fresh.append((path, data))
        self.fresh_known = True
        now = datetime.now(timezone.utc)
        for path, _ in self.fresh:
            stamp = datetime.strptime(path.rsplit("/", 1)[1][:16], STAMP).replace(tzinfo=timezone.utc)
            if (stamp - now).total_seconds() > AHEAD:
                self.complain(f"{path} is stamped {stamp:%Y-%m-%d %H:%M:%S} UTC, ahead of this check's clock, "
                              f"{now:%Y-%m-%d %H:%M:%S} UTC; a stamp is the UTC time its fragment was made")
        # Main's fragments, each batch at the commit that first has its path, as its first entry was there, in the
        # chain's order: a path whose first entry is no fragment introduced no row, for good. One whose first entry
        # cannot be read is unresolved from there on, everywhere when that is unknown.
        batches: dict[str, list[tuple[str, bytes]]] = collections.defaultdict(list)
        for path, data in published:
            if path not in occupied:
                reason = f"{path}: no commit of main's first-parent chain has it, so its introduction cannot be judged"
                self.unresolve(reason, True, -1)
                self.leave_unresolved([(path, data)], reason, False)
                continue
            commit, (mode, kind, _) = occupied[path]
            problem = None if kind == "blob" and mode in REGULAR else f"no regular file: {occupant(mode, kind)}"
            then = b""
            if problem is None:
                try:
                    then = history.read(commit, path)
                except Unavailable as error:
                    self.unresolve(f"{path}: {error}", True, history.at(commit))
                    self.leave_unresolved([(path, data)], str(error), False)
                    continue
                problem = "no regular file" if then is None else content_problem(then)
            if problem is not None:
                self.warnings.append(f"{path} was introduced at {commit[:12]} as no fragment ({problem}): it "
                                     "introduced no row, and its later content is not honoured")
                continue
            if then != data:
                self.warnings.append(f"{path} changed after its introduction at {commit[:12]}: the rows introduced "
                                     "there are judged, and its later content is not honoured")
            batches[commit].append((path, then))
        for commit in sorted(batches, key=history.at):
            rows, bad = parse_rows(batches[commit])
            self.warnings += bad
            position = history.at(commit)
            self.judge_batch(rows, self.snapshot(commit), position - 1, False, position)
        rows, bad = parse_rows(self.fresh)
        for problem in bad:
            self.complain(problem)
        if rows:
            # Only new rows need main's chain here: without them, nothing of it is read, so nothing is fetched.
            self.judge_batch(rows, self.head, history.at(tip), self.strict, None)

    def p0(self, judging: Snapshot, reserved: Collection[str]) -> tuple[dict[str, Owner] | None, tuple | None]:
        """P0, the plan of ``judging`` with the reservations ``reserved``; or why it cannot be made, as the state
        ("unavailable", why)."""
        if judging.problem:
            return None, ("unavailable", f"{judging.label[:12]}: {judging.problem}")
        found = self.plan(judging, reserved)
        return (None, ("unavailable", found)) if isinstance(found, str) else (found, None)

    def assess(self, row: MoveRow, at: int, p0: dict[str, Owner] | None, state: tuple | None,
               judging: Snapshot) -> tuple[str, str, bool]:
        """Checks 2 to 5 of a row whose commit is on the chain, on its own, once what they need is known:
        ("accepted", why, plain); ("refused", why, False) when a check fails; ("fixed", why, False) when its witness and
        its introducing commit (``judging``) have other universe inputs, which refuses it whatever the reservations are,
        as it could never have been verified where it was introduced; ("stored", why, False) when the two share universe
        inputs that are provably not the run's, so that its plans cannot be recomputed on the run's graph; or
        ("unavailable", why, False) when what its judgement needs cannot be read."""
        then = self.snapshot(row.existed_at)
        for snapshot in (then, judging):
            if snapshot.problem or snapshot.universe is None:
                why = snapshot.problem or f"the universe inputs of {snapshot.label[:12]} cannot all be read"
                return "unavailable", why, False
        if then.universe != judging.universe:
            return "fixed", (f"its witness {row.existed_at[:12]} and {judging.label[:12]}, where it is introduced, "
                             f"have other universe inputs ({differences(then.universe, judging.universe)}), so its "
                             "plans cannot be recomputed on one graph: it could never have been verified where it was "
                             "introduced"), False
        if self.universe is None:
            return "unavailable", self.universe_problem or "the run's universe is unknown", False
        if judging.universe != self.universe:
            return "stored", (f"the universe inputs of {judging.label[:12]} are not the run's "
                              f"({differences(judging.universe, self.universe)})"), False
        if state is not None:
            return state[0], state[1], False
        witness = self.plan(then, self.reserved_at(at))
        if isinstance(witness, str):
            return "unavailable", witness, False
        route = row.index or "the root"
        owner = witness.get(row.index)
        if owner is None:
            return "refused", f"{route} is no index page in the plan of {row.existed_at[:12]}", False
        claimed = Owner(row.kind, row.title, row.modules)
        if owner != claimed:
            differ = [name for name in ("kind", "title", "modules") if getattr(owner, name) != getattr(claimed, name)]
            return "refused", (f"its {' and '.join(differ)} {'differs' if len(differ) == 1 else 'differ'} from its "
                               f"owner's in the plan of {row.existed_at[:12]}, the {owner.kind} {owner.title!r} with "
                               f"{count(len(owner.modules), 'module')}"), False
        if row.index in p0:
            held = p0[row.index]
            return ("refused", f"{route} is live at {judging.label[:12]}, the {held.kind} {held.title!r}: it did not "
                    "move", False)
        target = ((row.to,) if row.to in self.module_set else None) if MODULE_NAME.fullmatch(row.to) else (
            p0[row.to].modules if row.to in p0 else None)
        if target is None:
            return "refused", f"its target {row.to or 'the root'} is not live at {judging.label[:12]}", False
        plain = not set(target) & set(row.modules)
        return "accepted", "its target shares no module with it: its notice is plain" if plain else "", plain

    def judge_batch(self, rows: list[MoveRow], judging: Snapshot, limit: int | None, strict: bool,
                    position: int | None) -> None:
        """The rows of the fragments one commit introduces, judged together at ``judging``: each row's commit is on
        main's chain at or before ``limit``, and each row passes on its own against its commit's plan and P0, the plan
        of ``judging`` with the reservations of the verified rows before, none of these. Only the rows that pass are
        verified and reserve their routes, so that no two rows justify one another, and a second row for a topic route
        is a duplicate only of a verified one: refused when strict, plain on main. A row whose plans cannot be
        recomputed on the run's graph is stored, a refusal when strict; one whose judgement needs what cannot be read
        is unresolved, and so is every row judged after an unresolved one, whose reservations are unknown, unless what
        decides it does not depend on them: such rows are neither verified nor refused."""
        if not rows:
            return
        recomputable = judging.problem is None and judging.universe is not None and judging.universe == self.universe
        p0, state = self.p0(judging, self.reserved) if recomputable else (None, None)
        accepted = set(self.reserved_topics)
        # An established failure is an error for a new row only: main's rows that fail are warnings, and reserve
        # nothing (what is unresolved is kept apart, whichever rows it concerns).
        complain = self.errors.append if strict else self.warnings.append
        order = math.inf if position is None else position
        verdicts = []
        for row in rows:
            verdict = Verdict(row, judged_at=judging.label, new=strict, position=position)
            verdicts.append(verdict)
            at = self.at(row.existed_at)
            if at is None or limit is None or at > limit:
                verdict.reason = (f"existed_at {row.existed_at[:12]} is no commit of main's first-parent chain from "
                                  f"{PAGES_SINCE[:12]} to before {judging.label[:12]}")
                complain(f"{row.where}: {verdict.reason}")
                continue
            outcome, reason, plain = self.assess(row, at, p0, state, judging)
            if outcome == "stored" and strict:
                outcome, reason = "fixed", f"it cannot be recomputed ({reason}), and a new row must be"
            if outcome == "fixed":
                # Refused whatever the reservations are.
                verdict.reason = reason
                complain(f"{row.where}: {verdict.reason}")
                continue
            if outcome == "stored":
                # Proved, whatever the reservations are: a weak reservation, no notice.
                verdict.stored = True
                verdict.reason = f"stored, not recomputed: {reason}; it keeps a weak reservation and has no notice"
                self.warnings.append(f"{row.where}: {verdict.reason}")
                continue
            blocker = self.blocked(order)
            if outcome == "unavailable" or blocker is not None:
                verdict.unresolved = True
                if outcome == "unavailable":
                    verdict.reason = f"it cannot be verified ({reason}): unresolved"
                else:
                    known = ("on what is known it passes" if outcome == "accepted" else
                             f"on what is known it is refused ({reason})")
                    verdict.reason = (f"unresolved, as the reservations it is judged against are unknown ({blocker}); "
                                      f"{known}")
                self.unresolve(f"{row.where}: {verdict.reason}", position is not None, order)
                continue
            duplicate = row.kind == "topic" and row.index in accepted
            if outcome == "accepted":
                if duplicate and strict:
                    verdict.reason = f"{row.index} has a row already, and a recorded topic route is reserved for good"
                    complain(f"{row.where}: {verdict.reason}")
                    continue
                verdict.honoured, verdict.plain, verdict.duplicate = True, plain, duplicate
                verdict.how, verdict.reason = "recomputed", reason
                if duplicate:
                    verdict.reason = (f"a second row for the topic route {row.index}: its notice is plain"
                                      + (f"; {verdict.reason}" if verdict.reason else ""))
                    self.warnings.append(f"{row.where}: {verdict.reason}")
                if row.kind == "topic":
                    accepted.add(row.index)
            else:
                verdict.reason = reason
                complain(f"{row.where}: {verdict.reason}")
        self.verdicts += verdicts

    # Notices

    def pick(self, route: str, rows: dict[str, list[MoveRow]]) -> tuple[MoveRow | None, str]:
        return pick(route, rows, self.at)

    def notices(self, live: dict[str, Owner], hosted: Collection[str]) -> tuple[dict[str, Notice], list[str]]:
        """The notices of the verified rows (resolve)."""
        return resolve(self.verdicts, self.at, live, hosted)

    # Reports

    @staticmethod
    def notice_label(route: str, notices: dict[str, Notice], live: Collection[str]) -> str:
        """What a route shows: the notice the build writes there, a page, or nothing; read from what is built, so that
        a receipt never says other than the site."""
        notice = notices.get(route)
        if notice is not None:
            return f"{'automatic' if notice.automatic else 'plain'}, to {notice.target}"
        return "none: a page holds the route" if route in live else "none"

    def receipt(self, notices: dict[str, Notice], warnings: list[str], live: Collection[str],
                admission: Admission | None = None) -> dict:
        """The rows, each with its state, its reservation, its reason and what its route shows in the built site, the
        reservations of the live plan, what is unresolved, and the notices, for the build's report."""
        admitted = admission.admitted if admission is not None else frozenset()
        turned_away = admission.turned_away if admission is not None else {}

        def reservation(verdict: Verdict) -> str:
            if verdict.honoured:
                return "strong"
            if not verdict.weak:
                return "none"
            if verdict.row.index in self.reserved:
                return "weak, under a verified row's strong reservation"
            if verdict.row.index in admitted:
                return "weak"
            return f"weak, turned away: {turned_away.get(verdict.row.index, 'not admitted')}"

        return {
            "rows": [{"row": v.row.where, "index": v.row.index, "to": v.row.to,
                      "verdict": v.state, "judged_at": v.judged_at, "how": v.how, "duplicate": v.duplicate,
                      "reservation": reservation(v), "route_shows": self.notice_label(v.row.index, notices, live),
                      "reason": v.reason}
                     for v in self.verdicts],
            "notices": [{"index": n.index, "path": route_path(n.index),
                         "notice": "automatic" if n.automatic else "plain", "to": n.target, "reason": n.reason}
                        for _, n in sorted(notices.items())],
            "reservations": {"strong": sorted(self.reserved), "weak": sorted(admitted),
                             "turned_away": sorted(turned_away)},
            "errors": list(self.errors),
            "unresolved": [f"{'prior record' if prior else 'new rows'}: {reason}" for prior, reason in self.unresolved],
            "warnings": self.warnings + warnings,
        }

    def advice(self, command: str) -> list[str]:
        """On a pull request whose base and head share universe inputs, what the two plans show that the record may
        lack; it never fails anything."""
        if self.history is None or self.history.problem or self.base is None:
            return []
        tip = self.history.tip
        base = self.snapshot(tip)
        if base.universe is None or self.head.universe is None or base.universe != self.head.universe:
            return [f"advice: {tip[:12]} and the head do not share known universe inputs: the plans are not compared"]
        before = self.plan(base, self.reserved_on_main)
        after = self.plan(self.head, self.reserved)
        if isinstance(before, str) or isinstance(after, str):
            return [f"advice: the plans are not compared: {before if isinstance(before, str) else after}"]
        recorded = {verdict.row.index for verdict in self.verdicts}
        lines = []
        for route in sorted(set(before) - set(after) - recorded):
            lines.append(f"advice: {route}, the {before[route].kind} {before[route].title!r}, vanishes without a row; "
                         f"`{command}` proposes rows")
        for route in sorted(set(before) & set(after)):
            one, two = before[route], after[route]
            shared = set(one.modules) & set(two.modules)
            if one.kind != two.kind or (one.kind == "topic" and (one.title != two.title or not shared)):
                lines.append(f"advice: {route or 'the root'} changes owner, from the {one.kind} {one.title!r} to the "
                             f"{two.kind} {two.title!r}" + ("" if shared else ", with no module in common"))
        natural: dict[tuple[str, str], list[str]] = collections.defaultdict(list)
        for route, owner in after.items():
            if owner.kind == "topic":
                natural[(route.rsplit("/", 1)[0], slugify(owner.title))].append(route)
        for (scope, slug), routes in sorted(natural.items()):
            if len(routes) > 1:
                lines.append(f"advice: {len(routes)} topics of {scope} share the folder name {slug}: "
                             + ", ".join(sorted(routes)))
        scopes = set(taxonomy_tree(json.loads(self.head.taxonomy))[2])
        lines += [f"advice: the topic route {route} is a scope's path" for route, owner in sorted(after.items())
                  if owner.kind == "topic" and route in scopes]
        return lines


def propose(before: dict[str, Owner], after: dict[str, Owner], modules: Collection[str], existed_at: str,
            recorded: Collection[str] = ()) -> list[dict]:
    """A row for each index route of ``before`` that ``after`` lacks and no row records, ``existed_at`` being the commit
    of ``before``, its target traced by its modules: the index route or module page of ``after`` sharing most of them,
    the one with fewest modules among those, then one of the route's kind, then a route before a module page."""
    rows = []
    for route in sorted(set(before) - set(after) - set(recorded)):
        owner = before[route]
        held = set(owner.modules)
        candidates = [(-len(held & set(o.modules)), len(o.modules), o.kind != owner.kind, 0, r)
                      for r, o in after.items()]
        candidates += [(-1, 1, True, 1, module) for module in owner.modules if module in modules]
        best = min((c for c in candidates if c[0] < 0), default=None)
        if best is None:
            continue
        rows.append({"index": route, "existed_at": existed_at, "kind": owner.kind, "title": owner.title,
                     "modules": list(owner.modules), "to": best[4]})
    return rows


def site_name() -> str:
    """The site's name, mkdocs.yml's `site_name`, which ends every page's title."""
    try:
        found = re.search(r"^site_name:\s*(.+?)\s*$", (ROOT / "mkdocs.yml").read_text(encoding="utf-8"), re.M)
    except OSError:
        found = None
    return found.group(1).strip("\"'") if found else "ATLAS"


def notice_page(notice: Notice) -> str:
    """The notice at ``notice``'s route, in the form of the card pages' notices (hooks/card_pages.py, which
    hooks/trim_pages.py publishes as a bare document): a heading and a plain relative link to the live page; when
    automatic, a script that follows the link with `location.replace`, keeping the address's fragment when the link has
    none, a refresh for a reader without JavaScript and the link as canonical; never indexed by a search engine."""
    href = relative(notice.target, route_path(notice.index))
    noun = "section" if notice.kind == "group" else "page"
    heading = f"This {noun} moved" if notice.automatic else f"This {noun} was reorganised"
    head = ['<meta charset="utf-8">', '<meta name="viewport" content="width=device-width,initial-scale=1">',
            f"<title>{heading} - {esc(site_name())}</title>", '<meta name="robots" content="noindex">']
    body = [f"<h1>{heading}</h1>", f'{NOTICE} data-ml-notice="{"automatic" if notice.automatic else "plain"}">',
            f'<p><a href="{esc(href)}">Continue to {esc(notice.title)}</a></p>']
    if notice.automatic:
        head += [f'<link rel="canonical" href="{esc(href)}">',
                 f'<noscript><meta http-equiv="refresh" content="0; url={esc(href)}"></noscript>']
        target = json.dumps(href).replace("<", "\\u003c")
        body.append(f"<script>(function(){{var to=new URL({target},location.href);"
                    "if(!to.hash)to.hash=location.hash;location.replace(to.href)})();</script>")
    body.append("</div>")
    return ('<!doctype html>\n<html lang="en">\n<head>\n' + "\n".join(head) + "\n</head>\n<body>\n" + "\n".join(body)
            + "\n</body>\n</html>\n")


NOTICE_LINK = re.compile(r'<div class="ml-moved"[^>]*>\s*<p><a href="([^"]*)"')
NOTICE_CANONICAL = re.compile(r'<link rel="canonical" href="([^"]*)">')
NOTICE_REFRESH = re.compile(r'<meta http-equiv="refresh" content="0; url=([^"]*)">')
NOTICE_SCRIPT = re.compile(r'new URL(\("(?:[^"\\]|\\.)*"),location\.href\)')


def notice_problems(path: str, page: str) -> list[str]:
    """Whether a notice's link, canonical, refresh and script name one address: an automatic notice has all four, a
    plain one its link alone."""
    links = [html.unescape(x) for x in NOTICE_LINK.findall(page)]
    others = {"canonical": [html.unescape(x) for x in NOTICE_CANONICAL.findall(page)],
              "refresh": [html.unescape(x) for x in NOTICE_REFRESH.findall(page)],
              "script": [json.loads(x[1:]) for x in NOTICE_SCRIPT.findall(page)]}
    if len(links) != 1:
        return [f"{path}: a notice has one link, not {len(links)}"]
    automatic = 'data-ml-notice="automatic"' in page
    errors = []
    for role, found in others.items():
        if found != ([links[0]] if automatic else []):
            errors.append(f"{path}: its {role} is {found}, its link {links[0]}" if automatic else
                          f"{path}: a plain notice has no {role}")
    return errors


def pull_request_base() -> tuple[str | None, str | None]:
    """The base commit of the pull request a GitHub Actions run checks, from its event (GITHUB_EVENT_PATH), and what
    went wrong reading it; no base for any other run."""
    if os.environ.get("GITHUB_EVENT_NAME") != "pull_request":
        return None, None
    try:
        event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text(encoding="utf-8"))
        base = event["pull_request"]["base"]["sha"]
    except (KeyError, OSError, ValueError, TypeError) as error:
        return None, f"the pull request's base commit cannot be read from GITHUB_EVENT_PATH ({error!r})"
    if not isinstance(base, str) or not FULL_COMMIT.fullmatch(base):
        return None, f"the pull request's base commit is not a full commit: {base!r}"
    return base, None


def module_digest(modules: Iterable[str]) -> str:
    """The SHA-256 of a module inventory: its names, sorted, each once, one a line."""
    return hashlib.sha256("".join(f"{module}\n" for module in sorted(set(modules))).encode()).hexdigest()


@dataclass
class GraphInputs:
    """A mathlib-graph artifact as the record's commands read it, a directory or the ZIP CI serves: its versions, the
    modules of its nodes, and the digests that identify it, the ZIP's being the artifact's own digest."""

    source: str
    versions: dict
    modules: list[str]
    nodes_sha256: str
    stats_sha256: str
    zip_sha256: str | None

    @property
    def modules_sha256(self) -> str:
        return module_digest(self.modules)


GRAPH_FILES = ("stats.json", "nodes.jsonl.gz")


def zip_member(archive: zipfile.ZipFile, name: str) -> bytes:
    """The bytes of the one regular member of ``archive`` at ``name``. ZipFile.read takes the last of several members
    of one name, so a ZIP with no such member, or with several naming that path (``name``, ``./name``,
    ``dir/../name``, with either slash), is refused, as is a member that is a folder or a link: what it holds would be
    ambiguous or elsewhere."""
    found = [info for info in archive.infolist()
             if posixpath.normpath(info.filename.replace("\\", "/")) == name]
    if len(found) != 1:
        raise ValueError(f"the ZIP has {len(found)} members at {name}, not one: its inventory would be ambiguous")
    (info,) = found
    kind = stat.S_IFMT(info.external_attr >> 16)
    if info.filename != name or info.is_dir() or kind not in (0, stat.S_IFREG):
        raise ValueError(f"the ZIP's member {info.filename!r} is no regular file at {name}")
    return archive.read(info)


def read_graph_inputs(path: Path) -> GraphInputs:
    """A mathlib-graph artifact's stats.json and nodes.jsonl.gz, from a directory, where each is a regular file, or
    from its ZIP, where each is exactly one regular member (zip_member); an OSError, a KeyError, a ValueError or a
    zipfile.BadZipFile when it is none."""
    zip_digest = None
    if path.is_file():
        data = path.read_bytes()
        with zipfile.ZipFile(io.BytesIO(data)) as archive:
            stats, nodes = (zip_member(archive, name) for name in GRAPH_FILES)
        zip_digest = hashlib.sha256(data).hexdigest()
    else:
        for name in GRAPH_FILES:
            if not stat.S_ISREG(os.lstat(path / name).st_mode):
                raise ValueError(f"{path / name} is no regular file")
        stats, nodes = (path / "stats.json").read_bytes(), (path / "nodes.jsonl.gz").read_bytes()
    versions = json.loads(stats).get("versions") or {}
    modules: set[str] = set()
    with gzip.open(io.BytesIO(nodes), "rt", encoding="utf-8") as handle:
        for line in handle:
            if line.strip():
                modules.add(json.loads(line)["module"])
    return GraphInputs(str(path), versions if isinstance(versions, dict) else {}, sorted(modules),
                       hashlib.sha256(nodes).hexdigest(), hashlib.sha256(stats).hexdigest(), zip_digest)


def fresh_moves_name(slug: str, known: dict[str, str], now: datetime) -> tuple[str, str | None]:
    """The name card_moves.py's new-moves would give a fragment of ``slug`` (fresh_name), here: the current UTC time
    or, if later, one second after the latest stamp of ``known`` (fragment names to where they are), so that it sorts
    after each of them; or "" and why none: after the last stamp a name can have, or more than AHEAD seconds past the
    clock, which the check refuses of a new fragment."""
    stamps = [(datetime.strptime(name[:16], STAMP).replace(tzinfo=timezone.utc), where)
              for name, where in known.items() if name_problem(name) is None]
    stamp = now.replace(microsecond=0)
    if stamps:
        latest, where = max(stamps)
        if latest == datetime.max.replace(microsecond=0, tzinfo=timezone.utc):
            return "", (f"{where} holds the last stamp a fragment's name can have, {latest:%Y-%m-%d %H:%M:%S} UTC: no "
                        "later four-digit stamp exists, so no fragment can sort after it, and waiting will not help; "
                        "rename or remove that fragment")
        stamp = max(stamp, latest + timedelta(seconds=1))
        if (stamp - now).total_seconds() > AHEAD:
            return "", (f"{where} is stamped {latest:%Y-%m-%d %H:%M:%S} UTC: a fragment sorting after it would be "
                        f"stamped more than an hour ahead of the clock, {now:%Y-%m-%d %H:%M:%S} UTC, which the check "
                        f"refuses of a new fragment; run again at {stamp - timedelta(seconds=AHEAD):%Y-%m-%d %H:%M:%S} "
                        "UTC or later")
    return f"{stamp:%Y%m%dT%H%M%SZ}-{slug}.jsonl", None


def write_moves(checkout: Path, slug: str, rows: list[dict], base: str, now: datetime | None = None) -> tuple[int, str]:
    """Write ``rows`` to a new fragment of ``checkout``'s scripts/mathlib-moves.d, named as card_moves.py's new-moves
    names one (fresh_moves_name), after every fragment of the folder and of the commit ``base``, which must be read in
    full; and what was done, or why not (status 1). scripts/ and the folder are real folders, opened without following
    a link, and the fragment is made exclusively: no file or link is written over or through."""
    now = datetime.now(timezone.utc) if now is None else now
    if not SLUG.fullmatch(slug):
        return 2, f"{slug!r} is no slug: [a-z0-9][a-z0-9-]*"
    if not rows:
        return 1, "no row to write: a fragment holds at least one"
    history = History(checkout, base)
    unreadable = (f"--base {base} is no commit Git can read here: a new name sorts after every fragment of the "
                  "checkout and of that commit, so it must be read")
    if history.problem:
        return 1, unreadable
    try:
        published, problems = history.fragments(history.tip)
    except Unavailable:
        return 1, unreadable
    if problems:
        return 1, (f"--base {base}: the commit's record cannot be read in full ({'; '.join(problems)}): a new name "
                   "sorts after every fragment of the checkout and of that commit, so it must be read")
    known = {path.rsplit("/", 1)[1]: f"{path} at {base}" for path, _ in published}
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    top = os.open(checkout, os.O_RDONLY | os.O_DIRECTORY)
    try:
        scripts = os.open("scripts", flags, dir_fd=top)
    except OSError:
        return 1, "scripts is no folder"
    finally:
        os.close(top)
    try:
        try:
            folder = os.open("mathlib-moves.d", flags, dir_fd=scripts)
        except FileNotFoundError:
            folder = None
        except OSError:
            return 1, f"{MOVES} is no folder"
        if folder is not None:
            known.update({name: f"{MOVES}/{name}" for name in os.listdir(folder)})
        name, problem = fresh_moves_name(slug, known, now)
        if problem:
            return 1, problem
        if folder is None:
            os.mkdir("mathlib-moves.d", dir_fd=scripts)
            folder = os.open("mathlib-moves.d", flags, dir_fd=scripts)
        try:
            try:
                descriptor = os.open(name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644, dir_fd=folder)
            except FileExistsError:
                return 1, f"{MOVES}/{name} is there already; run again in a second"
            with os.fdopen(descriptor, "w", encoding="utf-8") as handle:
                handle.write("".join(json.dumps(row, ensure_ascii=False) + "\n" for row in rows))
        finally:
            os.close(folder)
    finally:
        os.close(scripts)
    return 0, f"{MOVES}/{name}: {count(len(rows), 'row')}"


# ---------------------------------------------------------------------------------------------------------------
# build


def resolve_notices(moves: MoveRecord, live: dict[str, Owner],
                    hosted: Collection[str]) -> tuple[dict[str, Notice], list[str]]:
    """The notices of the record for the live plan's index routes ``live``, ``hosted`` being the modules with a page,
    and what the resolution warns of: none, with a warning, should the resolution fail, as the record never fails the
    build; the check resolves them the same way."""
    try:
        return moves.notices(live, hosted)
    except Exception as error:  # noqa: BLE001
        return {}, [f"the notices cannot be resolved: {error!r}"]


def live_plan(verdicts: list[Verdict], graph: Graph, hosted: set[int], taxonomy: dict) -> Admission:
    """The plan of the site's pages with the reservations of rows judged as ``verdicts``: the strong ones, and the weak
    ones that move no page (admit). The build writes it, and the check makes it again from the build's receipt."""
    return admit(verdicts, lambda reserved: plan_pages(graph, hosted, taxonomy, reserved=reserved), owners)


def checkout_head(checkout: Path) -> str | None:
    """The commit the checkout ``checkout`` has checked out; None when there is none."""
    return git_run(checkout, "rev-parse", "--verify", "--quiet", "HEAD^{commit}").stdout.decode().strip() or None


def record_identity(moves: MoveRecord, graph: Graph, offline: bool = False) -> dict:
    """What the record was judged at and on: the head, the base, and the graph, this run's own artifact when its
    producer is the head, else another commit's, which only an offline replay takes."""
    head = checkout_head(moves.checkout)
    trust = ("this run's own artifact" if head and head == graph.atlas_commit else
             "another commit's, in an offline replay that certifies nothing" if offline else
             "not established: the checkout has no commit")
    return {"head": head, "base": moves.base,
            "graph": {"producer": graph.atlas_commit, "mathlib_rev": graph.rev, "trust": trust,
                      "modules": len(set(graph.module)), "modules_sha256": module_digest(graph.module)}}


def receipt_path(out: Path) -> Path:
    """Where the build writes the receipt of the notices of OUT: next to it, outside the published tree."""
    return out.with_name(out.name + RECEIPT_SUFFIX)


def report_path(out: Path) -> Path:
    """Where the build writes its report, which names the receipt by its SHA-256: next to OUT, outside it."""
    return out.with_name(out.name + REPORT_SUFFIX)


def report_text(report: dict) -> str:
    """The build's report as build writes and prints it."""
    return json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def foreign_graph(head: str | None, graph: Graph) -> str | None:
    """Why the graph is known not to be the checkout's own: its producer is another commit than the checkout's HEAD.
    None when it is the checkout's own, or when the checkout has no commit to compare it with."""
    if head is None or head == graph.atlas_commit:
        return None
    return f"the graph is of {graph.atlas_commit[:12]}, not of this checkout's HEAD {head[:12]}"


def digest_of(value) -> str:
    """The SHA-256 of a JSON value, written canonically."""
    return hashlib.sha256(json.dumps(value, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


def plan_digest(routes: dict[str, Owner]) -> str:
    """The SHA-256 of a plan's index routes, each with its owner."""
    return digest_of(sorted([route, owner.kind, owner.title, list(owner.modules)] for route, owner in routes.items()))


def entries_digest(entries: dict[str, tuple[str, str, str]]) -> str:
    """The SHA-256 of the record folder's entries, each its path, mode, type and object id."""
    return digest_of(sorted([path, *identity] for path, identity in entries.items()))


def file_digest(path: Path) -> str | None:
    try:
        return hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError:
        return None


def notice_fields(notice: Notice) -> dict:
    return {"index": notice.index, "path": route_path(notice.index), "kind": notice.kind,
            "automatic": notice.automatic, "target": notice.target, "title": notice.title, "reason": notice.reason}


def receipt_inputs(graph: Graph, graph_dir: Path, site_commit: str | None, taxonomy: bytes,
                   hosted_modules: Iterable[str], record_entries: dict[str, tuple[str, str, str]], head: str | None,
                   base: str | None, offline: bool) -> dict:
    """What a build's notices are bound to: the checkout's head, the pull request's base, whether it is an offline
    replay, the site's commit, the graph (producer, pin and the digests of the files the build reads), the taxonomy,
    this script, the modules with a page and the record's entries. The check finds the same values or refuses the
    receipt."""
    hosted = sorted(set(hosted_modules))
    return {"head": head, "base": base, "offline_replay": offline, "site_commit": site_commit,
            "graph_producer": graph.atlas_commit, "graph_mathlib_rev": graph.rev,
            "graph_stats_sha256": file_digest(graph_dir / "stats.json"),
            "graph_nodes_sha256": file_digest(graph_dir / "nodes.jsonl.gz"),
            "taxonomy_sha256": hashlib.sha256(taxonomy).hexdigest(),
            "planner_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "hosted_modules": len(hosted), "hosted_modules_sha256": module_digest(hosted),
            "record_entries_sha256": entries_digest(record_entries)}


def notice_receipt(moves: MoveRecord, inputs: dict, live: Admission, notices: dict[str, Notice]) -> dict:
    """The receipt of a build's notices, written outside OUT (receipt_path): its inputs, every row with its state and,
    for a verified row, its witness's position on main's chain, the live plan's reservations, the count of its index
    routes and the SHA-256 of those routes with their owners (plan_digest), and each notice with the SHA-256 of its
    page. The check holds OUT to it, whatever it can read again of the record's history: this is the build's own
    intent, not a verdict kept across builds."""
    rows = []
    for verdict in moves.verdicts:
        row = verdict.row
        position = moves.at(row.existed_at) if verdict.honoured else None
        rows.append({"path": row.path, "number": row.number, "index": row.index, "existed_at": row.existed_at,
                     "kind": row.kind, "title": row.title, "modules": list(row.modules), "to": row.to,
                     "state": verdict.state, "witness_position": position})
    return {"schema": RECEIPT_SCHEMA, "inputs": inputs, "rows": rows,
            "reservations": {"strong": sorted(live.reserved - live.admitted), "weak": sorted(live.admitted),
                             "turned_away": sorted(live.turned_away)},
            "plan": {"index_routes": len(live.routes), "routes_sha256": plan_digest(live.routes)},
            "notices": [{**notice_fields(notice), "sha256": hashlib.sha256(notice_bytes(notice)).hexdigest()}
                        for _, notice in sorted(notices.items())]}


def notice_bytes(notice: Notice) -> bytes:
    """The bytes of the notice page build writes at ``notice``'s route."""
    return notice_page(notice).encode("utf-8")


def receipt_shape(data) -> str | None:
    """Why ``data`` is no receipt of RECEIPT_SCHEMA, checked before anything in it is used or any path it names is
    read: its fields and their types; each row's identity (a fragment path of the record and a line number), unique,
    its content (row_problem) and its state, with a witness position for a verified row alone; the reservations'
    routes; and each notice's route, path, kind, target and digest."""
    fields = {"schema", "inputs", "rows", "reservations", "plan", "notices"}
    if not isinstance(data, dict) or data.get("schema") != RECEIPT_SCHEMA or set(data) != fields:
        return f"not a receipt of schema {RECEIPT_SCHEMA}"
    if not (isinstance(data["inputs"], dict) and isinstance(data["rows"], list) and isinstance(data["notices"], list)
            and isinstance(data["reservations"], dict) and isinstance(data["plan"], dict)):
        return "its inputs, rows, reservations, plan or notices are of the wrong type"
    seen: set[tuple[str, int]] = set()
    for n, item in enumerate(data["rows"], 1):
        if not isinstance(item, dict) or set(item) != {*ROW_FIELDS, "path", "number", "state", "witness_position"}:
            return f"its row {n} is not a row of a receipt"
        path, number, position = item["path"], item["number"], item["witness_position"]
        name = path[len(MOVES) + 1:] if isinstance(path, str) and path.startswith(f"{MOVES}/") else ""
        if not name or "/" in name or name_problem(name) is not None:
            return f"its row {n}: {path!r} is no fragment of the record"
        if not isinstance(number, int) or isinstance(number, bool) or number < 1:
            return f"its row {n}: {number!r} is no line number"
        if (path, number) in seen:
            return f"its row {n}: {path}:{number} is listed twice"
        seen.add((path, number))
        if problem := row_problem({key: item[key] for key in ROW_FIELDS}):
            return f"its row {n}: {problem}"
        if item["state"] not in STATES:
            return f"its row {n}: {item['state']!r} is no state of a row"
        positioned = isinstance(position, int) and not isinstance(position, bool) and position >= 0
        if positioned != (item["state"] == "verified") or (position is not None and not positioned):
            return f"its row {n}: {position!r} is no witness position for a {item['state']} row"
    if set(data["reservations"]) != {"strong", "weak", "turned_away"} or not all(
            isinstance(routes, list) and all(route_problem(route) is None for route in routes)
            for routes in data["reservations"].values()):
        return "its reservations are not lists of routes"
    plan = data["plan"]
    if (set(plan) != {"index_routes", "routes_sha256"} or not isinstance(plan["index_routes"], int)
            or not isinstance(plan["routes_sha256"], str) or not SHA256.fullmatch(plan["routes_sha256"])):
        return "its plan is not an index route count and a SHA-256"
    indices: set[str] = set()
    for n, item in enumerate(data["notices"], 1):
        keys = {"index", "path", "kind", "automatic", "target", "title", "reason", "sha256"}
        if not isinstance(item, dict) or set(item) != keys:
            return f"its notice {n} is not a notice of a receipt"
        if route_problem(item["index"]) or item["index"] in indices or item["path"] != route_path(item["index"]):
            return f"its notice {n}: {item['index']!r} is no route of its own, or not at its path"
        indices.add(item["index"])
        target = item["target"]
        routed = isinstance(target, str) and target.startswith(f"{SECTION}/") and target.endswith("/index.html") and (
            route_problem(route_of(target)) is None and route_path(route_of(target)) == target)
        moduled = isinstance(target, str) and target.endswith(".html") and bool(MODULE_NAME.fullmatch(
            "Mathlib." + target[len(SECTION) + 1:-len(".html")])) and module_path(
            "Mathlib." + target[len(SECTION) + 1:-len(".html")]) == target
        if (item["kind"] not in ("topic", "group") or not isinstance(item["automatic"], bool) or not (routed or moduled)
                or not isinstance(item["title"], str) or not isinstance(item["reason"], str)
                or not isinstance(item["sha256"], str) or not SHA256.fullmatch(item["sha256"])):
            return f"its notice {n} at {item['index'] or 'the root'}: a field is of the wrong kind or type"
    return None


def receipt_verdicts(data: dict) -> tuple[list[Verdict], dict[str, int]]:
    """The rows of a receipt as verdicts, each in its state, and the witness positions of its verified rows."""
    verdicts, positions = [], {}
    for item in data["rows"]:
        row = MoveRow(item["path"], item["number"], item["index"], item["existed_at"], item["kind"], item["title"],
                      tuple(item["modules"]), item["to"])
        state = item["state"]
        verdicts.append(Verdict(row, honoured=state == "verified", stored=state == "stored",
                                unresolved=state == "unresolved"))
        if state == "verified" and isinstance(item.get("witness_position"), int):
            positions[row.existed_at] = item["witness_position"]
    return verdicts, positions


def build_collision(out: Path) -> str | None:
    """Why a build cannot put OUT in place with the receipt and the report next to it: OUT is there, or a directory is
    at the receipt's or the report's path. A file or a link there, an earlier build's, stays as it is until a build
    succeeds, which then replaces it (the link itself, not its target)."""
    if out.exists() or out.is_symlink():
        return f"{out} exists"
    for sidecar in (receipt_path(out), report_path(out)):
        if sidecar.is_dir() and not sidecar.is_symlink():
            return f"{sidecar} is a directory, which the build's own file cannot replace"
    return None


def build(site: Path, graph_dir: Path, out: Path, mkdocs: list[str], keep: set[str] | None = None,
          record: Path | None = None, pull_request: str | None = None, offline: bool = False) -> dict:
    """Write OUT, and the receipt and the report next to it, only once the build has succeeded: they are written under a
    temporary name beside OUT, then put in place each in one rename, OUT first and the report, which names the receipt,
    last. A build that refuses its inputs or fails before then writes no OUT and leaves a receipt or report already next
    to it as it was, so an earlier build's is never taken for this one's."""
    if problem := build_collision(out):
        raise SystemExit(problem)
    staged = out.with_name(f".{out.name}.{os.urandom(8).hex()}.partial")
    try:
        report = write_build(site, graph_dir, staged, mkdocs, keep, record, pull_request, offline)
        if problem := build_collision(out):
            raise SystemExit(problem)
        staged.rename(out)
        for sidecar in (receipt_path, report_path):
            os.replace(sidecar(staged), sidecar(out))
        return report
    finally:
        for sidecar in (receipt_path(staged), report_path(staged)):
            if sidecar.exists() or sidecar.is_symlink():
                sidecar.unlink()
        if staged.exists():
            shutil.rmtree(staged)


def write_build(site: Path, graph_dir: Path, out: Path, mkdocs: list[str], keep: set[str] | None = None,
                record: Path | None = None, pull_request: str | None = None, offline: bool = False) -> dict:
    """The build at a path of its own, which build puts in place once this returns."""
    graph = load_graph(graph_dir)
    info = read_site(site)
    if info.commit != graph.atlas_commit:
        raise SystemExit(f"the site is ATLAS {info.commit or 'of an unknown revision'}, the Mathlib layer is ATLAS "
                         f"{graph.atlas_commit}")
    foreign = foreign_graph(checkout_head(RECORD_ROOT if record is None else record), graph)
    if foreign and not offline:
        raise SystemExit(f"{foreign}: build and check a site on its own commit's graph, or compare older artifacts "
                         "with --offline-replay, outside CI, which certifies nothing")
    if any(path.startswith(f"{SECTION}/") for path in info.pages):
        raise SystemExit(f"the site already has a {SECTION}/ folder")
    if keep is None:
        hosted = set(range(len(graph.names)))
    else:
        unknown = sorted(keep - graph.index.keys())
        if unknown:
            raise SystemExit(f"{len(unknown)} declarations to keep are not Mathlib nodes, such as {unknown[:3]}")
        hosted = {graph.index[name] for name in keep}
    taxonomy_bytes = TAXONOMY.read_bytes()
    taxonomy = json.loads(taxonomy_bytes)
    _, descriptions, _, _ = taxonomy_tree(taxonomy)
    # The record of moved index pages (``record``'s scripts/mathlib-moves.d, this checkout's by default), judged on this
    # graph, as a pull request's check judges it when ``pull_request`` names its base: its verified routes stay
    # reserved, and the weak reservations of its stored and unresolved rows are admitted only where they move no page.
    moves = MoveRecord(graph.module, record, pull_request, strict=None if pull_request is not None else False,
                       producer=graph.atlas_commit, pin=graph.rev)
    live = live_plan(moves.verdicts, graph, hosted, taxonomy)
    plan = live.plan
    ctx = Context(graph, info, plan, hosted, scan_credits(site, info, graph), {})
    ctx.atlas_topics = atlas_topic_pages(info, plan)
    with tempfile.TemporaryDirectory() as work:
        chrome, search = render_chrome(plan, Path(work), mkdocs)
    shutil.copytree(site, out)
    docs = Docstrings(lambda name: ctx.href(graph.index[name]) if name in graph.index else None)
    below = modules_below(plan)
    for page in plan.pages:
        ctx.here = page.path
        body = render_module(ctx, page, docs) if page.kind == "module" else render_index(ctx, page, descriptions, below)
        target = out / page.path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(chrome[page.path].replace(SLOT, body), encoding="utf-8")
    (out / STYLESHEET_PATH).write_bytes(STYLESHEET.read_bytes())
    # A notice at each verified route no page holds, out of the navigation, the search index and the counts.
    notices, notice_warnings = resolve_notices(moves, live.routes, set(plan.members))
    for notice in notices.values():
        target = out / route_path(notice.index)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(notice_bytes(notice))
    index = json.loads((out / SEARCH_INDEX).read_text(encoding="utf-8"))
    index["docs"].extend(search)
    (out / SEARCH_INDEX).write_text(
        json.dumps(index, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n", encoding="utf-8")
    enricher = Enricher(ctx)
    for path in info.pages:
        source = (site / path).read_text(encoding="utf-8")
        enriched = enricher.page(source, path)
        if enriched != source:
            (out / path).write_text(enriched, encoding="utf-8")
            enricher.report["ATLAS pages changed"] += 1
    # The receipt of the notices, bound to the inputs, outside OUT: check holds OUT to it.
    inputs = receipt_inputs(graph, graph_dir, info.commit, taxonomy_bytes, plan.members, moves.head_tree.entries,
                            checkout_head(moves.checkout), pull_request, offline)
    text = (json.dumps(notice_receipt(moves, inputs, live, notices), indent=1, sort_keys=True, ensure_ascii=False)
            + "\n").encode()
    receipt_path(out).write_bytes(text)
    report = {
        "atlas_commit": graph.atlas_commit,
        "mathlib_rev": graph.rev,
        "declarations": len(hosted),
        "modules": len(plan.members),
        "mathlib_pages": len(plan.pages),
        "mathlib_notices": len(notices),
        "moves": {**moves.receipt(notices, live.warnings + notice_warnings, live.routes, live),
                  **record_identity(moves, graph, offline), "notice_receipt_sha256": hashlib.sha256(text).hexdigest()},
        "credited_declarations": len(ctx.credits),
        "bridge_names_not_in_the_site": sum(1 for name in graph.bridge if name not in info.by_lean),
        "catalog_articles_not_published": info.unpublished,
        "links": dict(sorted(enricher.report.items())),
        "problems": enricher.problems,
    }
    # The report, next to OUT as well: it names the receipt by its SHA-256, which the check requires.
    report_path(out).write_text(report_text(report), encoding="utf-8")
    return report


# ---------------------------------------------------------------------------------------------------------------
# check


RESTORE_BLOCKS = re.compile(
    r'<details class="bp-dependencies ml-added">.*?</details>'
    r'|<div class="bp-row ml-row">.*?</div>'
    r'|<span class="ml-sum">.*?</span>'
    r'|<div class="bp-hero-coverage ml-entry">.*?</div>',
    re.DOTALL,
)
CREDIT = re.compile(r'<a href="[^"]*" data-ml="c">(<code>[^<]*</code>)</a>')
MARKED = re.compile(r'<a\s[^>]*\sdata-ml="([ad])">')


def restore(page: str, path: str, graph: Graph) -> str:
    """The page `build` started from: its additions taken out and its links put back."""
    page = CREDIT.sub(r"\1", RESTORE_BLOCKS.sub("", page))

    def back(match: re.Match) -> str:
        tag, marker = match.group(), match.group(1)
        name = decoded(urlsplit(attributes(tag)["href"]).fragment)
        i = graph.index.get(name) if name is not None else None
        if i is None:
            raise ValueError(f"{path}: a link marked as a Mathlib page link names no Mathlib declaration")
        original = docs_href(graph.names[i]) if marker == "d" else graph.source(i)
        start = tag.index(' href="') + len(' href="')
        end = tag.index('"', start)
        suffix = f' data-ml="{marker}">'
        return f"{tag[:start]}{esc(original)}{tag[end:-len(suffix)]}>"

    return MARKED.sub(back, page)


def check(site: Path, graph_dir: Path, out: Path, record: Path | None = None, pull_request: str | None = None,
          advice: list[str] | None = None, notes: list[str] | None = None, offline: bool = False,
          same_run: bool = False, receipt: Path | None = None, report: Path | None = None) -> list[str]:
    """What is wrong with OUT, the site that build wrote from SITE and the graph, its notices held to the build's
    receipt (``receipt``, by default next to OUT), which must be the one the build's report (``report``, by default
    next to OUT) names; ``advice`` gets the record's advice on a pull request, and ``notes`` its warnings, which fail
    nothing. The graph must be the checkout's own unless ``offline``, an offline replay, which certifies nothing; with
    ``same_run``, as in CI, or on a pull request (``pull_request``, its base), even a checkout with no commit fails."""
    graph = load_graph(graph_dir)
    resolver = Resolver(out)
    info = read_site(site)
    expected = Expected(out, info, graph)
    errors: list[str] = []
    if info.commit != graph.atlas_commit:
        errors.append(f"the site is ATLAS {info.commit or 'of an unknown revision'}, the Mathlib layer is ATLAS "
                      f"{graph.atlas_commit}")
    before = {p.relative_to(site).as_posix() for p in site.rglob("*") if p.is_file()}
    after = {p.relative_to(out).as_posix() for p in out.rglob("*") if p.is_file()}
    errors += [f"{path}: missing from the built site" for path in sorted(before - after)]
    errors += [f"{path}: added outside {SECTION}/" for path in sorted(after - before)
               if not path.startswith(f"{SECTION}/") and path != STYLESHEET_PATH]
    for path in sorted(before & after):
        old, new = (site / path).read_bytes(), (out / path).read_bytes()
        if old == new:
            continue
        if path == SEARCH_INDEX:
            a, b = json.loads(old), json.loads(new)
            extra = b["docs"][len(a["docs"]):]
            same = b["docs"][: len(a["docs"])] == a["docs"] and {**b, "docs": None} == {**a, "docs": None}
            if not same or any(not doc["location"].startswith(f"{SECTION}/") for doc in extra):
                errors.append(f"{path}: changed beyond the Mathlib pages' entries")
            errors += [f"{path}: {doc['location']} names no file" for doc in extra
                       if doc["location"] not in after]
            continue
        if not path.endswith(".html"):
            errors.append(f"{path}: changed")
            continue
        page = new.decode("utf-8")
        try:
            restored = restore(page, path, graph)
        except ValueError as error:
            errors.append(str(error))
            continue
        if restored.encode("utf-8") != old:
            text = old.decode("utf-8")
            at = next((n for n, (x, y) in enumerate(zip(text, restored)) if x != y), min(len(text), len(restored)))
            errors.append(f"{path}: changed beyond the Mathlib links and additions, at {at}: "
                          f"{restored[max(0, at - 80):at + 80]!r}")
        # Every link the build added or changed resolves, and exactly where the build would have put it.
        blocks = "".join(block.group() for block in RESTORE_BLOCKS.finditer(page))
        added = [m.group() for m in REFERENCE.finditer(blocks)]
        added += [m.group() for m in REFERENCE.finditer(page) if " data-ml=" in m.group()]
        errors += [error for tag in added if (error := resolver.check(path, tag))]
        for match in ROW_LINK.finditer(blocks):
            errors += expected.declaration(path, match.group(1), match.group(2))
        for match in CREDIT_LINK.finditer(page):
            errors += expected.declaration(path, match.group(1), match.group(2))
        for match in MARKED.finditer(page):
            attrs = attributes(match.group())
            if decoded(urlsplit(attrs["href"]).fragment) != attrs.get("title") or attrs["title"] not in expected.hosted:
                errors.append(f"{path}: the Mathlib page link titled {attrs.get('title')!r} leads to {attrs['href']}")
            else:
                errors += expected.declaration(path, esc(attrs["href"]), esc(attrs["title"]))
        if path == "index.html" and 'href="mathlib/index.html">' not in blocks:
            errors.append("index.html: the link to the Mathlib pages is not mathlib/index.html")
    for path in sorted(after - before):
        if path.endswith(".html"):
            page = (out / path).read_text(encoding="utf-8")
            errors += [error for m in REFERENCE.finditer(page) if (error := resolver.check(path, m.group()))]
            errors += expected.page(path, page)
    return errors + check_notices(out, graph, graph_dir, info, after - before, record, pull_request, advice, notes,
                                  offline, same_run, receipt, report)


def check_notices(out: Path, graph: Graph, graph_dir: Path, info: Site, added: set[str], record: Path | None,
                  pull_request: str | None, advice: list[str] | None, notes: list[str] | None = None,
                  offline: bool = False, same_run: bool = False, receipt: Path | None = None,
                  report: Path | None = None) -> list[str]:
    """The notices of OUT held to the build's receipt, exactly, in every mode. The receipt must be the one the build's
    report names by its SHA-256, and the report and the receipt must say the same of what the build decided
    (verify_report); the receipt must be of this build's inputs, well formed and consistent (verify_receipt); each
    notice it lists is in OUT byte for byte, no other file is a notice, no notice is in the search index, and each
    notice's link, refresh, canonical and script name one address. None of that reads the record's history.

    The receipt's rows are then reconciled with the record as this check reads it (reconcile). A definite contradiction,
    one that no change of evidence explains (a row this check judges from complete evidence that the receipt omits,
    lists in another state or reads otherwise, or a row the receipt lists that the record, read in full, does not
    have), fails in every mode. A difference that a change of evidence explains, what the build or this check could not
    read, is a warning on main and on a pull request that does not change the record, in ``notes``, and on one that
    changes it, or whose change cannot be told, a line of its own (NOT_CERTIFIED), as is any of its record left
    unresolved; its new rows must pass. The graph must be the checkout's HEAD's unless ``offline``; on a pull request,
    or with ``same_run``, a checkout with no commit fails too. ``advice`` gets what the base's and the head's plans
    show."""
    notes = [] if notes is None else notes
    moves = MoveRecord(graph.module, record, pull_request, strict=None if pull_request is not None else False,
                       producer=graph.atlas_commit, pin=graph.rev)
    errors = list(moves.errors)
    head = checkout_head(moves.checkout)
    foreign = foreign_graph(head, graph)
    if offline:
        compared = foreign or "the graph is taken as another commit's"
        notes.append(f"offline replay: {compared}: this check compares other inputs and certifies nothing")
    elif foreign:
        errors.append(f"{foreign}: a site is checked on its own commit's graph; an offline replay (--offline-replay, "
                      "outside CI) compares other inputs and certifies nothing")
    elif head is None and (pull_request is not None or same_run):
        errors.append(f"the checkout has no commit: whether the graph, of {graph.atlas_commit[:12]}, is its own cannot "
                      "be told, and a pull request's site, and a CI run's, is checked on its own run's graph")
    elif head is None:
        notes.append("moved index pages: the checkout has no commit: whether the graph is its own is not checked")
    notes += [f"moved index pages: {warning}" for warning in moves.warnings]
    strict = pull_request is not None and moves.strict
    if strict:
        # What cannot be established is neither a pass nor a refusal (main gives such lines alone UNRESOLVED).
        errors += [f"{NOT_CERTIFIED}{'prior record unresolved' if prior else 'unresolved'}: {reason}"
                   for prior, reason in moves.unresolved]
    elif pull_request is not None and moves.warnings:
        notes.append(f"moved index pages: the pull request does not change {MOVES}: main's rows are judged as on main, "
                     "and what they get wrong or leave unresolved is a warning")
    if advice is not None:
        advice += moves.advice(f"python scripts/build_mathlib_pages.py moves --base {pull_request} --graph GRAPH")
    hosted_modules = {module for module in set(graph.module) if (out / module_path(module)).is_file()}
    hosted = {i for i, module in enumerate(graph.module) if module in hosted_modules}
    taxonomy_bytes = TAXONOMY.read_bytes()
    taxonomy = json.loads(taxonomy_bytes)
    inputs = receipt_inputs(graph, graph_dir, info.commit, taxonomy_bytes, hosted_modules, moves.head_tree.entries,
                            head, pull_request, offline)
    expected, problems, data, raw = verify_receipt(receipt or receipt_path(out), out, graph, hosted, hosted_modules,
                                                   taxonomy, inputs)
    errors += problems
    errors += verify_report(report or report_path(out), raw, data)
    # OUT against the build's notices, byte for byte, whatever this check can read again.
    found = set()
    for path in sorted(added):
        if path.startswith(f"{SECTION}/") and path.endswith(".html"):
            page = (out / path).read_text(encoding="utf-8")
            if NOTICE in page:
                found.add(path)
                if path not in expected:
                    errors.append(f"{path}: a notice that the build's receipt does not list")
                errors += notice_problems(path, page)
    for path, page in sorted(expected.items()):
        if path not in added:
            errors.append(f"{path}: missing, a notice of the build's receipt")
        elif (out / path).read_bytes() != page:
            errors.append(f"{path}: not the notice of the build's receipt, byte for byte")
    if found and (out / SEARCH_INDEX).is_file():
        docs = json.loads((out / SEARCH_INDEX).read_text(encoding="utf-8")).get("docs", [])
        errors += [f"{SEARCH_INDEX}: {doc['location']} is a notice, which stays out of search" for doc in docs
                   if str(doc.get("location", "")).split("#")[0] in found]
    # The receipt's rows against the record as this check reads it.
    if data is not None:
        definite, variance = reconcile(data, moves, graph, hosted, hosted_modules, taxonomy)
        errors += [f"the build's receipt contradicts the record as this check reads it: {line}" for line in definite]
        if variance:
            message = ("judged again on what this check can read, the record differs from the build's receipt in ways "
                       f"that a change of evidence explains: {'; '.join(variance)}; the site is held to the receipt")
            if strict:
                errors.append(f"{NOT_CERTIFIED}unresolved: {message}")
            else:
                notes.append(f"moved index pages: {message}")
    return errors


def row_fields(row: MoveRow) -> dict:
    return {"index": row.index, "existed_at": row.existed_at, "kind": row.kind, "title": row.title,
            "modules": list(row.modules), "to": row.to}


def reconcile(data: dict, moves: MoveRecord, graph: Graph, hosted: set[int], hosted_modules: set[str],
              taxonomy: dict) -> tuple[list[str], list[str]]:
    """The receipt's rows, ``data``'s, reconciled with the rows of the record as this check reads and judges it
    (``moves``), by identity (fragment path and line): the definite contradictions, which no change of evidence
    explains, and the differences that one does. A row this check judges conclusively, in any state but unresolved,
    must be in the receipt, with the same content and state and, verified, the same witness position on main's chain;
    a row the receipt lists that this check does not see is definite when this check read the whole record and the
    receipt judged it, as the build then read the same bytes. Where either side is unresolved, what it could not read
    explains the difference: a fragment edited after its introduction is read at its introduction with main's history
    and as it is without. When the rows agree, the notices this check's own judgement gives on its own live plan must
    be the receipt's."""
    complete = not moves.unresolved
    theirs = {(item["path"], item["number"]): item for item in data["rows"]}
    ours = {(verdict.row.path, verdict.row.number): verdict for verdict in moves.verdicts}
    definite: list[str] = []
    variance: list[str] = []
    for key in sorted(set(theirs) | set(ours), key=lambda key: (os.fsencode(key[0]), key[1])):
        where, item, verdict = f"{key[0]}:{key[1]}", theirs.get(key), ours.get(key)
        if item is None:
            (variance if verdict.unresolved else definite).append(
                f"{where}, {verdict.state} here, is not in the build's receipt")
            continue
        if verdict is None:
            (definite if complete and item["state"] != "unresolved" else variance).append(
                f"{where}, {item['state']} in the build's receipt, is no row of the record as read here")
            continue
        unresolved = item["state"] == "unresolved" or verdict.unresolved
        if {name: item[name] for name in ROW_FIELDS} != row_fields(verdict.row):
            (variance if unresolved else definite).append(f"{where} reads otherwise in the build's receipt than here")
        elif item["state"] != verdict.state:
            (variance if unresolved else definite).append(
                f"{where} is {item['state']} in the build's receipt and {verdict.state} here")
        elif verdict.honoured and moves.at(verdict.row.existed_at) not in (None, item["witness_position"]):
            definite.append(f"{where}: its witness is at position {item['witness_position']} of main's chain in the "
                            f"build's receipt and at {moves.at(verdict.row.existed_at)} here")
    if not definite and not variance:
        mine = live_plan(moves.verdicts, graph, hosted, taxonomy)
        notices, _ = resolve_notices(moves, mine.routes, hosted_modules)
        if [notice_fields(notice) for _, notice in sorted(notices.items())] != [
                {key: value for key, value in item.items() if key != "sha256"} for item in data["notices"]]:
            (definite if complete else variance).append("its notices are not the ones this check's rows give")
    return definite, variance


def report_decisions(report: dict) -> dict:
    """What the build's report says the build decided, in the form receipt_decisions gives a receipt's: how many
    notices it counts and lists, how many rows it lists, each row by fragment and line with its route, target and
    state, each notice by route with its path, kind (automatic or plain), target and reason, the reservations, the
    number of modules with a page and the graph's Mathlib pin."""
    moves = report["moves"]
    kinds = {"automatic": True, "plain": False}
    return {"notices counted": report["mathlib_notices"], "notices listed": len(moves["notices"]),
            "rows listed": len(moves["rows"]), "modules with a page": report["modules"],
            "Mathlib pin": report["mathlib_rev"],
            "rows": {row["row"]: (row["index"], row["to"], row["verdict"]) for row in moves["rows"]},
            "notices": {notice["index"]: (notice["path"], kinds[notice["notice"]], notice["to"], notice["reason"])
                        for notice in moves["notices"]},
            "reservations": {kind: sorted(moves["reservations"][kind]) for kind in ("strong", "weak", "turned_away")}}


def receipt_decisions(data: dict) -> dict:
    """What a receipt says the build decided, in the form report_decisions gives the report's."""
    return {"notices counted": len(data["notices"]), "notices listed": len(data["notices"]),
            "rows listed": len(data["rows"]), "modules with a page": data["inputs"].get("hosted_modules"),
            "Mathlib pin": data["inputs"].get("graph_mathlib_rev"),
            "rows": {f"{item['path']}:{item['number']}": (item["index"], item["to"], item["state"])
                     for item in data["rows"]},
            "notices": {item["index"]: (item["path"], item["automatic"], item["target"], item["reason"])
                        for item in data["notices"]},
            "reservations": {kind: sorted(data["reservations"][kind]) for kind in ("strong", "weak", "turned_away")}}


def decision_differences(report: dict, data: dict) -> list[str]:
    """Where the build's report and its receipt, two accounts of one build, say different things it decided
    (report_decisions, receipt_decisions): no history is read, and no change of evidence explains a difference."""
    ours, theirs = report_decisions(report), receipt_decisions(data)
    lines = [f"{name}: {ours[name]!r} in the report, {theirs[name]!r} in the receipt"
             for name in ("notices counted", "notices listed", "rows listed", "modules with a page", "Mathlib pin")
             if ours[name] != theirs[name]]

    def told(value: tuple | None, names: tuple[str, ...]) -> str:
        return "absent" if value is None else ", ".join(f"{name} {item!r}" for name, item in zip(names, value))

    shapes = {"row": ("route", "target", "state"), "notice": ("path", "automatic", "target", "reason")}
    for kind, names in shapes.items():
        a, b = ours[f"{kind}s"], theirs[f"{kind}s"]
        lines += [f"the {kind} {key or 'at the root'}: {told(a.get(key), names)} in the report, "
                  f"{told(b.get(key), names)} in the receipt"
                  for key in sorted(set(a) | set(b), key=str) if a.get(key) != b.get(key)]
    lines += [f"the {kind} reservations: {ours['reservations'][kind]} in the report, "
              f"{theirs['reservations'][kind]} in the receipt" for kind in ("strong", "weak", "turned_away")
              if ours["reservations"][kind] != theirs["reservations"][kind]]
    return lines


def verify_report(path: Path, receipt: bytes | None, data: dict | None) -> list[str]:
    """Whether the receipt read, ``receipt``'s bytes, is the one the build's report at ``path`` names by its SHA-256,
    the report is of the receipt's head, base and graph, and the two say the same of what the build decided
    (decision_differences): the report is the build's own account of its notices, kept apart from the receipt (next to
    OUT, or wherever build --report put a copy), and two accounts of one build that disagree fail in every mode,
    whatever this check can read of the record's history."""
    try:
        report = json.loads(path.read_text(encoding="utf-8"))
        named, moves = report["moves"]["notice_receipt_sha256"], report["moves"]
    except (OSError, ValueError, KeyError, TypeError) as error:
        return [f"{path}: the build's report, which names the receipt of its notices by its SHA-256, cannot be read "
                f"({error!r}): build writes it next to OUT, and check --report takes another copy of it"]
    if receipt is None:
        return []
    errors = []
    found = hashlib.sha256(receipt).hexdigest()
    if named != found:
        errors.append(f"{path}: the receipt of the notices is not the one the build's report names: its SHA-256 is "
                      f"{found}, the report's {named!r}")
    if data is not None:
        given = data["inputs"]
        for name, value in (("head", moves.get("head")), ("base", moves.get("base")),
                            ("graph_producer", report.get("atlas_commit"))):
            if given.get(name) != value:
                errors.append(f"{path}: the build's report is of {name} {value!r}, its receipt of {given.get(name)!r}")
        try:
            differences = decision_differences(report, data)
        except (KeyError, TypeError, AttributeError) as error:
            errors.append(f"{path}: the build's report cannot be read as an account of what the build decided "
                          f"({error!r})")
        else:
            errors += [f"{path}: the build's report and its receipt disagree, which no change of evidence explains: "
                       f"{line}" for line in differences]
    return errors


def verify_receipt(path: Path, out: Path, graph: Graph, hosted: set[int], hosted_modules: set[str], taxonomy: dict,
                   inputs: dict) -> tuple[dict[str, bytes], list[str], dict | None, bytes | None]:
    """The notice pages OUT must hold, by site path, as bytes, from the build's receipt at ``path``; what is wrong with
    the receipt; the receipt; and its bytes. It must be well formed (receipt_shape) before anything in it is used, and
    of this build's inputs (``inputs``); and consistent: the live plan made again from its verified and weak rows
    (live_plan) has its reservations and index routes, every index page of that plan is in OUT and no notice, and the
    notices its verified rows give on that plan (resolve) are its notices, each page's SHA-256 its page's. Consistency
    does not make its rows the build's admitted rows: reconcile holds them to the record. A receipt that cannot be read
    gives no notice, and every notice in OUT is then refused."""
    try:
        raw = path.read_bytes()
        data = json.loads(raw.decode("utf-8"))
        problem = receipt_shape(data)
        if problem:
            raise ValueError(problem)
    except (OSError, ValueError) as error:
        return {}, [f"{path}: the build's receipt of its notices cannot be read ({error}): build and check run on one "
                    "OUT, and the receipt the build writes next to it is what the check holds OUT to"], None, None
    verdicts, positions = receipt_verdicts(data)
    listed = [(item, Notice(item["index"], item["kind"], item["automatic"], item["target"], item["title"],
                            item["reason"])) for item in data["notices"]]
    errors = []
    for name in sorted(set(inputs) | set(data["inputs"])):
        if data["inputs"].get(name) != inputs.get(name):
            errors.append(f"{path}: not this build's receipt: its {name} is {data['inputs'].get(name)!r}, here "
                          f"{inputs.get(name)!r}")
    live = live_plan(verdicts, graph, hosted, taxonomy)
    reservations = {"strong": sorted(live.reserved - live.admitted), "weak": sorted(live.admitted),
                    "turned_away": sorted(live.turned_away)}
    if data["reservations"] != reservations:
        errors.append(f"{path}: its reservations are not what its rows give: {data['reservations']} against "
                      f"{reservations}")
    if data["plan"] != {"index_routes": len(live.routes), "routes_sha256": plan_digest(live.routes)}:
        errors.append(f"{path}: its live plan is not the one its rows give")
    for route in sorted(live.routes):
        page = out / route_path(route)
        if not page.is_file() or NOTICE in page.read_text(encoding="utf-8"):
            errors.append(f"{route_path(route)}: an index page of the live plan, missing or a notice")
    given, _ = resolve(verdicts, positions.get, live.routes, hosted_modules)
    if [notice_fields(notice) for _, notice in sorted(given.items())] != [notice_fields(n) for _, n in listed]:
        errors.append(f"{path}: its notices are not the ones its verified rows give on its live plan")
    expected = {}
    for item, notice in listed:
        page = notice_bytes(notice)
        if hashlib.sha256(page).hexdigest() != item["sha256"]:
            errors.append(f"{path}: the notice at {notice.index or 'the root'} is not the page it names")
        if notice.index in live.routes:
            errors.append(f"{route_path(notice.index)}: a notice where the live plan has a page")
        expected[route_path(notice.index)] = page
    return expected, errors, data, raw


ROW_LINK = re.compile(r'<a class="bp-ref bp-ref-mathlib" href="([^"]*)">([^<]*)</a>')
CREDIT_LINK = re.compile(r'<a href="([^"]*)" data-ml="c"><code>([^<]*)</code></a>')
BLOCK = re.compile(r'<div class="ml-decl" id="([^"]*)">')
USES = re.compile(r'<p class="ml-(?:uses|used)">(.*?)</p>', re.DOTALL)
ATLAS_LINKS = re.compile(r'<p class="ml-(?:atlas|credit)">(.*?)</p>', re.DOTALL)
DOC_LINK = re.compile(r'<code><a href="([^"]*)">([^<]*)</a></code>')
LINK = re.compile(r'<a href="([^"]*)">([^<]*)</a>')


class Expected:
    """Where `build` links a declaration from a page, by the built site itself: to its block on its module's page
    when that page has it, else to its pinned source line; and where an ATLAS article is published."""

    def __init__(self, out: Path, site: Site, graph: Graph):
        self.graph = graph
        self.hosted: set[str] = set()
        for module in sorted(set(graph.module)):
            page = out / module_path(module)
            if page.is_file():
                found = {html.unescape(x) for x in BLOCK.findall(page.read_text(encoding="utf-8"))}
                self.hosted.update(n for n in found if n in graph.index and graph.module[graph.index[n]] == module)
        self.articles = {(a.path, a.anchor) for a in site.articles.values()}

    def link(self, name: str, here: str) -> str:
        i = self.graph.index[name]
        if name not in self.hosted:
            return self.graph.source(i)
        page, anchor = module_path(self.graph.module[i]), "#" + fragment(name)
        return anchor if page == here else relative(page, here) + anchor

    def declaration(self, here: str, raw: str, text: str) -> list[str]:
        """A link written `<a href="raw">text</a>` to the declaration named `text`."""
        name, href = html.unescape(text), html.unescape(raw)
        if name not in self.graph.index or href != self.link(name, here):
            return [f"{here}: the link to {name} leads to {href}"]
        return []

    def page(self, here: str, page: str) -> list[str]:
        """The links a Mathlib page writes to declarations and to ATLAS articles."""
        errors = []
        marks = list(BLOCK.finditer(page))
        for n, mark in enumerate(marks):
            block = page[mark.start(): marks[n + 1].start() if n + 1 < len(marks) else len(page)]
            name = html.unescape(mark.group(1))
            if name not in self.hosted or module_path(self.graph.module[self.graph.index[name]]) != here:
                errors.append(f"{here}: the block of {name} is not on its module's page")
            for uses in USES.finditer(block):
                for m in LINK.finditer(uses.group(1)):
                    errors += self.declaration(here, m.group(1), m.group(2))
            errors += [e for m in DOC_LINK.finditer(block) for e in self.declaration(here, m.group(1), m.group(2))]
            for paragraph in ATLAS_LINKS.finditer(block):
                for m in LINK.finditer(paragraph.group(1)):
                    target = urlsplit(html.unescape(m.group(1)))
                    route = (posixpath.normpath(posixpath.join(posixpath.dirname(here), target.path)), target.fragment)
                    if route not in self.articles:
                        errors.append(f"{here}: {m.group(1)} is not a published ATLAS article")
        return errors


REFERENCE = re.compile(r'<(?:a|link|script|img)\s[^>]*?(?:href|src)="[^"]*"[^>]*>')
REFERENCE_VALUE = re.compile(r'\s(?:href|src)="([^"]*)"')
IDS = re.compile(r'\sid="([^"]*)"')


class Resolver:
    """Whether a relative reference of a page of the built site names a file and, with a fragment, an id in it."""

    def __init__(self, out: Path):
        self.out = out
        self.ids: dict[str, set[str]] = {}
        self.exists: dict[str, bool] = {}

    def check(self, path: str, tag: str) -> str | None:
        href = html.unescape(REFERENCE_VALUE.search(tag).group(1))
        target = urlsplit(href)
        if target.scheme or target.netloc:
            return None
        file = posixpath.normpath(posixpath.join(posixpath.dirname(path), target.path)) if target.path else path
        if file not in self.exists:
            self.exists[file] = not file.startswith("../") and (self.out / file).is_file()
        if not self.exists[file]:
            return f"{path}: {href} names no file"
        if target.fragment and file.endswith(".html"):
            if file not in self.ids:
                self.ids[file] = {html.unescape(x) for x in IDS.findall((self.out / file).read_text(encoding="utf-8"))}
            if decoded(target.fragment) not in self.ids[file]:
                return f"{path}: {href} names no anchor"
        return None


# ---------------------------------------------------------------------------------------------------------------


def inventory(args: argparse.Namespace) -> tuple[list[str], str, GraphInputs | None]:
    """The run's modules for moves and check-moves: those of a mathlib-graph artifact, a directory or its ZIP, or of a
    list; a description of them; and the graph."""
    if args.graph is not None:
        graph = read_graph_inputs(args.graph)
        return graph.modules, (f"the {len(graph.modules):,} modules with a node of {args.graph} (Mathlib "
                               f"{graph.versions.get('mathlib_rev', '?')}, ATLAS "
                               f"{graph.versions.get('atlas_commit', '?')})"), graph
    modules = sorted({line.strip() for line in args.modules.read_text(encoding="utf-8").splitlines() if line.strip()})
    return modules, f"the {len(modules):,} modules listed in {args.modules}", None


def checkout_problem() -> str | None:
    """Why the writer would not write in the checkout it is run from: that checkout is the Git top level of the current
    folder, and the script run is its own scripts/build_mathlib_pages.py, as card_moves.py's helpers require."""
    invoked = Path(__file__).absolute()
    found = git_run(Path.cwd(), "rev-parse", "--show-toplevel")
    if found.returncode != 0:
        return "the writer writes in the checkout it is run from, and the current folder is in no Git checkout"
    top = Path(os.path.realpath(found.stdout.decode().strip()))
    if ((invoked.parent.name, invoked.name) != ("scripts", "build_mathlib_pages.py")
            or Path(os.path.realpath(invoked.parent.parent)) != top or Path(os.path.realpath(RECORD_ROOT)) != top):
        return f"{invoked} is not the scripts/build_mathlib_pages.py of the checkout it is run from, {top}"
    return None


def moves_command(args: argparse.Namespace) -> int:
    """Propose rows for the index routes that vanish between a commit and the checkout (--base), or across a commit of
    main (--at, from its first parent), on the run's modules; with --write, put them in a new fragment. Proposals are
    advisory: the rows are judged by check-moves and by the pull request's check."""
    modules, source, _ = inventory(args)
    record = MoveRecord(modules, base=args.base)
    for warning in record.errors + record.warnings:
        print(f"warning: {warning}", file=sys.stderr)
    history = record.main
    if history.problem:
        print(f"error: {history.problem}", file=sys.stderr)
        return 1
    if args.at is not None:
        commit, parent = history.commit(args.at), history.commit(f"{args.at}^1")
        if commit is None or parent is None or record.at(commit) is None:
            print(f"error: {args.at} is no commit of main's first-parent chain since {PAGES_SINCE[:12]} with a parent",
                  file=sys.stderr)
            return 1
        before = record.plan(record.snapshot(parent), record.reserved_at(record.at(parent)))
        after = record.plan(record.snapshot(commit), record.reserved_at(record.at(commit)))
        recorded = {v.row.index for v in record.verdicts if v.position is not None and v.position <= record.at(commit)}
    else:
        parent = history.tip
        before = record.plan(record.snapshot(parent), record.reserved_on_main)
        after = record.plan(record.head, record.reserved)
        recorded = {verdict.row.index for verdict in record.verdicts}
    for plan in (before, after):
        if isinstance(plan, str):
            print(f"error: {plan}", file=sys.stderr)
            return 1
    print(f"# Proposals (advisory): index routes of {parent[:12]} that {args.at[:12] if args.at else 'the checkout'} "
          f"lacks, on {source}", file=sys.stderr)
    rows = propose(before, after, record.module_set, parent, recorded)
    for row in rows:
        print(json.dumps(row, ensure_ascii=False))
    if args.write is None:
        return 0
    if problem := checkout_problem():
        print(f"error: {problem}", file=sys.stderr)
        return 1
    try:
        now = None if args.now is None else datetime.strptime(args.now, STAMP).replace(tzinfo=timezone.utc)
    except ValueError:
        print(f"error: --now {args.now} is no UTC time written YYYYMMDDTHHMMSSZ", file=sys.stderr)
        return 2
    status, message = write_moves(RECORD_ROOT, args.write, rows, args.base or "origin/main", now)
    print(message if status == 0 else f"error: {message}", file=sys.stderr if status else sys.stdout)
    return status


def check_moves_command(args: argparse.Namespace) -> int:
    """The pull request's check of its new rows, run by their author on the head commit, whose tree alone is read: the
    receipt a pull request that changes the record carries when its site build, whose Mathlib pages job judges the new
    rows against the base, did not run.

    With --graph, a verification of record: the graph is node-bearing, its producer commit is read and is the head or a
    commit of main's first-parent chain, its Mathlib pin is the one that commit's manifest pins, and its universe
    inputs are the head's; the base is a strict ancestor of the head, the head adds at least one row, and this script
    is the head's own. The receipt names the full head and base, the new fragments by blob and row count, and the
    graph by its digests and its sorted modules' count and digest, for reviewers to compare with the pull request and
    with the CI artifact. Main's rows are judged as on main: one that is refused or stored is a warning. Exit 0 when it
    certifies that every new row is verified; 1 when a new row is refused, the change has another error, or something
    established makes certifying impossible; 4 when what the judgement needs cannot be established here (main's record
    or a row of it, a reservation, a witness, the base, which fragments are new, main's history down to PAGES_SINCE),
    which is neither a pass nor a refusal. With --modules, the same judgement on a module list, which establishes no
    graph: advisory, exit 3."""
    found = git_run(RECORD_ROOT, "rev-parse", "--verify", "--quiet", "HEAD^{commit}")
    if found.returncode != 0:
        print("error: the checkout has no commit to judge", file=sys.stderr)
        return REFUSED
    head = found.stdout.decode().strip()
    try:
        modules, source, graph = inventory(args)
    except (OSError, KeyError, ValueError, zipfile.BadZipFile) as error:
        print(f"not certified: {args.graph or args.modules} cannot be read as a module inventory: {error}")
        print("result: not certified")
        return REFUSED
    advisory = graph is None
    producer = None if advisory else str(graph.versions.get("atlas_commit") or "")
    pin = None if advisory else str(graph.versions.get("mathlib_rev") or "")
    record = MoveRecord(modules, base=args.base, strict=True, head=head, producer=producer, pin=pin)
    history = record.main
    base = history.tip
    # What is established and refuses (exit 1), and what cannot be established here (exit 4, unless something
    # refuses): what cannot be read is never taken for what it would have shown.
    blocking: list[str] = []
    unknown: list[str] = []
    if history.problem:
        unknown.append(history.problem)
    elif base == head:
        blocking.append("the base is the head: a receipt certifies what a head adds to its base")
    else:
        ancestor = history.is_ancestor(base, head)
        if ancestor is None:
            unknown.append(f"whether the base {base[:12]} is an ancestor of the head cannot be read here")
        elif not ancestor:
            blocking.append(f"the base {base[:12]} is not an ancestor of the head: rebase on it, or give the merge "
                            "base")
    # The judgement is this script's, and the join and the fragments' rules are those of the scripts it imports.
    for path in (PLANNER, "scripts/card_moves.py", "scripts/extract_mathlib_graph.py",
                 "scripts/extract_v2_lean_dependencies.py"):
        try:
            theirs = record.main.read(head, path)
        except Unavailable as error:
            unknown.append(f"the head's {path} cannot be read here ({error})")
            continue
        try:
            ours = (Path(__file__).resolve().parent / Path(path).name).read_bytes()
        except OSError as error:
            unknown.append(f"the {path} run cannot be read here ({error})")
            continue
        if theirs != ours:
            blocking.append(f"the {path} run is not the head's: run the head's own scripts, unchanged")
    new = [verdict for verdict in record.verdicts if verdict.new]
    if not record.fresh_known:
        # Main's record could not be read: what the head adds is unknown, not nothing (the record says why).
        pass
    elif not record.fresh:
        blocking.append("the head adds no fragment to its base: there is nothing to certify")
    elif not new:
        blocking.append("the head's new fragments hold no row: there is nothing to certify")
    if not advisory:
        if not graph.modules:
            blocking.append("the graph has no node")
        if record.universe is None:
            # Unread for want of budget is unknown, never a refusal.
            (unknown if history.exhausted else blocking).append(record.universe_problem or
                                                                "the graph's universe is unknown")
        else:
            # The producer as run_universe established it: never looked up again, so that a budget spent since cannot
            # make it look off main's chain.
            made = record.producer_commit
            if made != head and history.chain_problem():
                unknown.append(f"whether the graph's producer {producer[:12]} is on main's first-parent chain cannot "
                               f"be established ({history.chain_problem()})")
            elif made != head and history.at(made) is None:
                blocking.append(f"the graph's producer {producer[:12]} is neither the head nor a commit of main's "
                                f"first-parent chain from {PAGES_SINCE[:12]}")
            if record.head.problem:
                # Unreadable here is unknown, never a mismatch.
                unknown.append(f"the head's planner, taxonomy or universe inputs cannot all be read here "
                               f"({record.head.problem})")
            elif record.head.universe is None:
                blocking.append("the head lacks a universe input, or its manifest pins no Mathlib: its universe is "
                                "unknown")
            elif record.head.universe != record.universe:
                blocking.append(f"the graph's producer {producer[:12]} has other universe inputs than the head "
                                f"({differences(record.universe, record.head.universe)}): the graph cannot stand for "
                                "the head's plans")
    admission = record.admission()
    live = admission.routes
    notices, _ = record.notices(live, record.module_set)
    print("check-moves receipt: "
          + ("ADVISORY, NOT A VERIFICATION OF RECORD" if advisory else "verification of record"))
    print(f"head: {head} (its commit tree is judged; the working tree is not read)")
    print(f"base: {base or args.base}")
    if advisory:
        print(f"modules: {source}, sorted list sha256 {module_digest(modules)}: a list establishes no graph")
    else:
        made = record.producer_commit
        where = ("the head" if made == head else f"main's first-parent chain, position {history.at(made)}"
                 if made and history.at(made) is not None else "unknown")
        print(f"graph: {graph.source}" + (f", a ZIP of sha256 {graph.zip_sha256}" if graph.zip_sha256 else
                                           ", a directory"))
        print(f"  producer: ATLAS {producer or '(none)'} ({where})")
        print(f"  Mathlib pin: {pin or '(none)'}")
        print(f"  stats.json sha256: {graph.stats_sha256}")
        print(f"  nodes.jsonl.gz sha256: {graph.nodes_sha256}")
        print(f"  modules with a node: {len(graph.modules):,}, sorted list sha256 {graph.modules_sha256}")
        print("  identity: compare these digests with those of the CI artifact the graph comes from")
    rows_by_file = collections.Counter(verdict.row.path for verdict in new)
    if record.fresh_known:
        print(f"new fragments: {len(record.fresh)}, {count(len(new), 'row')}")
    else:
        print(f"new fragments: unknown, as main's record at the base cannot be read; the head's fragments hold "
              f"{count(len(new), 'row')}")
    for path, data in record.fresh:
        print(f"  {path}: blob {blob_id(data, history.form)}, sha256 {hashlib.sha256(data).hexdigest()}, "
              f"{count(rows_by_file[path], 'row')}")
    for verdict in new:
        state = verdict.state if verdict.honoured else f"{verdict.state} ({verdict.reason})"
        print(f"row {verdict.row.where}: {verdict.row.index} -> {verdict.row.to}: {state}; its route at the head "
              f"shows: {MoveRecord.notice_label(verdict.row.index, notices, live)}")
    for line in record.advice(f"python scripts/build_mathlib_pages.py moves --base {base} --graph GRAPH"):
        print(line)
    for warning in record.warnings + admission.warnings:
        print(f"warning: {warning}")
    for error in record.errors:
        print(f"error: {error}")
    for prior, reason in record.unresolved:
        print(f"not certified: {'prior record unresolved' if prior else 'unresolved'}: {reason}")
    passing = sum(1 for verdict in new if verdict.honoured)
    if advisory:
        print(f"result: advisory, not a verification of record: {passing} of {count(len(new), 'new row')} pass on "
              "this list" + "".join(f"; and {reason}" for reason in blocking + unknown))
        return ADVISORY
    for reason in blocking:
        print(f"not certified: {reason}")
    if blocking:
        print("result: not certified")
        return REFUSED
    if record.errors:
        # Each new row refused is an error of its own; any other error is the change's, beyond its rows.
        refused = [verdict for verdict in new if verdict.state == "refused"]
        others = [error for error in record.errors if error not in {f"{v.row.where}: {v.reason}" for v in refused}]
        parts = [f"{len(refused)} of {count(len(new), 'new row')} do not pass"] if refused else []
        parts += [f"{count(len(others), 'error')} beyond the new rows"] if others else []
        print(f"result: refused: {'; '.join(parts)}")
        return REFUSED
    for reason in unknown:
        print(f"not certified: unresolved: {reason}")
    if record.unresolved or unknown:
        # Unknown is neither a pass nor a refusal: rerun where the whole record can be read.
        print("result: not certified: " + ("prior record unresolved" if record.prior_unresolved else
                                           "the new rows are unresolved" if record.unresolved else
                                           "what the receipt needs cannot be established here"))
        return UNRESOLVED
    print(f"result: certified: every one of the {count(len(new), 'new row')} passes")
    return CERTIFIED


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    b = commands.add_parser("build", help="write the site with its Mathlib pages")
    b.add_argument("--report", type=Path, help="also write the build report (JSON) here; build writes it next to OUT")
    b.add_argument("--strict-links", action="store_true",
                   help="fail when a Mathlib source link does not match its title")
    b.add_argument("--mkdocs", default=f"{sys.executable} -m mkdocs", help="the MkDocs command")
    c = commands.add_parser("check", help="check a site that build wrote")
    c.add_argument("--report", type=Path,
                   help="the build's report, which names the receipt of OUT's notices (default: next to OUT)")
    for command in (b, c):
        command.add_argument("--offline-replay", action="store_true",
                             help="take a graph of another commit than the checkout's, outside CI: certifies nothing")
        command.add_argument("site", type=Path, help="the built site")
        command.add_argument("graph", type=Path, help="the mathlib-graph artifact of the same revision")
        command.add_argument("out", type=Path, help="the site with its Mathlib pages")
    m = commands.add_parser("moves", help="propose rows for the index routes a change removes (advisory)")
    where = m.add_mutually_exclusive_group(required=True)
    where.add_argument("--base", help="a commit of main: the routes it has that the checkout lacks")
    where.add_argument("--at", help="a commit of main: the routes its first parent has that it lacks")
    m.add_argument("--write", metavar="SLUG", help="write the rows to a new fragment of scripts/mathlib-moves.d")
    m.add_argument("--now", metavar="YYYYMMDDTHHMMSSZ", help="the UTC time the writer takes for now (for tests)")
    k = commands.add_parser("check-moves", help="judge the head commit's new rows as a pull request's check does")
    k.add_argument("--base", required=True, help="the pull request's base, a commit of main")
    for command in (m, k):
        given = command.add_mutually_exclusive_group(required=True)
        given.add_argument("--graph", type=Path,
                           help="a mathlib-graph artifact, a directory or the ZIP CI serves (certifying)")
        given.add_argument("--modules", type=Path, help="a list of modules, one a line (advisory)")
    args = parser.parse_args(argv)
    if args.command == "moves":
        return moves_command(args)
    if args.command == "check-moves":
        return check_moves_command(args)
    pull_request, problem = pull_request_base()
    offline = args.offline_replay
    if offline and os.environ.get("GITHUB_ACTIONS") == "true":
        print("error: --offline-replay compares other inputs and certifies nothing: it is not for CI", file=sys.stderr)
        return USAGE
    if args.command == "build":
        report = build(args.site, args.graph, args.out, args.mkdocs.split(), pull_request=pull_request,
                       offline=offline)
        text = report_text(report)
        if args.report:
            args.report.write_text(text, encoding="utf-8")
        print(text, end="")
        for problem_found in report["problems"]:
            print(f"warning: {problem_found}", file=sys.stderr)
        # The record never fails the build: the check fails on what a pull request's new rows get wrong.
        for warning in ([problem] if problem else []) + report["moves"]["errors"] + report["moves"]["warnings"]:
            print(f"warning: moved index pages: {warning}", file=sys.stderr)
        return 1 if args.strict_links and report["problems"] else 0
    advice: list[str] = []
    notes: list[str] = []
    # A pull request whose base cannot be read cannot tell whether it changes the record: not certified, never
    # unrelated.
    unknown = [f"{NOT_CERTIFIED}unresolved: {problem}: whether the pull request changes {MOVES} cannot be told"
               ] if problem else []
    errors = unknown + check(args.site, args.graph, args.out, pull_request=pull_request, advice=advice, notes=notes,
                             offline=offline, same_run=os.environ.get("GITHUB_ACTIONS") == "true", report=args.report)
    for line in advice:
        print(line)
    for note in notes:
        print(f"warning: {note}", file=sys.stderr)
    for error in errors[:200]:
        print(error, file=sys.stderr)
    if errors:
        print(f"{len(errors):,} problems", file=sys.stderr)
        # A pull request whose record alone is unresolved is neither passed nor refused.
        return UNRESOLVED if all(error.startswith(NOT_CERTIFIED) for error in errors) else REFUSED
    print("Every page of the site is unchanged apart from its Mathlib links and additions, and every link resolves.")
    if offline:
        print("offline replay: the graph need not be this checkout's own; this check certifies nothing (exit 3)")
        return ADVISORY
    return 0


if __name__ == "__main__":
    sys.exit(main())
