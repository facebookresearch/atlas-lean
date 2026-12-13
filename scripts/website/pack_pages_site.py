#!/usr/bin/env python3
"""The GitHub Pages copy of the site, with its pages, the map's and explorer's data, the catalog and publication.json
stored gzipped.

    python scripts/website/pack_pages_site.py pack SITE OUT
    python scripts/website/pack_pages_site.py check SITE OUT

GitHub Pages publishes sites of up to 1 GB. It compresses the files it sends but counts the files it stores, and it
serves a stored `.gz` file as `application/gzip`, without `Content-Encoding`, so a browser does not inflate it by
itself. `pack` copies a built site, the wiki job's or the full site of scripts/website/build_mathlib_pages.py, to OUT and stores
each page under `mathlib/`, `roadmap/` and `wiki/` gzipped, in a bundle of its folder, `packed-N.bin`: the folder's
pages one gzip member after another, in the order of their paths, a new bundle starting where the next page would take
the bundle past 1 MiB. At the page's address it writes a small page that names the page's bundle, where its member
starts, its length and its last 8 bytes, the gzip trailer that holds the page's CRC-32 and length. The Pages archive
carries each file with a 512-byte header and pads it to a whole block, so one bundle a folder instead of one stored file
a page saves both on every page. The small page loads scripts/website/pages_packing.js, which OUT serves as
`javascripts/pages-packing.js`: the script fetches the page's member, asking for its bytes alone by range and cutting it
from the whole bundle if the server sends that, checks that it is a gzip member with that trailer, inflates it with
`DecompressionStream` and opens it in place of the small page. A small page cached from an earlier copy may name another
place than the bundle now has, or a bundle cached from an earlier copy may hold another member there; the script then
fetches the small page and its member again, past the cache, so that it never opens another page. Pages load the script
as `pages-packing.js?v=4` (LOADER_VERSION). The explorer and the project map fetch the pages they show, and their data;
the script answers their fetch of a stored file with the inflated file, so the other pages that run either load it too,
at the start of their head. The map's data under `dependencies/map/data/`, but its `index.json`, and the explorer's
scope and chapter data under `dependencies/scopes/` and `dependencies/chapters/` are stored as `FILE.gz` alone, since
only the map and the explorer read them, by fetch. Each `data_url` of `dependencies/index.json`, the catalog, that names
a stored file gets `.gz`, the address of its stored copy, and `dependencies/wiki-links.json`, bound to the catalog by
its SHA-256 in `index_sha256`, names the SHA-256 of the catalog so changed. The catalog so changed is stored as
`dependencies/index.json.gz`, with which the script also answers the explorer's fetch of `dependencies/index.json`; its
own address holds only a short note that names its stored copy, and each link of a page to the catalog, the download of
the explorer's data, names `dependencies/index.json.gz` instead. `publication.json`, Autoform's manifest of the render,
which nothing in the site reads, is stored as `publication.json.gz` alone too: its public address at the site's root
changes from `publication.json` to `publication.json.gz`. The book's redirect pages at its old addresses under
`roadmap/`, one for every page of the book, which publishes under `wiki/`, are left out: GitHub Pages serves the site's
404 page at an address the copy lacks, and that page (website/theme/404.html) sends an address under `roadmap/` on to
the same path under `wiki/`. Every other file is copied unchanged.

`check` verifies OUT against SITE: every file of SITE but the redirect pages it leaves out comes back from OUT byte
for byte, as its copy, by inflating its
stored copy or its member of its folder's bundle, by removing the script tag `pack` added or by undoing those changes to
the catalog, to `dependencies/wiki-links.json` and to the links to the catalog, each small page is the one `pack` writes
and names its page's member where `pack` puts it, with its trailer, each member is exactly the one `pack` writes and
inflates to the page, each bundle holds its members and nothing else, each stored data file and `publication.json` have
no plain copy, the catalog's address holds the note and nothing else, every `data_url` that names a stored data file
names its stored copy, no page of the copy links to, preloads or loads a file stored as `FILE.gz`, whose address holds
nothing or the note, and OUT has no other file. docs/infra/website.md describes the GitHub Pages copy. Nothing this script
writes is committed.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import html
import json
import os
import posixpath
import re
import shutil
import sys
import zlib
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[2]
LOADER = ROOT / "scripts" / "website" / "pages_packing.js"
LOADER_PATH = "javascripts/pages-packing.js"
# The query of the loader's address in the pages that load it: the small pages and the pages that run the explorer or
# the map. Bump it whenever the small page's format or the files the loader answers with change, so that a browser
# never runs a cached older loader on a new copy (v=4: the book's pages stored under wiki/); the loader finds the site's
# root from its own address, which ignores the query.
LOADER_VERSION = "?v=4"
# The pages stored gzipped; scripts/website/pages_packing.js applies the same rule to the explorer's fetches. The book
# publishes under wiki/, and roadmap/ keeps the card hook's notices at the addresses the card move ledger retired.
PACKED = ("mathlib/", "roadmap/", "wiki/")
# The book's old addresses. AutoformBot publishes the book under BOOK, and at the old address under OLD_BOOK of each
# page it publishes writes a bare page that sends its readers on to the page, naming it by its canonical link
# (graph_pages.write_moved). The copy leaves those pages out (left_out): each costs a header and a padded block of the
# Pages archive, and the book has one for every page. GitHub Pages serves the site's 404 page at an address the copy
# lacks, and website/theme/404.html sends an address under OLD_BOOK on to the same path under BOOK, with its query and
# fragment. A page under OLD_BOOK larger than REDIRECT_LIMIT is not one of them, and is not read to see.
BOOK, OLD_BOOK = "wiki/", "roadmap/"
CANONICAL = re.compile(rb'<link rel="canonical" href="([^"]*)">')
REDIRECT_LIMIT = 4096
# The bundles of a folder's stored pages, numbered from 0, and the size past which the next page starts a new one: a
# browser that cannot ask for a page's bytes by range fetches its whole bundle, which this bounds.
BUNDLE = "packed-{}.bin"
BUNDLE_NAME = re.compile(r"packed-(0|[1-9][0-9]*)\.bin")
BUNDLE_LIMIT = 1 << 20
# Where a small page says its page is stored: the bundle's name, the start of the page's member in it, its length and
# its last 8 bytes in hexadecimal, the gzip trailer (the page's CRC-32 and length), by which the loader knows it.
PLACE = re.compile(rb' data-packed="(packed-(?:0|[1-9][0-9]*)\.bin),(0|[1-9][0-9]*),([1-9][0-9]*),([0-9a-f]{16})"')
# The data of the project map and of the explorer, stored gzipped with nothing at its address: only the map and the
# explorer read it, by fetch, and scripts/website/pages_packing.js applies the same rule to those fetches. The map's index.json
# stays as built, since the pages that run the explorer preload it with a link. So does every other data file, but for
# the catalog and the wiki layer's digest of it, and Autoform's manifest, below: tasks.json is read outside the site;
# and the theme's bundle reads search/search_index.json with XMLHttpRequest, which the script does not wrap, and posts
# it to its search worker.
MAP_DATA = "dependencies/map/data/"
DATA = (MAP_DATA, "dependencies/scopes/", "dependencies/chapters/")
MAP_INDEX = MAP_DATA + "index.json"
# Autoform's manifest of the render, which lists the site's files with their hashes: stored as MANIFEST.gz with nothing
# at its address, as the data above is, since nothing in the site reads it. No page fetches it either, so it is outside
# the rules of scripts/website/pages_packing.js. Its public address is publication.json.gz; the blueprint-site and
# blueprint-site-full artifacts keep publication.json as built.
MANIFEST = "publication.json"
# The catalog's entries name the explorer's data by data_url, which the copy points at FILE.gz. The wiki layer names the
# catalog's SHA-256 in index_sha256, and the explorer hides the layer unless it is that of the catalog it fetched,
# hashing the bytes of the answer to its fetch, which scripts/website/pages_packing.js inflates from the catalog's
# stored copy: so the layer names the SHA-256 of the copy's catalog, as stored gzipped. The catalog, which
# docs/contributing/picking-work.md publishes, is stored as CATALOG.gz, and its address holds CATALOG_NOTE, a short note
# naming its stored copy, rather than the whole file or nothing: a reader or a tool that asks for the old address learns
# where the catalog is, and an older loader's explorer, which fetches the address itself, finds no catalog and says so
# rather than read another file. The pages link to the catalog for download; the copy's pages link to CATALOG.gz instead
# (pages_links).
CATALOG = "dependencies/index.json"
CATALOG_NOTE = (b'{"stored_as": "index.json.gz", "note": "The catalog is published gzipped at '
                b'dependencies/index.json.gz; download it and gunzip it."}\n')
WIKI_LINKS = "dependencies/wiki-links.json"
# A data_url of the catalog, with its value up to any query or fragment, and the wiki layer's digest of the catalog.
DATA_URL = re.compile(rb'("data_url"\s*:\s*")((?:[^"\\?#]|\\.)*)')
INDEX_SHA256 = re.compile(rb'("index_sha256"\s*:\s*")([0-9a-f]{64})"')
# What comes before the quoted value of an attribute that a browser follows or loads: a link, a preload, a script.
LINK = re.compile(rb"\s(?:href|src)\s*=\s*$", re.IGNORECASE)
HEAD = b"<head>"
# The scripts of the explorer and of the project map, which fetch the pages they show and the map's data.
EXPLORER = re.compile(rb'<script\b[^>]*\ssrc="[^"]*\bjavascripts/(?:blueprint-dag|project-map)\.js"')
TITLE = re.compile(rb"<title>(.*?)</title>", re.S)


def is_packed(path: str) -> bool:
    return path.startswith(PACKED) and path.endswith(".html")


def left_out(site: Path, files: list[str]) -> set[str]:
    """The book's redirect pages at its old addresses, which the copy leaves out: each page under OLD_BOOK, of at most
    REDIRECT_LIMIT bytes, whose canonical link names the file at the same path under BOOK, which the site has."""
    present = set(files)
    found = set()
    for path in files:
        if not (path.startswith(OLD_BOOK) and path.endswith(".html")) or (site / path).stat().st_size > REDIRECT_LIMIT:
            continue
        canonical = CANONICAL.search((site / path).read_bytes())
        if canonical is None:
            continue
        target = site_path(path, urlsplit(html.unescape(canonical.group(1).decode("utf-8", "replace"))))
        if target == BOOK + path[len(OLD_BOOK):] and target in present:
            found.add(path)
    return found


def listed(names) -> str:
    """`a`, `a and b` or `a, b and c`."""
    names = list(names)
    return names[0] if len(names) == 1 else f"{', '.join(names[:-1])} and {names[-1]}"


def is_data(path: str) -> bool:
    return path.startswith(DATA) and path.endswith(".json") and path != MAP_INDEX


def is_fetched(path: str) -> bool:
    """Whether the copy stores the site's file at `path` gzipped, as `path.gz`, for the map or the explorer to fetch:
    their data, and the catalog. scripts/website/pages_packing.js answers a fetch of it, at that address or at
    `path.gz`, with the inflated file."""
    return is_data(path) or path == CATALOG


def is_stored(path: str) -> bool:
    """Whether the copy stores the site's file at `path` as `path.gz`: the data of the map and the explorer, Autoform's
    manifest and the catalog. Only the catalog's address holds anything then, a note."""
    return is_data(path) or path in (MANIFEST, CATALOG)


def at_address(path: str) -> str:
    """What the copy keeps at the address of the file at `path`, stored as `path.gz`."""
    return "only a note at its address" if path == CATALOG else "nothing at its address"


def site_path(path: str, address) -> str | None:
    """The file of the site that *address*, split by urlsplit, names from the page at `path`, as a relative path; None
    for an address outside the site."""
    if address.scheme or address.netloc:
        return None
    name = unquote(address.path)
    if not name.startswith("/"):
        name = posixpath.join(posixpath.dirname(path), name)
    return posixpath.normpath(name).lstrip("/")


def quoted_links(path: str, page: bytes):
    """The quoted values of an href or src around `.json` in the page at `path`, that a browser follows or loads: each
    one's start and end in the page, its address, split by urlsplit, and the file of the site it names, None for none,
    in the order of the page. The page is searched for `.json`, not parsed."""
    seen = set()
    at = page.find(b".json")
    while at >= 0:
        # The quote that opens the value around `.json`, if it is the value of an href or src.
        start = max(page.rfind(b'"', 0, at), page.rfind(b"'", 0, at))
        end = page.find(page[start:start + 1], at) if start >= 0 else -1
        if start >= 0 and end >= 0 and (start, end) not in seen and LINK.search(page, max(0, start - 64), start):
            seen.add((start, end))
            address = urlsplit(html.unescape(page[start + 1:end].decode("utf-8", "replace")))
            yield start + 1, end, address, site_path(path, address)
        at = page.find(b".json", at + 5)


def linked_data(path: str, page: bytes) -> set[str]:
    """The files stored as `FILE.gz` that the page at `path` names in a quoted href or src: a link, a preload or a
    script that would find nothing at its address, or, for the catalog, only a note."""
    return {name for *_, name in quoted_links(path, page) if name is not None and is_stored(name)}


def pages_links(path: str, page: bytes) -> tuple[bytes, int]:
    """The page at `path` as the copy publishes it, and how many links it changes: each quoted href or src that names
    the catalog, the download of the explorer's data, names its stored copy, CATALOG.gz, `.gz` added after the
    address's path, before any query or fragment. ValueError for a link to the catalog in which pack cannot find the end
    of that path."""
    parts, last = [], 0
    for start, end, address, name in quoted_links(path, page):
        if name != CATALOG:
            continue
        value = page[start:end]
        cut = min([value.index(mark) for mark in (b"?", b"#") if mark in value] or [len(value)])
        moved = value[:cut] + b".gz" + value[cut:]
        then = urlsplit(html.unescape(moved.decode("utf-8", "replace")))
        if start < last or site_path(path, then) != CATALOG + ".gz" or (then.query, then.fragment) != (
                address.query, address.fragment):
            raise ValueError(f"{path}: links to {CATALOG} in a form that pack cannot point at {CATALOG}.gz")
        parts += [page[last:start], moved]
        last = end
    return b"".join(parts) + page[last:], len(parts) // 2


def stored_urls(catalog: bytes):
    """The data_url values of the catalog that name a stored data file: each one's match and the file's path."""
    for found in DATA_URL.finditer(catalog):
        address = urlsplit(json.loads(b'"' + found.group(2) + b'"'))
        name = unquote(address.path)
        if not name.startswith("/"):
            name = posixpath.join(posixpath.dirname(CATALOG), name)
        name = posixpath.normpath(name).lstrip("/")
        if not address.scheme and not address.netloc and is_data(name):
            yield found, name


def pages_catalog(catalog: bytes) -> bytes:
    """The catalog as the copy publishes it: `.gz` after each data_url that names a stored data file, before any query
    or fragment, and no other change."""
    parts, at = [], 0
    for found, _name in stored_urls(catalog):
        parts += [catalog[at:found.end()], b".gz"]
        at = found.end()
    return b"".join(parts) + catalog[at:]


def pages_wiki_links(links: bytes, catalog: bytes) -> bytes:
    """The wiki layer as the copy publishes it: bound to the copy's catalog if it is bound to the site's."""
    site, copy = (hashlib.sha256(data).hexdigest().encode() for data in (catalog, pages_catalog(catalog)))
    return INDEX_SHA256.sub(lambda found: found.group(1) + (copy if found.group(2) == site else found.group(2)) + b'"',
                            links)


def to_root(path: str) -> str:
    """The relative address of the site's root from the file at `path`."""
    return "../" * path.count("/")


def deflate(data: bytes) -> bytes:
    # No name and no time stamp in the header: the same page always gives the same bytes.
    return gzip.compress(data, compresslevel=9, mtime=0)


def stub(path: str, page: bytes, bundle: str, at: int, member: bytes) -> bytes:
    """The small page that `pack` writes at the address of a page it stores gzipped: the page's *member* of *bundle*, a
    bundle of its folder, starts at byte *at*; the small page names its length and its trailer, its last 8 bytes.

    Its note shows only if the page has not opened after two seconds; the loader replaces it with what went wrong if
    opening fails. The loader comes after the note, so that a slow download of the loader cannot hold back the note.
    It leaves out the tags HTML lets a page omit and fits in one 512-byte block of the Pages archive unless its title
    or its depth is unusually long: each page under mathlib/, roadmap/ and wiki/ has one, so every byte over a block
    costs a block per page.
    """
    found = TITLE.search(page)
    title = found.group(1).decode("utf-8").strip() if found else ""
    return (
        '<!doctype html><html lang="en"><meta charset="utf-8">'
        '<meta name="viewport" content="width=device-width,initial-scale=1">'
        '<meta name="color-scheme" content="light dark">'
        f"<title>{title}</title>"
        "<style>p{animation:h 2s step-end}@keyframes h{0%{visibility:hidden}}</style>"
        "<p>This page is stored compressed: it opens with JavaScript.</p>"
        f'<script src="{to_root(path)}{LOADER_PATH}{LOADER_VERSION}" '
        f'data-packed="{bundle},{at},{len(member)},{member[-8:].hex()}">'
        "</script>\n"
    ).encode()


def bundled(files: list[str]) -> dict[str, list[str]]:
    """The pages `pack` stores gzipped, by folder, each folder's in the order of their paths."""
    folders: dict[str, list[str]] = {}
    for path in files:
        if is_packed(path):
            folders.setdefault(posixpath.dirname(path), []).append(path)
    for pages in folders.values():
        pages.sort()
    return folders


def next_place(bundle: int, at: int, size: int) -> tuple[int, int]:
    """Where `pack` puts a member of *size* bytes when the folder's last bundle so far, number *bundle*, has *at*:
    in it, unless that would take a bundle that is not empty past BUNDLE_LIMIT."""
    return (bundle + 1, 0) if at and at + size > BUNDLE_LIMIT else (bundle, at)


def loader_tag(path: str) -> bytes:
    return f'<script src="{to_root(path)}{LOADER_PATH}{LOADER_VERSION}"></script>'.encode()


def with_loader(path: str, page: bytes) -> bytes:
    """A page that runs the explorer or the map, with the loader's tag at the start of its head, before every other
    script."""
    if page.count(HEAD) != 1:
        raise ValueError(f"{path}: runs the explorer or the map but has {page.count(HEAD)} <head> tags, not one")
    if LOADER_PATH.encode() in page:
        raise ValueError(f"{path}: already names {LOADER_PATH}")
    return page.replace(HEAD, HEAD + loader_tag(path), 1)


def runs_explorer(path: str, page: bytes) -> bool:
    return path.endswith(".html") and not is_packed(path) and EXPLORER.search(page) is not None


def site_files(site: Path) -> list[str]:
    """The files of a site directory, as sorted relative paths. A symbolic link is refused, and so is a directory
    that cannot be read."""
    if site.is_symlink() or not site.is_dir():
        raise ValueError(f"{site}: not a directory")

    def unreadable(error: OSError):
        raise ValueError(f"{error.filename}: {error.strerror}")

    paths = []
    for directory, subdirectories, files in os.walk(site, onerror=unreadable):
        for name in subdirectories + files:
            if (Path(directory) / name).is_symlink():
                raise ValueError(f"{(Path(directory) / name).relative_to(site).as_posix()}: a symbolic link")
        paths += [(Path(directory) / name).relative_to(site).as_posix() for name in files]
    return sorted(paths)


def pack(site: Path, out: Path) -> list[str]:
    files = site_files(site)
    present = set(files)
    redirects = left_out(site, files)
    for path in files:
        if is_stored(path) and path + ".gz" in present:
            raise ValueError(f"{path}: the site already has {path}.gz")
        if path.startswith(PACKED) and BUNDLE_NAME.fullmatch(posixpath.basename(path)):
            raise ValueError(f"{path}: has the name of a bundle of stored pages")
    if LOADER_PATH in present:
        raise ValueError(f"the site already has {LOADER_PATH}")
    if out.exists() or out.is_symlink():
        raise ValueError(f"{out} already exists")
    catalog = (site / CATALOG).read_bytes() if CATALOG in present else None
    packed = [0, 0, 0]
    data = [0, 0, 0]
    manifest = [0, 0, 0]
    explorer = [0, 0, 0]
    rewritten = [0, 0, 0, 0]
    # The links to the catalog that the copy's pages name its stored copy by, and the pages that have them; the other
    # pages so changed, that neither are stored nor run the explorer, and their bytes before and after.
    links = [0, 0]
    linking = [0, 0, 0]
    folders = bundled([path for path in files if path not in redirects])
    bundles = 0
    for folder, pages in folders.items():
        (out / folder).mkdir(parents=True, exist_ok=True)
        # The members of the folder's last bundle so far, number *number*, whose next member starts at *at*.
        number, at, members = 0, 0, []
        for path in pages:
            original = (site / path).read_bytes()
            page, changed = pages_links(path, original)
            links = [links[0] + changed, links[1] + bool(changed)]
            stored = deflate(page)
            place = next_place(number, at, len(stored))
            if place[0] != number:
                (out / folder / BUNDLE.format(number)).write_bytes(b"".join(members))
                members = []
            number, at = place
            small = stub(path, page, BUNDLE.format(number), at, stored)
            (out / path).write_bytes(small)
            members.append(stored)
            at += len(stored)
            packed = [packed[0] + 1, packed[1] + len(original), packed[2] + len(small) + len(stored)]
        (out / folder / BUNDLE.format(number)).write_bytes(b"".join(members))
        bundles += number + 1
    for path in files:
        source, target = site / path, out / path
        if is_packed(path) or path in redirects:
            continue
        target.parent.mkdir(parents=True, exist_ok=True)
        if catalog is not None and path in (CATALOG, WIKI_LINKS):
            content = source.read_bytes()
            if path == CATALOG:
                # The copy's catalog, stored gzipped, and at its address the note that names its stored copy.
                stored = deflate(pages_catalog(content))
                target.with_name(target.name + ".gz").write_bytes(stored)
                target.write_bytes(CATALOG_NOTE)
                copy, urls = len(stored) + len(CATALOG_NOTE), sum(1 for _ in stored_urls(content))
            else:
                copy, urls = len(written := pages_wiki_links(content, catalog)), 0
                target.write_bytes(written)
            rewritten = [rewritten[0] + 1, rewritten[1] + len(content), rewritten[2] + copy, rewritten[3] + urls]
        elif is_stored(path):
            content = source.read_bytes()
            stored = deflate(content)
            target.with_name(target.name + ".gz").write_bytes(stored)
            if is_data(path):
                data = [data[0] + 1, data[1] + len(content), data[2] + len(stored)]
            else:
                manifest = [manifest[0] + 1, manifest[1] + len(content), manifest[2] + len(stored)]
        elif path.endswith(".html"):
            content = source.read_bytes()
            page, changed = pages_links(path, content)
            links = [links[0] + changed, links[1] + bool(changed)]
            if runs_explorer(path, content):
                loaded = with_loader(path, page)
                target.write_bytes(loaded)
                explorer = [explorer[0] + 1, explorer[1] + len(content), explorer[2] + len(loaded)]
            else:
                target.write_bytes(page)
                if changed:
                    linking = [linking[0] + 1, linking[1] + len(content), linking[2] + len(page)]
        else:
            shutil.copyfile(source, target)
    loader = out / LOADER_PATH
    loader.parent.mkdir(parents=True, exist_ok=True)
    loader.write_bytes(LOADER.read_bytes())
    total_in = sum((site / path).stat().st_size for path in files)
    total_out = sum((out / path).stat().st_size for path in site_files(out))
    left = sum((site / path).stat().st_size for path in redirects)
    return [
        f"pages under {listed(PACKED)}: {packed[0]:,} pages, {packed[1]:,} bytes, stored with their small "
        f"pages in {packed[2]:,} bytes, in {bundles:,} bundles of {len(folders):,} folders",
        f"the book's redirect pages at its old addresses under {OLD_BOOK}, left out for the 404 page to send on to "
        f"{BOOK}: {len(redirects):,} pages, {left:,} bytes",
        f"the data under {', '.join(DATA)} but the map's index.json: {data[0]:,} files, {data[1]:,} bytes, "
        f"stored in {data[2]:,} bytes",
        f"{MANIFEST}, Autoform's manifest of the render, stored as {MANIFEST}.gz alone: {manifest[0]:,} files, "
        f"{manifest[1]:,} bytes, stored in {manifest[2]:,} bytes",
        f"other pages that run the explorer or the map, loading {LOADER_PATH} first: {explorer[0]:,} pages, "
        f"{explorer[1]:,} -> {explorer[2]:,} bytes",
        f"{CATALOG}, with .gz after its {rewritten[3]:,} data_url values of stored files, stored as {CATALOG}.gz with "
        f"a note at its address, and {WIKI_LINKS}, bound to it: {rewritten[0]:,} files, {rewritten[1]:,} -> "
        f"{rewritten[2]:,} bytes",
        f"links to {CATALOG}, naming {CATALOG}.gz instead: {links[0]:,} links in {links[1]:,} pages, of which "
        f"{linking[0]:,} other pages, {linking[1]:,} -> {linking[2]:,} bytes",
        f"other files, copied unchanged: "
        f"{len(files) - len(redirects) - packed[0] - data[0] - manifest[0] - explorer[0] - rewritten[0] - linking[0]:,}"
        f" files, "
        f"{total_in - left - packed[1] - data[1] - manifest[1] - explorer[1] - rewritten[1] - linking[1]:,} bytes",
        f"site: {len(files):,} files, {total_in:,} bytes -> "
        f"{len(files) - len(redirects) + bundles + 1 + (catalog is not None):,} files, {total_out:,} bytes, with "
        f"{LOADER_PATH}",
    ]


def stored_errors(path: str, stored: Path, content: bytes, what: str = "") -> list[str]:
    """What is wrong with `stored`, the gzipped copy of the site's file at `path`, which must inflate to `content`, the
    file's bytes or *what* the copy makes of them."""
    if not stored.is_file():
        return [f"{path}.gz: missing"]
    try:
        if gzip.decompress(stored.read_bytes()) != content:
            return [f"{path}.gz: does not inflate to {what or path}"]
    except (OSError, EOFError, zlib.error) as error:
        return [f"{path}.gz: not gzip: {error}"]
    return []


def bundle_errors(site: Path, out: Path, folder: str, pages: list[str], expected: set[str]) -> list[str]:
    """What is wrong with the stored pages of *folder*, *pages* in the order of their paths: each small page must be the
    one `pack` writes for the place it names, with the length and the trailer of the page's member, that place must be
    where `pack` puts the page, after the folder's page before it, and the member there must be exactly the one `pack`
    writes, of the page with its links to the catalog naming its stored copy (pages_links), and inflate to that page as
    rewritten, not to the site's page; each bundle must end with its last member. Adds the small pages and the bundles
    to *expected*."""
    errors: list[str] = []
    number, at, data = 0, 0, None
    sizes: dict[str, int] = {}
    for path in pages:
        expected.add(path)
        small = out / path
        try:
            content, _ = pages_links(path, (site / path).read_bytes())
        except ValueError as error:
            errors.append(str(error))
            continue
        found = PLACE.search(small.read_bytes()) if small.is_file() else None
        if not found:
            errors.append(f"{path}: not the small page that opens it from a bundle of its folder")
            continue
        name, start, stored = found.group(1).decode(), int(found.group(2)), deflate(content)
        size = len(stored)
        if small.read_bytes() != stub(path, content, name, start, stored):
            errors.append(f"{path}: not the small page that opens it from {name}, with its member's length and "
                          "trailer")
            continue
        place = next_place(number, at, size) if path != pages[0] else (0, 0)
        if (BUNDLE.format(place[0]), place[1]) != (name, start):
            errors.append(f"{path}: names {name} at {start}, not where pack puts it, "
                          f"{BUNDLE.format(place[0])} at {place[1]}")
            continue
        if data is None or place[0] != number:
            number, at = place
            bundle = out / folder / BUNDLE.format(number)
            data = bundle.read_bytes() if bundle.is_file() else b""
        member = data[start:start + size]
        if member != stored:
            errors.append(f"{path}: does not come back from {posixpath.join(folder, name)} at {start}, {size} bytes, "
                          "as the member pack writes")
        # The member must inflate to the page as the copy publishes it, its links to the catalog naming the catalog's
        # stored copy (content, from pages_links), not to the site's page as built.
        try:
            inflated, why = gzip.decompress(member), ""
        except (OSError, EOFError, zlib.error) as error:
            inflated, why = None, f": {error}"
        if inflated != content:
            errors.append(f"{path}: its member in {posixpath.join(folder, name)} at {start}, {size} bytes, does not "
                          f"inflate to the page{why}")
        at = start + size
        sizes[posixpath.join(folder, name)] = at
    for bundle, size in sizes.items():
        expected.add(bundle)
        if not (out / bundle).is_file():
            errors.append(f"{bundle}: missing")
        elif (out / bundle).stat().st_size != size:
            errors.append(f"{bundle}: has {(out / bundle).stat().st_size:,} bytes, not the {size:,} of its members")
    return errors


def check(site: Path, out: Path) -> list[str]:
    errors = []
    try:
        files = site_files(site)
    except ValueError as error:
        return [str(error)]
    expected = {LOADER_PATH}
    catalog = (site / CATALOG).read_bytes() if CATALOG in files else None
    redirects = left_out(site, files)
    for path in files:
        if path in redirects:
            continue
        source, target = site / path, out / path
        content = source.read_bytes()
        expected.add(path)
        # The page as the copy publishes it, its links to the catalog naming its stored copy.
        copy = content
        if path.endswith(".html"):
            try:
                copy, _ = pages_links(path, content)
            except ValueError as error:
                errors.append(str(error))
            errors += [f"{path}: links to {data}, which is stored as {data}.gz with {at_address(data)}"
                       for data in sorted(linked_data(path, copy))]
        if is_packed(path):
            continue
        elif path == CATALOG:
            expected.add(path + ".gz")
            errors += stored_errors(path, target.with_name(target.name + ".gz"), pages_catalog(content),
                                    f"the site's {path} with .gz after each data_url of a stored data file")
            if target.is_symlink() or not target.is_file() or target.read_bytes() != CATALOG_NOTE:
                errors.append(f"{path}: is not the note that names {path}.gz")
            errors += [f"{path}: a data_url names {name}.gz, which is not a file of the packed site"
                       for _found, name in stored_urls(content) if not (out / f"{name}.gz").is_file()]
        elif is_stored(path):
            expected.add(path + ".gz")
            errors += stored_errors(path, target.with_name(target.name + ".gz"), content)
            if target.exists() or target.is_symlink():
                errors.append(f"{path}: copied plain, though it is stored as {path}.gz")
        elif not target.is_file():
            errors.append(f"{path}: missing")
        elif path == WIKI_LINKS and catalog is not None:
            if target.read_bytes() != pages_wiki_links(content, catalog):
                errors.append(f"{path}: is not the site's file bound to the packed {CATALOG}")
        elif runs_explorer(path, content):
            packed, tag = target.read_bytes(), loader_tag(path)
            at = copy.find(HEAD) + len(HEAD)
            if packed[:at + len(tag)] != copy[:at] + tag or packed[at + len(tag):] != copy[at:]:
                errors.append(f"{path}: is not the site's page with {LOADER_PATH} loaded first in its head"
                              + (" and its links to the catalog naming its stored copy" if copy != content else ""))
        elif target.read_bytes() != copy:
            errors.append(f"{path}: differs from the site's file"
                          + (" with its links to the catalog naming its stored copy" if copy != content else ""))
    for folder, pages in bundled([path for path in files if path not in redirects]).items():
        errors += bundle_errors(site, out, folder, pages, expected)
    loader = out / LOADER_PATH
    if not loader.is_file() or loader.read_bytes() != LOADER.read_bytes():
        errors.append(f"{LOADER_PATH}: not scripts/website/pages_packing.js")
    try:
        packed_files = site_files(out)
    except ValueError as error:
        return errors + [str(error)]
    errors += [f"{path}: not a file of the packed site" for path in sorted(set(packed_files) - expected)]
    return errors


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("pack", "check"):
        command = commands.add_parser(name)
        command.add_argument("site", type=Path)
        command.add_argument("out", type=Path)
    args = parser.parse_args(argv)
    try:
        if args.command == "pack":
            report, errors = pack(args.site, args.out), []
        else:
            report, errors = [], check(args.site, args.out)
    except (ValueError, OSError) as error:
        report, errors = [], [str(error)]
    for error in errors[:100]:
        print(f"error: {error}", file=sys.stderr)
    if len(errors) > 100:
        print(f"error: and {len(errors) - 100} more", file=sys.stderr)
    if errors:
        return 1
    if args.command == "check":
        report = [f"{args.out}: every file of {args.site} comes back byte for byte"]
    print("\n".join(report))
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        with open(summary, "a", encoding="utf-8") as stream:
            stream.write("".join(f"- {line}\n" for line in report))
    return 0


if __name__ == "__main__":
    sys.exit(main())
