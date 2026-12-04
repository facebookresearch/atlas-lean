#!/usr/bin/env python3
"""The GitHub Pages copy of the site, with its pages and the data of the project map and the explorer stored gzipped.

    python scripts/pack_pages_site.py pack SITE OUT
    python scripts/pack_pages_site.py check SITE OUT

GitHub Pages publishes sites of up to 1 GB. It compresses the files it sends but counts the files it stores, and
it serves a stored `.gz` file as `application/gzip`, without `Content-Encoding`, so a browser does not inflate it
by itself. `pack` keeps a small HTML page at each `mathlib/` and `roadmap/` address. It stores nearby pages in
content-addressed gzip bundles with a dictionary of repeated HTML fragments. Small groups, groups over the
compressed-size cap and non-UTF-8 groups keep individual `PAGE.gz` files. scripts/pages_packing.js opens either
representation at the original address. The explorer and the project map fetch their pages and data through it.
The map's data under `dependencies/map/data/`, except its `index.json`, and the explorer's scope and chapter data under
`dependencies/scopes/` and `dependencies/chapters/` are stored as `FILE.gz` alone, since only the map and the
explorer read them, by fetch. Each `data_url` of `dependencies/index.json` that names a stored file gets `.gz`, the
address of its stored copy, and `dependencies/wiki-links.json`, bound to the index by its SHA-256 in `index_sha256`,
names the SHA-256 of the index so changed. Every other file is copied unchanged.

`check` compares copies and reconstructed pages against their original bytes. It checks each bundle's digest and
fragment indices, and requires every row to be referenced exactly once and to name its source page. It verifies
individual gzip files, small pages, explorer loader tags, the catalog's `data_url` rewrites and the wiki-layer
digest. It rejects unexpected files, plain copies of compressed-only data and links to their absent addresses.
See docs/BLUEPRINT.md. Nothing this script writes is committed.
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
from collections import Counter
from collections.abc import Iterator
from pathlib import Path
from urllib.parse import quote, unquote, urlsplit

ROOT = Path(__file__).resolve().parent.parent
LOADER = ROOT / "scripts" / "pages_packing.js"
LOADER_PATH = "javascripts/pages-packing.js"
BUNDLE_DIR = "javascripts/page-bundles/"
# Bound the independent download for a page. A single oversized page stays in its own group.
BUNDLE_BYTES = 2 * 1024 * 1024
BUNDLE_PAGES = 32
MAX_DOWNLOAD = 512 * 1024  # Beyond this, keep pages individually compressed instead of one large download.
BUNDLE_REF = re.compile(rb'<script src="(?:\.\./)*javascripts/pages-packing\.js\?v=2" '
                        rb'data-page-bundle="([0-9a-f]{64}):(0|[1-9][0-9]?)"></script>\n\Z')
# The pages stored gzipped; scripts/pages_packing.js applies the same rule to the explorer's fetches.
PACKED = ("mathlib/", "roadmap/")
# The data of the project map and of the explorer, stored gzipped with nothing at its address: only the map and the
# explorer read it, by fetch, and scripts/pages_packing.js applies the same rule to those fetches. The map's index.json
# stays as built, since the pages that run the explorer preload it with a link. So does every other data file, but for
# the catalog's data_url values and the wiki layer's digest of the catalog, below: pages link to
# dependencies/index.json, the catalog that CONTRIBUTING.md publishes, for download; tasks.json and publication.json
# are read outside the site; and the theme's bundle reads search/search_index.json with XMLHttpRequest, which the
# script does not wrap, and posts it to its search worker.
MAP_DATA = "dependencies/map/data/"
DATA = (MAP_DATA, "dependencies/scopes/", "dependencies/chapters/")
MAP_INDEX = MAP_DATA + "index.json"
# The catalog's entries name the explorer's data by data_url, which the copy points at FILE.gz. The wiki layer names
# the catalog's SHA-256 in index_sha256, and the explorer hides the layer unless it is that of the catalog it fetched.
CATALOG = "dependencies/index.json"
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


def is_data(path: str) -> bool:
    return path.startswith(DATA) and path.endswith(".json") and path != MAP_INDEX


def linked_data(path: str, page: bytes) -> set[str]:
    """The stored data files that the page at `path` names in a quoted href or src: a link, a preload or a script that
    would find nothing at its address. The page is searched for `.json`, not parsed."""
    found = set()
    at = page.find(b".json")
    while at >= 0:
        # The quote that opens the value around `.json`, if it is the value of an href or src.
        start = max(page.rfind(b'"', 0, at), page.rfind(b"'", 0, at))
        end = page.find(page[start:start + 1], at)
        if start >= 0 and end >= 0 and LINK.search(page, max(0, start - 64), start):
            address = urlsplit(html.unescape(page[start + 1:end].decode("utf-8", "replace")))
            name = unquote(address.path)
            if not name.startswith("/"):
                name = posixpath.join(posixpath.dirname(path), name)
            name = posixpath.normpath(name).lstrip("/")
            if not address.scheme and not address.netloc and is_data(name):
                found.add(name)
        at = page.find(b".json", at + 5)
    return found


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


def page_groups(site: Path, files: list[str]) -> Iterator[list[tuple[str, bytes]]]:
    """Adjacent page paths tend to share navigation. Keep both download size and page count bounded."""
    group = []
    size = 0
    for path in files:
        if not is_packed(path):
            continue
        page = (site / path).read_bytes()
        if group and (len(group) == BUNDLE_PAGES or size + len(page) > BUNDLE_BYTES or
                      path.split("/", 1)[0] != group[0][0].split("/", 1)[0]):
            yield group
            group, size = [], 0
        group.append((path, page))
        size += len(page)
    if group:
        yield group


def bundle_pages(group: list[tuple[str, bytes]]) -> bytes:
    """A gzipped JSON pair [dictionary, pages]. Split on a literal '>', not an HTML parse:
    joining the pieces restores every character, including separators in text, scripts and attributes.
    Only repeated pieces earn a dictionary entry; a number refers to it, a string is literal."""
    pages = [(path, page.decode("utf-8").split(">")) for path, page in group]
    counts = Counter(piece for _, pieces in pages for piece in pieces if len(piece) >= 6)
    indices = {piece: i for i, piece in enumerate(piece for piece, count in counts.items() if count > 1)}
    rows = [[path, [indices.get(piece, piece) for piece in pieces]] for path, pieces in pages]
    return deflate(json.dumps([list(indices), rows], ensure_ascii=False, separators=(",", ":")).encode())


def bundle_path(key: str) -> str:
    return BUNDLE_DIR + key + ".json.gz"


def stub(path: str, page: bytes, bundle: str | None = None) -> bytes:
    """The small page that `pack` writes at the address of a page it stores gzipped.

    Its note shows only if the page has not opened after two seconds; the loader replaces it with what went wrong if
    opening fails. The loader comes after the note, so that a slow download of the loader cannot hold back the note.
    It leaves out the tags HTML lets a page omit and fits in one 512-byte block of the Pages archive unless its title
    or its depth is unusually long: each page under mathlib/ and roadmap/ has one, so every byte over a block costs a
    block per page.
    """
    found = TITLE.search(page)
    title = found.group(1).decode("utf-8", errors="replace").strip() if found else ""
    stored = html.escape(quote(posixpath.basename(path) + ".gz"))
    attribute = f'data-page-bundle="{bundle}"' if bundle else f'data-packed-page="{stored}"'
    loader = LOADER_PATH + "?v=2"
    return (
        '<!doctype html><html lang="en"><meta charset="utf-8">'
        '<meta name="viewport" content="width=device-width,initial-scale=1">'
        '<meta name="color-scheme" content="light dark">'
        f"<title>{title}</title>"
        "<style>p{animation:h 2s step-end}@keyframes h{0%{visibility:hidden}}</style>"
        "<p>This page is stored compressed: it opens with JavaScript.</p>"
        f'<script src="{to_root(path)}{loader}" {attribute}></script>\n'
    ).encode()


def loader_tag(path: str) -> bytes:
    return f'<script src="{to_root(path)}{LOADER_PATH}?v=2"></script>'.encode()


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
    for path in files:
        if (is_packed(path) or is_data(path)) and path + ".gz" in present:
            raise ValueError(f"{path}: the site already has {path}.gz")
    if LOADER_PATH in present or any(p == BUNDLE_DIR[:-1] or p.startswith(BUNDLE_DIR) for p in files):
        raise ValueError("the site already contains a Pages packing asset")
    if out.exists() or out.is_symlink():
        raise ValueError(f"{out} already exists")
    catalog = (site / CATALOG).read_bytes() if CATALOG in present else None
    packed = [0, 0, 0]
    data = [0, 0, 0]
    explorer = [0, 0, 0]
    rewritten = [0, 0, 0, 0]
    bundles = 0
    for group in page_groups(site, files):
        key = None
        if len(group) >= 4:
            try:
                stored = bundle_pages(group)
            except UnicodeDecodeError:
                stored = b""  # Not UTF-8: retain the original byte-oriented gzip representation.
            if stored and len(stored) <= MAX_DOWNLOAD:
                key = hashlib.sha256(stored).hexdigest()
                dest = out / bundle_path(key)
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(stored)
                packed[2] += len(stored)
                bundles += 1
        for i, (path, page) in enumerate(group):
            target = out / path
            target.parent.mkdir(parents=True, exist_ok=True)
            small = stub(path, page, f"{key}:{i}" if key else None)
            target.write_bytes(small)
            if key is None:
                stored = deflate(page)
                target.with_name(target.name + ".gz").write_bytes(stored)
                packed[2] += len(stored)
            packed = [packed[0] + 1, packed[1] + len(page), packed[2] + len(small)]
    for path in files:
        if is_packed(path):
            continue
        source, target = site / path, out / path
        target.parent.mkdir(parents=True, exist_ok=True)
        if is_data(path):
            content = source.read_bytes()
            stored = deflate(content)
            target.with_name(target.name + ".gz").write_bytes(stored)
            data = [data[0] + 1, data[1] + len(content), data[2] + len(stored)]
        elif catalog is not None and path in (CATALOG, WIKI_LINKS):
            content = source.read_bytes()
            copy = pages_catalog(content) if path == CATALOG else pages_wiki_links(content, catalog)
            target.write_bytes(copy)
            urls = sum(1 for _ in stored_urls(content)) if path == CATALOG else 0
            rewritten = [rewritten[0] + 1, rewritten[1] + len(content), rewritten[2] + len(copy), rewritten[3] + urls]
        elif path.endswith(".html") and runs_explorer(path, page := source.read_bytes()):
            loaded = with_loader(path, page)
            target.write_bytes(loaded)
            explorer = [explorer[0] + 1, explorer[1] + len(page), explorer[2] + len(loaded)]
        else:
            shutil.copyfile(source, target)
    loader = out / LOADER_PATH
    loader.parent.mkdir(parents=True, exist_ok=True)
    loader.write_bytes(LOADER.read_bytes())
    total_in = sum((site / path).stat().st_size for path in files)
    output_files = site_files(out)
    total_out = sum((out / path).stat().st_size for path in output_files)
    return [
        *([f"page bundles: {bundles:,} content-addressed downloads"] if bundles else []),
        f"pages under {' and '.join(PACKED)}: {packed[0]:,} pages, {packed[1]:,} bytes, stored with their small "
        f"pages in {packed[2]:,} bytes",
        f"the data under {', '.join(DATA)} but the map's index.json: {data[0]:,} files, {data[1]:,} bytes, "
        f"stored in {data[2]:,} bytes",
        f"other pages that run the explorer or the map, loading {LOADER_PATH} first: {explorer[0]:,} pages, "
        f"{explorer[1]:,} -> {explorer[2]:,} bytes",
        f"{CATALOG}, with .gz after its {rewritten[3]:,} data_url values of stored files, and {WIKI_LINKS}, bound "
        f"to it: {rewritten[0]:,} files, {rewritten[1]:,} -> {rewritten[2]:,} bytes",
        f"other files, copied unchanged: {len(files) - packed[0] - data[0] - explorer[0] - rewritten[0]:,} files, "
        f"{total_in - packed[1] - data[1] - explorer[1] - rewritten[1]:,} bytes",
        f"site: {len(files):,} files, {total_in:,} bytes -> {len(output_files):,} files, {total_out:,} bytes, "
        f"with {LOADER_PATH}",
    ]


def stored_errors(path: str, stored: Path, content: bytes) -> list[str]:
    """What is wrong with `stored`, the gzipped copy of the site's file at `path`, whose bytes are `content`."""
    if not stored.is_file():
        return [f"{path}.gz: missing"]
    try:
        if gzip.decompress(stored.read_bytes()) != content:
            return [f"{path}.gz: does not inflate to {path}"]
    except (OSError, EOFError) as error:
        return [f"{path}.gz: not gzip: {error}"]
    return []


def check_bundle(out: Path, name: str, members: list[tuple[int, str]], site: Path) -> list[str]:
    """Read one stored bundle, independently of the encoder. Every row must be used exactly once."""
    try:
        stored = (out / bundle_path(name)).read_bytes()
        if len(stored) > MAX_DOWNLOAD or hashlib.sha256(stored).hexdigest() != name:
            raise ValueError("bundle too large or digest does not match its name")
        words, rows = json.loads(gzip.decompress(stored))
        if not isinstance(words, list) or not all(isinstance(w, str) for w in words):
            raise ValueError("invalid dictionary")
        if not isinstance(rows, list) or sorted(i for i, _ in members) != list(range(len(rows))):
            raise ValueError("unreferenced, repeated or missing row")
        for index, path in members:
            entry, tokens = rows[index]
            if entry != path or not isinstance(tokens, list):
                raise ValueError(f"row {index} does not identify {path}")
            if not all(isinstance(t, str) or type(t) is int and 0 <= t < len(words) for t in tokens):
                raise ValueError(f"invalid fragment reference at {path}")
            page = ">".join(words[t] if type(t) is int else t for t in tokens).encode()
            if page != (site / path).read_bytes():
                raise ValueError(f"does not reconstruct {path} byte for byte")
    except (OSError, EOFError, ValueError, TypeError, KeyError) as error:
        return [f"{bundle_path(name)}: {error}"]
    return []


def check(site: Path, out: Path) -> list[str]:
    errors = []
    bundles: dict[str, list[tuple[int, str]]] = {}
    try:
        files = site_files(site)
        packed_files = site_files(out)
    except ValueError as error:
        return [str(error)]
    expected = {LOADER_PATH}
    catalog = (site / CATALOG).read_bytes() if CATALOG in files else None
    for path in files:
        source, target = site / path, out / path
        content = source.read_bytes()
        expected.add(path)
        if path.endswith(".html"):
            errors += [f"{path}: links to {data}, which is stored as {data}.gz with nothing at its address"
                       for data in sorted(linked_data(path, content))]
        if is_packed(path):
            small = target.read_bytes() if target.is_file() else b""
            ref = BUNDLE_REF.search(small)
            if ref:
                key, row = (word.decode() for word in ref.groups())
                if small != stub(path, content, f"{key}:{row}") or int(row) >= BUNDLE_PAGES:
                    errors.append(f"{path}: invalid bundle stub")
                else:
                    expected.add(bundle_path(key))
                    bundles.setdefault(key, []).append((int(row), path))
            else:
                expected.add(path + ".gz")
                errors += stored_errors(path, target.with_name(target.name + ".gz"), content)
                if small != stub(path, content):
                    errors.append(f"{path}: not the small page that opens {path}.gz")
        elif is_data(path):
            expected.add(path + ".gz")
            errors += stored_errors(path, target.with_name(target.name + ".gz"), content)
            if target.exists() or target.is_symlink():
                errors.append(f"{path}: copied plain, though it is stored as {path}.gz")
        elif not target.is_file():
            errors.append(f"{path}: missing")
        elif path == CATALOG:
            if target.read_bytes() != pages_catalog(content):
                errors.append(f"{path}: is not the site's file with .gz after each data_url of a stored data file")
            errors += [f"{path}: a data_url names {name}.gz, which is not a file of the packed site"
                       for _found, name in stored_urls(content) if not (out / f"{name}.gz").is_file()]
        elif path == WIKI_LINKS and catalog is not None:
            if target.read_bytes() != pages_wiki_links(content, catalog):
                errors.append(f"{path}: is not the site's file bound to the packed {CATALOG}")
        elif runs_explorer(path, content):
            packed, tag = target.read_bytes(), loader_tag(path)
            at = content.find(HEAD) + len(HEAD)
            if packed[:at + len(tag)] != content[:at] + tag or packed[at + len(tag):] != content[at:]:
                errors.append(f"{path}: is not the site's page with {LOADER_PATH} loaded first in its head")
        elif target.read_bytes() != content:
            errors.append(f"{path}: differs from the site's file")
    for key, members in bundles.items():
        errors.extend(check_bundle(out, key, members, site))
    loader = out / LOADER_PATH
    if not loader.is_file() or loader.read_bytes() != LOADER.read_bytes():
        errors.append(f"{LOADER_PATH}: not scripts/pages_packing.js")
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
