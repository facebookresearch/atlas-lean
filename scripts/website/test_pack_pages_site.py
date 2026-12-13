#!/usr/bin/env python3
"""Tests for scripts/website/pack_pages_site.py and scripts/website/pages_packing.js on a small site."""

from __future__ import annotations

import base64
import gzip
import hashlib
import json
import os
import posixpath
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
import zlib
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pack_pages_site as packing  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts" / "website" / "pack_pages_site.py"


def page(title: str, body: str = "") -> str:
    return (f'<!doctype html>\n<html lang="en" class="no-js">\n<head>\n<meta charset="utf-8">\n<title>{title}</title>\n'
            f'<script>__md_scope=new URL("..",location)</script>\n</head>\n<body>\n{body}\n</body>\n</html>\n')


def explorer(title: str, to_root: str, body: str = "") -> str:
    return page(title, f'<div class="bp-dag-viewer" hidden></div>\n{body}\n'
                       f'<script defer="defer" src="{to_root}javascripts/blueprint-dag.js"></script>')


def moved(target: str, title: str) -> str:
    """A redirect page of the book's at an old address, as AutoformBot writes it (graph_pages.write_moved)."""
    script = "(function(){var to=new URL(" + json.dumps(target) + ",location.href);to.hash=location.hash;" \
             "location.replace(to.href);})();"
    return (f'<!doctype html>\n<html lang="en"><head><meta charset="utf-8">\n<title>Moved: {title}</title>\n'
            f'<link rel="canonical" href="{target}">\n<script>{script}</script>\n'
            f'<noscript><meta http-equiv="refresh" content="0; url={target}"></noscript>\n</head><body>\n'
            f'<div class="bp-dag-viewer" data-page-href="{target}" hidden></div>\n'
            f'<p><a href="{target}">{title}</a> has moved.</p>\n</body></html>\n')


SITE = {
    # The home page runs the explorer, which fetches the catalog its host names, and links to the catalog for download.
    "index.html": explorer("ATLAS", "",
                           '<link rel="preload" href="dependencies/map/data/index.json" as="fetch" crossorigin>\n'
                           '<div class="bp-dag-viewer" data-catalog-src="dependencies/index.json"></div>\n'
                           '<p><a href="dependencies/index.json">Download the complete graph data</a>.</p>'),
    "coverage/index.html": explorer("What the sources cover - ATLAS", "../"),
    "404.html": page("ATLAS", '<script src="/assets/javascripts/bundle.js"></script>'),
    "wiki/index.html": explorer("ATLAS roadmap - ATLAS", "../"),
    # A page whose fallback link downloads the explorer's data, and which preloads the map's index: both must stay
    # where the links lead.
    "wiki/Logic/first-order-syntax/index.html": explorer(
        "First-order syntax - ATLAS", "../../../",
        '<link rel="preload" href="../../../dependencies/map/data/index.json" as="fetch" crossorigin>\n'
        '<div data-graph-src="../../../dependencies/scopes/Logic/first-order-syntax.json" '
        'data-catalog-src="../../../dependencies/index.json"></div>\n'
        '<a href="../../../dependencies/index.json" download>Download the complete graph data</a>\n'
        '<a href="../../../mathlib/Topology.Basic.html#IsOpen.union">IsOpen.union</a>'),
    # The book's redirect pages at its old addresses under roadmap/, each naming its page under wiki/ by its canonical
    # link: the copy leaves them out, and the site's 404 page sends their addresses on.
    "roadmap/index.html": moved("../wiki/index.html", "ATLAS roadmap"),
    "roadmap/Logic/first-order-syntax/index.html": moved("../../../wiki/Logic/first-order-syntax/index.html",
                                                         "First-order syntax"),
    # Other pages under roadmap/ are stored as the book's are: the card hook's notice at a retired address, and a
    # redirect page whose page the site does not have.
    "roadmap/Logic/old.html": page("This page moved - ATLAS", '<h1>This page moved</h1>\n<div class="bp-moved"><p>'
                                   '<a href="../../wiki/Logic/first-order-syntax/index.html">Continue</a></p></div>'),
    "roadmap/Logic/gone.html": moved("../../wiki/Logic/gone.html", "Gone"),
    # A page that runs no explorer and links to the catalog with a query and a fragment, and names it in its text and
    # at another site.
    "sources/notes.html": page("Notes - ATLAS", '<p>The catalog, dependencies/index.json:</p>\n'
                                                '<a href=\'../dependencies/index.json?v=2#nodes\'>catalog</a>\n'
                                                '<a href="https://example.test/atlas-lean/dependencies/index.json">'
                                                'elsewhere</a>'),
    "dependencies/map/index.html": ('<!doctype html>\n<html lang="en">\n<head>\n<title>ATLAS roadmap · map</title>\n'
                                    '<script defer src="../../javascripts/project-map.js"></script>\n</head>\n'
                                    '<body class="pm-page"></body>\n</html>\n'),
    # The catalog names each scope's graph data, which the explorer fetches; the copy stores it gzipped.
    "dependencies/index.json": json.dumps({"nodes": [{"id": "roadmap", "title": "ATLAS roadmap"}] * 50 + [
        {"id": "Logic/first-order-syntax", "data_url": "scopes/Logic/first-order-syntax.json"}]}),
    "dependencies/scopes/Logic/first-order-syntax.json": json.dumps({"nodes": [{"id": "Logic"}] * 50}),
    "dependencies/map/data/index.json": json.dumps({"regions": [{"id": "Logic", "file": "0f.json"}] * 20}),
    "dependencies/map/data/parts/0f.json": json.dumps({"part": "0f", "nodes": list(range(500))}),
    "dependencies/map/data/search.json": json.dumps({"rows": [["Logic", "first-order syntax"]] * 100}),
    "dependencies/map/data/relations.json": json.dumps({"uses": [[0, 1]] * 200}),
    "dependencies/scopes/Logic/first-order-syntax.html": page("This page moved - ATLAS"),
    "publication.json": json.dumps({"files": {"index.html": "0" * 64}}),
    "tasks.json": json.dumps({"items": [{"node_id": "Logic/first-order-syntax"}] * 20}),
    "search/search_index.json": json.dumps({"docs": [{"location": "mathlib/Topology.Basic.html", "title": "T"}]}),
    "mathlib/index.html": page("Mathlib - ATLAS", '<a href="Topology.Basic.html#IsOpen.union">IsOpen.union</a>'),
    "mathlib/Topology.Basic.html": page("Mathlib.Topology.Basic - ATLAS",
                                        '<div class="ml-decl" id="IsOpen.union">' + "theorem IsOpen.union " * 200 + "</div>"),
    "mathlib/Topology/topological-spaces/index.html": page("Topological spaces &amp; maps - ATLAS"),
    "javascripts/blueprint-dag.js": "// the explorer\n",
    "javascripts/project-map.js": "// the map\n",
    "assets/stylesheets/main.css": "body { margin: 0 }\n",
    "stylesheets/mathlib.css": ".ml-decl { margin: 0 }\n",
}
# The wiki layer names the catalog's SHA-256, which the explorer compares with that of the catalog it fetched.
SITE["dependencies/wiki-links.json"] = json.dumps({
    "schema": "autoform-wiki-links/v1", "availability": "complete", "references": [[50, 0]], "unavailable_sources": [],
    "index_sha256": hashlib.sha256(SITE["dependencies/index.json"].encode()).hexdigest()})
PACKED = ["mathlib/Topology.Basic.html", "mathlib/Topology/topological-spaces/index.html", "mathlib/index.html",
          "wiki/index.html", "wiki/Logic/first-order-syntax/index.html", "roadmap/Logic/gone.html",
          "roadmap/Logic/old.html"]
# The bundles of the stored pages, one a folder here, as none reaches the size that starts a new one.
BUNDLES = ["mathlib/packed-0.bin", "mathlib/Topology/topological-spaces/packed-0.bin", "wiki/packed-0.bin",
           "wiki/Logic/first-order-syntax/packed-0.bin", "roadmap/Logic/packed-0.bin"]
# The book's redirect pages at its old addresses, which the copy leaves out.
LEFT_OUT = ["roadmap/index.html", "roadmap/Logic/first-order-syntax/index.html"]
EXPLORER = ["index.html", "coverage/index.html", "dependencies/map/index.html"]
DATA = ["dependencies/map/data/parts/0f.json", "dependencies/map/data/relations.json",
        "dependencies/map/data/search.json", "dependencies/scopes/Logic/first-order-syntax.json"]
# The files that pack changes: the catalog, whose data_url values it changes and which it stores as its .gz with a note
# at its address, and the wiki layer's digest of the catalog.
REWRITTEN = ["dependencies/index.json", "dependencies/wiki-links.json"]
CATALOG = "dependencies/index.json"
# The page that pack changes, besides those it stores and those that run the explorer, for its link to the catalog.
LINKING = ["sources/notes.html"]

# Autoform's manifest of the render, which nothing in the site reads: the copy publishes it as publication.json.gz.
MANIFEST = "publication.json"
# A relative address in an attribute that a browser follows or loads: a link, a preload or a script.
LINK = re.compile(r'\s(?:href|src)="(?![a-z]+:|/|#)([^"#?]*)')


def copied(path: str) -> bytes:
    """The page at `path` of SITE as the copy publishes it: its links to the catalog name the catalog's stored copy."""
    return re.sub(rb'(href=["\'][./]*dependencies/index\.json)', rb"\1.gz", SITE[path].encode())


def write_site(root: Path, files: dict[str, str]) -> None:
    for path, content in files.items():
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_text(content, encoding="utf-8")


def tree(root: Path) -> dict[str, bytes]:
    return {path.relative_to(root).as_posix(): path.read_bytes() for path in root.rglob("*") if path.is_file()}


def zlib_breaking(member: bytes) -> bytes:
    """*member* with one byte of its compressed data changed so that zlib itself refuses it (zlib.error)."""
    for at in range(10, len(member) - 8):
        spoiled = member[:at] + bytes([member[at] ^ 0xFF]) + member[at + 1:]
        try:
            gzip.decompress(spoiled)
        except zlib.error:
            return spoiled
        except (OSError, EOFError):
            pass
    raise AssertionError("no single byte change makes zlib refuse the member")


def tampered(page: bytes, size: int) -> bytes:
    """The gzip member of another page than *page*, one byte changed, whose length is *size*, as pack writes members."""
    for at in range(len(page)):
        for byte in b"xyz":
            other = page[:at] + bytes([byte]) + page[at + 1:]
            if other != page and len(member := packing.deflate(other)) == size:
                return member
    raise AssertionError("no one-byte change keeps the member's length")


def stored_page(out: Path, path: str) -> tuple[str, int, int, bytes]:
    """The place a small page of the copy names, and the member of its folder's bundle there, which must end with the
    trailer the place names."""
    name, at, size, trailer = re.search(r' data-packed="([^",]+),([0-9]+),([0-9]+),([0-9a-f]{16})"',
                                        (out / path).read_text()).groups()
    data = (out / posixpath.dirname(path) / name).read_bytes()
    member = data[int(at):int(at) + int(size)]
    assert member[-8:].hex() == trailer, (path, trailer)
    return name, int(at), int(size), member


class PackTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        self.site, self.out = self.root / "site", self.root / "out"
        write_site(self.site, SITE)
        self.report = packing.pack(self.site, self.out)

    def test_pages_under_mathlib_roadmap_and_wiki_become_small_pages_that_open_their_stored_copy(self):
        for path in PACKED:
            original = (self.site / path).read_bytes()
            name, at, size, member = stored_page(self.out, path)
            self.assertEqual((name, len(member)), ("packed-0.bin", size))
            # The page as the copy publishes it: its link to the catalog, if any, names the catalog's stored copy.
            self.assertEqual(member, packing.deflate(copied(path)))
            self.assertEqual(gzip.decompress(member), copied(path))
            self.assertFalse((self.out / f"{path}.gz").exists(), path)
            small = (self.out / path).read_text(encoding="utf-8")
            title = re.search(r"<title>(.*)</title>", original.decode()).group(1)
            self.assertIn(f"<title>{title}</title>", small)
            src, place = re.search(r'<script src="([^"]+)" data-packed="([^"]+)"></script>', small).groups()
            src, _, version = src.partition("?")
            self.assertEqual(posixpath.normpath(posixpath.join(posixpath.dirname(path), src)), packing.LOADER_PATH)
            self.assertEqual(version, "v=4")
            self.assertEqual(place, f"packed-0.bin,{at},{size},{member[-8:].hex()}")
            self.assertEqual(small.count("<script"), 1)
            # A note that says why the page needs JavaScript, shown after two seconds, in one block of the archive.
            self.assertIn("<p>This page is stored compressed: it opens with JavaScript.</p>", small)
            self.assertIn("p{animation:h 2s step-end}@keyframes h{0%{visibility:hidden}}", small)
            self.assertLess(small.index("<p>"), small.index("<script"))
            self.assertLessEqual(len(small.encode()), 512)
        logic = "wiki/Logic/first-order-syntax/index.html"
        self.assertEqual(copied(logic), SITE[logic].replace('<a href="../../../dependencies/index.json" download>',
                                                            '<a href="../../../dependencies/index.json.gz" download>')
                         .encode())
        self.assertIn(b'data-catalog-src="../../../dependencies/index.json"', copied(logic))
        member = packing.deflate((self.site / "mathlib/Topology/topological-spaces/index.html").read_bytes())
        # The place ends with the member's gzip trailer, its CRC-32 and length, by which the loader knows the member.
        self.assertIn(f'src="../../../javascripts/pages-packing.js?v=4" data-packed="packed-0.bin,0,{len(member)},'
                      f'{member[-8:].hex()}"',
                      (self.out / "mathlib/Topology/topological-spaces/index.html").read_text())
        # A folder's bundle holds its pages one after another, in the order of their paths, and nothing else.
        index, basic = (packing.deflate((self.site / f"mathlib/{name}").read_bytes())
                        for name in ("index.html", "Topology.Basic.html"))
        self.assertEqual((self.out / "mathlib/packed-0.bin").read_bytes(), basic + index)
        self.assertEqual(stored_page(self.out, "mathlib/index.html")[1:3], (len(basic), len(index)))

    def test_check_inflates_each_member_to_the_page_with_its_catalog_links_rewritten(self):
        # check inflates each stored page's member and compares it with the page as the copy publishes it, its links to
        # the catalog naming the catalog's stored copy, not with the site's page. The page names the stored copy in
        # its text too, so that the member of the page as built and that of the page as rewritten have one length:
        # the member deflated from the page as built then fits the place that the small page names.
        path = "wiki/Same/index.html"
        built = page("Same - ATLAS", '<p>The catalog, stored as dependencies/index.json.gz.</p>\n'
                                     '<a href="../../dependencies/index.json">catalog</a>').encode()
        rewritten, changed = packing.pages_links(path, built)
        self.assertEqual((changed, rewritten), (1, built.replace(b'index.json">', b'index.json.gz">')))
        self.assertEqual(len(packing.deflate(built)), len(packing.deflate(rewritten)))
        site, out = self.root / "site-same", self.root / "out-same"
        write_site(site, {**SITE, path: built.decode()})
        packing.pack(site, out)
        self.assertEqual(packing.check(site, out), [])
        name, at, size, member = stored_page(out, path)
        self.assertEqual(gzip.decompress(member), rewritten)
        # The member deflated from the page as built, in place of pack's, at the place the small page names.
        bundle = out / posixpath.dirname(path) / name
        data = bundle.read_bytes()
        bundle.write_bytes(data[:at] + packing.deflate(built) + data[at + size:])
        errors = packing.check(site, out)
        self.assertIn(f"{path}: its member in wiki/Same/{name} at {at}, {size} bytes, does not inflate to the page",
                      errors)
        self.assertIn(f"{path}: does not come back from wiki/Same/{name} at {at}, {size} bytes, as the member pack "
                      "writes", errors)

    def test_a_folder_s_pages_start_a_new_bundle_where_the_next_would_take_one_past_the_limit(self):
        pages = {f"wiki/Big/p{n:02}.html": page(f"Page {n} - ATLAS", os.urandom(200).hex()) for n in range(30)}
        site, out = self.root / "site-big", self.root / "out-big"
        write_site(site, {**SITE, **pages})
        sizes = [len(packing.deflate((site / path).read_bytes())) for path in sorted(pages)]
        limit = sum(sizes[:7]) + 1
        original = packing.BUNDLE_LIMIT
        packing.BUNDLE_LIMIT = limit
        self.addCleanup(setattr, packing, "BUNDLE_LIMIT", original)
        packing.pack(site, out)
        self.assertEqual(packing.check(site, out), [])
        places = [stored_page(out, path)[:3] for path in sorted(pages)]
        number, at = 0, 0
        for size, place in zip(sizes, places):
            if at and at + size > limit:
                number, at = number + 1, 0
            self.assertEqual(place, (f"packed-{number}.bin", at, size))
            at += size
        self.assertGreater(number, 2)
        self.assertEqual(sorted(p for p in tree(out) if p.startswith("wiki/Big/") and p.endswith(".bin")),
                         [f"wiki/Big/packed-{n}.bin" for n in range(number + 1)])
        for n in range(number + 1):
            self.assertLessEqual((out / f"wiki/Big/packed-{n}.bin").stat().st_size, limit)
        # A member that fills a bundle exactly to the limit stays in it; the next one starts a new bundle.
        packing.BUNDLE_LIMIT = sum(sizes[:7])
        packing.pack(site, self.root / "out-exact")
        self.assertEqual(packing.check(site, self.root / "out-exact"), [])
        self.assertEqual([stored_page(self.root / "out-exact", path)[:2] for path in sorted(pages)[6:8]],
                         [("packed-0.bin", sum(sizes[:6])), ("packed-1.bin", 0)])
        self.assertEqual((self.root / "out-exact/wiki/Big/packed-0.bin").stat().st_size, packing.BUNDLE_LIMIT)
        # A page larger than the limit has a bundle of its own.
        packing.BUNDLE_LIMIT = 10
        packing.pack(site, self.root / "out-tiny")
        self.assertEqual(packing.check(site, self.root / "out-tiny"), [])
        self.assertEqual(stored_page(self.root / "out-tiny", "wiki/Big/p29.html")[:2], ("packed-29.bin", 0))

    def test_every_page_loads_the_loader_by_its_versioned_address(self):
        # The small pages and the pages that run the explorer or the map name one address of the loader, with the
        # version of the small page's format as its query, so that a browser never pairs a new small page with an
        # older loader it cached; check requires it, as stub and loader_tag write it.
        self.assertEqual(packing.LOADER_VERSION, "?v=4")
        for path in PACKED + EXPLORER:
            self.assertEqual(re.findall(r'<script src="(?:\.\./)*javascripts/pages-packing\.js([^"]*)"',
                                        (self.out / path).read_text()), ["?v=4"], path)
        out = self.root / "unversioned"
        shutil.copytree(self.out, out)
        for path in (PACKED[0], EXPLORER[0]):
            (out / path).write_bytes((out / path).read_bytes().replace(b"pages-packing.js?v=4", b"pages-packing.js"))
        errors = packing.check(self.site, out)
        self.assertIn(f"{EXPLORER[0]}: is not the site's page with {packing.LOADER_PATH} loaded first in its head "
                      "and its links to the catalog naming its stored copy", errors)
        self.assertTrue(any(error.startswith(f"{PACKED[0]}: not the small page that opens it") for error in errors),
                        errors)

    def test_other_pages_that_run_the_explorer_or_the_map_load_the_loader_before_any_other_script(self):
        for path in EXPLORER:
            packed = (self.out / path).read_bytes()
            src = re.match(rb'(?s).*?<head><script src="([^"]+)"></script>', packed).group(1).decode()
            file, _, version = src.partition("?")
            self.assertEqual(posixpath.normpath(posixpath.join(posixpath.dirname(path), file)), packing.LOADER_PATH)
            self.assertEqual(version, "v=4")
            self.assertEqual(packed.replace(f'<script src="{src}"></script>'.encode(), b"", 1), copied(path))
            self.assertLess(packed.index(b"pages-packing.js"), packed.index(b"<script", packed.index(b"</script>")))

    def test_the_map_s_data_is_stored_gzipped_with_nothing_at_its_address(self):
        for path in DATA:
            self.assertEqual(gzip.decompress((self.out / f"{path}.gz").read_bytes()), (self.site / path).read_bytes())
            self.assertFalse((self.out / path).exists(), path)
        self.assertTrue(all(packing.is_data(path) for path in DATA))
        # The map's index, which pages preload, and the data that pages link to or that is read outside the site stay
        # as built.
        for path in ("dependencies/map/data/index.json", "tasks.json", "search/search_index.json"):
            self.assertFalse(packing.is_data(path), path)
            self.assertEqual((self.out / path).read_bytes(), (self.site / path).read_bytes(), path)
            self.assertFalse((self.out / f"{path}.gz").exists(), path)

    def test_publication_json_is_stored_gzipped_with_nothing_at_its_address(self):
        original, stored = (self.site / MANIFEST).read_bytes(), (self.out / f"{MANIFEST}.gz").read_bytes()
        self.assertEqual(gzip.decompress(stored), original)
        self.assertFalse((self.out / MANIFEST).exists())
        self.assertFalse((self.out / MANIFEST).is_symlink())
        self.assertEqual([path for path in tree(self.out) if "publication" in path], [f"{MANIFEST}.gz"])
        # Stored as the other .gz files are: level 9, no name and no time stamp in the header.
        self.assertEqual(stored, gzip.compress(original, compresslevel=9, mtime=0))
        self.assertEqual((stored[:4], stored[4:8]), (b"\x1f\x8b\x08\x00", b"\x00\x00\x00\x00"))
        # Only the root's manifest: a file of that name elsewhere is copied as it is. No page fetches the manifest, so
        # the loader's rule, is_data, leaves it out.
        self.assertTrue(packing.is_stored(MANIFEST))
        self.assertFalse(packing.is_data(MANIFEST))
        for path in ("wiki/publication.json", "publication.json.gz", "Publication.json", "tasks.json"):
            self.assertFalse(packing.is_stored(path), path)
        self.assertEqual(packing.check(self.site, self.out), [])
        # check fails if the stored copy is missing, is not gzip, or does not inflate to the site's file, and if the
        # plain file is left in the copy.
        cases = {
            "missing": (lambda out: (out / f"{MANIFEST}.gz").unlink(), f"{MANIFEST}.gz: missing"),
            "corrupt": (lambda out: (out / f"{MANIFEST}.gz").write_bytes(stored[:-8]), f"{MANIFEST}.gz: not gzip"),
            "other": (lambda out: (out / f"{MANIFEST}.gz").write_bytes(packing.deflate(b"{}")),
                      f"{MANIFEST}.gz: does not inflate to {MANIFEST}"),
            "plain": (lambda out: shutil.copyfile(self.site / MANIFEST, out / MANIFEST),
                      f"{MANIFEST}: copied plain, though it is stored as {MANIFEST}.gz"),
            "moved": (lambda out: (out / f"{MANIFEST}.gz").rename(out / "dependencies" / f"{MANIFEST}.gz"),
                      f"{MANIFEST}.gz: missing"),
            # A corruption that zlib itself refuses (zlib.error) is reported too, not raised.
            "zlib": (lambda out: (out / f"{MANIFEST}.gz").write_bytes(zlib_breaking(stored)),
                     f"{MANIFEST}.gz: not gzip"),
        }
        for name, (spoil, expected) in cases.items():
            with self.subTest(name):
                out = self.root / f"manifest-{name}"
                shutil.copytree(self.out, out)
                spoil(out)
                errors = packing.check(self.site, out)
                self.assertTrue(any(error.startswith(expected) for error in errors), errors)

    def test_every_other_file_is_copied_unchanged_and_the_loader_is_added(self):
        packed = tree(self.out)
        for path, content in SITE.items():
            if path not in PACKED + EXPLORER + DATA + REWRITTEN + LINKING + LEFT_OUT + [MANIFEST]:
                self.assertEqual(packed[path], content.encode(), path)
        # A page that runs no explorer is changed in its links to the catalog alone; text and other sites are not.
        self.assertEqual(packed["sources/notes.html"], SITE["sources/notes.html"].replace(
            "'../dependencies/index.json?v=2#nodes'", "'../dependencies/index.json.gz?v=2#nodes'").encode())
        self.assertEqual(packed["sources/notes.html"], copied("sources/notes.html"))
        self.assertEqual(packed[packing.LOADER_PATH], (ROOT / "scripts" / "website" / "pages_packing.js").read_bytes())
        self.assertEqual(set(packed), set(SITE) - set(DATA) - {MANIFEST} - set(LEFT_OUT)
                         | {f"{p}.gz" for p in DATA + [MANIFEST, CATALOG]} | set(BUNDLES) | {packing.LOADER_PATH})
        # Every address a page of the copy links to, preloads or loads still has its file: the data download, now the
        # catalog's stored copy, the map's index and the Mathlib page's small page among them. So does every file that
        # the copy's catalog names. No page links to the catalog's own address, which holds only a note.
        links = set()
        for path, content in SITE.items():
            # The pages of the copy, but the redirect page whose page the site does not have, which links nowhere.
            if path.endswith(".html") and path not in LEFT_OUT + ["roadmap/Logic/gone.html"]:
                links |= {posixpath.normpath(posixpath.join(posixpath.dirname(path), href))
                          for href in LINK.findall(copied(path).decode())}
        catalog = json.loads(gzip.decompress(packed["dependencies/index.json.gz"]))["nodes"]
        links |= {posixpath.join("dependencies", node["data_url"]) for node in catalog if "data_url" in node}
        for link in ("dependencies/index.json.gz", "dependencies/map/data/index.json", "mathlib/Topology.Basic.html",
                     "dependencies/scopes/Logic/first-order-syntax.json.gz"):
            self.assertIn(link, links)
        self.assertNotIn(CATALOG, links)
        for link in links:
            self.assertIn(link + "index.html" if link.endswith("/") else link, packed)

    def test_the_catalog_names_the_explorer_s_data_by_its_stored_address_and_the_wiki_layer_stays_bound_to_it(self):
        site = (self.site / "dependencies/index.json").read_bytes()
        stored = (self.out / "dependencies/index.json.gz").read_bytes()
        catalog = gzip.decompress(stored)
        # The copy's catalog is stored gzipped, as the other .gz files are; only the data_url of the stored scope file
        # changes, by ".gz". The loader answers the explorer's fetch of the catalog with it (is_fetched).
        self.assertEqual(stored, packing.deflate(catalog))
        self.assertEqual(catalog, site.replace(b'"scopes/Logic/first-order-syntax.json"',
                                               b'"scopes/Logic/first-order-syntax.json.gz"', 1))
        self.assertTrue(packing.is_fetched(CATALOG) and packing.is_stored(CATALOG))
        self.assertFalse(packing.is_data(CATALOG))
        # Its address holds only a note, which names the stored copy, as JSON that is no catalog: the explorer of an
        # older loader, which fetches the address itself, finds no catalog there and says so.
        note = (self.out / CATALOG).read_bytes()
        self.assertEqual(note, packing.CATALOG_NOTE)
        self.assertEqual(json.loads(note)["stored_as"], "index.json.gz")
        self.assertNotIn("schema", json.loads(note))
        self.assertNotIn("nodes", json.loads(note))
        self.assertLess(len(note), 512)
        # The wiki layer names the SHA-256 of the copy's catalog as stored, the bytes the explorer hashes when the
        # loader answers its fetch with the inflated file, and nothing else in it changes.
        links = (self.out / "dependencies/wiki-links.json").read_bytes()
        digests = [hashlib.sha256(data).hexdigest().encode() for data in (site, catalog)]
        self.assertEqual(json.loads(links)["index_sha256"], digests[1].decode())
        self.assertEqual(links, (self.site / "dependencies/wiki-links.json").read_bytes().replace(*digests))
        # A layer bound to another catalog is left as it is.
        stale = links.replace(digests[1], b"0" * 64)
        self.assertEqual(packing.pages_wiki_links(stale, site), stale)
        # The change is made on the bytes, before a query or a fragment, and only to a data_url that names a stored
        # data file; a "data_url" inside a string is text.
        before = (b'{"nodes":[{"data_url":"../dependencies.json"},{"data_url":"scopes\\/a%20b.json?v=2#n"},'
                  b'{"data_url" : "chapters/C.json","title":"a \\"data_url\\":\\"scopes/b.json\\""},'
                  b'{"data_url":"https://example.test/dependencies/scopes/c.json"},{"data_url":"scopes/d.html"}]}')
        after = packing.pages_catalog(before)
        self.assertEqual(after, before.replace(b"a%20b.json", b"a%20b.json.gz").replace(b"C.json", b"C.json.gz"))
        self.assertEqual(json.loads(after)["nodes"][1]["data_url"], "scopes/a%20b.json.gz?v=2#n")
        self.assertEqual([name for _found, name in packing.stored_urls(before)],
                         ["dependencies/scopes/a b.json", "dependencies/chapters/C.json"])

    def test_check_passes_and_packing_is_deterministic(self):
        self.assertEqual(packing.check(self.site, self.out), [])
        again = self.root / "again"
        self.assertEqual(packing.pack(self.site, again), self.report)
        self.assertEqual(tree(again), tree(self.out))
        sizes = {path: len(content.encode()) for path, content in SITE.items()}
        stored = sum((self.out / p).stat().st_size for p in PACKED + BUNDLES)
        deflated = sum((self.out / f"{p}.gz").stat().st_size for p in DATA)
        manifest = (self.out / f"{MANIFEST}.gz").stat().st_size
        loaded = sum((self.out / p).stat().st_size for p in EXPLORER)
        pages, data, others, rewritten, linking, left = (sum(sizes[p] for p in paths) for paths in
                                                         (PACKED, DATA, EXPLORER, REWRITTEN, LINKING, LEFT_OUT))
        written = sum((self.out / p).stat().st_size for p in [f"{CATALOG}.gz"] + REWRITTEN)
        total = sum(len(content) for content in tree(self.out).values())
        self.assertEqual(self.report, [
            f"pages under mathlib/, roadmap/ and wiki/: 7 pages, {pages:,} bytes, stored with their small pages in "
            f"{stored:,} bytes, in 5 bundles of 5 folders",
            f"the book's redirect pages at its old addresses under roadmap/, left out for the 404 page to send on to "
            f"wiki/: 2 pages, {left:,} bytes",
            f"the data under dependencies/map/data/, dependencies/scopes/, dependencies/chapters/ but the map's "
            f"index.json: 4 files, {data:,} bytes, stored in {deflated:,} bytes",
            f"publication.json, Autoform's manifest of the render, stored as publication.json.gz alone: 1 files, "
            f"{sizes[MANIFEST]:,} bytes, stored in {manifest:,} bytes",
            f"other pages that run the explorer or the map, loading {packing.LOADER_PATH} first: 3 pages, "
            f"{others:,} -> {loaded:,} bytes",
            f"dependencies/index.json, with .gz after its 1 data_url values of stored files, stored as "
            f"dependencies/index.json.gz with a note at its address, and dependencies/wiki-links.json, bound to it: "
            f"2 files, {rewritten:,} -> {written:,} bytes",
            f"links to dependencies/index.json, naming dependencies/index.json.gz instead: 3 links in 3 pages, of "
            f"which 1 other pages, {linking:,} -> {linking + 3:,} bytes",
            f"other files, copied unchanged: {len(SITE) - 20} files, "
            f"{sum(sizes.values()) - left - pages - data - sizes[MANIFEST] - others - rewritten - linking:,} bytes",
            f"site: {len(SITE)} files, {sum(sizes.values()):,} bytes -> {len(SITE) + 5} files, {total:,} bytes, "
            f"with {packing.LOADER_PATH}",
        ])

    def test_the_books_redirect_pages_at_its_old_addresses_are_left_out(self):
        # A page under roadmap/ is left out when its canonical link names the file at the same path under wiki/, which
        # the site has; check then requires it to be absent. Nothing else under roadmap/ is: the card hook's notice and
        # a redirect page whose page the site does not have are stored as the book's pages are.
        self.assertEqual(packing.left_out(self.site, packing.site_files(self.site)), set(LEFT_OUT))
        for path in LEFT_OUT:
            self.assertFalse((self.out / path).exists(), path)
        out = self.root / "with-redirect"
        shutil.copytree(self.out, out)
        (out / LEFT_OUT[0]).write_text(SITE[LEFT_OUT[0]], encoding="utf-8")
        self.assertEqual(packing.check(self.site, out), [f"{LEFT_OUT[0]}: not a file of the packed site"])
        # The canonical link is read as the page writes it, escaped and percent-encoded; a page that names another
        # page under wiki/, or that is too large to be a redirect page, is no redirect page of the book's.
        cases = {
            "roadmap/Logic/a b.html": (moved("../../wiki/Logic/a%20b.html", "A &amp; B"), True),
            "roadmap/Logic/q.html": (moved("../../wiki/Logic/q.html?x=1&amp;y=2", "Q"), True),
            "roadmap/Logic/other.html": (moved("../../wiki/Logic/a%20b.html", "Other"), False),
            "roadmap/Logic/large.html": (moved("../../wiki/Logic/large.html", "L" * packing.REDIRECT_LIMIT), False),
            "roadmap/Logic/none.html": (page("No canonical"), False),
            "mathlib/Logic/x.html": (moved("../../wiki/Logic/x.html", "Not the book"), False),
        }
        site = self.root / "cases"
        write_site(site, {**{path: content for path, (content, _) in cases.items()},
                          **{f"wiki/{path.split('/', 1)[1]}": page("Live") for path in cases}})
        self.assertEqual(packing.left_out(site, packing.site_files(site)),
                         {path for path, (_, left) in cases.items() if left})

    def test_check_reports_every_departure_from_the_site(self):
        mathlib_page, explorer_page = PACKED[0], EXPLORER[1]
        map_part, map_index = DATA[0], "dependencies/map/data/index.json"
        tag = packing.loader_tag(explorer_page)

        bundle = "mathlib/packed-0.bin"

        def bad_gzip(out):
            data = (out / bundle).read_bytes()
            (out / bundle).write_bytes(b"x" * 20 + data[20:])

        def other_content(out):
            other = packing.deflate(b"<p>another page</p>")
            name, at, size, _ = stored_page(out, mathlib_page)
            (out / mathlib_page).write_bytes(packing.stub(mathlib_page, (self.site / mathlib_page).read_bytes(),
                                                          name, at, other))
            data = (out / bundle).read_bytes()
            (out / bundle).write_bytes(data[:at] + other + data[at + size:])

        def other_trailer(out):
            path = out / mathlib_page
            small = path.read_bytes()
            trailer = re.search(rb',([0-9a-f]{16})"', small).group(1)
            path.write_bytes(small.replace(trailer, b"0" * 16))

        def other_stream(out):
            # A member of the same length whose deflate stream is another page's: caught by inflating it too.
            _name, at, size, _member = stored_page(out, mathlib_page)
            other = tampered((self.site / mathlib_page).read_bytes(), size)
            data = (out / bundle).read_bytes()
            (out / bundle).write_bytes(data[:at] + other + data[at + size:])

        def other_encoding(out):
            # The same page, with the same length and trailer, but a time stamp in the gzip header: it inflates to the
            # page, yet it is not the member pack writes.
            _name, at, size, member = stored_page(out, mathlib_page)
            data = (out / bundle).read_bytes()
            (out / bundle).write_bytes(data[:at] + member[:4] + b"\x01\x00\x00\x00" + member[8:] + data[at + size:])

        def missing_stored(out):
            (out / bundle).unlink()

        def longer_bundle(out):
            with open(out / bundle, "ab") as file:
                file.write(b"\0")

        def elsewhere(out):
            name, _at, _size, member = stored_page(out, PACKED[2])
            (out / PACKED[2]).write_bytes(packing.stub(PACKED[2], (self.site / PACKED[2]).read_bytes(), name, 0,
                                                       member))

        def old_copy(out):
            (out / f"{mathlib_page}.gz").write_bytes(packing.deflate((self.site / mathlib_page).read_bytes()))

        def missing_file(out):
            (out / "dependencies/index.json").unlink()

        def other_title(out):
            path = out / mathlib_page
            path.write_bytes(path.read_bytes().replace(b"Mathlib.Topology.Basic", b"Elsewhere"))

        def plain_page(out):
            shutil.copyfile(self.site / mathlib_page, out / mathlib_page)

        def no_loader(out):
            shutil.copyfile(self.site / explorer_page, out / explorer_page)

        def loader_twice(out):
            path = out / explorer_page
            path.write_bytes(path.read_bytes().replace(b"</head>", tag + b"</head>"))

        def loader_late(out):
            path = out / explorer_page
            path.write_bytes(path.read_bytes().replace(tag, b"").replace(b"</head>", tag + b"</head>"))

        def changed_file(out):
            (out / "tasks.json").write_text("{}")

        def bad_data(out):
            (out / f"{map_part}.gz").write_bytes(b"not gzip")

        def other_data(out):
            (out / f"{map_part}.gz").write_bytes(packing.deflate(b"{}"))

        def missing_data(out):
            (out / f"{map_part}.gz").unlink()

        def plain_data(out):
            shutil.copyfile(self.site / map_part, out / map_part)

        def plain_catalog(out):
            shutil.copyfile(self.site / "dependencies/index.json", out / "dependencies/index.json")

        def missing_catalog(out):
            (out / f"{CATALOG}.gz").unlink()

        def linked_note(out):
            # The note's bytes, at a symbolic link to a file outside the copy.
            note = out.parent / f"{out.name}-note.json"
            note.write_bytes(packing.CATALOG_NOTE)
            (out / CATALOG).unlink()
            (out / CATALOG).symlink_to(note)

        def site_catalog(out):
            (out / f"{CATALOG}.gz").write_bytes(packing.deflate((self.site / CATALOG).read_bytes()))

        def explorer_link(out):
            # The home page with the loader but its download link still at the catalog's own address.
            (out / "index.html").write_bytes(packing.with_loader("index.html", SITE["index.html"].encode()))

        def other_link(out):
            shutil.copyfile(self.site / LINKING[0], out / LINKING[0])

        def stored_link(out):
            # The book page stored as the site has it, its download link at the catalog's own address, with the
            # small page that names that member: the member is not the one pack writes.
            path = "wiki/Logic/first-order-syntax/index.html"
            member = packing.deflate(SITE[path].encode())
            (out / path).write_bytes(packing.stub(path, SITE[path].encode(), "packed-0.bin", 0, member))
            (out / posixpath.dirname(path) / "packed-0.bin").write_bytes(member)

        def missing_scope(out):
            (out / f"{DATA[3]}.gz").unlink()

        def stale_wiki_links(out):
            shutil.copyfile(self.site / "dependencies/wiki-links.json", out / "dependencies/wiki-links.json")

        def stored_index(out):
            (out / f"{map_index}.gz").write_bytes(packing.deflate((out / map_index).read_bytes()))
            (out / map_index).unlink()

        def changed_loader(out):
            (out / packing.LOADER_PATH).write_text("// another script\n")

        def extra(out):
            (out / "mathlib/extra.html").write_text("<p>extra</p>")

        def link(out):
            (out / "assets/link.css").symlink_to(out / "assets/stylesheets/main.css")

        loads = f"{explorer_page}: is not the site's page with {packing.LOADER_PATH} loaded first"
        cases = {
            bad_gzip: f"{mathlib_page}: does not come back from {bundle}",
            other_content: f"{mathlib_page}: not the small page that opens it from packed-0.bin",
            other_trailer: f"{mathlib_page}: not the small page that opens it from packed-0.bin",
            other_encoding: f"{mathlib_page}: does not come back from {bundle}",
            other_stream: f"{mathlib_page}: its member in {bundle} at 0, ",
            missing_stored: f"{bundle}: missing", longer_bundle: f"{bundle}: has ",
            elsewhere: f"{PACKED[2]}: names packed-0.bin at 0, not where pack puts it",
            old_copy: f"{mathlib_page}.gz: not a file of the packed site",
            missing_file: "dependencies/index.json: is not the note that names dependencies/index.json.gz",
            other_title: f"{mathlib_page}: not the small page", plain_page: f"{mathlib_page}: not the small page",
            no_loader: loads, loader_twice: loads, loader_late: loads,
            changed_file: "tasks.json: differs from the site's file",
            bad_data: f"{map_part}.gz: not gzip", other_data: f"{map_part}.gz: does not inflate to",
            missing_data: f"{map_part}.gz: missing",
            plain_data: f"{map_part}: copied plain, though it is stored as {map_part}.gz",
            plain_catalog: "dependencies/index.json: is not the note that names dependencies/index.json.gz",
            missing_catalog: "dependencies/index.json.gz: missing",
            linked_note: "dependencies/index.json: a symbolic link",
            site_catalog: "dependencies/index.json.gz: does not inflate to the site's dependencies/index.json with "
                          ".gz after each data_url of a stored data file",
            explorer_link: "index.html: is not the site's page with javascripts/pages-packing.js loaded first in its "
                           "head and its links to the catalog naming its stored copy",
            other_link: f"{LINKING[0]}: differs from the site's file with its links to the catalog naming its stored "
                        "copy",
            stored_link: "wiki/Logic/first-order-syntax/index.html: not the small page that opens it from "
                         "packed-0.bin, with its member's length and trailer",
            missing_scope: f"dependencies/index.json: a data_url names {DATA[3]}.gz, which is not a file",
            stale_wiki_links: "dependencies/wiki-links.json: is not the site's file bound to the packed",
            stored_index: f"{map_index}: missing",
            changed_loader: f"{packing.LOADER_PATH}: not scripts/website/pages_packing.js",
            extra: "mathlib/extra.html: not a file of the packed site", link: "assets/link.css: a symbolic link",
        }
        for spoil, expected in cases.items():
            with self.subTest(spoil.__name__):
                out = self.root / spoil.__name__
                shutil.copytree(self.out, out)
                spoil(out)
                errors = packing.check(self.site, out)
                self.assertTrue(any(expected in error for error in errors), errors)

    def test_check_reports_a_member_that_zlib_refuses_without_raising(self):
        # A member with a valid gzip header whose deflate data zlib itself refuses (zlib.error): check reports it both
        # as not the member pack writes and as not inflating to its page, and raises nothing; the command line exits 1
        # with those error lines.
        page, bundle = PACKED[0], "mathlib/packed-0.bin"
        out = self.root / "zlib-member"
        shutil.copytree(self.out, out)
        _name, at, size, member = stored_page(out, page)
        spoiled = zlib_breaking(member)
        self.assertEqual((len(spoiled), spoiled[:10]), (size, member[:10]))
        with self.assertRaises(zlib.error):
            gzip.decompress(spoiled)
        data = (out / bundle).read_bytes()
        (out / bundle).write_bytes(data[:at] + spoiled + data[at + size:])
        errors = packing.check(self.site, out)
        self.assertIn(f"{page}: does not come back from {bundle} at {at}, {size} bytes, as the member pack writes",
                      errors)
        self.assertTrue(any(error.startswith(f"{page}: its member in {bundle} at {at}, {size} bytes, does not inflate "
                                             "to the page: ") for error in errors), errors)
        run = subprocess.run([sys.executable, str(SCRIPT), "check", str(self.site), str(out)], capture_output=True,
                             text=True, check=False)
        self.assertEqual(run.returncode, 1)
        self.assertIn(f"error: {page}: its member in {bundle} at {at}, {size} bytes, does not inflate", run.stderr)
        self.assertNotIn("Traceback", run.stderr)

    def test_check_fails_on_a_page_that_links_to_preloads_or_loads_a_stored_data_file(self):
        stored = "dependencies/map/data/search.json"
        cases = {
            "link": ("wiki/Logic/first-order-syntax/index.html",
                     '<a href="../../../dependencies/map/data/search.json">'),
            "preload": ("index.html",
                        '<link rel="preload" href="dependencies/map/data/search.json" as="fetch" crossorigin>'),
            "script": ("coverage/index.html", "<script src='../dependencies/map/data/search.json?v=2#x'></script>"),
            "root": ("404.html", '<A HREF="/dependencies/map/data/s%65arch.json">'),
        }
        for name, (page, tag) in cases.items():
            with self.subTest(name):
                site, out = self.root / f"site-{name}", self.root / f"out-{name}"
                write_site(site, {**SITE, page: SITE[page].replace("</body>", f"{tag}\n</body>")})
                packing.pack(site, out)
                self.assertIn(f"{page}: links to {stored}, which is stored as {stored}.gz with nothing at its address",
                              packing.check(site, out))
        # The manifest has nothing at its address either.
        site, out = self.root / "site-manifest", self.root / "out-manifest"
        manifest_link = SITE["404.html"].replace("</body>", '<a href="/publication.json">\n</body>')
        write_site(site, {**SITE, "404.html": manifest_link})
        packing.pack(site, out)
        self.assertIn(f"404.html: links to {MANIFEST}, which is stored as {MANIFEST}.gz with nothing at its address",
                      packing.check(site, out))
        # A link to the catalog in a form whose path pack cannot extend, an escaped question mark here: pack refuses
        # the site, and check says why.
        site, out = self.root / "site-unrewritable", self.root / "out-unrewritable"
        odd = SITE["404.html"].replace("</body>", '<a href="dependencies/index.json&#63;v=1">\n</body>')
        write_site(site, {**SITE, "404.html": odd})
        with self.assertRaises(ValueError) as refused:
            packing.pack(site, out)
        message = ("404.html: links to dependencies/index.json in a form that pack cannot point at "
                   "dependencies/index.json.gz")
        self.assertEqual(str(refused.exception), message)
        self.assertIn(message, packing.check(site, self.out))
        # pack points every link to the catalog at its stored copy, so a copy has none at the note's address; one
        # that had would link to the note.
        self.assertEqual(packing.linked_data("index.html", b'<a href="dependencies/index.json">'), {CATALOG})
        self.assertEqual(packing.linked_data("index.html", b'<a href="dependencies/index.json.gz">'), set())
        # A value with a second ".json", in its query, is one link, changed once.
        self.assertEqual(packing.pages_links("a/b.html", b'<a href="../dependencies/index.json?from=a.json">'),
                         (b'<a href="../dependencies/index.json.gz?from=a.json">', 1))
        self.assertEqual(packing.pages_links("a/b.html", b'<a href="../dependencies/index.json#x" download>'
                                                         b'<link rel="preload" href="/dependencies/index.json">'
                                                         b'<a href="../dependencies/index.json.gz">'),
                         (b'<a href="../dependencies/index.json.gz#x" download>'
                          b'<link rel="preload" href="/dependencies/index.json.gz">'
                          b'<a href="../dependencies/index.json.gz">', 2))
        # What only the explorer and the map read is no link: an explorer attribute, a map path, text, a script's fetch.
        for page in ('<div data-graph-src="dependencies/map/data/search.json"></div>',
                     '<div data-map-path="[[&quot;Logic&quot;,&quot;0f.json&quot;]]"></div>',
                     '<a href="x">dependencies/map/data/search.json</a>', '<a href="">parts/0f.json</a>',
                     '<script>fetch("dependencies/map/data/search.json")</script>',
                     '<a href="https://example.test/dependencies/map/data/search.json">elsewhere</a>',
                     '<link rel="preload" href="dependencies/map/data/index.json" as="fetch" crossorigin>',
                     '<div data-catalog-src="dependencies/index.json"></div>',
                     '<p>dependencies/index.json</p>'):
            self.assertEqual(packing.linked_data("index.html", page.encode()), set(), page)
            self.assertEqual(packing.pages_links("index.html", page.encode()), (page.encode(), 0), page)

    def test_pack_refuses_what_it_cannot_store_faithfully(self):
        cases = {
            "collision": {"wiki/packed-0.bin": "a bundle's name"},
            "mathlib-collision": {"mathlib/Topology/packed-12.bin": "a bundle's name"},
            "data-collision": {"dependencies/map/data/search.json.gz": "stored already"},
            "manifest-collision": {"publication.json.gz": "stored already"},
            "loader": {packing.LOADER_PATH: "// a script of the same name\n"},
            "heads": {"index.html": SITE["index.html"].replace("</body>", "<pre><head></pre></body>")},
            "named": {"index.html": SITE["index.html"].replace("</body>", f"<!-- {packing.LOADER_PATH} --></body>")},
        }
        for name, change in cases.items():
            with self.subTest(name):
                site = self.root / f"site-{name}"
                write_site(site, {**SITE, **change})
                with self.assertRaises(ValueError):
                    packing.pack(site, self.root / f"out-{name}")
        with self.assertRaises(ValueError):
            packing.pack(self.site, self.out)
        site = self.root / "site-link"
        write_site(site, SITE)
        (site / "assets/link.css").symlink_to(site / "assets/stylesheets/main.css")
        with self.assertRaises(ValueError):
            packing.pack(site, self.root / "out-link")

    def test_a_missing_or_unreadable_site_is_refused_not_packed_empty(self):
        missing = self.root / "missing"
        with self.assertRaises(ValueError):
            packing.pack(missing, self.root / "out-missing")
        self.assertFalse((self.root / "out-missing").exists())
        self.assertTrue(packing.check(missing, self.out))
        self.assertTrue(packing.check(self.site, self.root / "missing-out"))
        linked = self.root / "linked"
        linked.symlink_to(self.site, target_is_directory=True)
        with self.assertRaises(ValueError):
            packing.pack(linked, self.root / "out-linked")
        if os.geteuid() != 0:  # root reads any directory
            closed = self.site / "mathlib/Topology"
            closed.chmod(0)
            self.addCleanup(closed.chmod, 0o755)
            with self.assertRaises(ValueError):
                packing.pack(self.site, self.root / "out-closed")

    def test_command_line(self):
        out, summary = self.root / "cli", self.root / "summary.md"
        env = {**os.environ, "GITHUB_STEP_SUMMARY": str(summary)}
        run = subprocess.run([sys.executable, str(SCRIPT), "pack", str(self.site), str(out)],
                             capture_output=True, text=True, env=env)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(run.stdout.splitlines(), self.report)
        self.assertEqual(summary.read_text().splitlines(), [f"- {line}" for line in self.report])
        run = subprocess.run([sys.executable, str(SCRIPT), "check", str(self.site), str(out)], capture_output=True, text=True)
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertFalse((out / MANIFEST).exists())
        (out / "tasks.json").write_text("{}")
        (out / f"{MANIFEST}.gz").unlink()
        run = subprocess.run([sys.executable, str(SCRIPT), "check", str(self.site), str(out)], capture_output=True, text=True)
        self.assertEqual(run.returncode, 1)
        self.assertIn("error: tasks.json: differs from the site's file", run.stderr)
        self.assertIn(f"error: {MANIFEST}.gz: missing", run.stderr)
        for args in ([str(self.site), str(out)], [str(self.root / "missing"), str(self.root / "cli-missing")]):
            run = subprocess.run([sys.executable, str(SCRIPT), "pack", *args], capture_output=True, text=True)
            self.assertEqual(run.returncode, 1)
            self.assertIn("error: ", run.stderr)


def node_fetches() -> bool:
    """Whether Node.js is there with the browser's fetch and DecompressionStream (Node.js 18 or later)."""
    if not shutil.which("node"):
        return False
    probe = "process.exit(typeof Request === 'function' && typeof DecompressionStream === 'function' ? 0 : 1)"
    return subprocess.run(["node", "-e", probe], capture_output=True).returncode == 0


# The files the fake server below serves for the loader's tests: a folder's two pages stored in its bundle, with their
# small pages as pack writes them; a small page of the copy before bundles, with its stored page; a small page whose
# bundle is missing; a page that is no small page; the map's and the explorer's stored data; the catalog, with the note
# at its address; and two folders after a deploy that removed their first page, F of pages whose members have equal
# sizes and G of pages whose members do not, with the small pages of the deploy before, "stale:", which a browser's
# cache may still give.
LOGIC, OTHER, OLD = b"<p>Logic</p>", b"<p>Other</p>", b"<p>Old</p>"
CATALOG_TEXT = '{"schema": "autoform-dag-search/v1", "nodes": [{"id": "Logic", "title": "Logique é"}]}'.encode()
EQUAL = {f"p{n}": f"<p>Page p{n}: stored in one bundle with its siblings.</p>".encode() for n in "123"}
UNEQUAL = {f"q{n}": f"<p>Page q{n}</p>".encode() + f"x{k}".encode() * k for n, k in (("1", 300), ("2", 20), ("3", 10))}


def deployed(folder: str, pages: dict[str, bytes], names: list[str], prefix: str = "") -> dict[str, bytes]:
    """A folder's small pages and bundle as pack writes them for its pages *names*, under *prefix*: "stale:" for the
    small pages alone."""
    files, at, bundle = {}, 0, b""
    for name in names:
        member = packing.deflate(pages[name])
        path = f"{folder}/{name}.html"
        files[prefix + path] = packing.stub(path, pages[name], "packed-0.bin", at, member)
        at, bundle = at + len(member), bundle + member
    if not prefix:
        files[f"{folder}/packed-0.bin"] = bundle
    return files


def loader_files() -> dict[str, bytes]:
    other, logic = packing.deflate(OTHER), packing.deflate(LOGIC)
    assert len({len(packing.deflate(page)) for page in EQUAL.values()}) == 1
    assert len({len(packing.deflate(page)) for page in UNEQUAL.values()}) == 3
    old = (b'<!doctype html><html lang="en"><meta charset="utf-8"><title>Old - ATLAS</title>'
           b"<p>This page is stored compressed: it opens with JavaScript.</p>"
           b'<script src="../../javascripts/pages-packing.js" data-packed-page="index.html.gz"></script>\n')
    return {
        "wiki/Logic/a.html": packing.stub("wiki/Logic/a.html", OTHER, "packed-0.bin", 0, other),
        "wiki/Logic/index.html": packing.stub("wiki/Logic/index.html", LOGIC, "packed-0.bin", len(other),
                                                 logic),
        "wiki/Logic/packed-0.bin": other + logic,
        "wiki/Old/index.html": old,
        # Small pages of the old form that name a stored file outside their folder: neither is fetched.
        "wiki/Evil/index.html": old.replace(b'"index.html.gz"', b'"https://evil.test/x.gz"'),
        "wiki/Up/index.html": old.replace(b'"index.html.gz"', b'"../Old/index.html.gz"'),
        "wiki/Old/index.html.gz": packing.deflate(OLD),
        "wiki/Gone/index.html": packing.stub("wiki/Gone/index.html", LOGIC, "packed-0.bin", 0, logic),
        "wiki/plain.html": b"<p>A page as built</p>",
        "dependencies/map/data/parts/0f.json.gz": packing.deflate(b'{"parts": {"Logic": {}}}'),
        "dependencies/scopes/Logic/x.json.gz": packing.deflate(b'{"nodes": []}'),
        "dependencies/chapters/Logic.json.gz": packing.deflate(b'{"nodes": [1]}'),
        "dependencies/other/x.json.gz": packing.deflate(b'{"other": true}'),
        # The catalog, stored as the copy stores it: gzipped, with the note at its address.
        "dependencies/index.json": packing.CATALOG_NOTE,
        "dependencies/index.json.gz": packing.deflate(CATALOG_TEXT),
        **deployed("wiki/F", EQUAL, ["p2", "p3"]), **deployed("wiki/F", EQUAL, ["p1", "p2", "p3"], "stale:"),
        **deployed("wiki/G", UNEQUAL, ["q2", "q3"]), **deployed("wiki/G", UNEQUAL, ["q1", "q2", "q3"], "stale:"),
        # H: the same deploy, but with the bundle of the deploy before in the browser's cache, and no stale small page.
        **deployed("wiki/H", EQUAL, ["p2", "p3"]),
        "stale:wiki/H/packed-0.bin": deployed("wiki/H", EQUAL, ["p1", "p2", "p3"])["wiki/H/packed-0.bin"],
    }


# A fake server for the loader, run by Node.js: it serves loader_files() at the site's address, a bundle's range as
# asked unless its mode is "whole", which sends the whole bundle, as a server that ignores ranges does, "short", which
# sends the whole bundle but its last byte, "wrong", which sends a range one byte later than asked, or "end", which
# sends the range asked but its last byte; a "stale:" small page in place of the current one, as a browser's cache
# does, unless the request is made past the cache ("no-cache"), or always in mode "stale"; it refuses a redirect it was
# told to refuse, as the browser does; every other GET under wiki/ or mathlib/, or of a .gz or a bundle, finds
# nothing; any other request is answered "plain". It records each request: method, URL, credentials, whether its
# signal is aborted, redirect, range, cache mode and body.
SERVER = r"""
const fs = require("fs"), vm = require("vm");
const [loaderPath, site, filesPath, mode] = process.argv.slice(1);
const files = Object.fromEntries(Object.entries(JSON.parse(fs.readFileSync(filesPath, "utf8")))
  .map(([path, data]) => [path, Buffer.from(data, "base64")]));
const calls = [];
async function server(input, init) {
  const request = new Request(input, init);
  const body = request.body ? await request.text() : null;
  const range = request.headers.get("Range");
  calls.push([request.method, request.url, request.credentials, request.signal.aborted, request.redirect, range,
              request.cache, body]);
  const file = request.url.split("?")[0].slice(site.length);
  if (file.endsWith("redirected.html")) {
    if (request.redirect === "error") throw new TypeError("Failed to fetch");
    return new Response("elsewhere");
  }
  if (request.method !== "GET") return new Response("plain");
  if (file in files) {
    const cached = files["stale:" + file] && (request.cache !== "no-cache" || mode === "stale");
    let data = cached ? files["stale:" + file] : files[file];
    const asked = /^bytes=([0-9]+)-([0-9]+)$/.exec(range || "");
    if (file.endsWith(".bin") && mode === "short") data = data.subarray(0, data.length - 1);
    if (file.endsWith(".bin") && mode === "magic") data = Buffer.concat([Buffer.from([0]), data.subarray(1)]);
    if (asked && file.endsWith(".bin") && mode !== "whole" && mode !== "short") {
      const start = Number(asked[1]) + (mode === "wrong" ? 1 : 0);
      const end = Math.min(Number(asked[2]) + (mode === "wrong" ? 1 : 0) - (mode === "end" ? 1 : 0), data.length - 1);
      return new Response(data.subarray(start, end + 1),
                          {status: 206, headers: {"Content-Range": `bytes ${start}-${end}/${data.length}`}});
    }
    const type = file.endsWith(".html") ? "text/html" : "application/octet-stream";
    return new Response(data, {headers: {"Content-Type": file.endsWith(".gz") ? "application/gzip" : type}});
  }
  if (/^(roadmap|wiki|mathlib)\//.test(file) || /\.(gz|bin)$/.test(file)) return new Response("missing", {status: 404});
  return new Response("plain");
}
"""


@unittest.skipUnless(node_fetches(), "needs Node.js 18 or later")
class LoaderTests(unittest.TestCase):
    """The loader, run by Node.js at the site's address with a fake server (SERVER): its answer to the fetches of the
    explorer and the map, and its opening of a small page."""

    SITE_URL = "https://example.test/atlas-lean/"
    # The paths below the site's root that a fetch may name; whether each is stored must follow pack_pages_site.py.
    PATHS = ["mathlib/Topology.Basic.html", "mathlib/index.html", "wiki/index.html", "wiki/Logic/a%20b.html",
             "roadmap/index.html", "roadmap/Logic/a%20b.html", "roadmap.html", "xroadmap/a.html", "roadmap/a.json",
             "wiki/Logic/", "index.html", "coverage/index.html", "404.html", "dependencies/index.json",
             "dependencies/scopes/Logic/x.html", "wiki.html", "mathlib.html", "xwiki/a.html", "wiki/a.json",
             "wiki/a.html.gz", "search/search_index.json", "dependencies/map/data/index.json",
             "dependencies/map/data/search.json", "dependencies/map/data/relations.json",
             "dependencies/map/data/parts/0f.json", "dependencies/map/data/parts/index.json",
             "dependencies/map/data/parts/", "dependencies/map/data/parts/0f.json.gz", "dependencies/map/data/a.html",
             "dependencies/map/data.json", "dependencies/map/index.html", "dependencies/scopes/Logic/x.json",
             "dependencies/chapters/Logic.json", "xdependencies/map/data/a.json", "dependencies/map/data/.json",
             "tasks.json", "publication.json", "wiki/Logic/packed-0.bin", "dependencies/index.json.gz",
             "dependencies/index.json.gz/", "xdependencies/index.json", "dependencies/index.json/x.json",
             "dependencies/wiki-links.json"]
    HARNESS = SERVER + r"""
const window = {fetch: server};
const context = {window, URL, Request, Response, DecompressionStream, TypeError, Error, String, Number,
  location: {href: site + "wiki/index.html", hash: ""},
  document: {baseURI: site + "wiki/index.html",
             currentScript: {src: site + "javascripts/pages-packing.js?v=4", getAttribute: () => null}}};
vm.createContext(context);
const loader = fs.readFileSync(loaderPath, "utf8");
vm.runInContext(loader, context);
vm.runInContext(loader, context);  // loaded twice: the fetch is wrapped once
async function read(promise) {
  try { const response = await promise; return [response.status, await response.text()]; }
  catch (error) { return [error.name, error.message]; }
}
(async () => {
  const out = {};
  let response;
  try {
    response = await window.fetch(site + "wiki/Logic/index.html?v=2", {credentials: "same-origin"});
    out.page = [response.status, response.headers.get("Content-Type"), response.url, response.redirected,
                await response.text()];
  } catch (error) { out.page = [error.name, error.message]; }
  out.first = await read(window.fetch(site + "wiki/Logic/a.html"));
  out.slash = await read(window.fetch(site + "wiki/Logic/"));
  out.old = await read(window.fetch(site + "wiki/Old/index.html"));
  out.plain = await read(window.fetch(site + "wiki/plain.html"));
  out.gone = await read(window.fetch(site + "wiki/Gone/index.html"));
  out.missing = await read(window.fetch(site + "wiki/missing.html"));
  out.redirected = await read(window.fetch(site + "wiki/redirected.html"));
  // The explorer fetches the catalog at its address, which holds only a note: the answer is the stored catalog,
  // inflated, also when asked for at the stored address that the copy's pages link to.
  response = await window.fetch(site + "dependencies/index.json", {credentials: "same-origin"});
  out.catalog = [response.status, response.headers.get("Content-Type"), response.url,
                 Buffer.from(await response.arrayBuffer()).toString("base64")];
  out.catalogStored = await (await window.fetch(site + "dependencies/index.json.gz")).text();
  out.data = await (await window.fetch(site + "dependencies/x.json")).text();
  out.post = await (await window.fetch(site + "wiki/Logic/index.html", {method: "POST", body: "{}"})).text();
  // A request object with a body reaches the browser's fetch unread.
  out.postRequest = await (await window.fetch(new Request(site + "dependencies/x.json", {method: "POST", body: "[1]"}))).text();
  out.getRequest = await read(window.fetch(new Request(site + "wiki/Logic/index.html")));
  out.relative = await read(window.fetch("Logic/index.html"));
  out.other = await (await window.fetch("https://other.test/atlas-lean/wiki/Logic/index.html")).text();
  out.outside = await (await window.fetch("https://example.test/elsewhere/wiki/Logic/index.html")).text();
  const controller = new AbortController();
  controller.abort();
  await read(window.fetch(site + "wiki/Logic/index.html", {signal: controller.signal}));
  // The map asks for its data with a URL object and a signal, and reads it with json(); the explorer reads a file
  // with the address it asked for when the answer has none (response.url || asked).
  response = await window.fetch(new URL("parts/0f.json", site + "dependencies/map/data/"),
                                {signal: new AbortController().signal});
  out.mapPart = [response.status, response.headers.get("Content-Type"), response.url, response.redirected,
                 await response.json()];
  response = await window.fetch(site + "dependencies/map/data/parts/0f.json", {credentials: "same-origin"});
  out.mapRead = [response.url || site + "dependencies/map/data/parts/0f.json", await response.text()];
  out.mapIndex = await (await window.fetch(site + "dependencies/map/data/index.json")).text();
  out.mapMissing = (await window.fetch(site + "dependencies/map/data/parts/aa.json")).status;
  response = await window.fetch(site + "dependencies/scopes/Logic/x.json", {credentials: "same-origin"});
  out.scope = await response.text();
  // The copy's catalog names the explorer's data by its stored address, which is answered the same way; the .gz
  // address of a file that is not stored data is fetched as it is.
  response = await window.fetch(site + "dependencies/scopes/Logic/x.json.gz", {credentials: "same-origin"});
  out.scopeStored = [response.status, response.headers.get("Content-Type"), response.url, await response.text()];
  out.indexStored = (await window.fetch(site + "dependencies/map/data/index.json.gz")).status;
  response = await window.fetch(site + "dependencies/chapters/Logic.json.gz", {credentials: "same-origin"});
  out.chapterStored = [response.status, response.headers.get("Content-Type"), response.url, await response.text()];
  // Outside the stored data, a .json and its .gz are fetched as they are: neither is inflated.
  out.otherPlain = await (await window.fetch(site + "dependencies/other/x.json")).text();
  out.otherStored = (await window.fetch(site + "dependencies/other/x.json.gz")).headers.get("Content-Type");
  out.calls = calls.splice(0);
  out.rule = [];
  for (const path of JSON.parse(process.argv[5])) {
    await read(window.fetch(site + path));
    out.rule.push([calls[0][1].slice(site.length), calls[0][4]]);
    calls.splice(0);
  }
  console.log(JSON.stringify(out));
})();
"""
    # A small page, opened by the loader: the document it writes, the note it shows, and what it fetched.
    OPEN = SERVER + r"""
const [, , , , , pagePath, attribute, value, hash] = process.argv;
const written = [], listeners = [];
const note = {textContent: "This page is stored compressed: it opens with JavaScript.", style: {}};
const document = {
  baseURI: site + pagePath, body: {appendChild: (node) => node},
  currentScript: {src: site + "javascripts/pages-packing.js?v=4",
                  getAttribute: (name) => name === attribute ? value : null},
  querySelector: () => note, createElement: () => ({style: {}}), addEventListener: () => {},
  open: () => written.push("open"), write: (text) => written.push(text), close: () => written.push("close"),
  getElementById: () => null};
const window = {fetch: server, addEventListener: (name) => listeners.push(name)};
const context = {window, document, URL, Request, Response, DecompressionStream, TypeError, Error, String, Number,
  decodeURIComponent, location: {href: site + pagePath + hash, hash}};
vm.createContext(context);
vm.runInContext(fs.readFileSync(loaderPath, "utf8"), context);
setTimeout(() => console.log(JSON.stringify({
  written, listeners, note: [note.textContent, note.style.visibility || null],
  calls: calls.map(call => [call[1].slice(site.length), call[2], call[4], call[5]]),
  caches: calls.map(call => call[6])})), 500);
"""

    def run_node(self, script: str, *args: str, files: dict[str, bytes] | None = None) -> dict:
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as stream:
            json.dump({path: base64.b64encode(data).decode()
                       for path, data in (loader_files() if files is None else files).items()}, stream)
        self.addCleanup(os.unlink, stream.name)
        run = subprocess.run(["node", "-e", script, str(ROOT / "scripts" / "website" / "pages_packing.js"), self.SITE_URL,
                              stream.name, *args], capture_output=True, text=True, timeout=60)
        self.assertEqual(run.returncode, 0, run.stderr)
        return json.loads(run.stdout)

    # A browser without DecompressionStream: the loader refuses a stored data file, saying why, and lets the rest
    # through.
    BARE = r"""
const fs = require("fs"), vm = require("vm");
const [loaderPath, site] = process.argv.slice(1);
const calls = [];
const window = {fetch: async (input, init) => {
  calls.push(new Request(input, init).url);
  return new Response("plain");
}};
const context = {window, URL, Request, Response, TypeError, String,
  location: {href: site + "wiki/index.html", hash: ""},
  document: {baseURI: site + "wiki/index.html",
             currentScript: {src: site + "javascripts/pages-packing.js?v=4", getAttribute: () => null}}};
vm.createContext(context);
vm.runInContext(fs.readFileSync(loaderPath, "utf8"), context);
(async () => {
  const out = {};
  try { await window.fetch(site + "dependencies/map/data/parts/0f.json"); out.data = "answered"; }
  catch (error) { out.data = [error.name, error.message]; }
  try { await window.fetch(site + "dependencies/index.json"); out.catalog = "answered"; }
  catch (error) { out.catalog = [error.name, error.message]; }
  out.page = await (await window.fetch(site + "wiki/Logic/index.html")).text();
  out.index = await (await window.fetch(site + "dependencies/map/data/index.json")).text();
  out.calls = calls.map(url => url.slice(site.length));
  console.log(JSON.stringify(out));
})();
"""

    def test_without_decompression_stream_a_stored_data_file_fails_with_the_reason(self):
        run = subprocess.run(["node", "-e", self.BARE, str(ROOT / "scripts" / "website" / "pages_packing.js"), self.SITE_URL],
                             capture_output=True, text=True, timeout=60)
        self.assertEqual(run.returncode, 0, run.stderr)
        out = json.loads(run.stdout)
        self.assertEqual(out["data"], ["TypeError", "This file is stored compressed, and this browser cannot open it: "
                                                    "it lacks DecompressionStream"])
        self.assertEqual(out["catalog"], out["data"])
        # A stored page's address still answers with its small page, as without the loader.
        self.assertEqual([out["page"], out["index"]], ["plain", "plain"])
        self.assertEqual(out["calls"], ["wiki/Logic/index.html", "dependencies/map/data/index.json"])

    def test_the_explorer_s_fetch_of_a_stored_file_is_answered_with_the_inflated_file(self):
        out = self.run_node(self.HARNESS, "range", json.dumps(self.PATHS))
        site, files = self.SITE_URL, loader_files()
        other = len(packing.deflate(OTHER))
        logic = f"bytes={other}-{other + len(packing.deflate(LOGIC)) - 1}"
        # The answer has no URL of its own, so the explorer reads the page as the one it asked for.
        self.assertEqual(out["page"], [200, "text/html; charset=utf-8", "", False, "<p>Logic</p>"])
        self.assertEqual(out["first"], [200, "<p>Other</p>"])
        self.assertEqual(out["slash"], [200, "<p>Logic</p>"])
        # A small page of the copy before bundles opens its page's own stored file; a page that is no small page is
        # answered as it came; a small page whose bundle is missing, and a page that is missing, answer 404.
        self.assertEqual(out["old"], [200, "<p>Old</p>"])
        self.assertEqual(out["plain"], [200, "<p>A page as built</p>"])
        self.assertEqual([out["gone"], out["missing"]], [[404, "missing"], [404, "missing"]])
        self.assertEqual(out["redirected"], ["TypeError", "Failed to fetch"])
        for key in ("data", "post", "postRequest", "other", "outside"):
            self.assertEqual(out[key], "plain", key)
        # The catalog comes back inflated, byte for byte, with no URL of its own: the explorer reads it as the file at
        # the address it asked for and hashes these bytes, which the copy's wiki layer names.
        self.assertEqual(out["catalog"][:3], [200, "application/json; charset=utf-8", ""])
        self.assertEqual(base64.b64decode(out["catalog"][3]), CATALOG_TEXT)
        self.assertEqual(out["catalogStored"], CATALOG_TEXT.decode())
        self.assertEqual([out["getRequest"], out["relative"]], [[200, "<p>Logic</p>"]] * 2)
        # The map's data comes back inflated as JSON, again with no URL of its own, and so do the explorer's scope
        # files; the map's index, which pages preload, is fetched as it is.
        self.assertEqual(out["mapPart"], [200, "application/json; charset=utf-8", "", False, {"parts": {"Logic": {}}}])
        self.assertEqual(out["mapRead"], [f"{site}dependencies/map/data/parts/0f.json", '{"parts": {"Logic": {}}}'])
        self.assertEqual(out["mapIndex"], "plain")
        self.assertEqual(out["mapMissing"], 404)
        self.assertEqual(out["scope"], '{"nodes": []}')
        self.assertEqual(out["scopeStored"], [200, "application/json; charset=utf-8", "", '{"nodes": []}'])
        self.assertEqual(out["indexStored"], 404)
        self.assertEqual(out["chapterStored"], [200, "application/json; charset=utf-8", "", '{"nodes": [1]}'])
        self.assertEqual([out["otherPlain"], out["otherStored"]], ["plain", "application/gzip"])
        # Each stored file is asked for with the asking request's credentials and signal, and never redirected; a
        # page's member, by its range alone.
        stored = ["same-origin", False, "error", None, "default", None]
        again = ["same-origin", False, "error", None, "no-cache", None]
        plain = ["same-origin", False, "follow", None, "default", None]

        def member(url, asked, cache="default"):
            return ["GET", url, "same-origin", False, "error", asked, cache, None]
        self.assertEqual(out["calls"], [
            ["GET", f"{site}wiki/Logic/index.html?v=2", *stored],
            member(f"{site}wiki/Logic/packed-0.bin?v=2", logic),
            ["GET", f"{site}wiki/Logic/a.html", *stored],
            member(f"{site}wiki/Logic/packed-0.bin", f"bytes=0-{other - 1}"),
            ["GET", f"{site}wiki/Logic/index.html", *stored],
            member(f"{site}wiki/Logic/packed-0.bin", logic),
            ["GET", f"{site}wiki/Old/index.html", *stored],
            ["GET", f"{site}wiki/Old/index.html.gz", *stored],
            ["GET", f"{site}wiki/plain.html", *stored],
            # A missing bundle: the small page once more, past the cache, then the bundle's 404.
            ["GET", f"{site}wiki/Gone/index.html", *stored],
            member(f"{site}wiki/Gone/packed-0.bin", f"bytes=0-{len(packing.deflate(LOGIC)) - 1}"),
            ["GET", f"{site}wiki/Gone/index.html", *again],
            member(f"{site}wiki/Gone/packed-0.bin", f"bytes=0-{len(packing.deflate(LOGIC)) - 1}", "no-cache"),
            ["GET", f"{site}wiki/missing.html", *stored],
            ["GET", f"{site}wiki/redirected.html", *stored],
            ["GET", f"{site}wiki/redirected.html", *again],
            ["GET", f"{site}dependencies/index.json.gz", *stored],
            ["GET", f"{site}dependencies/index.json.gz", *stored],
            ["GET", f"{site}dependencies/x.json", *plain],
            ["POST", f"{site}wiki/Logic/index.html", "same-origin", False, "follow", None, "default", "{}"],
            ["POST", f"{site}dependencies/x.json", "same-origin", False, "follow", None, "default", "[1]"],
            ["GET", f"{site}wiki/Logic/index.html", *stored],
            member(f"{site}wiki/Logic/packed-0.bin", logic),
            ["GET", f"{site}wiki/Logic/index.html", *stored],
            member(f"{site}wiki/Logic/packed-0.bin", logic),
            ["GET", "https://other.test/atlas-lean/wiki/Logic/index.html", *plain],
            ["GET", "https://example.test/elsewhere/wiki/Logic/index.html", *plain],
            ["GET", f"{site}wiki/Logic/index.html", "same-origin", True, "error", None, "default", None],
            ["GET", f"{site}wiki/Logic/packed-0.bin", "same-origin", True, "error", logic, "default", None],
            ["GET", f"{site}dependencies/map/data/parts/0f.json.gz", *stored],
            ["GET", f"{site}dependencies/map/data/parts/0f.json.gz", *stored],
            ["GET", f"{site}dependencies/map/data/index.json", *plain],
            ["GET", f"{site}dependencies/map/data/parts/aa.json.gz", *stored],
            ["GET", f"{site}dependencies/scopes/Logic/x.json.gz", *stored],
            ["GET", f"{site}dependencies/scopes/Logic/x.json.gz", *stored],
            ["GET", f"{site}dependencies/map/data/index.json.gz", *plain],
            ["GET", f"{site}dependencies/chapters/Logic.json.gz", *stored],
            ["GET", f"{site}dependencies/other/x.json", *plain],
            ["GET", f"{site}dependencies/other/x.json.gz", *plain],
        ])
        self.assertIn("wiki/Logic/packed-0.bin", files)
        # The script asks for the small page at a stored page's own address, and for a stored data file's .gz, also
        # when asked for that .gz, both never redirected; every other address goes to the browser's fetch as it came.
        # The manifest, which pack stores gzipped too but no page fetches, and a bundle, are fetched as they came.
        expected = []
        for path in self.PATHS:
            file = path + "index.html" if path.endswith("/") else path
            name = file.replace("%20", " ")
            if packing.is_packed(name) or name.endswith(".json.gz") and packing.is_fetched(name[:-3]):
                expected.append([file, "error"])
            else:
                expected.append([file + ".gz", "error"] if packing.is_fetched(name) else [path, "follow"])
        self.assertEqual(out["rule"], expected)
        self.assertEqual(out["rule"][self.PATHS.index("publication.json")], ["publication.json", "follow"])
        self.assertEqual([out["rule"][self.PATHS.index(path)] for path in ("dependencies/index.json",
                                                                           "dependencies/index.json.gz")],
                         [["dependencies/index.json.gz", "error"]] * 2)
        self.assertEqual(out["rule"][self.PATHS.index("wiki/Logic/packed-0.bin")],
                         ["wiki/Logic/packed-0.bin", "follow"])

    # The explorer on a page of a packed copy: it fetches the catalog its host names and hashes the bytes of the answer,
    # as Autoform's navigation does before it takes the wiki layer, which must name that SHA-256; and the download
    # link's stored copy, fetched as a browser does, without the loader.
    CATALOG_READ = SERVER + r"""
const window = {fetch: server};
const context = {window, URL, Request, Response, DecompressionStream, TypeError, Error, String, Number, Uint8Array,
  Math, location: {href: site + "wiki/index.html", hash: ""},
  document: {baseURI: site + "wiki/Logic/first-order-syntax/index.html",
             currentScript: {src: site + "javascripts/pages-packing.js", getAttribute: () => null}}};
vm.createContext(context);
vm.runInContext(fs.readFileSync(loaderPath, "utf8"), context);
(async () => {
  const response = await window.fetch("../../../dependencies/index.json", {credentials: "same-origin"});
  const bytes = new Uint8Array(await response.arrayBuffer());
  const digest = Buffer.from(await crypto.subtle.digest("SHA-256", bytes)).toString("hex");
  const layer = JSON.parse(await (await window.fetch(site + "dependencies/wiki-links.json")).text());
  const download = await server(site + "dependencies/index.json.gz");
  const note = await (await server(site + "dependencies/index.json")).text();
  console.log(JSON.stringify({status: response.status, url: response.url, digest, bound: layer.index_sha256,
                              catalog: Buffer.from(bytes).toString("base64"), note,
                              download: [download.headers.get("Content-Type"),
                                         Buffer.from(await download.arrayBuffer()).toString("base64")]}));
})();
"""

    def test_the_explorer_reads_the_copy_s_catalog_with_the_digest_its_wiki_layer_names(self):
        with tempfile.TemporaryDirectory() as directory:
            site, out = Path(directory) / "site", Path(directory) / "out"
            write_site(site, SITE)
            packing.pack(site, out)
            result = self.run_node(self.CATALOG_READ, "range", "[]", files=tree(out))
        catalog = base64.b64decode(result["catalog"])
        self.assertEqual((result["status"], result["url"]), (200, ""))
        self.assertEqual(catalog, packing.pages_catalog(SITE[CATALOG].encode()))
        self.assertEqual(result["digest"], hashlib.sha256(catalog).hexdigest())
        self.assertEqual(result["bound"], result["digest"])
        # The download link's address gives the catalog gzipped, as a browser saves it; the old address, a note.
        self.assertEqual(result["download"][0], "application/gzip")
        self.assertEqual(gzip.decompress(base64.b64decode(result["download"][1])), catalog)
        self.assertEqual(result["note"].encode(), packing.CATALOG_NOTE)

    # The explorer's fetches of the catalog and of a missing scope file, in a copy that has no stored catalog: the
    # answers' status and text, and the requests, with their redirect mode.
    FALLBACK = SERVER + r"""
const window = {fetch: server};
const context = {window, URL, Request, Response, DecompressionStream, TypeError, Error, String, Number, Uint8Array,
  Math, location: {href: site + "index.html", hash: ""},
  document: {baseURI: site + "index.html",
             currentScript: {src: site + "javascripts/pages-packing.js", getAttribute: () => null}}};
vm.createContext(context);
vm.runInContext(fs.readFileSync(loaderPath, "utf8"), context);
(async () => {
  const out = {answers: []};
  for (const path of ["dependencies/index.json", "dependencies/index.json.gz", "dependencies/scopes/Logic/gone.json"]) {
    const response = await window.fetch(site + path, {credentials: "same-origin"});
    out.answers.push([response.status, await response.text()]);
  }
  out.calls = calls.map(call => [call[1].slice(site.length), call[2], call[4], call[6]]);
  console.log(JSON.stringify(out));
})();
"""
    # The explorer's fetch of the catalog, with a signal, when the stored catalog's answer is not the file: the server
    # answers 500 (mode "500"), or 404 while the asker aborts (mode "abort"). As a browser does, the fetch of a request
    # whose signal is aborted fails with an AbortError and sends nothing.
    FALLBACK_EDGE = SERVER + r"""
const controller = new AbortController();
const window = {fetch: async (input, init) => {
  const request = new Request(input, init);
  if (request.signal.aborted) throw new DOMException("The operation was aborted.", "AbortError");
  if (mode === "500" && request.url.endsWith("dependencies/index.json.gz")) {
    calls.push([request.method, request.url, request.credentials, request.signal.aborted, request.redirect, null,
                request.cache, null]);
    return new Response("unavailable", {status: 500});
  }
  const response = await server(input, init);
  if (mode === "abort" && request.url.endsWith("dependencies/index.json.gz")) controller.abort();
  return response;
}};
const context = {window, URL, Request, Response, DecompressionStream, TypeError, Error, String, Number, Uint8Array,
  Math, location: {href: site + "index.html", hash: ""},
  document: {baseURI: site + "index.html",
             currentScript: {src: site + "javascripts/pages-packing.js", getAttribute: () => null}}};
vm.createContext(context);
vm.runInContext(fs.readFileSync(loaderPath, "utf8"), context);
(async () => {
  const out = {};
  try {
    const response = await window.fetch(site + "dependencies/index.json", {signal: controller.signal});
    out.answer = [response.status, await response.text()];
  } catch (error) { out.answer = [error.name, error.message]; }
  out.calls = calls.map(call => [call[1].slice(site.length), call[3], call[4], call[6]]);
  console.log(JSON.stringify(out));
})();
"""

    def test_a_copy_without_the_stored_catalog_is_read_at_the_catalog_s_address(self):
        # A copy from before the catalog was stored gzipped, as after a rollback while a browser keeps this loader:
        # the catalog is read plain at its address, as it is. A copy whose stored catalog is missing gives the note,
        # which the explorer refuses, never other data. Other stored files have no such fallback.
        files = {path: data for path, data in loader_files().items() if not path.startswith("dependencies/index.json")}
        for name, at_address in (("plain", CATALOG_TEXT), ("note", packing.CATALOG_NOTE)):
            with self.subTest(name):
                out = self.run_node(self.FALLBACK, "range", "[]", files={**files, CATALOG: at_address})
                self.assertEqual(out["answers"], [[200, at_address.decode()]] * 2 + [[404, "missing"]])
                # The plain address is asked for past the cache: a copy whose stored catalog is missing gives its
                # note, never a catalog the browser kept from the copy before.
                twice = [["dependencies/index.json.gz", "same-origin", "error", "default"],
                         ["dependencies/index.json", "same-origin", "error", "no-cache"]]
                self.assertEqual(out["calls"], twice * 2 + [["dependencies/scopes/Logic/gone.json.gz", "same-origin",
                                                             "error", "default"]])

    def test_the_catalog_s_fallback_is_for_a_404_alone_and_keeps_the_asker_s_signal(self):
        files = {path: data for path, data in loader_files().items() if not path.startswith("dependencies/index.json")}
        files[CATALOG] = CATALOG_TEXT
        # Another failure than a missing file is answered as it came, with no fetch of the plain address.
        out = self.run_node(self.FALLBACK_EDGE, "500", "[]", files=files)
        self.assertEqual(out["answer"], [500, "unavailable"])
        self.assertEqual(out["calls"], [["dependencies/index.json.gz", False, "error", "default"]])
        # The fallback carries the asker's signal: aborted after the 404, it fails as aborted and asks for nothing more.
        out = self.run_node(self.FALLBACK_EDGE, "abort", "[]", files=files)
        self.assertEqual(out["answer"], ["AbortError", "The operation was aborted."])
        self.assertEqual(out["calls"], [["dependencies/index.json.gz", False, "error", "default"]])

    def test_a_server_that_ignores_ranges_or_sends_another_range(self):
        # A server that ignores the range sends the whole bundle, which the script cuts to the page's member; one
        # that sends another range than asked fails the fetch, never answering with the wrong page.
        out = self.run_node(self.HARNESS, "whole", "[]")
        self.assertEqual([out["page"][4], out["first"], out["slash"]],
                         ["<p>Logic</p>", [200, "<p>Other</p>"], [200, "<p>Logic</p>"]])
        out = self.run_node(self.HARNESS, "wrong", "[]")
        wrong = ["Error", "the server sent another part of the stored file"]
        self.assertEqual([out["page"], out["first"], out["slash"], out["old"]],
                         [wrong, wrong, wrong, [200, "<p>Old</p>"]])
        # The range asked for but its last byte: refused as well.
        out = self.run_node(self.HARNESS, "end", "[]")
        self.assertEqual([out["page"], out["first"], out["slash"]], [wrong, wrong, wrong])
        # A whole bundle shorter than the page's member: refused; a member it holds whole still opens.
        out = self.run_node(self.HARNESS, "short", "[]")
        self.assertEqual([out["page"], out["first"]],
                         [["Error", "the stored file is shorter than the page"], [200, "<p>Other</p>"]])
        # A member with its trailer but no gzip header (the bundle's first byte changed): refused before inflating.
        out = self.run_node(self.HARNESS, "magic", "[]")
        self.assertEqual([out["first"], out["page"][4]],
                         [["Error", "the stored page does not match its bundle"], "<p>Logic</p>"])

    def test_an_old_small_page_opens_only_a_stored_file_of_its_folder(self):
        out = self.run_node(self.EXPLORE, "range", json.dumps(["wiki/Evil/index.html", "wiki/Up/index.html",
                                                               "wiki/Old/index.html"]))
        refused = ["Error", "the small page names no stored page of its folder"]
        self.assertEqual(out["answers"], [refused, refused, [200, "<p>Old</p>"]])
        self.assertEqual([call[0] for call in out["calls"]],
                         ["wiki/Evil/index.html", "wiki/Evil/index.html", "wiki/Up/index.html",
                          "wiki/Up/index.html", "wiki/Old/index.html", "wiki/Old/index.html.gz"])

    # The explorer's fetch of each page of PAGES (argv), after the server's files: each answer's status and text, or
    # the error, and the requests.
    EXPLORE = SERVER + r"""
const window = {fetch: server};
const context = {window, URL, Request, Response, DecompressionStream, TypeError, Error, String, Number, Uint8Array,
  Math, location: {href: site + "index.html", hash: ""},
  document: {baseURI: site + "index.html",
             currentScript: {src: site + "javascripts/pages-packing.js?v=4", getAttribute: () => null}}};
vm.createContext(context);
vm.runInContext(fs.readFileSync(loaderPath, "utf8"), context);
(async () => {
  const out = {answers: []};
  for (const path of JSON.parse(process.argv[5])) {
    try {
      const response = await window.fetch(site + path);
      out.answers.push([response.status, await response.text()]);
    } catch (error) { out.answers.push([error.name, error.message]); }
  }
  out.calls = calls.map(call => [call[1].slice(site.length), call[5], call[6]]);
  console.log(JSON.stringify(out));
})();
"""

    def test_after_a_deploy_a_cached_bundle_never_opens_another_page(self):
        # A deploy removed the first page of H, and the browser still caches H's bundle of the deploy before: the new
        # small page of p2 names p2's place in the new bundle, where the cached one holds p1. The member's trailer does
        # not check; the loader fetches the small page once more past the cache, then the member past the cache too,
        # and opens p2. With the member's retry from the cache, it would find p1 again and give up.
        size = len(packing.deflate(EQUAL["p1"]))
        place = re.search(r'data-packed="([^"]+)"', loader_files()["wiki/H/p2.html"].decode()).group(1)
        self.assertEqual(place.split(",")[1:3], ["0", str(size)])
        out = self.run_node(self.OPEN, "range", "wiki/H/p2.html", "data-packed", place, "")
        self.assertEqual(out["written"], ["open", EQUAL["p2"].decode(), "close"])
        self.assertEqual(out["calls"], [["wiki/H/packed-0.bin", "same-origin", "error", f"bytes=0-{size - 1}"],
                                        ["wiki/H/p2.html", "same-origin", "error", None],
                                        ["wiki/H/packed-0.bin", "same-origin", "error", f"bytes=0-{size - 1}"]])
        self.assertEqual(out["caches"], ["default", "no-cache", "no-cache"])
        for mode in ("range", "whole"):
            with self.subTest(mode):
                out = self.run_node(self.EXPLORE, mode, json.dumps(["wiki/H/p2.html", "wiki/H/p3.html"]))
                self.assertEqual(out["answers"], [[200, EQUAL["p2"].decode()], [200, EQUAL["p3"].decode()]])
                self.assertEqual(out["calls"][:4], [["wiki/H/p2.html", None, "default"],
                                                    ["wiki/H/packed-0.bin", f"bytes=0-{size - 1}", "default"],
                                                    ["wiki/H/p2.html", None, "no-cache"],
                                                    ["wiki/H/packed-0.bin", f"bytes=0-{size - 1}", "no-cache"]])

    # The explorer's fetch of p2 in folder H, its bundle of the deploy before in the browser's cache, with a signal that
    # the page aborts while the loader fetches the small page again past the cache, after the stale member failed; as
    # a browser does, a request whose signal is aborted is never sent, and fails with AbortError.
    ABORT = SERVER + r"""
const controller = new AbortController();
async function browser(input, init) {
  const request = new Request(input, init);
  if (request.signal.aborted) throw new DOMException("This operation was aborted", "AbortError");
  const response = await server(input, init);
  if (request.cache === "no-cache" && request.url.endsWith(".html")) controller.abort();
  return response;
}
const window = {fetch: browser};
const context = {window, URL, Request, Response, DecompressionStream, TypeError, Error, String, Number, Uint8Array,
  Math, location: {href: site + "index.html", hash: ""},
  document: {baseURI: site + "index.html",
             currentScript: {src: site + "javascripts/pages-packing.js?v=4", getAttribute: () => null}}};
vm.createContext(context);
vm.runInContext(fs.readFileSync(loaderPath, "utf8"), context);
(async () => {
  let answer;
  try {
    const response = await window.fetch(site + "wiki/H/p2.html", {signal: controller.signal});
    answer = [response.status, await response.text()];
  } catch (error) { answer = [error.name, error.message]; }
  console.log(JSON.stringify({answer, calls: calls.map(call => [call[1].slice(site.length), call[5], call[6]])}));
})();
"""

    def test_an_abort_during_the_explorer_s_retry_ends_the_fetch(self):
        # The stale member fails its check; the page aborts while the small page is fetched again. The retried member
        # request carries the asking request's signal, so it is never sent, and the fetch fails with AbortError.
        size = len(packing.deflate(EQUAL["p1"]))
        out = self.run_node(self.ABORT, "range")
        self.assertEqual(out["answer"][0], "AbortError")
        self.assertEqual(out["calls"], [["wiki/H/p2.html", None, "default"],
                                        ["wiki/H/packed-0.bin", f"bytes=0-{size - 1}", "default"],
                                        ["wiki/H/p2.html", None, "no-cache"]])

    def test_after_a_deploy_a_cached_small_page_never_opens_another_page(self):
        # A deploy removed the first page of F, whose pages' members have equal sizes, and of G, whose members do not:
        # a small page of the deploy before, from the browser's cache, names p2's old place, where the new bundle holds
        # p3, or a place that no longer holds a member. The member's trailer does not check; the loader fetches the
        # small page once more, past the cache, and opens p2 from its new place. If the server still sends the old
        # small page, the note says why; never does it open another page.
        files = loader_files()
        size = len(packing.deflate(EQUAL["p1"]))
        stale = re.search(r'data-packed="([^"]+)"', files["stale:wiki/F/p2.html"].decode()).group(1)
        self.assertEqual(stale.split(",")[1:3], [str(size), str(size)])
        out = self.run_node(self.OPEN, "range", "wiki/F/p2.html", "data-packed", stale, "")
        self.assertEqual(out["written"], ["open", EQUAL["p2"].decode(), "close"])
        self.assertEqual(out["calls"], [
            ["wiki/F/packed-0.bin", "same-origin", "error", f"bytes={size}-{2 * size - 1}"],
            ["wiki/F/p2.html", "same-origin", "error", None],
            ["wiki/F/packed-0.bin", "same-origin", "error", f"bytes=0-{size - 1}"]])
        stale_q = re.search(r'data-packed="([^"]+)"', files["stale:wiki/G/q2.html"].decode()).group(1)
        out = self.run_node(self.OPEN, "range", "wiki/G/q2.html", "data-packed", stale_q, "")
        self.assertEqual(out["written"], ["open", UNEQUAL["q2"].decode(), "close"])
        for mode in ("range", "whole"):
            with self.subTest(mode):
                out = self.run_node(self.EXPLORE, mode, json.dumps(["wiki/F/p2.html", "wiki/G/q2.html",
                                                                    "wiki/F/p3.html"]))
                self.assertEqual(out["answers"], [[200, EQUAL["p2"].decode()], [200, UNEQUAL["q2"].decode()],
                                                  [200, EQUAL["p3"].decode()]])
                self.assertEqual([call for call in out["calls"] if call[0] == "wiki/F/p2.html"],
                                 [["wiki/F/p2.html", None, "default"], ["wiki/F/p2.html", None, "no-cache"]])
        # A server that keeps sending the small page of the deploy before, even past the cache.
        mismatch = "the stored page does not match its bundle"
        out = self.run_node(self.OPEN, "stale", "wiki/F/p2.html", "data-packed", stale, "")
        self.assertEqual(out["written"], [])
        self.assertEqual(out["note"],
                         [f"This page is stored compressed and could not be opened: {mismatch}.", "visible"])
        out = self.run_node(self.EXPLORE, "stale", json.dumps(["wiki/F/p2.html", "wiki/G/q2.html"]))
        # In G, the old place runs past the new bundle's end, so the server sends a shorter range than asked.
        self.assertEqual(out["answers"],
                         [["Error", mismatch], ["Error", "the server sent another part of the stored file"]])

    def test_a_small_page_opens_its_page_from_its_bundle(self):
        other = len(packing.deflate(OTHER))
        logic = f"bytes={other}-{other + len(packing.deflate(LOGIC)) - 1}"
        place = re.search(r'data-packed="([^"]+)"', loader_files()["wiki/Logic/index.html"].decode()).group(1)
        for mode in ("range", "whole"):
            with self.subTest(mode):
                out = self.run_node(self.OPEN, mode, "wiki/Logic/index.html", "data-packed", place, "#IsOpen.union")
                self.assertEqual(out["written"], ["open", "<p>Logic</p>", "close"])
                self.assertEqual(out["listeners"], ["load"])
                self.assertEqual(out["calls"], [["wiki/Logic/packed-0.bin", "same-origin", "error", logic]])
                self.assertEqual(out["note"][1], None)
        # A small page of the copy before bundles opens its page's own stored file.
        out = self.run_node(self.OPEN, "range", "wiki/Old/index.html", "data-packed-page", "index.html.gz", "")
        self.assertEqual(out["written"], ["open", "<p>Old</p>", "close"])
        self.assertEqual(out["calls"], [["wiki/Old/index.html.gz", "same-origin", "error", None]])
        # Another range than asked, a missing bundle or a place that pack does not write: the page is not opened, and
        # the note says why.
        for mode, path, value, why in (
                ("wrong", "wiki/Logic/index.html", place, "the server sent another part of the stored file"),
                ("range", "wiki/Gone/index.html", place, "HTTP 404"),
                ("range", "wiki/Logic/index.html", "packed-0.bin,0,0", None),
                ("range", "wiki/Logic/index.html", "../index.html,0,10," + "0" * 16, None)):
            with self.subTest(mode=mode, path=path, value=value):
                out = self.run_node(self.OPEN, mode, path, "data-packed", value, "")
                self.assertEqual(out["written"], [])
                if why:
                    self.assertEqual(out["note"], [f"This page is stored compressed and could not be opened: {why}.",
                                                   "visible"])
                else:
                    self.assertEqual(out, {"written": [], "listeners": [], "calls": [], "caches": [],
                                           "note": ["This page is stored compressed: it opens with JavaScript.", None]})


if __name__ == "__main__":
    unittest.main()
