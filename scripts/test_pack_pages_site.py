#!/usr/bin/env python3
"""Tests for scripts/pack_pages_site.py and scripts/pages_packing.js on a small site."""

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
from collections import Counter
from pathlib import Path
from unittest.mock import patch
from urllib.parse import quote, unquote

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pack_pages_site as packing  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
SCRIPT = ROOT / "scripts" / "pack_pages_site.py"


def page(title: str, body: str = "") -> str:
    return (f'<!doctype html>\n<html lang="en" class="no-js">\n<head>\n<meta charset="utf-8">\n<title>{title}</title>\n'
            f'<script>__md_scope=new URL("..",location)</script>\n</head>\n<body>\n{body}\n</body>\n</html>\n')


def explorer(title: str, to_root: str, body: str = "") -> str:
    return page(title, f'<div class="bp-dag-viewer" hidden></div>\n{body}\n'
                       f'<script defer="defer" src="{to_root}javascripts/blueprint-dag.js"></script>')


SITE = {
    "index.html": explorer("ATLAS", "",
                           '<link rel="preload" href="dependencies/map/data/index.json" as="fetch" crossorigin>'),
    "coverage/index.html": explorer("What the sources cover - ATLAS", "../"),
    "404.html": page("ATLAS", '<script src="/assets/javascripts/bundle.js"></script>'),
    "roadmap/index.html": explorer("ATLAS roadmap - ATLAS", "../"),
    # A page whose fallback link downloads the explorer's data, and which preloads the map's index: both must stay
    # where the links lead.
    "roadmap/Logic/first-order-syntax/index.html": explorer(
        "First-order syntax - ATLAS", "../../../",
        '<link rel="preload" href="../../../dependencies/map/data/index.json" as="fetch" crossorigin>\n'
        '<div data-graph-src="../../../dependencies/scopes/Logic/first-order-syntax.json"></div>\n'
        '<a href="../../../dependencies/index.json" download>Download the complete graph data</a>\n'
        '<a href="../../../mathlib/Topology.Basic.html#IsOpen.union">IsOpen.union</a>'),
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
          "roadmap/index.html", "roadmap/Logic/first-order-syntax/index.html"]
EXPLORER = ["index.html", "coverage/index.html", "dependencies/map/index.html"]
DATA = ["dependencies/map/data/parts/0f.json", "dependencies/map/data/relations.json",
        "dependencies/map/data/search.json", "dependencies/scopes/Logic/first-order-syntax.json"]
# The files that pack changes in place: the catalog's data_url values and the wiki layer's digest of the catalog.
REWRITTEN = ["dependencies/index.json", "dependencies/wiki-links.json"]
# A relative address in an attribute that a browser follows or loads: a link, a preload or a script.
LINK = re.compile(r'\s(?:href|src)="(?![a-z]+:|/|#)([^"#?]*)')


def write_site(root: Path, files: dict[str, str]) -> None:
    for path, content in files.items():
        (root / path).parent.mkdir(parents=True, exist_ok=True)
        (root / path).write_text(content, encoding="utf-8")


def tree(root: Path) -> dict[str, bytes]:
    return {path.relative_to(root).as_posix(): path.read_bytes() for path in root.rglob("*") if path.is_file()}


class PackTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        self.site, self.out = self.root / "site", self.root / "out"
        write_site(self.site, SITE)
        self.report = packing.pack(self.site, self.out)

    def test_pages_under_mathlib_and_roadmap_become_small_pages_that_open_their_stored_copy(self):
        for path in PACKED:
            original = (self.site / path).read_bytes()
            self.assertEqual(gzip.decompress((self.out / f"{path}.gz").read_bytes()), original)
            small = (self.out / path).read_text(encoding="utf-8")
            title = re.search(r"<title>(.*)</title>", original.decode()).group(1)
            self.assertIn(f"<title>{title}</title>", small)
            src, stored = re.search(r'<script src="([^"]+)" data-packed-page="([^"]+)"></script>', small).groups()
            self.assertEqual(posixpath.normpath(posixpath.join(posixpath.dirname(path), src)), packing.LOADER_PATH + '?v=2')
            self.assertEqual(stored, posixpath.basename(path) + ".gz")
            self.assertEqual(small.count("<script"), 1)
            # A note that says why the page needs JavaScript, shown after two seconds, in one block of the archive.
            self.assertIn("<p>This page is stored compressed: it opens with JavaScript.</p>", small)
            self.assertIn("p{animation:h 2s step-end}@keyframes h{0%{visibility:hidden}}", small)
            self.assertLess(small.index("<p>"), small.index("<script"))
            self.assertLessEqual(len(small.encode()), 512)
        self.assertIn('src="../../../javascripts/pages-packing.js?v=2" data-packed-page="index.html.gz"',
                      (self.out / "mathlib/Topology/topological-spaces/index.html").read_text())

    def test_other_pages_that_run_the_explorer_or_the_map_load_the_loader_before_any_other_script(self):
        for path in EXPLORER:
            original, packed = (self.site / path).read_bytes(), (self.out / path).read_bytes()
            src = re.match(rb'(?s).*?<head><script src="([^"]+)"></script>', packed).group(1).decode()
            self.assertEqual(posixpath.normpath(posixpath.join(posixpath.dirname(path), src)), packing.LOADER_PATH + '?v=2')
            self.assertEqual(packed.replace(f'<script src="{src}"></script>'.encode(), b"", 1), original)
            self.assertLess(packed.index(b"pages-packing.js"), packed.index(b"<script", packed.index(b"</script>")))

    def test_the_map_s_data_is_stored_gzipped_with_nothing_at_its_address(self):
        for path in DATA:
            self.assertEqual(gzip.decompress((self.out / f"{path}.gz").read_bytes()), (self.site / path).read_bytes())
            self.assertFalse((self.out / path).exists(), path)
        self.assertTrue(all(packing.is_data(path) for path in DATA))
        # The map's index, which pages preload, and the data that pages link to or that is read outside the site stay
        # as built.
        for path in ("dependencies/map/data/index.json", "publication.json", "tasks.json", "search/search_index.json"):
            self.assertFalse(packing.is_data(path), path)
            self.assertEqual((self.out / path).read_bytes(), (self.site / path).read_bytes(), path)
            self.assertFalse((self.out / f"{path}.gz").exists(), path)

    def test_every_other_file_is_copied_unchanged_and_the_loader_is_added(self):
        packed = tree(self.out)
        for path, content in SITE.items():
            if path not in PACKED + EXPLORER + DATA + REWRITTEN:
                self.assertEqual(packed[path], content.encode(), path)
        self.assertEqual(packed[packing.LOADER_PATH], (ROOT / "scripts" / "pages_packing.js").read_bytes())
        self.assertEqual(set(packed),
                         set(SITE) - set(DATA) | {f"{p}.gz" for p in PACKED + DATA} | {packing.LOADER_PATH})
        # Every address a page links to, preloads or loads still has its file: the data download, the map's index and
        # the Mathlib page's small page among them. So does every file that the copy's catalog names.
        links = set()
        for path, content in SITE.items():
            if path.endswith(".html"):
                links |= {posixpath.normpath(posixpath.join(posixpath.dirname(path), href))
                          for href in LINK.findall(content)}
        catalog = json.loads(packed["dependencies/index.json"])["nodes"]
        links |= {posixpath.join("dependencies", node["data_url"]) for node in catalog if "data_url" in node}
        for link in ("dependencies/index.json", "dependencies/map/data/index.json", "mathlib/Topology.Basic.html",
                     "dependencies/scopes/Logic/first-order-syntax.json.gz"):
            self.assertIn(link, links)
        for link in links:
            self.assertIn(link + "index.html" if link.endswith("/") else link, packed)

    def test_the_catalog_names_the_explorer_s_data_by_its_stored_address_and_the_wiki_layer_stays_bound_to_it(self):
        site = (self.site / "dependencies/index.json").read_bytes()
        catalog = (self.out / "dependencies/index.json").read_bytes()
        # The catalog stays plain at its address; only the data_url of the stored scope file changes, by ".gz".
        self.assertFalse(packing.is_data("dependencies/index.json"))
        self.assertFalse((self.out / "dependencies/index.json.gz").exists())
        self.assertEqual(catalog, site.replace(b'"scopes/Logic/first-order-syntax.json"',
                                               b'"scopes/Logic/first-order-syntax.json.gz"', 1))
        # The wiki layer names the SHA-256 of the copy's catalog, and nothing else in it changes.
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
        stored = sum((self.out / p).stat().st_size + (self.out / f"{p}.gz").stat().st_size for p in PACKED)
        deflated = sum((self.out / f"{p}.gz").stat().st_size for p in DATA)
        loaded = sum((self.out / p).stat().st_size for p in EXPLORER)
        pages, data, others, rewritten = (sum(sizes[p] for p in paths) for paths in (PACKED, DATA, EXPLORER, REWRITTEN))
        total = sum(len(content) for content in tree(self.out).values())
        self.assertEqual(self.report, [
            f"pages under mathlib/ and roadmap/: 5 pages, {pages:,} bytes, stored with their small pages in "
            f"{stored:,} bytes",
            f"the data under dependencies/map/data/, dependencies/scopes/, dependencies/chapters/ but the map's "
            f"index.json: 4 files, {data:,} bytes, stored in {deflated:,} bytes",
            f"other pages that run the explorer or the map, loading {packing.LOADER_PATH} first: 3 pages, "
            f"{others:,} -> {loaded:,} bytes",
            f"dependencies/index.json, with .gz after its 1 data_url values of stored files, and "
            f"dependencies/wiki-links.json, bound to it: 2 files, {rewritten:,} -> {rewritten + 3:,} bytes",
            f"other files, copied unchanged: {len(SITE) - 14} files, "
            f"{sum(sizes.values()) - pages - data - others - rewritten:,} bytes",
            f"site: {len(SITE)} files, {sum(sizes.values()):,} bytes -> {len(SITE) + 6} files, {total:,} bytes, "
            f"with {packing.LOADER_PATH}",
        ])

    def test_check_reports_every_departure_from_the_site(self):
        mathlib_page, explorer_page = PACKED[0], EXPLORER[1]
        map_part, map_index = DATA[0], "dependencies/map/data/index.json"
        tag = packing.loader_tag(explorer_page)

        def bad_gzip(out):
            (out / f"{mathlib_page}.gz").write_bytes(b"not gzip")

        def other_content(out):
            (out / f"{mathlib_page}.gz").write_bytes(packing.deflate(b"<p>another page</p>"))

        def missing_stored(out):
            (out / f"{mathlib_page}.gz").unlink()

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
            (out / "publication.json").write_text("{}")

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
            bad_gzip: f"{mathlib_page}.gz: not gzip", other_content: f"{mathlib_page}.gz: does not inflate to",
            missing_stored: f"{mathlib_page}.gz: missing", missing_file: "dependencies/index.json: missing",
            other_title: f"{mathlib_page}: not the small page", plain_page: f"{mathlib_page}: not the small page",
            no_loader: loads, loader_twice: loads, loader_late: loads,
            changed_file: "publication.json: differs from the site's file",
            bad_data: f"{map_part}.gz: not gzip", other_data: f"{map_part}.gz: does not inflate to",
            missing_data: f"{map_part}.gz: missing",
            plain_data: f"{map_part}: copied plain, though it is stored as {map_part}.gz",
            plain_catalog: "dependencies/index.json: is not the site's file with .gz after each data_url",
            missing_scope: f"dependencies/index.json: a data_url names {DATA[3]}.gz, which is not a file",
            stale_wiki_links: "dependencies/wiki-links.json: is not the site's file bound to the packed",
            stored_index: f"{map_index}: missing",
            changed_loader: f"{packing.LOADER_PATH}: not scripts/pages_packing.js",
            extra: "mathlib/extra.html: not a file of the packed site", link: "assets/link.css: a symbolic link",
        }
        for spoil, expected in cases.items():
            with self.subTest(spoil.__name__):
                out = self.root / spoil.__name__
                shutil.copytree(self.out, out)
                spoil(out)
                errors = packing.check(self.site, out)
                self.assertTrue(any(expected in error for error in errors), errors)

    def test_check_fails_on_a_page_that_links_to_preloads_or_loads_a_stored_data_file(self):
        stored = "dependencies/map/data/search.json"
        cases = {
            "link": ("roadmap/Logic/first-order-syntax/index.html",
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
        # What only the explorer and the map read is no link: an explorer attribute, a map path, text, a script's fetch.
        for page in ('<div data-graph-src="dependencies/map/data/search.json"></div>',
                     '<div data-map-path="[[&quot;Logic&quot;,&quot;0f.json&quot;]]"></div>',
                     '<a href="x">dependencies/map/data/search.json</a>', '<a href="">parts/0f.json</a>',
                     '<script>fetch("dependencies/map/data/search.json")</script>',
                     '<a href="https://example.test/dependencies/map/data/search.json">elsewhere</a>',
                     '<link rel="preload" href="dependencies/map/data/index.json" as="fetch" crossorigin>'):
            self.assertEqual(packing.linked_data("index.html", page.encode()), set(), page)

    def test_pack_refuses_what_it_cannot_store_faithfully(self):
        cases = {
            "collision": {"roadmap/index.html.gz": "stored already"},
            "data-collision": {"dependencies/map/data/search.json.gz": "stored already"},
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
        (out / "publication.json").write_text("{}")
        run = subprocess.run([sys.executable, str(SCRIPT), "check", str(self.site), str(out)], capture_output=True, text=True)
        self.assertEqual(run.returncode, 1)
        self.assertIn("error: publication.json: differs from the site's file", run.stderr)
        for args in ([str(self.site), str(out)], [str(self.root / "missing"), str(self.root / "cli-missing")]):
            run = subprocess.run([sys.executable, str(SCRIPT), "pack", *args], capture_output=True, text=True)
            self.assertEqual(run.returncode, 1)
            self.assertIn("error: ", run.stderr)


class BundlePackTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.site, self.out = self.root / "site", self.root / "out"
        self.names = [f"mathlib/{n}.html" for n in ("a", "b", "c", "λ #?%")]
        self.pages = {name: "\ufeff<title>Atlas</title>\r\n>π>>☄\x00>" + name for name in self.names}
        write_site(self.site, self.pages)

    def test_bundle_roundtrip_and_determinism(self):
        packing.pack(self.site, self.out)
        self.assertEqual(packing.check(self.site, self.out), [])
        files = list((self.out / packing.BUNDLE_DIR).iterdir())
        self.assertEqual(len(files), 1)
        words, rows = json.loads(gzip.decompress(files[0].read_bytes()))
        self.assertTrue(words)
        for i, (name, tokens) in enumerate(rows):
            self.assertEqual(name, self.names[i])
            self.assertEqual(">".join(words[t] if isinstance(t, int) else t for t in tokens), self.pages[name])
            self.assertIn(f'{files[0].name.split(".")[0]}:{i}', (self.out / name).read_text())
            self.assertFalse((self.out / (name + ".gz")).exists())
        other = self.root / "other"
        packing.pack(self.site, other)
        self.assertEqual(tree(self.out), tree(other))

    def test_bad_row_digest_and_reserved_path(self):
        packing.pack(self.site, self.out)
        name = self.names[0]
        stub = self.out / name
        original = stub.read_bytes()
        stub.write_bytes(original.replace(b':0"', b':1"'))
        self.assertTrue(any('row' in e for e in packing.check(self.site, self.out)))
        stub.write_bytes(original)
        blob, = (self.out / packing.BUNDLE_DIR).iterdir()
        blob.write_bytes(blob.read_bytes() + b'!')
        self.assertTrue(any('digest' in e for e in packing.check(self.site, self.out)))
        collision = self.site / packing.BUNDLE_DIR / 'existing'
        collision.parent.mkdir(parents=True)
        collision.touch()
        with self.assertRaises(ValueError):
            packing.pack(self.site, self.root / 'collision')

    def test_valid_digest_does_not_hide_wrong_content_paths_or_unused_rows(self):
        pages = list(self.pages.items())
        (first, text), *rest = pages
        members = list(enumerate(self.names))
        for label, rows, problem in (
            ("unchanged", pages, None),
            ("wrong bytes", [(first, text + "!"), *rest], f"does not reconstruct {first} byte for byte"),
            ("wrong path", [(self.names[1], text), *rest], f"row 0 does not identify {first}"),
            ("unused row", [*pages, ("mathlib/unused.html", text)], "unreferenced, repeated or missing row"),
        ):
            with self.subTest(label=label):
                key, stored = page_bundle(rows)
                asset = packing.bundle_path(key)
                blob = self.out / asset
                blob.parent.mkdir(parents=True, exist_ok=True)
                blob.write_bytes(stored)
                errors = packing.check_bundle(self.out, key, members, self.site)
                self.assertEqual(errors, [] if problem is None else [f"{asset}: {problem}"])

    def test_bundle_limits_and_non_utf8_fallback(self):
        paths = sorted(self.pages)
        with patch.object(packing, 'BUNDLE_PAGES', 2):
            self.assertEqual([len(g) for g in packing.page_groups(self.site, paths)], [2, 2])
        separate = self.root / 'download-limit'
        with patch.object(packing, 'MAX_DOWNLOAD', 1):
            packing.pack(self.site, separate)
        self.assertFalse((separate / packing.BUNDLE_DIR).exists())
        self.assertEqual(packing.check(self.site, separate), [])
        (self.site / paths[1]).write_bytes(b'<title>Non-UTF-8: \xff</title>')
        with patch.object(packing, 'BUNDLE_BYTES', 8):
            self.assertEqual([len(g) for g in packing.page_groups(self.site, paths)], [1] * 4)
        packing.pack(self.site, self.out)
        self.assertEqual(packing.check(self.site, self.out), [])
        self.assertFalse((self.out / packing.BUNDLE_DIR).exists())
        self.assertEqual(gzip.decompress((self.out / (paths[1] + '.gz')).read_bytes()),
                         (self.site / paths[1]).read_bytes())


def node_fetches() -> bool:
    """Whether Node.js is there with the browser's fetch and DecompressionStream (Node.js 18 or later)."""
    if not shutil.which("node"):
        return False
    probe = "process.exit(typeof Request === 'function' && typeof DecompressionStream === 'function' ? 0 : 1)"
    return subprocess.run(["node", "-e", probe], capture_output=True).returncode == 0


@unittest.skipUnless(node_fetches(), "needs Node.js 18 or later")
class LoaderTests(unittest.TestCase):
    """The loader's answer to the fetches of the explorer and the map, run by Node.js at the site's address with a
    fake server."""

    SITE_URL = "https://example.test/atlas-lean/"
    # The paths below the site's root that a fetch may name; whether each is stored gzipped must follow is_packed.
    PATHS = ["mathlib/Topology.Basic.html", "mathlib/index.html", "roadmap/index.html", "roadmap/Logic/a%20b.html",
             "roadmap/Logic/", "index.html", "coverage/index.html", "404.html", "dependencies/index.json",
             "dependencies/scopes/Logic/x.html", "roadmap.html", "mathlib.html", "xroadmap/a.html", "roadmap/a.json",
             "roadmap/a.html.gz", "search/search_index.json", "dependencies/map/data/index.json",
             "dependencies/map/data/search.json", "dependencies/map/data/relations.json",
             "dependencies/map/data/parts/0f.json", "dependencies/map/data/parts/index.json",
             "dependencies/map/data/parts/", "dependencies/map/data/parts/0f.json.gz", "dependencies/map/data/a.html",
             "dependencies/map/data.json", "dependencies/map/index.html", "dependencies/scopes/Logic/x.json",
             "dependencies/chapters/Logic.json", "xdependencies/map/data/a.json", "dependencies/map/data/.json",
             "tasks.json", "publication.json"]
    HARNESS = r"""
const fs = require("fs"), vm = require("vm"), zlib = require("zlib");
const [loaderPath, site, pathsJSON, pagesJSON] = process.argv.slice(1);
// The small pages that pack_pages_site.py wrote before page bundles, at their addresses, served to a GET.
const pages = JSON.parse(pagesJSON);
const stored = {[site + "roadmap/Logic/index.html.gz"]: zlib.gzipSync("<p>Logic</p>"),
                [site + "dependencies/map/data/parts/0f.json.gz"]: zlib.gzipSync('{"parts": {"Logic": {}}}'),
                [site + "dependencies/scopes/Logic/x.json.gz"]: zlib.gzipSync('{"nodes": []}'),
                [site + "dependencies/chapters/Logic.json.gz"]: zlib.gzipSync('{"nodes": [1]}'),
                [site + "dependencies/other/x.json.gz"]: zlib.gzipSync('{"other": true}')};
const calls = [];
async function server(input, init) {
  const request = new Request(input, init);
  const body = request.body ? await request.text() : null;
  calls.push([request.method, request.url, request.credentials, request.signal.aborted, request.redirect, body]);
  // The browser refuses an aborted request.
  if (request.signal.aborted) throw request.signal.reason;
  let file = request.url.split("?")[0];
  if (file.endsWith("/")) file += "index.html";
  // The browser refuses a redirect it was told to refuse, as a network error.
  if (file.endsWith("/redirected.html.gz")) {
    if (request.redirect === "error") throw new TypeError("Failed to fetch");
    return new Response("elsewhere");
  }
  if (file in stored) return new Response(stored[file], {headers: {"Content-Type": "application/gzip"}});
  if (file.endsWith(".gz")) return new Response("missing", {status: 404});
  if (request.method === "GET" && file in pages) {
    return new Response(pages[file], {headers: {"Content-Type": "text/html; charset=utf-8"}});
  }
  if (file.endsWith("/missing.html")) return new Response("missing", {status: 404});
  return new Response("plain");
}
const window = {fetch: server};
const context = {window, URL, Request, Response, DecompressionStream, TypeError, String,
  location: {href: site + "roadmap/index.html", hash: ""},
  document: {baseURI: site + "roadmap/index.html",
             currentScript: {src: site + "javascripts/pages-packing.js", getAttribute: () => null}}};
vm.createContext(context);
const loader = fs.readFileSync(loaderPath, "utf8");
vm.runInContext(loader, context);
vm.runInContext(loader, context);  // loaded twice: the fetch is wrapped once
(async () => {
  const out = {};
  let response = await window.fetch(site + "roadmap/Logic/index.html?v=2", {credentials: "same-origin"});
  out.page = [response.status, response.headers.get("Content-Type"), response.url, response.redirected,
              await response.text()];
  out.slash = await (await window.fetch(site + "roadmap/Logic/")).text();
  out.missing = (await window.fetch(site + "roadmap/missing.html")).status;
  try { await window.fetch(site + "roadmap/redirected.html"); out.redirected = "answered"; }
  catch (error) { out.redirected = error.name; }
  out.data = await (await window.fetch(site + "dependencies/index.json")).text();
  out.post = await (await window.fetch(site + "roadmap/Logic/index.html", {method: "POST", body: "{}"})).text();
  // A request object with a body reaches the browser's fetch unread.
  out.postRequest = await (await window.fetch(new Request(site + "dependencies/x.json", {method: "POST", body: "[1]"}))).text();
  out.getRequest = await (await window.fetch(new Request(site + "roadmap/Logic/index.html"))).text();
  out.relative = await (await window.fetch("Logic/index.html")).text();
  out.other = await (await window.fetch("https://other.test/atlas-lean/roadmap/Logic/index.html")).text();
  out.outside = await (await window.fetch("https://example.test/elsewhere/roadmap/Logic/index.html")).text();
  const controller = new AbortController();
  controller.abort();
  try { await window.fetch(site + "roadmap/Logic/index.html", {signal: controller.signal}); out.aborted = "answered"; }
  catch (error) { out.aborted = error.name; }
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
  for (const path of JSON.parse(pathsJSON)) await window.fetch(site + path);
  out.rule = calls.map(call => call[1].slice(site.length));
  console.log(JSON.stringify(out));
})();
"""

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
  location: {href: site + "roadmap/index.html", hash: ""},
  document: {baseURI: site + "roadmap/index.html",
             currentScript: {src: site + "javascripts/pages-packing.js", getAttribute: () => null}}};
vm.createContext(context);
vm.runInContext(fs.readFileSync(loaderPath, "utf8"), context);
(async () => {
  const out = {};
  try { await window.fetch(site + "dependencies/map/data/parts/0f.json"); out.data = "answered"; }
  catch (error) { out.data = [error.name, error.message]; }
  out.page = await (await window.fetch(site + "roadmap/Logic/index.html")).text();
  out.index = await (await window.fetch(site + "dependencies/map/data/index.json")).text();
  out.calls = calls.map(url => url.slice(site.length));
  console.log(JSON.stringify(out));
})();
"""

    def test_without_decompression_stream_a_stored_data_file_fails_with_the_reason(self):
        run = subprocess.run(["node", "-e", self.BARE, str(ROOT / "scripts" / "pages_packing.js"), self.SITE_URL],
                             capture_output=True, text=True, timeout=60)
        self.assertEqual(run.returncode, 0, run.stderr)
        out = json.loads(run.stdout)
        self.assertEqual(out["data"], ["TypeError", "This file is stored compressed, and this browser cannot open it: "
                                                    "it lacks DecompressionStream"])
        # A stored page's address still answers with its small page, as without the loader.
        self.assertEqual([out["page"], out["index"]], ["plain", "plain"])
        self.assertEqual(out["calls"], ["roadmap/Logic/index.html", "dependencies/map/data/index.json"])

    def test_the_explorer_s_fetch_of_a_stored_file_is_answered_with_the_inflated_file(self):
        site = self.SITE_URL
        pages = {f"{site}{name}": legacy_stub(unquote(name)) for name in ("roadmap/Logic/index.html", "roadmap/redirected.html")}
        for path in self.PATHS:
            file = path + "index.html" if path.endswith("/") else path
            if file.endswith(".html"):
                pages[site + file] = legacy_stub(unquote(file))
        run = subprocess.run(["node", "-e", self.HARNESS, str(ROOT / "scripts" / "pages_packing.js"), self.SITE_URL,
                              json.dumps(self.PATHS), json.dumps(pages)], capture_output=True, text=True, timeout=60)
        self.assertEqual(run.returncode, 0, run.stderr)
        out = json.loads(run.stdout)
        # The answer has no URL of its own, so the explorer reads the page as the one it asked for.
        self.assertEqual(out["page"], [200, "text/html; charset=utf-8", "", False, "<p>Logic</p>"])
        self.assertEqual(out["slash"], "<p>Logic</p>")
        self.assertEqual(out["missing"], 404)
        self.assertEqual(out["redirected"], "TypeError")
        self.assertEqual(out["aborted"], "AbortError")
        for key in ("data", "post", "postRequest", "other", "outside"):
            self.assertEqual(out[key], "plain", key)
        self.assertEqual(out["getRequest"], "<p>Logic</p>")
        self.assertEqual(out["relative"], "<p>Logic</p>")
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
        # A page is fetched as asked; its small page names the stored file, fetched as a plain GET that refuses a
        # redirect. A missing page is answered as it came, and an aborted fetch stops at the page.
        stored, asked = ["same-origin", False, "error", None], ["same-origin", False, "follow", None]
        self.assertEqual(out["calls"], [
            ["GET", f"{site}roadmap/Logic/index.html?v=2", *asked],
            ["GET", f"{site}roadmap/Logic/index.html.gz?v=2", *stored],
            ["GET", f"{site}roadmap/Logic/", *asked],
            ["GET", f"{site}roadmap/Logic/index.html.gz", *stored],
            ["GET", f"{site}roadmap/missing.html", *asked],
            ["GET", f"{site}roadmap/redirected.html", *asked],
            ["GET", f"{site}roadmap/redirected.html.gz", *stored],
            ["GET", f"{site}dependencies/index.json", "same-origin", False, "follow", None],
            ["POST", f"{site}roadmap/Logic/index.html", "same-origin", False, "follow", "{}"],
            ["POST", f"{site}dependencies/x.json", "same-origin", False, "follow", "[1]"],
            ["GET", f"{site}roadmap/Logic/index.html", *asked],
            ["GET", f"{site}roadmap/Logic/index.html.gz", *stored],
            ["GET", f"{site}roadmap/Logic/index.html", *asked],
            ["GET", f"{site}roadmap/Logic/index.html.gz", *stored],
            ["GET", "https://other.test/atlas-lean/roadmap/Logic/index.html", "same-origin", False, "follow", None],
            ["GET", "https://example.test/elsewhere/roadmap/Logic/index.html", "same-origin", False, "follow", None],
            ["GET", f"{site}roadmap/Logic/index.html", "same-origin", True, "follow", None],
            ["GET", f"{site}dependencies/map/data/parts/0f.json.gz", *stored],
            ["GET", f"{site}dependencies/map/data/parts/0f.json.gz", *stored],
            ["GET", f"{site}dependencies/map/data/index.json", "same-origin", False, "follow", None],
            ["GET", f"{site}dependencies/map/data/parts/aa.json.gz", *stored],
            ["GET", f"{site}dependencies/scopes/Logic/x.json.gz", *stored],
            ["GET", f"{site}dependencies/scopes/Logic/x.json.gz", *stored],
            ["GET", f"{site}dependencies/map/data/index.json.gz", "same-origin", False, "follow", None],
            ["GET", f"{site}dependencies/chapters/Logic.json.gz", *stored],
            ["GET", f"{site}dependencies/other/x.json", "same-origin", False, "follow", None],
            ["GET", f"{site}dependencies/other/x.json.gz", "same-origin", False, "follow", None],
        ])
        # The script fetches gzipped the pages and the data that pack_pages_site.py stores gzipped, and only those:
        # a page through its small page, served here at every address of a page.
        expected = []
        for path in self.PATHS:
            file = path + "index.html" if path.endswith("/") else path
            name = file.replace("%20", " ")
            if packing.is_packed(name):
                expected += [path, file + ".gz"]
                if file != "roadmap/Logic/index.html":  # The other page payloads are absent: one bounded refresh.
                    expected += [path, file + ".gz"]
            else:
                expected.append(file + ".gz" if packing.is_data(name) else path)
        self.assertEqual(out["rule"], expected)


# Build the old and new on-disk formats independently of the packer, so loader changes keep reading existing stubs.


def small_page(path: str, tag: str, title: str = "") -> str:
    """A small page at `path` that ends with `tag`, in the form pack_pages_site.py writes."""
    return ('<!doctype html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n'
            '<meta name="viewport" content="width=device-width,initial-scale=1">\n'
            f'<meta name="color-scheme" content="light dark">\n<title>{title}</title>\n'
            "<style>p{visibility:hidden;animation:shown 0s 2s forwards}@keyframes shown{to{visibility:visible}}</style>\n"
            "<noscript><style>p{animation:none;visibility:visible}</style></noscript>\n</head>\n<body>\n"
            "<p>This page is stored compressed, to keep the site within GitHub Pages' size limit. It opens with "
            "JavaScript, in a browser that has DecompressionStream.</p>\n"
            f"{tag}\n</body>\n</html>\n")


def legacy_stub(path: str, title: str = "") -> str:
    """The small page that names the page's own stored file, as on the site before page bundles."""
    name = quote(posixpath.basename(path) + ".gz")
    return small_page(path, f'<script src="{"../" * path.count("/")}javascripts/pages-packing.js" '
                            f'data-packed-page="{name}"></script>', title)


def bundle_stub(path: str, digest: str, ordinal: int, up: str | None = None) -> str:
    up = "../" * path.count("/") if up is None else up
    return (f'<!doctype html><title>ATLAS</title><p>This page is stored compressed: it opens with JavaScript.</p>'
            f'<script src="{up}javascripts/pages-packing.js?v=2" '
            f'data-page-bundle="{digest}:{ordinal}"></script>\n')


def page_bundle(pages: list[tuple[str, str]]) -> tuple[str, bytes]:
    """The bundle of `pages` ([path, page]): its SHA-256 name and its gzipped [words, rows]."""
    split = [page.split(">") for _, page in pages]
    counts = Counter(part for parts in split for part in parts)
    words = sorted(part for part, count in counts.items() if count > 1)
    index = {word: number for number, word in enumerate(words)}
    rows = [[path, [index.get(part, part) for part in parts]] for (path, _), parts in zip(pages, split)]
    stored = gzip.compress(json.dumps([words, rows], ensure_ascii=False).encode("utf-8"), mtime=0)
    return hashlib.sha256(stored).hexdigest(), stored


@unittest.skipUnless(node_fetches(), "needs Node.js 18 or later")
class BundleLoaderTests(unittest.TestCase):
    """The loader on small pages that name a row of a page bundle, run by Node.js with a fake server: the explorer's
    fetch of a page and the opening of a page at its address."""

    HARNESS = r"""
const fs = require("fs"), vm = require("vm");
const [loaderPath, scenarioJSON] = process.argv.slice(1);
const s = JSON.parse(scenarioJSON);
const answers = {};
for (const [url, list] of Object.entries(s.files)) answers[url] = list.slice();
const calls = [];
let answered = null;
async function server(input, init) {
  const request = new Request(input, init);
  calls.push({method: request.method, url: request.url, credentials: request.credentials, redirect: request.redirect,
              cache: request.cache, aborted: request.signal.aborted, authorization: request.headers.get("Authorization")});
  if (request.signal.aborted) throw request.signal.reason;
  let file = request.url.split("?")[0];
  if (file.endsWith("/")) file += "index.html";
  const list = answers[file];
  let response;
  if (!list) {
    response = new Response("missing", {status: 404, headers: {"Content-Type": "text/html"}});
  } else {
    // An address may answer differently once: a deployment between two fetches.
    const [status, type, body, flag] = list.length > 1 ? list.shift() : list[0];
    if (flag === "redirect") {
      if (request.redirect === "error") throw new TypeError("Failed to fetch");
      return new Response("elsewhere");
    }
    response = new Response(Buffer.from(body, "base64"), {status, headers: {"Content-Type": type}});
    if (flag === "redirected") Object.defineProperty(response, "redirected", {value: true});
  }
  if (answered) { const then = answered; answered = null; then(); }
  return response;
}
const written = [], scrolled = [], loads = [];
let finish;
const done = new Promise(resolve => { finish = resolve; });
let noteText = null;
const note = {style: {}, set textContent(text) { noteText = text; finish(); }, get textContent() { return noteText; }};
const window = {fetch: server, addEventListener: (type, then) => loads.push([type, then])};
const location = {href: s.location, hash: new URL(s.location).hash};
const document = {
  baseURI: s.location, body: {},
  currentScript: {src: s.script, getAttribute: name => (name in s.attributes ? s.attributes[name] : null)},
  querySelector: () => note, open() {}, write(text) { written.push(text); }, close() { finish(); },
  getElementById: id => (s.ids.includes(id) ? {scrollIntoView() { scrolled.push(id); }} : null),
  addEventListener() {}};
const context = vm.createContext({window, location, document, URL, Request, Response, DecompressionStream, TypeError,
                                  String});
vm.runInContext(fs.readFileSync(loaderPath, "utf8"), context);
(async () => {
  const out = [];
  if (s.mode === "direct") {
    await Promise.race([done, new Promise(resolve => setTimeout(resolve, 5000).unref())]);
    for (const [type, then] of loads) if (type === "load") then();
    console.log(JSON.stringify({written, note: noteText, scrolled, calls}));
    return;
  }
  for (const step of s.steps) {
    const before = calls.length;
    let input = step.url, init = Object.assign({}, step.init || {});
    if (step.abortAfterFirst) {
      const controller = new AbortController();
      init.signal = controller.signal;
      answered = () => controller.abort();
    }
    if (step.request) { input = new Request(input, init); init = undefined; }
    try {
      const response = await window.fetch(input, init);
      out.push({status: response.status, type: response.headers.get("Content-Type"), url: response.url,
                text: await response.text(), calls: calls.slice(before)});
    } catch (error) {
      out.push({error: error.name, message: error.message, calls: calls.slice(before)});
    }
    answered = null;
  }
  console.log(JSON.stringify(out));
})();
"""

    PAGES = {
        "roadmap/Logic/index.html": page("Logic - ATLAS", '<a href="first%20order/%C3%A9%E2%88%80.html">é∀ &gt; x</a>'),
        "roadmap/Logic/first order/é∀.html": page("é∀ - ATLAS", "<p>a > b >> c</p><br>>\n∀ε>0"),
        "mathlib/Topology.Basic.html": SITE["mathlib/Topology.Basic.html"] + ">",
        "mathlib/index.html": SITE["mathlib/index.html"],
    }

    def run_loader(self, scenario: dict):
        run = subprocess.run(["node", "-e", self.HARNESS, str(ROOT / "scripts" / "pages_packing.js"),
                              json.dumps(scenario)], capture_output=True, text=True, timeout=60)
        self.assertEqual(run.returncode, 0, run.stderr)
        return json.loads(run.stdout)

    @staticmethod
    def answer(content: str | bytes, status: int = 200, kind: str = "text/html; charset=utf-8", flag: str = ""):
        data = content.encode("utf-8") if isinstance(content, str) else content
        return [status, kind, base64.b64encode(data).decode(), flag]

    def setUp(self):
        self.paths = list(self.PAGES)
        self.digest, self.stored = page_bundle(list(self.PAGES.items()))
        self.fresh, self.fresh_stored = page_bundle([("roadmap/stale.html", page("Stale", "<p>fresh</p>"))])
        self.missing = "f" * 64
        self.plain_page = page("Plain", "<pre>" + bundle_stub("roadmap/plain.html", self.digest, 0) + "</pre>")

    def files(self, site: str) -> dict:
        def at(path):
            return site + quote(path)

        files = {at(path): [self.answer(bundle_stub(path, self.digest, number))]
                 for number, path in enumerate(self.paths)}
        files[f"{site}javascripts/page-bundles/{self.digest}.json.gz"] = [self.answer(self.stored, kind="application/gzip")]
        files[f"{site}javascripts/page-bundles/{self.fresh}.json.gz"] = [
            self.answer(self.fresh_stored, kind="application/gzip")]
        files[f"{site}javascripts/page-bundles/{'e' * 64}.json.gz"] = [self.answer(b"", flag="redirect")]
        files.update({
            # A small page whose row is another page's.
            at("mathlib/wrong.html"): [self.answer(bundle_stub("mathlib/wrong.html", self.digest, 0))],
            # A page of its own that shows the tag, and a small page whose tag is at another depth: not small pages.
            at("roadmap/plain.html"): [self.answer(self.plain_page, kind="text/html")],
            at("roadmap/deep/depth.html"): [self.answer(bundle_stub("roadmap/deep/depth.html", self.digest, 0, "../"))],
            # A small page from before a deployment, whose bundle is gone; read again, it names the new bundle, or
            # still the same, or the address now holds a page of its own.
            at("roadmap/stale.html"): [self.answer(bundle_stub("roadmap/stale.html", self.missing, 3)),
                                       self.answer(bundle_stub("roadmap/stale.html", self.fresh, 0))],
            at("roadmap/gone.html"): [self.answer(bundle_stub("roadmap/gone.html", self.missing, 3))],
            at("roadmap/now-plain.html"): [self.answer(bundle_stub("roadmap/now-plain.html", self.missing, 3)),
                                           self.answer(page("Now plain"))],
            at("roadmap/moved.html"): [self.answer(bundle_stub("roadmap/moved.html", self.digest, 0),
                                                   flag="redirected")],
            at("roadmap/elsewhere.html"): [self.answer(bundle_stub("roadmap/elsewhere.html", "e" * 64, 0))],
            # A page stored by itself, as before page bundles, at an address with a space and a non-ASCII letter.
            at("roadmap/Logic/old é.html"): [self.answer(legacy_stub("roadmap/Logic/old é.html"))],
            # A small page stored by itself that names another page's stored file.
            at("roadmap/Logic/lie.html"): [self.answer(legacy_stub("roadmap/Logic/index.html"))],
            at("roadmap/Logic/old é.html.gz"): [self.answer(gzip.compress("<p>old é</p>".encode(), mtime=0),
                                                            kind="application/gzip")],
        })
        return files

    def test_explorer_reads_compact_and_legacy_stubs_for_the_same_page(self):
        site, path = "https://example.test/atlas-lean/", self.paths[0]
        legacy = legacy_stub(path)
        compact = packing.stub(path, self.PAGES[path].encode()).decode()
        self.assertTrue(legacy.endswith("</body>\n</html>\n"))
        self.assertTrue(compact.endswith("</script>\n"))
        for stub in (legacy, compact):
            with self.subTest(compact=stub == compact):
                files = {site + path: [self.answer(stub)], site + path + ".gz": [self.answer(
                    gzip.compress(self.PAGES[path].encode(), mtime=0), kind="application/gzip")]}
                result, = self.run_loader({"mode": "explorer", "location": site + "index.html",
                                           "script": site + "javascripts/pages-packing.js?v=2", "attributes": {},
                                           "ids": [], "files": files, "steps": [{"url": site + path}]})
                self.assertEqual(result["text"], self.PAGES[path])
                self.assertEqual([call["url"] for call in result["calls"]], [site + path, site + path + ".gz"])

    def test_the_explorer_s_fetch_of_a_bundled_page_is_answered_with_the_page(self):
        for site in ("https://example.test/atlas-lean/", "https://example.test/"):
            with self.subTest(site):
                self.explorer(site)

    def explorer(self, site):
        unicode_page = site + quote("roadmap/Logic/first order/é∀.html")
        steps = [
            {"url": unicode_page, "init": {"credentials": "include", "headers": {"Authorization": "Bearer t"}}},
            {"url": site + "mathlib/Topology.Basic.html", "request": True},
            {"url": site + "roadmap/Logic/"},
            {"url": site + "mathlib/index.html?v=3"},
            {"url": site + "mathlib/wrong.html"},
            {"url": site + "roadmap/plain.html"},
            {"url": site + "roadmap/deep/depth.html"},
            {"url": site + "roadmap/none.html"},
            {"url": site + "roadmap/moved.html"},
            {"url": site + quote("roadmap/Logic/old é.html")},
            {"url": site + "roadmap/Logic/index.html", "abortAfterFirst": True},
            {"url": site + "roadmap/elsewhere.html"},
            {"url": site + "roadmap/gone.html"},
            {"url": site + "roadmap/now-plain.html"},
            {"url": site + "roadmap/stale.html"},
            {"url": site + "roadmap/Logic/lie.html"},
        ]
        out = self.run_loader({"mode": "explorer", "location": site + "index.html",
                               "script": site + "javascripts/pages-packing.js", "attributes": {}, "ids": [],
                               "files": self.files(site), "steps": steps})
        asset = f"{site}javascripts/page-bundles/{self.digest}.json.gz"

        def call(url, credentials="same-origin", redirect="error", cache="default", aborted=False, authorization=None):
            return {"method": "GET", "url": url, "credentials": credentials, "redirect": redirect, "cache": cache,
                    "aborted": aborted, "authorization": authorization}

        def asked(url, **changes):
            return call(url, redirect="follow", **changes)

        def opened(result, path):
            self.assertEqual(result["status"], 200, result)
            self.assertEqual([result["type"], result["url"], result["text"]],
                             ["text/html; charset=utf-8", "", self.PAGES[path]])

        (first, cached, slash, query, wrong, plain, depth, none, moved, legacy, aborted, elsewhere, gone, now_plain,
         stale, lie) = out
        # The page is fetched as asked, the bundle as a plain GET of the site's file, without the asked headers.
        opened(first, "roadmap/Logic/first order/é∀.html")
        self.assertEqual(first["calls"], [asked(unicode_page, credentials="include", authorization="Bearer t"),
                                          call(asset)])
        # The explorer's next page in the same bundle needs only its small page.
        opened(cached, "mathlib/Topology.Basic.html")
        self.assertEqual(cached["calls"], [asked(site + "mathlib/Topology.Basic.html")])
        opened(slash, "roadmap/Logic/index.html")
        opened(query, "mathlib/index.html")
        self.assertEqual(query["calls"], [asked(site + "mathlib/index.html?v=3")])
        self.assertEqual([wrong["error"], wrong["message"]], ["TypeError", "The page bundle does not hold this page"])
        # Other answers come back as they came.
        self.assertEqual([plain["type"], plain["text"]], ["text/html", self.plain_page])
        self.assertEqual(depth["text"], bundle_stub("roadmap/deep/depth.html", self.digest, 0, "../"))
        for result in (plain, depth, moved):
            self.assertEqual(len(result["calls"]), 1, result)
        self.assertEqual([none["status"], none["text"], len(none["calls"])], [404, "missing", 1])
        self.assertEqual(moved["text"], bundle_stub("roadmap/moved.html", self.digest, 0))
        self.assertEqual([legacy["status"], legacy["text"]], [200, "<p>old é</p>"])
        self.assertEqual(legacy["calls"], [asked(site + quote("roadmap/Logic/old é.html")),
                                           call(site + quote("roadmap/Logic/old é.html") + ".gz")])
        # An abort after the small page stops before the bundle.
        self.assertEqual(aborted["error"], "AbortError")
        self.assertEqual(aborted["calls"], [asked(site + "roadmap/Logic/index.html")])
        # The bundle's fetch refuses a redirect.
        self.assertEqual(elsewhere["error"], "TypeError")
        self.assertEqual(elsewhere["calls"][1], call(f"{site}javascripts/page-bundles/{'e' * 64}.json.gz"))
        # A missing bundle: the small page once more past the cache, then what it names, or its bundle once more.
        gone_asset = f"{site}javascripts/page-bundles/{self.missing}.json.gz"
        self.assertEqual(gone["status"], 404)
        self.assertEqual(gone["calls"], [asked(site + "roadmap/gone.html"), call(gone_asset),
                                         call(site + "roadmap/gone.html", cache="no-cache"),
                                         call(gone_asset, cache="reload")])
        self.assertEqual([now_plain["status"], now_plain["text"]], [200, page("Now plain")])
        self.assertEqual(now_plain["calls"], [asked(site + "roadmap/now-plain.html"), call(gone_asset),
                                              call(site + "roadmap/now-plain.html", cache="no-cache")])
        self.assertEqual(stale["text"], page("Stale", "<p>fresh</p>"))
        self.assertEqual(stale["calls"], [asked(site + "roadmap/stale.html"), call(gone_asset),
                                          call(site + "roadmap/stale.html", cache="no-cache"),
                                          call(f"{site}javascripts/page-bundles/{self.fresh}.json.gz")])
        self.assertEqual([lie["error"], lie["message"]], ["TypeError", "The small page names another page's stored file"])
        self.assertEqual(lie["calls"], [asked(site + "roadmap/Logic/lie.html")])
        # Nothing went to another origin or outside the site.
        for result in out:
            for made in result["calls"]:
                self.assertTrue(made["url"].startswith(site), made)

    def direct(self, site, address, attributes, ids=(), files=None):
        return self.run_loader({"mode": "direct", "location": site + address,
                                "script": site + "javascripts/pages-packing.js?v=2", "attributes": attributes,
                                "ids": list(ids), "files": {**self.files(site), **(files or {})}, "steps": []})

    def test_a_bundled_page_opens_at_its_address(self):
        site = "https://example.test/atlas-lean/"
        asset = {"method": "GET", "url": f"{site}javascripts/page-bundles/{self.digest}.json.gz",
                 "credentials": "same-origin", "redirect": "error", "cache": "default", "aborted": False,
                 "authorization": None}
        unicode_path = "roadmap/Logic/first order/é∀.html"
        number = self.paths.index(unicode_path)
        # At its address with an anchor, and at the address without .html, which GitHub Pages also serves it at.
        for address in (quote(unicode_path) + "#%CE%B5%20x", quote(unicode_path[:-5])):
            with self.subTest(address):
                out = self.direct(site, address, {"data-page-bundle": f"{self.digest}:{number}"}, ["ε x"])
                self.assertEqual(out["written"], [self.PAGES[unicode_path]])
                self.assertEqual(out["calls"], [asset])
                self.assertEqual(out["scrolled"], ["ε x"] if "#" in address else [])
        out = self.direct(site, "roadmap/Logic/", {"data-page-bundle": f"{self.digest}:0"})
        self.assertEqual(out["written"], [self.PAGES["roadmap/Logic/index.html"]])
        out = self.direct("https://example.test/", "mathlib/index.html#x",
                          {"data-page-bundle": f"{self.digest}:{self.paths.index('mathlib/index.html')}"}, ["x"])
        self.assertEqual([out["written"], out["scrolled"]], [[self.PAGES["mathlib/index.html"]], ["x"]])
        # A small page from before a deployment opens the page its address names now.
        out = self.direct(site, "roadmap/stale.html", {"data-page-bundle": f"{self.missing}:3"}, files={
            site + "roadmap/stale.html": [self.answer(bundle_stub("roadmap/stale.html", self.fresh, 0))]})
        self.assertEqual(out["written"], [page("Stale", "<p>fresh</p>")])
        self.assertEqual([[call["url"], call["cache"]] for call in out["calls"]], [
            [f"{site}javascripts/page-bundles/{self.missing}.json.gz", "default"],
            [f"{site}roadmap/stale.html", "no-cache"], [f"{site}javascripts/page-bundles/{self.fresh}.json.gz", "default"]])
        # The page stored by itself opens as before.
        out = self.direct(site, quote("roadmap/Logic/old é.html"), {"data-packed-page": quote("old é.html.gz")})
        self.assertEqual(out["written"], ["<p>old é</p>"])
        self.assertEqual([[call["url"], call["redirect"]] for call in out["calls"]],
                         [[site + quote("roadmap/Logic/old é.html.gz"), "error"]])

    def test_invalid_dictionary_index_never_writes_a_partial_page(self):
        site, path = "https://example.test/atlas-lean/", self.paths[0]
        for token in (-1, 1, 0.5):  # The dictionary has just one entry, at index 0.
            with self.subTest(token=token):
                data = [["word"], [[path, ["prefix", token, "suffix"]]]]
                stored = gzip.compress(json.dumps(data).encode(), mtime=0)
                key = hashlib.sha256(stored).hexdigest()
                out = self.direct(site, path, {"data-page-bundle": f"{key}:0"}, files={
                    f"{site}javascripts/page-bundles/{key}.json.gz": [self.answer(stored, kind="application/gzip")]})
                self.assertEqual(out["written"], [])
                self.assertIn("The page bundle is malformed", out["note"])

    def test_legacy_stub_after_a_move_to_bundles(self):
        site = "https://example.test/atlas-lean/"
        out = self.direct(site, "roadmap/stale.html#section", {"data-packed-page": "stale.html.gz"}, ["section"],
                          files={site + "roadmap/stale.html": [self.answer(bundle_stub("roadmap/stale.html", self.fresh, 0))]})
        self.assertEqual(out["written"], [page("Stale", "<p>fresh</p>")])
        self.assertEqual(out["scrolled"], ["section"])
        self.assertEqual([call["url"] for call in out["calls"]], [site + "roadmap/stale.html.gz",
                         site + "roadmap/stale.html", site + f"javascripts/page-bundles/{self.fresh}.json.gz"])

    def test_a_bundled_page_that_cannot_be_opened_says_why_and_opens_nothing_else(self):
        site = "https://example.test/atlas-lean/"
        cases = {
            # A row that is another page's, at the address of a page in the bundle and at another address.
            "other row": ("mathlib/index.html", f"{self.digest}:0", "The page bundle does not hold this page"),
            "no row": ("mathlib/index.html", f"{self.digest}:99", "The page bundle does not hold this page"),
            "other address": ("mathlib/Topology.html", f"{self.digest}:2", "The page bundle does not hold this page"),
            "encoded slash": ("roadmap/Logic%2Findex.html", f"{self.digest}:0", "its address or its bundle"),
            "bad name": ("mathlib/index.html", f"{self.digest.upper()}:3", "its address or its bundle"),
            "gone": ("roadmap/gone.html", f"{self.missing}:3", "HTTP 404"),
        }
        for name, (address, attribute, message) in cases.items():
            with self.subTest(name):
                out = self.direct(site, address, {"data-page-bundle": attribute})
                self.assertEqual(out["written"], [])
                self.assertIn(message, out["note"])
                self.assertTrue(out["note"].startswith("This page is stored compressed and could not be opened: "))
                for made in out["calls"]:
                    self.assertTrue(made["url"].startswith(site), made)
        self.assertEqual(self.direct(site, "mathlib/index.html", {"data-page-bundle": "x:1"})["calls"], [])


if __name__ == "__main__":
    unittest.main()
