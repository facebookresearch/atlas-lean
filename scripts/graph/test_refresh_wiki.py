#!/usr/bin/env python3
"""Tests of the website's reader of the graph's rows, web/scripts/refresh-wiki.py's link_rows and load_links, held to
scripts/graph/fragments.py's reader, which every other tool reads the rows with. The site's script stays standalone,
since the site's data is made apart from these tools, so this contract is what keeps the two readers alike: on the
same checkout they read the same rows, in either layout, in and out of the snapshot's fields, each reference of the
same kind; both refuse a links folder that holds both layouts; neither reads a row through a symbolic link, the site's
reader not even one put in a row's or a folder's place while it reads; and the site's reader stops where fragments.py's
check would, rather than make a wiki without some rows or with a row read otherwise. The snapshot lists the roadmap and
reads its pages and READMEs as it reads the rows, through no symbolic link (Roadmap), and holds the pages of every
field unless --full names fewer (DefaultScope). No network."""

from __future__ import annotations

import contextlib
import importlib.util
import io
import json
import os
import posixpath
import shutil
import sys
import tempfile
import types
import unittest
from pathlib import Path
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import fragments  # noqa: E402

SPEC = importlib.util.spec_from_file_location("refresh_wiki", HERE.parents[1] / "web" / "scripts" / "refresh-wiki.py")
site = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(site)

PAGES = "graph/roadmap"
FIELDS = {"Physics", "Chemistry"}
NOT_FOLLOWED = "a symbolic link, which the wiki's reader does not follow"


def row_id(number: int) -> str:
    """An article id whose first two digits, its folder's name, are *number*'s."""
    return f"af_{number:02x}{number:022x}"


def row(number: int, subject: object, **members: object) -> dict:
    return {"subject": subject, "id": row_id(number), **members}


def page(uri: str) -> list[dict]:
    return [{"type": "generic", "uri": uri}]


# Rows in the legacy form, their references from the links folder; the first seven are about pages of FIELDS.
NEWTON = row(0x10, page("../roadmap/Physics/mechanics/newton.md"),
             object=[{"type": "lean", "location": {"declaration": "Mechanics.newton", "profile": "../lean.json"}}],
             extensions={"org.atlas-wiki": {"kind": "theorem"}})
PHYSICS = row(0x11, page("../roadmap/Physics/README.md"))
# A subject and an object that are one end each, not lists: Autoform and fragments.py read them so.
OPTICS = row(0x12, {"type": "generic", "uri": "../roadmap/Physics/optics.md"},
             object={"type": "lean", "uri": "../..", "location": {"declaration": "Optics.snell"}})
WAVES = row(0x13, page("../roadmap/Physics/waves.md#modes"), **{"$schema": "../schema/links.json"})
# An object whose ends hold each kind of reference a row may: relative, to a folder or to a file with a query and a
# fragment, to the web, absolute, of another scheme, empty, and no string at all. Both readers give each back as the
# legacy form has it, of the same kind: in a row's own file only the relative ones differ, by a folder.
SPECTRUM = row(0x14, page("../roadmap/Physics/spectrum.md"),
               object=[{"type": "lean", "uri": "../..",
                        "location": {"declaration": "Spectrum.lines", "profile": "../lean.json"}},
                       {"type": "generic", "uri": "notes/spectrum.md?draft=1#lines"},
                       {"type": "html", "uri": "https://example.org/spectrum#lines"},
                       {"type": "pdf", "uri": "/spectrum.pdf"},
                       {"type": "generic", "uri": "mailto:optics@example.org"},
                       {"type": "generic", "uri": ""},
                       {"type": "generic", "uri": 7}])
CAFE = row(0x20, page("../roadmap/Chemistry/caf%C3%A9.md"),
           object=[{"location": {"declaration": ""}}, {"location": {"declaration": "Cafe.brew"}}])
BASES = row(0x21, page("../roadmap/Chemistry/acids/../bases.md"))
CELL = row(0x30, page("../roadmap/Biology/cell.md"))
GENE = row(0x31, {"type": "generic", "uri": "../roadmap/Biology/gene.md"})
OUTSIDE = [CELL, GENE, row(0x40, page("../roadmap/README.md")), row(0x41, page("../coverage/README.md")),
           row(0x42, page("https://example.org/roadmap/Physics/x.md")), row(0x43, [])]
ROWS = [NEWTON, PHYSICS, OPTICS, WAVES, SPECTRUM, CAFE, BASES, *OUTSIDE]
# What the snapshot takes from those rows, by page.
LINKS = {
    "Physics/mechanics/newton": {"lean": "Mechanics.newton", "kind": "theorem"},
    "Physics/README": {"lean": None, "kind": None},
    "Physics/optics": {"lean": "Optics.snell", "kind": None},
    "Physics/waves": {"lean": None, "kind": None},
    "Physics/spectrum": {"lean": "Spectrum.lines", "kind": None},
    "Chemistry/café": {"lean": "Cafe.brew", "kind": None},
    "Chemistry/bases": {"lean": None, "kind": None},
}


def by_id(rows) -> list[dict]:
    return sorted(rows, key=lambda found: found["id"])


class Listing(list):
    """A folder's entries as os.scandir listed them, which a test hands the reader once it has changed the folder."""

    def __enter__(self) -> Listing:
        return self

    def __exit__(self, *_: object) -> None:
        return None


class Contract(unittest.TestCase):
    def checkout(self, layout: str) -> Path:
        """A checkout's graph/links/ holding ROWS in *layout*, `fragments` or `legacy`, as fragments.py writes them,
        with the links folder's defaults, which hold no row."""
        root = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, root)
        links = root / "graph" / "links"
        links.mkdir(parents=True)
        (links / "_defaults.json").write_text('{"object": {"type": "lean", "uri": "../.."}}\n')
        if layout == "fragments":
            for each in ROWS:
                fragments.write_link(each, root)
        else:
            for name, text in fragments.legacy_links(ROWS).items():
                (links / name).write_text(text, encoding="utf-8")
        return root

    def reader_rows(self, root: Path, fields: set[str] = FIELDS) -> list[dict]:
        """The rows of *fields* as fragments.py's reader gives them."""
        links = fragments.read_links(fragments.Worktree(root))
        return by_id(link.row for link in links if link.row is not None and fragments.area_of(link.row) in fields)

    def site_rows(self, root: Path, fields: set[str] = FIELDS) -> list[dict]:
        return by_id(site.link_rows(str(root), PAGES, fields))

    def assertStops(self, root: Path, *message: str) -> None:
        """The site's reader stops on *root*, with each part of *message* in what it says."""
        with self.assertRaises(SystemExit) as stopped:
            site.link_rows(str(root), PAGES, FIELDS)
        for part in message:
            self.assertIn(part, str(stopped.exception.code))

    def test_both_readers_read_the_same_rows_in_either_layout(self) -> None:
        expected = by_id(each for each in ROWS if fragments.area_of(each) in FIELDS)
        self.assertEqual([each["id"] for each in expected],
                         [row_id(n) for n in (0x10, 0x11, 0x12, 0x13, 0x14, 0x20, 0x21)])
        for layout in ("fragments", "legacy"):
            with self.subTest(layout=layout):
                root = self.checkout(layout)
                self.assertEqual(self.reader_rows(root), expected)
                self.assertEqual(self.site_rows(root), expected)
                self.assertEqual(site.load_links(str(root), PAGES, FIELDS), LINKS)
                for fields in ({"Biology"}, {"Geology"}, set()):
                    self.assertEqual(self.site_rows(root, fields), self.reader_rows(root, fields))

    def test_a_links_folder_with_both_layouts_is_refused(self) -> None:
        for layout, stray in (("fragments", "a links file"), ("legacy", "an id folder")):
            with self.subTest(layout=layout, stray=stray):
                root = self.checkout(layout)
                if layout == "fragments":
                    (root / "graph/links/Biology.jsonl").write_text(fragments.legacy_text(CELL) + "\n")
                else:
                    fragments.write_link(row(0x50, page("../roadmap/Physics/new.md")), root)
                with self.assertRaises(fragments.LayoutError):
                    fragments.read_links(fragments.Worktree(root))
                self.assertStops(root, "graph/links holds rows both in links files and in id folders")

    def test_no_row_is_read_through_a_symbolic_link(self) -> None:
        # Each case moves a part of the links out of the checkout and leaves a link to it in its place. The site's
        # reader stops on each; fragments.py's reader reads none of the moved rows through the four below the graph's
        # folder (a link above them is fragments.py's own to refuse, in its tests).
        newton = f"graph/links/10/{row_id(0x10)}.json"
        cases = [("fragments", "graph/links/10", {row_id(0x10)}),
                 ("fragments", newton, {row_id(0x10)}),
                 ("legacy", "graph/links/Physics.jsonl", {row_id(0x10), row_id(0x11), row_id(0x12), row_id(0x13)}),
                 ("fragments", "graph/links", {each["id"] for each in ROWS}),
                 ("fragments", "graph", None)]
        for layout, linked, moved in cases:
            with self.subTest(linked=linked):
                root = self.checkout(layout)
                elsewhere = Path(tempfile.mkdtemp()).resolve()
                self.addCleanup(shutil.rmtree, elsewhere)
                shutil.move(root / linked, elsewhere / "moved")
                os.symlink(elsewhere / "moved", root / linked)
                self.assertStops(root, f"{linked}: {NOT_FOLLOWED}")
                if moved is not None:
                    try:
                        read = {each["id"] for each in self.reader_rows(root, FIELDS | {"Biology"})}
                    except fragments.LayoutError:
                        read = set()
                    self.assertEqual(read & moved, set())
        # Nor is a row's file read when it is no regular file.
        root = self.checkout("fragments")
        os.remove(root / newton)
        (root / newton).mkdir()
        self.assertStops(root, f"{newton}: no regular file")

    def test_a_row_that_fragments_check_refuses_stops_the_site_s_reader(self) -> None:
        cell = f"graph/links/30/{row_id(0x30)}.json"
        for text, message in (
            ("[1]\n", "no JSON object"),
            ('{"subject": [\n', "not JSON"),
            # A reference that does not leave the row's folder, which only a row in the legacy form may hold.
            ('{"subject": [{"type": "generic", "uri": "../../roadmap/Biology/cell.md"}], "id": "%s", '
             '"object": [{"type": "lean", "uri": "lean/Cell.lean"}]}\n' % row_id(0x30), "does not leave its folder"),
        ):
            with self.subTest(text=text):
                root = self.checkout("fragments")
                (root / cell).write_text(text)
                self.assertTrue(any(problem.startswith(f"{cell}: ")
                                    for problem in fragments.check(fragments.Worktree(root))))
                # Though the row is not one of the snapshot's fields'.
                self.assertStops(root, f"{cell}: ", message)
        root = self.checkout("legacy")
        with open(root / "graph/links/Chemistry.jsonl", "a", encoding="utf-8") as rows:
            rows.write("{not json}\n")
        self.assertStops(root, "graph/links/Chemistry.jsonl:3: not JSON")

    def test_what_check_refuses_of_a_row_stops_the_site_s_reader_too(self) -> None:
        # Each case puts a file in a checkout of the fragments that fragments.py's check refuses for what the site reads
        # of it: check names the path, and the site's reader stops there, saying why as check does, though no row in
        # question is one of the snapshot's fields'. Python's reader would take the last of a key given twice; a
        # reference read without its `../` would be of another kind than the one written, an object's uri to the web,
        # say, rather than to a file; and a misnamed file is a row read under the wrong id, or not at all.
        cell, subject = f"graph/links/30/{row_id(0x30)}.json", page("../../roadmap/Biology/cell.md")

        def written(**members: object) -> bytes:
            return fragments.dumps({"subject": subject, "id": row_id(0x30), **members})

        def twice(member: str) -> bytes:
            """The row with *member* last, which gives a key that it holds already."""
            return ('{"subject": %s, "id": "%s", %s}\n' % (json.dumps(subject), row_id(0x30), member)).encode()

        cases = [(cell, twice(f'"id": "{row_id(0x30)}"'), cell, 'the key "id" is given twice'),
                 (cell, twice('"extensions": {"org.atlas-wiki": {"kind": "theorem", "kind": "lemma"}}'), cell,
                  'the key "kind" is given twice')]
        for reference in ("../https://example.org/cell", "..//cell", "../", "../#cell", "../?cell",
                          "../mailto:cell@example.org"):
            cases.append((cell, written(object=[{"type": "html", "uri": reference}]), cell,
                          f"{reference!r} would read as {reference[3:]!r} in the legacy form"))
        # The same reference anywhere else a row holds one.
        web = "../https://example.org/cell"
        for members in ({"$schema": web}, {"object": [{"type": "lean", "location": {"profile": web}}]},
                        {"subject": [{"type": "generic", "uri": web}]}):
            cases.append((cell, written(**members), cell, f"{web!r} would read as {web[3:]!r} in the legacy form"))
        # A file of an id folder that is not a row's, a row's file in another id's folder, a row whose id is not its
        # file's name, and a row's file in a folder that is no id's.
        misnamed = "not a row's file: <id[3:5]>/<id>.json, its article id af_ and 24 hexadecimal digits"
        stray = f"graph/links/30/{row_id(0x31)}.json"
        cases += [("graph/links/30/notes.md", b"# Notes\n", "graph/links/30/notes.md", misnamed),
                  (stray, fragments.link_bytes(row(0x31, page("../roadmap/Biology/gene.md")))[1], stray, misnamed),
                  (cell, written(id=row_id(0x32)), cell, f'its id is "{row_id(0x32)}", not its file\'s name'),
                  (f"graph/links/extra/{row_id(0x33)}.json", fragments.link_bytes(row(0x33, []))[1],
                   "graph/links/extra", "neither a folder of two hexadecimal digits nor _defaults.json")]
        for path, data, refused, message in cases:
            with self.subTest(path=path, data=data):
                root = self.checkout("fragments")
                (root / path).parent.mkdir(exist_ok=True)
                (root / path).write_bytes(data)
                problems = fragments.check(fragments.Worktree(root))
                self.assertTrue(any(problem.startswith(f"{refused}: ") and message in problem for problem in problems),
                                problems)
                self.assertStops(root, f"{refused}: ", message)
        # Before the split, a links file's line is read as strictly.
        root = self.checkout("legacy")
        line = '{"subject": %s, "id": "%s", "id": "%s"}' % (json.dumps(page("../roadmap/Chemistry/salt.md")),
                                                           row_id(0x22), row_id(0x22))
        with self.assertRaises(fragments.StrictJSONError):
            fragments.strict_loads(line)
        with open(root / "graph/links/Chemistry.jsonl", "a", encoding="utf-8") as rows:
            rows.write(line + "\n")
        self.assertStops(root, "graph/links/Chemistry.jsonl:3: ", 'the key "id" is given twice')

    def test_each_folder_and_file_is_opened_from_the_folder_above_it(self) -> None:
        # The site's reader opens the repository's root by its path, and every other folder and file by its name in a
        # folder it holds open, through no symbolic link: a folder from the folder above it, a file from the folder it
        # listed it in. No path is opened or listed again by name from the root, which would follow a link put on the
        # way since.
        for layout in ("fragments", "legacy"):
            with self.subTest(layout=layout):
                root = self.checkout(layout)
                expected = self.reader_rows(root)
                opened, listed, real_open, real_scandir = [], [], os.open, os.scandir

                def opening(path, flags, mode=0o777, *, dir_fd=None):
                    handle = real_open(path, flags, mode, dir_fd=dir_fd)
                    opened.append((path, flags, dir_fd, handle))
                    return handle

                def listing(folder):
                    listed.append(folder)
                    return real_scandir(folder)

                with patch.object(os, "open", opening), patch.object(os, "scandir", listing):
                    self.assertEqual(self.site_rows(root), expected)
                (path, _, dir_fd, handle), *others = opened
                self.assertEqual((path, dir_fd), (str(root), None))
                folders = {handle}
                for path, flags, dir_fd, handle in others:
                    self.assertNotIn("/", path)
                    self.assertTrue(flags & os.O_NOFOLLOW)
                    if flags & os.O_DIRECTORY:
                        self.assertIn(dir_fd, folders)
                        folders.add(handle)
                    else:
                        self.assertIn(dir_fd, listed)
                self.assertTrue(listed)
                self.assertTrue(all(isinstance(folder, int) for folder in listed))

    def test_a_file_swapped_for_a_link_once_listed_is_never_read_through(self) -> None:
        # Once the reader has listed the id folder of a row, the row's file, its id folder, the links folder or the
        # graph's folder is moved away and a symbolic link put in its place, to a copy outside the checkout where the
        # row names another declaration. The reader refuses the row's file so replaced, and reads a folder so replaced
        # as the one it opened: the copy is never read.
        zeta = row(0xF0, page("../roadmap/Physics/zeta.md"),
                   object=[{"type": "lean", "location": {"declaration": "Zeta.inside"}}])
        outside = {**zeta, "object": [{"type": "lean", "location": {"declaration": "Zeta.outside"}}]}
        name, data = fragments.link_bytes(outside)
        own = f"graph/links/{name}"
        for swapped in (own, "graph/links/f0", "graph/links", "graph"):
            with self.subTest(swapped=swapped):
                root = self.checkout("fragments")
                fragments.write_link(zeta, root)
                expected = self.site_rows(root)
                self.assertIn(zeta, expected)
                elsewhere = Path(tempfile.mkdtemp()).resolve()
                self.addCleanup(shutil.rmtree, elsewhere)
                copy = elsewhere / "copy"
                if swapped != own:
                    shutil.copytree(root / swapped, copy)
                copy.joinpath(*own.split("/")[swapped.count("/") + 1:]).write_bytes(data)
                real, done = os.scandir, []

                def listing(folder):
                    with real(folder) as entries:
                        found = Listing(entries)
                    for entry in found:  # each entry's kind as listed, before the swap
                        entry.is_symlink(), entry.is_dir(follow_symlinks=False), entry.is_file(follow_symlinks=False)
                    if not done and any(entry.name == posixpath.basename(own) for entry in found):
                        os.rename(root / swapped, elsewhere / "moved")
                        os.symlink(copy, root / swapped)
                        done.append(swapped)
                    return found

                with patch.object(os, "scandir", listing):
                    if swapped == own:
                        self.assertStops(root, f"{own}: {NOT_FOLLOWED}")
                    else:
                        self.assertEqual(self.site_rows(root), expected)
                self.assertEqual(done, [swapped])

    def test_the_snapshot_takes_each_page_s_lean_name_and_kind_from_its_row(self) -> None:
        root = self.checkout("fragments")
        for name, text in {"README.md": "# Roadmap\n", "Physics/README.md": "# Physics\n\n- [Optics](optics.md)\n",
                           "Physics/optics.md": "# Optics\n", "Physics/mechanics/README.md": "# Mechanics\n",
                           "Physics/mechanics/newton.md": "# Newton's laws\n"}.items():
            (root / PAGES / name).parent.mkdir(parents=True, exist_ok=True)
            (root / PAGES / name).write_text(text)
        facts = site.Facts(info={"Physics/optics": {"title": "Optics", "stage": "proved"}})
        tree = site.list_roadmap(str(root), PAGES, set())
        snapshot = site.Snapshot(str(root), PAGES, site.Scope(None, ["Physics"]), tree, facts)
        out = root / "out"
        snapshot.write(str(out))
        physics = json.loads((out / "p" / "Physics.json").read_text(encoding="utf-8"))
        self.assertEqual(physics["pages"]["optics"], {"t": "Optics", "md": "\n", "s": "proved", "l": "Optics.snell"})
        mechanics = json.loads((out / "p" / "Physics" / "mechanics.json").read_text(encoding="utf-8"))
        self.assertEqual(mechanics["pages"]["newton"], {"t": "Newton's laws", "md": "\n", "l": "Mechanics.newton",
                                                        "k": "theorem"})


# The roadmap's files a checkout holds for the snapshot's tests, by path from it.
ROADMAP = {"README.md": "# Roadmap\n", "Physics/README.md": "# Physics\n\n- [Optics](optics.md)\n",
           "Physics/optics.md": "# Optics\n\nSnell's law.\n", "Physics/mechanics/README.md": "# Mechanics\n",
           "Physics/mechanics/newton.md": "# Newton's laws\n"}


class Roadmap(unittest.TestCase):
    """The roadmap as the snapshot lists it (list_roadmap) and reads its pages and READMEs (Snapshot), from the
    repository's root one folder at a time, as the rows are read: a symbolic link in the roadmap, or on the way to it,
    is never followed."""

    def checkout(self) -> Path:
        root = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, root)
        for name, text in ROADMAP.items():
            (root / PAGES / name).parent.mkdir(parents=True, exist_ok=True)
            (root / PAGES / name).write_text(text)
        return root

    def snapshot(self, root: Path) -> site.Snapshot:
        """The snapshot of Physics, the map's results naming Newton's laws, as main makes one."""
        tree = site.list_roadmap(str(root), PAGES, {"Physics/mechanics/newton"})
        return site.Snapshot(str(root), PAGES, site.Scope(None, ["Physics"]), tree, site.Facts())

    def moved(self, root: Path, linked: str) -> None:
        """*linked*, a path from *root*, moved outside the checkout and a symbolic link left in its place, to a copy
        whose pages and READMEs say they are outside it."""
        elsewhere = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, elsewhere)
        shutil.move(root / linked, elsewhere / "moved")
        files = [elsewhere / "moved"] if (elsewhere / "moved").is_file() else (elsewhere / "moved").rglob("*.md")
        for page in files:
            page.write_text("# Outside\n\nRead through a link.\n")
        os.symlink(elsewhere / "moved", root / linked)

    def test_the_snapshot_reads_the_roadmap_s_pages_and_readmes(self) -> None:
        snapshot = self.snapshot(self.checkout())
        self.assertEqual(snapshot.pages, ["Physics/mechanics/newton", "Physics/optics"])
        self.assertEqual(snapshot.text["Physics/optics"], ("Optics", "Snell's law.\n"))
        self.assertEqual(snapshot.readme["Physics/mechanics"], ("Mechanics", "\n"))

    def test_no_page_readme_or_folder_is_read_through_a_symbolic_link(self) -> None:
        # A page, a README, a folder of the roadmap, the roadmap and the graph's folder each moved out of the checkout
        # and a link left in its place: listing or reading the roadmap stops on the link, whose copy is never read.
        for linked in (f"{PAGES}/Physics/optics.md", f"{PAGES}/Physics/README.md", f"{PAGES}/Physics/mechanics", PAGES,
                       "graph"):
            with self.subTest(linked=linked):
                root = self.checkout()
                self.moved(root, linked)
                with self.assertRaises(SystemExit) as stopped:
                    self.snapshot(root)
                self.assertEqual(stopped.exception.code, f"{linked}: {NOT_FOLLOWED}")

    def test_a_page_or_folder_swapped_for_a_link_once_listed_is_refused(self) -> None:
        # The roadmap is listed, then a page or a folder of it is moved away and a link put in its place, before the
        # snapshot reads it: the read stops on the link rather than follow it.
        for linked in (f"{PAGES}/Physics/optics.md", f"{PAGES}/Physics"):
            with self.subTest(linked=linked):
                root = self.checkout()
                tree = site.list_roadmap(str(root), PAGES, set())
                self.moved(root, linked)
                with self.assertRaises(SystemExit) as stopped:
                    site.Snapshot(str(root), PAGES, site.Scope(None, ["Physics"]), tree, site.Facts())
                self.assertEqual(stopped.exception.code, f"{linked}: {NOT_FOLLOWED}")

    def test_the_roadmap_is_listed_and_read_from_the_folder_above_each_file(self) -> None:
        # Every folder and file below the repository's root is opened by its name in a folder held open, through no
        # symbolic link, and listed through its descriptor; no path below the root is opened or listed by name.
        root = self.checkout()
        opened, listed, by_name = [], [], []
        real_open, real_scandir, real_builtin = os.open, os.scandir, open

        def opening(path, flags, mode=0o777, *, dir_fd=None):
            opened.append((path, flags, dir_fd))
            return real_open(path, flags, mode, dir_fd=dir_fd)

        def listing(folder="."):
            listed.append(folder)
            return real_scandir(folder)

        def builtin(file, *arguments, **options):
            by_name.append(file)
            return real_builtin(file, *arguments, **options)

        with patch.object(os, "open", opening), patch.object(os, "scandir", listing), patch("builtins.open", builtin):
            snapshot = self.snapshot(root)
        self.assertEqual(snapshot.text["Physics/mechanics/newton"], ("Newton's laws", "\n"))
        for path, flags, dir_fd in opened:
            if (path, dir_fd) != (str(root), None):
                self.assertNotIn("/", path)
                self.assertIsInstance(dir_fd, int)
                self.assertTrue(flags & os.O_NOFOLLOW)
        self.assertTrue(listed)
        self.assertTrue(all(isinstance(folder, int) for folder in listed))
        self.assertEqual([file for file in by_name if os.fspath(file).startswith(str(root))], [])


class DefaultScope(unittest.TestCase):
    """What main writes without --full: the pages of every field, with a scope in the manifest that names every field,
    which is what src/components/wiki/wikiData.js goes by. The commit, the map and the map's derived files are stubs."""

    # A field whose one page lies below a topic, beside Physics.
    FILES = {**ROADMAP, "Biology/README.md": "# Biology\n", "Biology/cells/README.md": "# Cells\n",
             "Biology/cells/membrane.md": "# Membrane\n"}

    def run_main(self, *options: str) -> tuple[Path, str]:
        """The folder main wrote and what it printed, run on FILES with *options*."""
        root = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, root)
        for name, text in self.FILES.items():
            (root / PAGES / name).parent.mkdir(parents=True, exist_ok=True)
            (root / PAGES / name).write_text(text)
        pin = {"commit": "c" * 40, "commit_date": "2026-12-20T00:00:00Z", "pages_root": PAGES, "data": "data/"}
        facts = site.Facts(info={"Biology/cells/membrane": {"title": "Membrane", "stage": "proved"}})
        graph_map = types.SimpleNamespace(main=lambda arguments: None)
        arguments = ["refresh-wiki.py", "--repo", str(root), "--out", str(root / "out"), *options]
        with patch.object(sys, "argv", arguments), patch.object(site, "read_json", return_value=pin), \
                patch.object(site, "check_commit"), patch.object(site, "load_map", return_value=facts), \
                patch.object(site, "refresh_graph_map", return_value=graph_map), \
                contextlib.redirect_stdout(io.StringIO()) as printed:
            site.main()
        return root / "out", printed.getvalue()

    def pages(self, out: Path) -> dict[str, list[str]]:
        """The pages in the snapshot's index, by folder."""
        folders = json.loads((out / "index.json").read_text())["folders"]
        return {folder: pages for folder, pages in folders.items() if pages}

    def test_without_full_the_pages_of_every_field_are_written(self) -> None:
        out, _ = self.run_main()
        self.assertEqual(json.loads((out / "manifest.json").read_text())["scope"]["full"], ["Biology", "Physics"])
        self.assertEqual(self.pages(out), {"Biology/cells": ["membrane"], "Physics": ["optics"],
                                           "Physics/mechanics": ["newton"]})
        for folder in ("Biology/cells", "Physics", "Physics/mechanics"):
            self.assertTrue((out / "p" / f"{folder}.json").is_file(), folder)

    def test_full_still_narrows_the_scope(self) -> None:
        out, _ = self.run_main("--full", "Biology")
        self.assertEqual(json.loads((out / "manifest.json").read_text())["scope"]["full"], ["Biology"])
        self.assertEqual(self.pages(out), {"Biology/cells": ["membrane"]})

    def test_the_sparse_patterns_without_full_ask_for_the_whole_roadmap_and_its_links(self) -> None:
        _, printed = self.run_main("--print-sparse-patterns")
        self.assertEqual(printed.split(), [f"/{PAGES}/", "/graph/links/"])


if __name__ == "__main__":
    unittest.main()
