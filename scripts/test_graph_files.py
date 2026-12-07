#!/usr/bin/env python3
"""Tests of scripts/graph_files.py: where the shared records live, read from both layouts as one set."""

import ast
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from scripts import generate_wiki as wiki
from scripts import graph_files as gf

ROOT = Path(__file__).resolve().parent.parent

TAXONOMY_TEXT = """{
 "schema": "atlas-wiki-taxonomy/v1",
 "regions": {"Algebra & Number Theory": ["Algebra"]},
 "placements": {
  "MathlibExt/Algebra/B": {"to": "Algebra/groups", "title": "Groups"},
  "MathlibExt/Algebra/A": {"to": "Algebra/groups", "title": "Groups"},
  "MathlibExt/Algebra/Dir": {"to": "Algebra/rings", "title": "Rings"},
  "Mathlib/Algebra/Group": {"to": "Algebra/groups", "title": "Groups"},
  "MathlibExt/Algebra/Wide": {
   "to": "Algebra/groups", "title": "Wide"
  }
 },
 "mathlib_exclusions": {}
}
"""


def digests_text(entries: dict) -> str:
    return json.dumps({"docstrings": dict(sorted(entries.items()))}, indent=0, ensure_ascii=False) + "\n"


class Repo:
    """A checkout in a temporary folder: files by path, committed on demand."""

    def __init__(self, files: dict[str, str | bytes]):
        self.folder = tempfile.TemporaryDirectory()
        self.root = Path(self.folder.name)
        self.put(files)

    def put(self, files: dict[str, str | bytes | None]) -> None:
        for path, data in files.items():
            target = self.root / path
            if data is None:
                target.unlink()
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data.encode("utf-8") if isinstance(data, str) else data)

    def commit(self) -> str:
        env = {**os.environ, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t", "GIT_COMMITTER_NAME": "t",
               "GIT_COMMITTER_EMAIL": "t@t"}
        for args in (["init", "-q"], ["add", "-A"], ["commit", "-q", "-m", "c", "--allow-empty"]):
            subprocess.run(["git", "-C", str(self.root), *args], check=True, env=env, capture_output=True)
        return subprocess.run(["git", "-C", str(self.root), "rev-parse", "HEAD"], check=True, capture_output=True,
                              text=True).stdout.strip()

    def checkout(self) -> gf.Checkout:
        return gf.Checkout(self.root)

    def close(self) -> None:
        self.folder.cleanup()


def base_repo(**extra) -> Repo:
    return Repo({"scripts/taxonomy.json": TAXONOMY_TEXT, "MathlibExt/Algebra/A.lean": "",
                 "MathlibExt/Algebra/B.lean": "", "MathlibExt/Algebra/Dir/X.lean": "", "MathlibExt/Algebra/C.lean": "",
                 **extra})


def sidecar(placement=None, docstrings=None) -> bytes:
    value = {"schema": gf.SCHEMA}
    if placement is not None:
        value["placement"] = placement
    if docstrings:
        value["docstrings"] = docstrings
    return gf.sidecar_bytes(value)


class PathTests(unittest.TestCase):
    def test_a_pages_links_file_in_each_layout(self):
        self.assertEqual(gf.links_file("blueprint/roadmap/Algebra/groups/x.md"),
                         "blueprint/links/roadmap/Algebra/groups/README.jsonl")
        self.assertEqual(gf.links_file("blueprint/roadmap/Algebra/groups/README.md"),
                         "blueprint/links/roadmap/Algebra/groups/README.jsonl")
        self.assertEqual(gf.links_file("blueprint/roadmap/README.md"), "blueprint/links/roadmap/README.jsonl")
        self.assertEqual(gf.subject_file("blueprint/roadmap/Algebra/groups/x.md"), "blueprint/links/Algebra.jsonl")
        self.assertEqual(gf.subject_file("blueprint/roadmap/README.md"), "blueprint/links/roadmap.jsonl")
        for page in ("blueprint/roadmap", "blueprint/sources/a.md", "blueprint/roadmap/a.txt",
                     "blueprint/roadmap/../x.md"):
            with self.assertRaises(gf.LayoutError):
                gf.links_file(page)

    def test_a_modules_sidecar(self):
        self.assertEqual(gf.sidecar("MathlibExt/Algebra/Foo"), "blueprint/modules/MathlibExt/Algebra/Foo.json")
        self.assertEqual(gf.module_of_sidecar("blueprint/modules/Domains/Biology/X.json"), "Domains/Biology/X")
        for module in ("Mathlib/Algebra/Foo", "MathlibExt", "MathlibExt//Foo", "MathlibExt/../Foo", "Other/Foo"):
            with self.assertRaises(gf.LayoutError):
                gf.sidecar(module)
        for path in ("blueprint/modules/Mathlib/Foo.json", "blueprint/modules/MathlibExt.json",
                     "blueprint/modules/MathlibExt/Foo.jsonl"):
            with self.assertRaises(gf.LayoutError):
                gf.module_of_sidecar(path)

    def test_the_kinds_of_shared_files(self):
        kinds = {"scripts/taxonomy.json": "taxonomy", "scripts/wiki-sync.json": "digests",
                 "blueprint/links/Algebra.jsonl": "rows", "blueprint/links/roadmap.jsonl": "rows",
                 "blueprint/links/roadmap/README.jsonl": "rows", "blueprint/links/roadmap/A/b/README.jsonl": "rows",
                 "blueprint/modules/WantedExt/A/B.json": "sidecar", "blueprint/roadmap/README.md": "folder-page",
                 "blueprint/roadmap/A/README.md": "folder-page", "blueprint/links/_defaults.json": None,
                 "blueprint/links/roadmap/A/x.jsonl": None, "blueprint/links/A/README.jsonl": None,
                 "blueprint/roadmap/A/x.md": None, "blueprint/modules/Mathlib/A.json": None,
                 "scripts/card-moves.jsonl": None}
        self.assertEqual({path: gf.kind_of(path) for path in kinds}, kinds)
        self.assertTrue(gf.is_shared("blueprint/modules/CSLibExt/X.json"))
        self.assertFalse(gf.is_shared("README.md"))

    def test_the_libraries_are_the_generators(self):
        self.assertEqual(gf.LIBRARIES, tuple(wiki.LIBRARIES))

    def test_every_switch_is_off_until_its_cutover(self):
        self.assertEqual(gf.NEW_PLACE, {"rows": False, "placements": False, "digests": False})


class SidecarTests(unittest.TestCase):
    def test_the_text_of_a_sidecar(self):
        text = gf.sidecar_bytes({"docstrings": {"B.b": "02", "A.é": "01"}, "schema": gf.SCHEMA,
                                 "placement": {"to": "Algebra/groups", "title": "Groupes é", "folder": "g"}})
        self.assertEqual(text.decode(), '{\n "schema": "atlas-module/v1",\n'
                         ' "placement": {"to": "Algebra/groups", "title": "Groupes é", "folder": "g"},\n'
                         ' "docstrings": {\n  "A.é": "01",\n  "B.b": "02"\n }\n}\n')
        self.assertEqual(gf.sidecar_bytes({"schema": gf.SCHEMA, "docstrings": {"A": "1"}}).decode(),
                         '{\n "schema": "atlas-module/v1",\n "docstrings": {\n  "A": "1"\n }\n}\n')
        self.assertEqual(gf.sidecar_bytes({"schema": gf.SCHEMA, "placement": {"to": "X/y", "title": "T"},
                                           "docstrings": {}}).decode(),
                         '{\n "schema": "atlas-module/v1",\n "placement": {"to": "X/y", "title": "T"}\n}\n')
        value = gf.parse_sidecar(text, "x.json")
        self.assertEqual(gf.sidecar_bytes(value), text)

    def test_what_no_sidecar_is(self):
        for value in ({}, {"schema": gf.SCHEMA}, {"schema": "other", "placement": {}},
                      {"schema": gf.SCHEMA, "placement": []}, {"schema": gf.SCHEMA, "docstrings": {"A": 1}},
                      {"schema": gf.SCHEMA, "placement": {}, "extra": 1}, []):
            with self.assertRaises(gf.LayoutError, msg=repr(value)):
                gf.sidecar_bytes(value)
        for data in (b"{", b"\xff", b'{"schema": "atlas-module/v1", "schema": "atlas-module/v1", "placement": {}}'):
            with self.assertRaises(gf.LayoutError):
                gf.parse_sidecar(data, "x.json")

    def test_the_sidecars_of_the_tree_a_file_is_in(self):
        repo = base_repo(**{"blueprint/modules/MathlibExt/Algebra/C.json": sidecar({"to": "X/y", "title": "T"})})
        self.addCleanup(repo.close)
        source = gf.beside(repo.root / gf.TAXONOMY, gf.TAXONOMY)
        self.assertEqual(source.root, repo.root)
        self.assertIn("MathlibExt/Algebra/C", gf.read_placements(source))
        # A file of its own elsewhere, as a test puts one, has no sidecars, whatever is beside its folder.
        (repo.root / "elsewhere").mkdir()
        (repo.root / "elsewhere" / "taxonomy.json").write_text(TAXONOMY_TEXT)
        lone = gf.beside(repo.root / "elsewhere" / "taxonomy.json", gf.TAXONOMY)
        self.assertEqual(gf.read_placements(lone), json.loads(TAXONOMY_TEXT)["placements"])
        self.assertEqual(gf.sidecars(gf.beside(repo.root / "x" / "wiki-sync.json", gf.DIGESTS)), {})

    def test_a_folder_of_sidecars_reached_through_a_link_is_refused(self):
        repo = base_repo(**{"elsewhere/MathlibExt/C.json": sidecar(docstrings={"C": "1"})})
        self.addCleanup(repo.close)
        (repo.root / "blueprint").mkdir()
        os.symlink(repo.root / "elsewhere", repo.root / "blueprint" / "modules")
        with self.assertRaisesRegex(gf.LayoutError, "blueprint/modules: it is not a regular file"):
            gf.sidecars(repo.checkout())

    def test_blueprint_modules_holds_only_sidecars(self):
        repo = base_repo(**{"blueprint/modules/MathlibExt/README.md": "x"})
        self.addCleanup(repo.close)
        with self.assertRaisesRegex(gf.LayoutError, "holds only the sidecars"):
            gf.sidecars(repo.checkout())
        repo.put({"blueprint/modules/MathlibExt/README.md": None})
        os.symlink("elsewhere.json", repo.root / "blueprint/modules/MathlibExt/A.json")
        with self.assertRaisesRegex(gf.LayoutError, "not a regular file"):
            gf.sidecars(repo.checkout())


class PlacementTests(unittest.TestCase):
    def test_todays_layout_reads_as_the_file(self):
        repo = base_repo()
        self.addCleanup(repo.close)
        for source in (repo.checkout(), gf.Commit(repo.commit(), repo.root)):
            found = gf.read_taxonomy(source)
            self.assertEqual(json.dumps(found), json.dumps(json.loads(TAXONOMY_TEXT)))
            taxonomy = json.loads(TAXONOMY_TEXT)
            self.assertIs(gf.with_sidecars(taxonomy, source), taxonomy)

    def test_both_layouts_read_as_one_set(self):
        repo = base_repo(**{"blueprint/modules/MathlibExt/Algebra/C.json":
                            sidecar({"to": "Algebra/groups", "title": "Groups", "folder": "g"}),
                            "blueprint/modules/MathlibExt/Algebra/D.json": sidecar(docstrings={"D.d": "0"})})
        self.addCleanup(repo.close)
        for source in (repo.checkout(), gf.Commit(repo.commit(), repo.root)):
            found = gf.placements(source)
            self.assertEqual(list(found.entries), [*json.loads(TAXONOMY_TEXT)["placements"], "MathlibExt/Algebra/C"])
            self.assertEqual(found.where["MathlibExt/Algebra/C"], "blueprint/modules/MathlibExt/Algebra/C.json")
            self.assertEqual(found.where["MathlibExt/Algebra/A"], gf.TAXONOMY)
            self.assertEqual(gf.read_taxonomy(source)["placements"]["MathlibExt/Algebra/C"]["folder"], "g")
            self.assertEqual(list(gf.read_taxonomy(source)), list(json.loads(TAXONOMY_TEXT)))

    def test_a_commit_is_listed_once_and_an_unreadable_object_refused(self):
        found = {f"blueprint/modules/MathlibExt/Algebra/M{n}.json": sidecar(docstrings={f"M{n}.m": "1"})
                 for n in range(30)}
        repo = base_repo(**found)
        self.addCleanup(repo.close)
        source = gf.Commit(repo.commit(), repo.root)
        calls = []
        real = source.git

        def counted(*args, **kwargs):
            calls.append(args[0])
            return real(*args, **kwargs)

        with mock.patch.object(source, "git", counted):
            self.assertEqual(len(gf.read_digests(source)), 30)
        # scripts/wiki-sync.json, absent here, and the folder of sidecars: one listing each, one read of them all.
        self.assertEqual((calls.count("ls-tree"), calls.count("cat-file")), (2, 1))
        broken = gf.Commit(source.rev, repo.root)
        broken.listed[gf.MODULES] = {"blueprint/modules/MathlibExt/X.json": ("100644", "0" * 40)}
        with self.assertRaisesRegex(gf.LayoutError, "git cannot read the object"):
            gf.sidecars(broken)

    def test_a_module_both_layouts_place_is_refused(self):
        repo = base_repo(**{"blueprint/modules/MathlibExt/Algebra/A.json": sidecar({"to": "X/y", "title": "T"})})
        self.addCleanup(repo.close)
        for source in (repo.checkout(), gf.Commit(repo.commit(), repo.root)):
            with self.assertRaisesRegex(gf.DoubleRecord, "MathlibExt/Algebra/A"):
                gf.read_placements(source)

    def test_new_and_dropped_placements_with_the_switch_off(self):
        repo = base_repo(**{"blueprint/modules/MathlibExt/Algebra/C.json":
                            sidecar({"to": "Algebra/groups", "title": "Groups"}, {"C.c": "1"}),
                            "blueprint/modules/MathlibExt/Algebra/E.json": sidecar({"to": "X/y", "title": "T"})})
        self.addCleanup(repo.close)
        source = repo.checkout()
        added = {"MathlibExt/Algebra/AA": {"to": "Algebra/groups", "title": "Groups"},
                 "MathlibExt/Algebra/C": {"to": "Algebra/rings", "title": "Rings"},
                 "MathlibExt/Algebra/B": {"to": "Algebra/rings", "title": "Rings"}}
        written = gf.placements_written(source, added, ["MathlibExt/Algebra/C", "MathlibExt/Algebra/B",
                                                        "MathlibExt/Algebra/E", "MathlibExt/Algebra/Wide"])
        old_added = {key: added[key] for key in ("MathlibExt/Algebra/AA", "MathlibExt/Algebra/B")}
        self.assertEqual(written[gf.TAXONOMY].decode(), gf.edit_placements(
            TAXONOMY_TEXT, old_added, ["MathlibExt/Algebra/B", "MathlibExt/Algebra/Wide"]))
        # A placement a sidecar holds stays there; a sidecar left with nothing goes.
        self.assertEqual(written["blueprint/modules/MathlibExt/Algebra/C.json"],
                         sidecar({"to": "Algebra/rings", "title": "Rings"}, {"C.c": "1"}))
        self.assertIsNone(written["blueprint/modules/MathlibExt/Algebra/E.json"])
        self.assertEqual(set(written), {gf.TAXONOMY, "blueprint/modules/MathlibExt/Algebra/C.json",
                                        "blueprint/modules/MathlibExt/Algebra/E.json"})
        gf.write(source, written)
        self.assertFalse((repo.root / "blueprint/modules/MathlibExt/Algebra/E.json").exists())
        self.assertEqual(gf.read_placements(source)["MathlibExt/Algebra/AA"], added["MathlibExt/Algebra/AA"])
        with self.assertRaisesRegex(ValueError, "already placed"):
            gf.placements_written(source, {"MathlibExt/Algebra/A": {"to": "X/y", "title": "T"}}, [])
        with self.assertRaisesRegex(ValueError, "no such placement"):
            gf.placements_written(source, {}, ["MathlibExt/Algebra/Nothing"])

    def test_the_old_file_is_written_as_graph_batch_writes_it(self):
        """edit_placements is graph_batch's: a new entry after the one whose module comes last before it, a dropped
        entry gone with all its lines, every other line as it was."""
        edited = gf.edit_placements(TAXONOMY_TEXT, {"MathlibExt/Algebra/AB": {"to": "Algebra/groups", "title": "G"}},
                                    ["MathlibExt/Algebra/Wide"])
        lines = edited.split("\n")
        self.assertEqual(lines[4:10], [
            '  "MathlibExt/Algebra/B": {"to": "Algebra/groups", "title": "Groups"},',
            '  "MathlibExt/Algebra/A": {"to": "Algebra/groups", "title": "Groups"},',
            '  "MathlibExt/Algebra/AB": {"to": "Algebra/groups", "title": "G"},',
            '  "MathlibExt/Algebra/Dir": {"to": "Algebra/rings", "title": "Rings"},',
            '  "Mathlib/Algebra/Group": {"to": "Algebra/groups", "title": "Groups"}',
            ' },'])

    def test_with_the_switch_on_new_and_edited_placements_go_to_sidecars(self):
        repo = base_repo()
        self.addCleanup(repo.close)
        source = repo.checkout()
        with mock.patch.dict(gf.NEW_PLACE, placements=True):
            written = gf.placements_written(source, {
                "MathlibExt/Algebra/C": {"to": "Algebra/groups", "title": "Groups"},
                "MathlibExt/Algebra/A": {"to": "Algebra/rings", "title": "Rings"},
                "MathlibExt/Algebra/Stale": {"to": "Algebra/rings", "title": "Rings"},
                "MathlibExt/Algebra/Other": {"to": "Algebra/rings", "title": "Rings"},
                "Mathlib/Algebra/Ring": {"to": "Algebra/rings", "title": "Rings"}},
                ["MathlibExt/Algebra/A"])
            repo.put({"MathlibExt/Algebra/Other/Y.lean": ""})
            directory = gf.placements_written(source, {"MathlibExt/Algebra/Other": {"to": "X/y", "title": "T"}}, [])
        self.assertEqual(set(written), {gf.TAXONOMY, "blueprint/modules/MathlibExt/Algebra/A.json",
                                        "blueprint/modules/MathlibExt/Algebra/C.json",
                                        "blueprint/modules/MathlibExt/Algebra/Other.json",
                                        "blueprint/modules/MathlibExt/Algebra/Stale.json"})
        taxonomy = json.loads(written[gf.TAXONOMY])["placements"]
        self.assertNotIn("MathlibExt/Algebra/A", taxonomy)
        self.assertEqual(taxonomy["Mathlib/Algebra/Ring"], {"to": "Algebra/rings", "title": "Rings"})
        # A folder of a library that no module shares the name of is a directory placement: it stays in the file.
        self.assertEqual(list(directory), [gf.TAXONOMY])
        # A file a test puts in a folder of its own has no sidecars, so a new placement goes to it, the switch on.
        lone = repo.root / "lone" / "taxonomy.json"
        lone.parent.mkdir()
        lone.write_text(TAXONOMY_TEXT)
        with mock.patch.dict(gf.NEW_PLACE, placements=True):
            written = gf.placements_written(gf.beside(lone, gf.TAXONOMY),
                                            {"MathlibExt/Algebra/C": {"to": "Algebra/groups", "title": "Groups"}}, [])
        self.assertEqual(written, {gf.TAXONOMY: gf.edit_placements(TAXONOMY_TEXT, {"MathlibExt/Algebra/C": {
            "to": "Algebra/groups", "title": "Groups"}}, []).encode()})


class DigestTests(unittest.TestCase):
    def test_both_layouts_read_as_one_set(self):
        repo = base_repo(**{"scripts/wiki-sync.json": digests_text({"A.a": "1", "B.b": "2"}),
                            "blueprint/modules/MathlibExt/Algebra/C.json": sidecar(docstrings={"C.c": "3"})})
        self.addCleanup(repo.close)
        for source in (repo.checkout(), gf.Commit(repo.commit(), repo.root)):
            found = gf.digests(source)
            self.assertEqual(found.entries, {"A.a": "1", "B.b": "2", "C.c": "3"})
            self.assertTrue(found.exists)
        repo.put({"blueprint/modules/MathlibExt/Algebra/C.json": sidecar(docstrings={"A.a": "3"})})
        with self.assertRaisesRegex(gf.DoubleRecord, "A.a"):
            gf.read_digests(repo.checkout())

    def test_no_baseline(self):
        repo = base_repo()
        self.addCleanup(repo.close)
        found = gf.digests(repo.checkout())
        self.assertFalse(found.exists)
        self.assertEqual(found.entries, {})
        # With the switch off, the sync makes the old file.
        self.assertEqual(gf.digests_written(repo.checkout(), {"A.a": "1"}),
                         {gf.DIGESTS: digests_text({"A.a": "1"}).encode()})
        self.assertEqual(gf.digests_written(repo.checkout(), {}, whole=True), {gf.DIGESTS: digests_text({}).encode()})

    def test_changes_stay_where_their_digests_are(self):
        repo = base_repo(**{"scripts/wiki-sync.json": digests_text({"A.a": "1", "B.b": "2"}),
                            "blueprint/modules/MathlibExt/Algebra/C.json":
                            sidecar({"to": "X/y", "title": "T"}, {"C.c": "3", "C.d": "4"}),
                            "blueprint/modules/MathlibExt/Algebra/D.json": sidecar(docstrings={"D.d": "5"})})
        self.addCleanup(repo.close)
        source = repo.checkout()
        written = gf.digests_written(source, {"A.a": "9", "B.b": None, "C.c": "8", "D.d": None, "N.n": "7"},
                                     lambda name: "MathlibExt/Algebra/N")
        self.assertEqual(written, {gf.DIGESTS: digests_text({"A.a": "9", "N.n": "7"}).encode(),
                                   "blueprint/modules/MathlibExt/Algebra/C.json":
                                   sidecar({"to": "X/y", "title": "T"}, {"C.c": "8", "C.d": "4"}),
                                   "blueprint/modules/MathlibExt/Algebra/D.json": None})
        # Nothing that changes nothing is written.
        self.assertEqual(gf.digests_written(source, {"A.a": "1", "C.c": "3"}), {})
        whole = gf.digests_written(source, {"A.a": "1", "C.c": "3"}, whole=True)
        self.assertEqual(whole, {gf.DIGESTS: digests_text({"A.a": "1"}).encode(),
                                 "blueprint/modules/MathlibExt/Algebra/C.json":
                                 sidecar({"to": "X/y", "title": "T"}, {"C.c": "3"}),
                                 "blueprint/modules/MathlibExt/Algebra/D.json": None})
        self.assertEqual(set(gf.write(source, whole)), {repo.root / gf.DIGESTS,
                                                        repo.root / "blueprint/modules/MathlibExt/Algebra/C.json",
                                                        repo.root / "blueprint/modules/MathlibExt/Algebra/D.json"})
        self.assertEqual(gf.read_digests(source), {"A.a": "1", "C.c": "3"})

    def test_the_old_file_is_written_as_the_sync_writes_it(self):
        repo = base_repo(**{"scripts/wiki-sync.json": '{"docstrings": {"B": "2", "A": "1"}, "other": 1}'})
        self.addCleanup(repo.close)
        self.assertEqual(gf.digests_written(repo.checkout(), {"A": "1"}),
                         {gf.DIGESTS: b'{\n"docstrings": {\n"A": "1",\n"B": "2"\n}\n}\n'})

    def test_with_the_switch_on_new_and_edited_digests_go_to_sidecars(self):
        repo = base_repo(**{"scripts/wiki-sync.json": digests_text({"A.a": "1", "B.b": "2"})})
        self.addCleanup(repo.close)
        modules = {"A.a": "MathlibExt/Algebra/A", "N.n": "MathlibExt/Algebra/A"}
        with mock.patch.dict(gf.NEW_PLACE, digests=True):
            written = gf.digests_written(repo.checkout(), {"A.a": "9", "N.n": "7", "B.b": None}, modules.get)
            with self.assertRaisesRegex(gf.LayoutError, "its module is not known"):
                gf.digests_written(repo.checkout(), {"X.x": "1"}, modules.get)
        self.assertEqual(written, {gf.DIGESTS: digests_text({}).encode(),
                                   "blueprint/modules/MathlibExt/Algebra/A.json": sidecar(docstrings={"A.a": "9",
                                                                                                       "N.n": "7"})})
        # A file a test puts in a folder of its own has no sidecars, so its records stay in it, the switch on or off.
        lone = repo.root / "lone" / "wiki-sync.json"
        lone.parent.mkdir()
        lone.write_text(digests_text({"A.a": "1"}))
        with mock.patch.dict(gf.NEW_PLACE, digests=True):
            self.assertEqual(gf.digests_written(gf.beside(lone, gf.DIGESTS), {"N.n": "7"}, modules.get),
                             {gf.DIGESTS: digests_text({"A.a": "1", "N.n": "7"}).encode()})
            # And with none there yet, the file is made.
            self.assertEqual(gf.digests_written(gf.beside(repo.root / "none" / "wiki-sync.json", gf.DIGESTS),
                                                {"N.n": "7"}, modules.get),
                             {gf.DIGESTS: digests_text({"N.n": "7"}).encode()})


# Rows.

def row(page: str, article: str | None = None, **extra) -> dict:
    """A row in today's frame, as the sync writes one, about *page* below the roadmap."""
    value = {"subject": [{"type": "generic", "uri": f"../roadmap/{page}"}]}
    if article is not None:
        value["id"] = article
    return {**value, **extra}


def lines(*rows: dict, file: str | None = None) -> str:
    return "".join(gf.row_text(value, file) + "\n" for value in rows)


A_ID, B_ID, C_ID, D_ID, E_ID = (f"af_{digit * 24}" for digit in "abcde")
LEAN = {"object": [{"type": "lean", "uri": "../..", "location": {"declaration": "Ext.a", "profile": "p.json"}},
                   {"type": "pdf", "uri": "https://example.org/a.pdf"}]}
NESTED = "blueprint/links/roadmap/Algebra/groups/README.jsonl"


def links_repo() -> Repo:
    """Today's layout: two subject files and the root's, with the folder defaults."""
    return Repo({"blueprint/links/_defaults.json": '{"object": {"type": "lean", "uri": "../.."}}\n',
                 "blueprint/links/Algebra.jsonl": lines(row("Algebra/README.md", A_ID),
                                                        row("Algebra/groups/a.md", B_ID, **LEAN),
                                                        row("Algebra/groups/c.md", C_ID)),
                 "blueprint/links/Analysis.jsonl": lines(row("Analysis/x.md", D_ID)),
                 "blueprint/links/roadmap.jsonl": lines(row("README.md", E_ID))})


def per_record(root: Path, folders: list[str] | None = None) -> None:
    """Move the rows of the pages in *folders* (below the roadmap, every page's when None) from today's files to the
    per-record layout's, as the rows' cutover moves them: through replaced_rows with the switch on, so only the rows
    that have an id."""
    source = gf.Checkout(root)
    moved = {item.data["id"]: item.data for items in gf.read_rows(source).values() for item in items
             if gf.OLD_ROWS.fullmatch(item.file) and isinstance(item.data.get("id"), str)
             and (page := gf.page_of(item.data)) is not None
             and (folders is None or any(page.startswith(f"{gf.ROADMAP}/{folder}/") for folder in folders))}
    with mock.patch.dict(gf.NEW_PLACE, rows=True):
        gf.write(source, gf.replaced_rows(source, moved))


class RowFrameTests(unittest.TestCase):
    def test_the_depth_of_each_links_file(self):
        self.assertEqual([gf.frame_depth(path) for path in (
            "blueprint/links/Algebra.jsonl", "blueprint/links/roadmap.jsonl", "blueprint/links/roadmap/README.jsonl",
            "blueprint/links/roadmap/Algebra/README.jsonl", NESTED, None)], [0, 0, 1, 2, 3, 0])
        for path in ("blueprint/links/roadmap/Algebra/x.jsonl", "blueprint/links/Algebra/README.jsonl",
                     "blueprint/links/_defaults.json"):
            with self.assertRaises(gf.LayoutError):
                gf.frame_depth(path)

    def test_a_rows_references_take_its_files_frame(self):
        value = {"$schema": "../schema.json", **row("Algebra/groups/a.md", B_ID, **LEAN),
                 "citation": {"uri": "../not-a-reference"}}
        nested = gf.local(value, NESTED)
        self.assertEqual(nested["$schema"], "../../../../schema.json")
        self.assertEqual(nested["subject"][0]["uri"], "../../../../roadmap/Algebra/groups/a.md")
        self.assertEqual(nested["object"][0]["uri"], "../../../../..")
        self.assertEqual(nested["object"][0]["location"]["profile"], "../../../p.json")
        # What no rebase changes stays: an absolute uri, a citation, an extension.
        self.assertEqual(nested["object"][1]["uri"], "https://example.org/a.pdf")
        self.assertEqual(nested["citation"], value["citation"])
        self.assertEqual(gf.canonical(nested, NESTED), value)
        # A side that is one end, not a list, is rebased too.
        self.assertEqual(gf.local({"subject": {"uri": "../roadmap/b.md"}}, "blueprint/links/roadmap/README.jsonl"),
                         {"subject": {"uri": "../../roadmap/b.md"}})
        # Today's files hold their rows in today's frame: the row itself.
        self.assertIs(gf.canonical(value, "blueprint/links/Algebra.jsonl"), value)
        self.assertIs(gf.local(value, None), value)

    def test_a_reference_out_of_its_files_frame_is_refused(self):
        for uri in ("../../roadmap/Algebra/groups/a.md", "x.md", "#statement", "?q", "../../../", "../../../#x"):
            with self.subTest(uri=uri), self.assertRaisesRegex(gf.LayoutError, NESTED):
                gf.canonical({"subject": [{"uri": uri}]}, NESTED)
        with self.assertRaisesRegex(gf.LayoutError, "names its own file"):
            gf.local({"subject": [{"uri": "#statement"}]}, NESTED)

    def test_the_page_a_row_is_about(self):
        self.assertEqual(gf.page_of(row("Algebra/%61.md")), "blueprint/roadmap/Algebra/a.md")
        self.assertEqual(gf.page_of(row("Algebra/./b/../a.md")), "blueprint/roadmap/Algebra/a.md")
        self.assertIsNone(gf.page_of({"subject": [{"uri": "../roadmap/Algebra/a.md#statement"}]}))
        self.assertIsNone(gf.page_of({"subject": [{"uri": "../roadmap/a.md"}, {"uri": "../roadmap/b.md"}]}))
        self.assertIsNone(gf.page_of({"subject": [{"uri": "https://example.org/a.md"}]}))
        self.assertEqual(gf.row_order(row("Algebra/groups/a.md")), ("Algebra", "groups", "a.md"))
        self.assertEqual(gf.row_order({"subject": [{"uri": "x#y"}]}), ("x#y",))


class RowReadTests(unittest.TestCase):
    def test_todays_layout_reads_as_its_files(self):
        repo = links_repo()
        self.addCleanup(repo.close)
        repo.put({"blueprint/links/Analysis.jsonl": "\n" + lines(row("Analysis/x.md", D_ID)).replace("\n", "\r\n")})
        for source in (repo.checkout(), gf.Commit(repo.commit(), repo.root)):
            found = gf.read_rows(source)
            self.assertEqual(list(found), ["blueprint/links/Algebra.jsonl", "blueprint/links/Analysis.jsonl",
                                           "blueprint/links/roadmap.jsonl"])
            for file, rows in found.items():
                text = (repo.root / file).read_text()
                self.assertEqual([item.data for item in rows], [json.loads(line) for line in text.splitlines()
                                                                if line.strip()])
            self.assertEqual([(item.line, item.raw) for item in found["blueprint/links/Analysis.jsonl"]],
                             [(2, lines(row("Analysis/x.md", D_ID)).strip())])
            self.assertEqual(sorted(gf.rows_by_id(source)), [A_ID, B_ID, C_ID, D_ID, E_ID])

    def test_both_layouts_read_as_one_set(self):
        repo = links_repo()
        self.addCleanup(repo.close)
        before = gf.read_rows(repo.checkout())
        per_record(repo.root, ["Algebra/groups"])
        per_record(repo.root)
        self.assertEqual(sorted(path.relative_to(repo.root).as_posix()
                                for path in (repo.root / "blueprint/links").rglob("*.jsonl")), [
            "blueprint/links/Algebra.jsonl", "blueprint/links/Analysis.jsonl", "blueprint/links/roadmap.jsonl",
            "blueprint/links/roadmap/Algebra/README.jsonl", NESTED, "blueprint/links/roadmap/Analysis/README.jsonl",
            "blueprint/links/roadmap/README.jsonl"])
        self.assertEqual((repo.root / NESTED).read_text(), lines(row("Algebra/groups/a.md", B_ID, **LEAN),
                                                                 row("Algebra/groups/c.md", C_ID), file=NESTED))
        self.assertEqual((repo.root / "blueprint/links/Algebra.jsonl").read_text(), "")
        for source in (repo.checkout(), gf.Commit(repo.commit(), repo.root),
                       gf.Checkout(Path("/nowhere"), links=repo.root / "blueprint/links")):
            found = gf.read_rows(source)
            self.assertEqual(sorted(item.data["id"] for rows in found.values() for item in rows),
                             [A_ID, B_ID, C_ID, D_ID, E_ID])
            self.assertEqual({item.data["id"]: item.data for rows in found.values() for item in rows},
                             {item.data["id"]: item.data for rows in before.values() for item in rows})
            self.assertEqual(gf.rows_by_id(source)[B_ID].file, NESTED)

    def test_a_record_both_layouts_hold_is_refused(self):
        repo = links_repo()
        self.addCleanup(repo.close)
        repo.put({NESTED: lines(row("Algebra/groups/a.md", "af_" + "f" * 24), file=NESTED)})
        for source in (repo.checkout(), gf.Commit(repo.commit(), repo.root)):
            with self.assertRaisesRegex(gf.DoubleRecord, "the page blueprint/roadmap/Algebra/groups/a.md "
                                                         rf"\(blueprint/links/Algebra.jsonl:2, {NESTED}:1\)"):
                gf.read_rows(source)
        repo.put({NESTED: lines(row("Algebra/groups/b.md", B_ID), file=NESTED)})
        with self.assertRaisesRegex(gf.DoubleRecord, f"the id {B_ID}"):
            gf.read_rows(repo.checkout())
        # In one layout, an id two rows hold is refused by rows_by_id, which keys them by it.
        repo.put({NESTED: None, "blueprint/links/Analysis.jsonl": lines(row("Analysis/x.md", D_ID),
                                                                        row("Analysis/y.md", D_ID))})
        self.assertEqual(len(gf.read_rows(repo.checkout())["blueprint/links/Analysis.jsonl"]), 2)
        with self.assertRaisesRegex(gf.DoubleRecord, f"{D_ID} .blueprint/links/Analysis.jsonl:1, "
                                                     "blueprint/links/Analysis.jsonl:2"):
            gf.rows_by_id(repo.checkout())

    def test_what_the_per_record_layout_refuses(self):
        cases = {
            "blueprint/links/roadmap/_defaults.json": ("{}", "the mark of its own moved layout"),
            "blueprint/links/roadmap/Algebra/_defaults.json": ("{}", "a defaults file below blueprint/links/"),
            "blueprint/links/roadmap/Algebra/README.jsonl": (
                lines(row("Algebra/groups/z.md"), file="blueprint/links/roadmap/Algebra/README.jsonl"),
                "README.jsonl:1: it is about blueprint/roadmap/Algebra/groups/z.md, whose row belongs in "
                f"{NESTED}: run `python3 scripts/graph_files.py place-rows`"),
            NESTED: ('{"subject": [{"uri": "../roadmap/Algebra/groups/z.md"}]}\n', f"{NESTED}:1: its uri"),
            "blueprint/links/roadmap/Analysis/README.jsonl": (
                '\n{"subject": [{"uri": "../../../roadmap/a.md#s"}, {"uri": "../../../roadmap/b.md"}]}\n',
                "README.jsonl:2: it is about several pages"),
            "blueprint/links/Logic.jsonl": ("[]\n", "Logic.jsonl:1: a line that is no JSON object")}
        for path, (text, message) in cases.items():
            with self.subTest(path=path):
                repo = links_repo()
                self.addCleanup(repo.close)
                repo.put({path: text})
                for source in (repo.checkout(), gf.Commit(repo.commit(), repo.root)):
                    with self.assertRaisesRegex(gf.LayoutError, re.escape(message)):
                        gf.read_rows(source)

    def test_the_files_of_each_layout(self):
        source = gf.Files({path: b"" for path in (
            "blueprint/links/A.jsonl", "blueprint/links/.hidden.jsonl", "blueprint/links/_defaults.json",
            "blueprint/links/A/x.jsonl", "blueprint/links/roadmap/README.jsonl", "blueprint/links/roadmap/a.jsonl",
            "blueprint/links/roadmap/A/b/README.jsonl", "blueprint/links/roadmap/A/README.json", "blueprint/x.jsonl")})
        self.assertEqual(gf.links_files(source), ["blueprint/links/.hidden.jsonl", "blueprint/links/A.jsonl",
                                                  "blueprint/links/roadmap/A/b/README.jsonl",
                                                  "blueprint/links/roadmap/README.jsonl"])


class RowWriteTests(unittest.TestCase):
    def test_with_the_switch_off_rows_stay_and_new_ones_go_to_todays_files(self):
        repo = links_repo()
        self.addCleanup(repo.close)
        per_record(repo.root, ["Algebra/groups"])
        source = repo.checkout()
        old = (repo.root / "blueprint/links/Algebra.jsonl").read_bytes()
        nested = (repo.root / NESTED).read_bytes()
        # A new row goes to its subject's file, after the row whose page comes last before its own, whichever layout
        # its folder's rows are in.
        one, two = row("Algebra/groups/b.md", "af_" + "1" * 24), row("Algebra/B.md", "af_" + "2" * 24)
        self.assertEqual(gf.added_rows(source, [one, two]),
                         {"blueprint/links/Algebra.jsonl": (lines(two) + old.decode() + lines(one)).encode()})
        with self.assertRaisesRegex(gf.LayoutError, "has a row already"):
            gf.added_rows(source, [row("Algebra/groups/a.md")])
        with self.assertRaisesRegex(gf.LayoutError, f"the id {A_ID} already"):
            gf.added_rows(source, [row("Algebra/new.md", A_ID)])
        # An edited row stays where it is, each other byte too, in its file's frame.
        edited = row("Algebra/groups/c.md", C_ID, extensions={"org.autoform": {"navigation": "topic"}})
        self.assertEqual(gf.replaced_row(source, C_ID, edited),
                         (NESTED, nested.replace(lines(row("Algebra/groups/c.md", C_ID), file=NESTED).encode(),
                                                 lines(edited, file=NESTED).encode())))
        self.assertEqual(gf.replaced_row(source, A_ID, row("Algebra/README.md", A_ID, kind="x")),
                         ("blueprint/links/Algebra.jsonl", lines(row("Algebra/README.md", A_ID, kind="x")).encode()))
        # A per-record row whose page moves goes to its new folder's file.
        moved = gf.replaced_rows(source, {C_ID: row("Algebra/rings/c.md", C_ID)})
        self.assertEqual(moved, {NESTED: lines(row("Algebra/groups/a.md", B_ID, **LEAN), file=NESTED).encode(),
                                 "blueprint/links/roadmap/Algebra/rings/README.jsonl":
                                 lines(row("Algebra/rings/c.md", C_ID),
                                       file="blueprint/links/roadmap/Algebra/rings/README.jsonl").encode()})
        with self.assertRaisesRegex(gf.LayoutError, "moves to another file"):
            gf.replaced_row(source, C_ID, row("Algebra/rings/c.md", C_ID))
        with self.assertRaisesRegex(gf.LayoutError, "no row has the id"):
            gf.replaced_rows(source, {"af_" + "9" * 24: row("x.md", "af_" + "9" * 24)})
        # Removed rows go with their separators; a per-record file left with none goes, its folders with it.
        removed = gf.removed_rows(source, [B_ID, C_ID, A_ID])
        self.assertEqual(removed, {"blueprint/links/Algebra.jsonl": b"", NESTED: None})
        gf.write(source, removed)
        self.assertFalse((repo.root / "blueprint/links/roadmap").exists())
        self.assertEqual(sorted(gf.rows_by_id(source)), [D_ID, E_ID])

    def test_with_the_switch_on_new_and_edited_rows_go_to_their_folders_files(self):
        repo = links_repo()
        self.addCleanup(repo.close)
        source = repo.checkout()
        old = (repo.root / "blueprint/links/Algebra.jsonl").read_text()
        with mock.patch.dict(gf.NEW_PLACE, rows=True):
            added = gf.added_rows(source, [row("Algebra/groups/b.md", "af_" + "1" * 24), row("Logic/x.md")])
            edited = gf.replaced_rows(source, {C_ID: row("Algebra/groups/c.md", C_ID, kind="x")})
            with self.assertRaisesRegex(gf.LayoutError, "use replaced_rows"):
                gf.replaced_row(source, C_ID, row("Algebra/groups/c.md", C_ID, kind="x"))
        self.assertEqual(added, {NESTED: lines(row("Algebra/groups/b.md", "af_" + "1" * 24), file=NESTED).encode()}
                         | {"blueprint/links/roadmap/Logic/README.jsonl": b'{"subject": [{"type": "generic", "uri": '
                                                                           b'"../../../roadmap/Logic/x.md"}]}\n'})
        self.assertEqual(edited, {"blueprint/links/Algebra.jsonl": old.replace(lines(row("Algebra/groups/c.md", C_ID)),
                                                                               "").encode(),
                                  NESTED: lines(row("Algebra/groups/c.md", C_ID, kind="x"), file=NESTED).encode()})

    def test_placing_rows_moves_each_to_its_pages_folder_file(self):
        repo = links_repo()
        self.addCleanup(repo.close)
        per_record(repo.root)
        # As Autoform's move of single pages leaves them: c.md into the folder of the same depth, a.md one level up,
        # each row rewritten in the file it was in.
        rings = "blueprint/links/roadmap/Algebra/rings/README.jsonl"
        text = (repo.root / NESTED).read_text()
        text = text.replace("roadmap/Algebra/groups/c.md", "roadmap/Algebra/rings/c.md")
        text = text.replace("roadmap/Algebra/groups/a.md", "roadmap/Algebra/a.md")
        repo.put({NESTED: text, rings: lines(row("Algebra/rings/b.md", "af_" + "1" * 24), file=rings)})
        source = repo.checkout()
        with self.assertRaisesRegex(gf.LayoutError, "run `python3 scripts/graph_files.py place-rows`"):
            gf.read_rows(source)
        written = gf.placed_rows(source)
        records = text.splitlines()
        self.assertEqual(written, {
            NESTED: None,
            rings: (lines(row("Algebra/rings/b.md", "af_" + "1" * 24), file=rings) + records[1] + "\n").encode(),
            "blueprint/links/roadmap/Algebra/README.jsonl": (
                (repo.root / "blueprint/links/roadmap/Algebra/README.jsonl").read_text()
                + lines(row("Algebra/a.md", B_ID, **LEAN), file="blueprint/links/roadmap/Algebra/README.jsonl")
            ).encode()})
        before = {item.data["id"]: item.data for item in gf.parsed_rows(source, placed=False)[NESTED]}
        # The command, run from a checkout's scripts/, writes them there.
        (repo.root / "scripts").mkdir()
        shutil.copy(ROOT / "scripts" / "graph_files.py", repo.root / "scripts" / "graph_files.py")
        done = subprocess.run([sys.executable, "scripts/graph_files.py", "place-rows"], cwd=repo.root,
                              capture_output=True, text=True)
        self.assertEqual((done.returncode, done.stdout.splitlines()[-1]), (0, "3 links files changed"), done.stderr)
        found = gf.rows_by_id(source)
        self.assertEqual({article: found[article].data for article in before}, before)
        self.assertEqual(found[C_ID].file, rings)
        self.assertEqual(gf.placed_rows(source), {})
        # A file it would write through a symbolic link is refused, and so is any other command.
        repo.put({NESTED: lines(row("Algebra/rings/d.md", "af_" + "3" * 24), file=NESTED)})
        (repo.root / rings).rename(repo.root / "elsewhere.jsonl")
        os.symlink(repo.root / "elsewhere.jsonl", repo.root / rings)
        with self.assertRaisesRegex(gf.LayoutError, "not a regular file"):
            gf.placed_rows(source)
        done = subprocess.run([sys.executable, "scripts/graph_files.py"], cwd=repo.root, capture_output=True, text=True)
        self.assertEqual((done.returncode, done.stderr.strip()),
                         (2, "python3 scripts/graph_files.py place-rows   move each per-record row to its page's "
                             "folder file"))

    def test_no_file_is_written_through_a_symbolic_link(self):
        # A row whose page's folder file is reached through a linked folder, which Checkout.files lists and never
        # enters: placing it would write out of the checkout, so nothing is written.
        repo = links_repo()
        self.addCleanup(repo.close)
        per_record(repo.root)
        outside = Path(tempfile.mkdtemp(dir=repo.root.parent))
        self.addCleanup(shutil.rmtree, outside, True)
        folder = repo.root / "blueprint/links/roadmap/Algebra/far"
        folder.symlink_to(outside)
        nested = "blueprint/links/roadmap/Algebra/README.jsonl"
        repo.put({nested: (repo.root / nested).read_text() + lines(row("Algebra/far/x.md", "af_" + "7" * 24),
                                                                   file=nested)})
        before = (repo.root / nested).read_bytes()
        source = repo.checkout()
        written = gf.placed_rows(source)
        self.assertIn("blueprint/links/roadmap/Algebra/far/README.jsonl", written)
        with self.assertRaisesRegex(gf.LayoutError, "blueprint/links/roadmap/Algebra/far: not a folder"):
            gf.write(source, written)
        with self.assertRaisesRegex(gf.LayoutError, "not a folder"):
            gf.write(source, {"blueprint/links/roadmap/Algebra/far/README.jsonl": None})
        self.assertEqual(((repo.root / nested).read_bytes(), list(outside.iterdir())), (before, []))
        (repo.root / "scripts").mkdir()
        shutil.copy(ROOT / "scripts" / "graph_files.py", repo.root / "scripts" / "graph_files.py")
        done = subprocess.run([sys.executable, "scripts/graph_files.py", "place-rows"], cwd=repo.root,
                              capture_output=True, text=True)
        self.assertEqual(done.returncode, 1, done.stdout)
        self.assertIn("error: blueprint/links/roadmap/Algebra/far: not a folder (a symbolic link, say)", done.stderr)
        self.assertEqual(list(outside.iterdir()), [])
        # A links file that is itself a link, and a sidecar's folder that is one, are refused too.
        folder.unlink()
        algebra = repo.root / "blueprint/links/Algebra.jsonl"
        algebra.rename(outside / "Algebra.jsonl")
        algebra.symlink_to(outside / "Algebra.jsonl")
        for name in ("blueprint/links/Algebra.jsonl", "blueprint/modules/MathlibExt/A.json"):
            with self.subTest(name=name):
                if name.startswith(gf.MODULES):
                    (repo.root / gf.MODULES).mkdir()
                    (repo.root / gf.MODULES / "MathlibExt").symlink_to(outside)
                with self.assertRaisesRegex(gf.LayoutError, "a symbolic link, say"):
                    gf.write(source, {name: b"{}\n"})
        self.assertEqual(sorted(path.name for path in outside.iterdir()), ["Algebra.jsonl"])
        self.assertNotEqual((outside / "Algebra.jsonl").read_bytes(), b"{}\n")

    def test_a_links_folder_that_is_a_symbolic_link_is_refused(self):
        # Source.files lists a linked folder and never enters it: the rows behind it are not read as none, and no file
        # is written through it, the folder itself being the first of unsafe's chain.
        repo = links_repo()
        self.addCleanup(repo.close)
        outside = Path(tempfile.mkdtemp(dir=repo.root.parent))
        self.addCleanup(shutil.rmtree, outside, True)
        links = repo.root / gf.LINKS
        links.rename(outside / "links")
        links.symlink_to(outside / "links")
        for source in (repo.checkout(), gf.Commit(repo.commit(), repo.root)):
            for read in (gf.links_files, gf.read_rows, gf.rows_by_id, gf.placed_rows):
                with self.subTest(source=type(source).__name__, read=read.__name__), \
                        self.assertRaisesRegex(gf.LayoutError, "blueprint/links: not a regular folder"):
                    read(source)
        before = (outside / "links" / "Algebra.jsonl").read_bytes()
        for written in ({"blueprint/links/Algebra.jsonl": b""}, {"blueprint/links/Algebra.jsonl": None}):
            with self.assertRaisesRegex(gf.LayoutError, "blueprint/links: not a folder"):
                gf.write(repo.checkout(), written)
        self.assertEqual((outside / "links" / "Algebra.jsonl").read_bytes(), before)

    def test_inserting_in_a_files_frame(self):
        text = lines(row("Algebra/groups/c.md", C_ID), file=NESTED)
        self.assertEqual(gf.inserted(text, [row("Algebra/groups/b.md"), row("Algebra/groups/d.md")], NESTED),
                         lines(row("Algebra/groups/b.md"), row("Algebra/groups/c.md", C_ID), row("Algebra/groups/d.md"),
                               file=NESTED))
        # Today's frame, as sync_wiki.inserted places rows, separators kept.
        text = lines(row("c.md")).replace("\n", "\r\n")
        self.assertEqual(gf.inserted(text, [row("d.md")]), text + lines(row("d.md")).replace("\n", "\r\n"))


class LayoutNames(unittest.TestCase):
    """Where the links rows are is graph_files.py's to say: no other script names a layout's files, by a glob, a
    regular expression or a path, but sync_wiki's LINKS_FILE, a compatibility name, graph_batch.py, which its own
    change routes through graph_files, and two that cannot import it, each held to it by a test: the site's card hook
    (test_card_pages) and preflight's list of data (queue.test_preflight)."""

    ALLOWED = {"scripts/graph_files.py": None, "scripts/graph_batch.py": None, "hooks/card_pages.py": "links_files",
               "scripts/queue/preflight.py": "DATA", "scripts/sync_wiki.py": "LINKS_FILE"}

    def test_no_script_names_the_layouts_files(self):
        named = re.compile(r"README\\?\.jsonl|links/roadmap|links/\[\^/\]|^\*\.jsonl$")
        found = []
        scripts = [*Path(ROOT / "scripts").rglob("*.py"), *Path(ROOT / "hooks").glob("*.py")]
        for path in sorted(scripts):
            relative = path.relative_to(ROOT).as_posix()
            if path.name.startswith("test_") or self.ALLOWED.get(relative, "") is None:
                continue
            tree = ast.parse(path.read_text(encoding="utf-8"))
            # Docstrings and other strings standing alone are prose, not names a script reads files by.
            skipped = {id(node.value) for node in ast.walk(tree) if isinstance(node, ast.Expr)}
            allowed = self.ALLOWED.get(relative)
            for node in ast.walk(tree):
                if (allowed and isinstance(node, (ast.FunctionDef, ast.Assign)) and allowed in (
                        [node.name] if isinstance(node, ast.FunctionDef) else
                        [target.id for target in node.targets if isinstance(target, ast.Name)])):
                    skipped |= {id(inner) for inner in ast.walk(node)}
            for node in ast.walk(tree):
                if id(node) in skipped or not isinstance(node, ast.Constant) or not isinstance(node.value, str):
                    continue
                if named.search(node.value):
                    found.append(f"{relative}:{node.lineno}: {node.value[:60]!r}")
        self.assertEqual(found, [])


if __name__ == "__main__":
    unittest.main()
