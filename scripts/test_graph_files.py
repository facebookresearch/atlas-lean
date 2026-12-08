#!/usr/bin/env python3
"""Tests of scripts/graph_files.py: where the shared records live, read from both layouts as one set."""

import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from scripts import generate_wiki as wiki
from scripts import graph_files as gf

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


if __name__ == "__main__":
    unittest.main()
