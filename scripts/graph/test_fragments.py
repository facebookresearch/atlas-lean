"""Tests of scripts/graph/fragments.py, the graph's per-entity data files, on small repositories made here. No
network."""

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import fragments  # noqa: E402

GIT_ENV = {"GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1", "GIT_AUTHOR_NAME": "Test",
           "GIT_AUTHOR_EMAIL": "test@example.com", "GIT_COMMITTER_NAME": "Test",
           "GIT_COMMITTER_EMAIL": "test@example.com", "GIT_AUTHOR_DATE": "2026-12-18T00:00:00Z",
           "GIT_COMMITTER_DATE": "2026-12-18T00:00:00Z"}

A1, A2, A3, A4 = ("af_" + digits * 12 for digits in ("a1", "a2", "b3", "c4"))
ROW_1 = {"subject": [{"type": "generic", "uri": "../roadmap/Algebra/one.md"}], "id": A1,
         "object": [{"location": {"declaration": "One.one"}}], "extensions": {"org.autoform": {"origin": "x"}}}
ROW_2 = {"id": A2, "subject": [{"type": "generic", "uri": "../roadmap/Algebra/two.md"}]}
ROW_3 = {"subject": [{"type": "generic", "uri": "../roadmap/Topology/three.md"}], "id": A3,
         "object": [{"type": "lean", "uri": "https://github.com/leanprover-community/mathlib4",
                     "location": {"declaration": "Nat.succ", "profile": "../profiles/lean.json"}}]}
ROW_ROOT = {"subject": [{"type": "generic", "uri": "../roadmap/README.md"}], "id": A4}
CORE = ('{\n "schema": "atlas-wiki-taxonomy/v1",\n "regions": {"R": ["Algebra", "Topology"]},\n'
        ' "subjects": {"Algebra": {"title": "Algebra", "fields": []}},\n')
PLACEMENTS = (' "placements": {\n  "MathlibExt/Algebra/Foo": {"to": "Algebra/rings", "title": "Foo"},\n'
              '  "CSLibExt/Algebra/Bar": {\n    "to": "Algebra/rings",\n    "title": "Bar", "folder": "bar"\n'
              '  }\n },\n')
EXCLUSIONS = ' "mathlib_exclusions": {"Mathlib/Util": "Utilities."}\n}\n'
ENTRY_A = "@article{alpha2020,\n  author = {A},\n  title = {T{\\'e}},\n  url = {https://example.org/a},\n}"
ENTRY_B = "@book{Beta-1,\n  title = {B},\n  url = {https://example.org/b},\n}"
BIB = f"{fragments.BIB_HEADER}\n\n{ENTRY_B}\n\n{ENTRY_A}\n"


def legacy_line(row: dict) -> str:
    return json.dumps(row, ensure_ascii=False)


def clone_env() -> dict[str, str]:
    """The environment of a test's `git clone`: GIT_ENV over this process's environment, less GIT_NO_LAZY_FETCH, whose
    1 would refuse the lazy fetch by which the checkout of a blobless clone gets HEAD's blobs."""
    return {name: value for name, value in {**os.environ, **GIT_ENV}.items() if name != "GIT_NO_LAZY_FETCH"}


class Repository:
    """A Git repository in the legacy layout, with this script copied in, as a checkout of main holds them."""

    def __init__(self, root: Path) -> None:
        self.root = root
        root.mkdir(parents=True, exist_ok=True)
        self.git("init", "-q", "-b", "main")
        for page in ("Algebra/one.md", "Algebra/two.md", "Topology/three.md", "README.md", "Algebra/README.md"):
            self.write(f"graph/roadmap/{page}", "# Page\n")
        self.write("graph/links/_defaults.json", '{"object": {"type": "lean", "uri": "../.."}}\n')
        # Insertion order, one row in compact form, and the keys in another order: what the split normalizes.
        self.write("graph/links/Algebra.jsonl", legacy_line(ROW_2) + "\n" + json.dumps(ROW_1, separators=(",", ":"))
                   + "\n")
        self.write("graph/links/Topology.jsonl", legacy_line(ROW_3) + "\n")
        self.write("graph/links/roadmap.jsonl", legacy_line(ROW_ROOT) + "\n")
        self.write("scripts/taxonomy.json", CORE + PLACEMENTS + EXCLUSIONS)
        self.write("docs/references.bib", BIB)
        self.write("scripts/card-moves.jsonl", json.dumps({"page": "Algebra/old", "to": "Algebra/one",
                                                           "article_id": A1}) + "\n")
        self.write("scripts/card-moves.d/20261201T000000Z-a.jsonl", json.dumps(
            {"statement": "af_" + "e7" * 12, "page": "Algebra/retired", "replaced_by": A1}) + "\n")
        self.install()
        self.commit("legacy")

    def install(self) -> None:
        target = self.root / "scripts/graph/fragments.py"
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(HERE / "fragments.py", target)

    def write(self, path: str, text: str) -> None:
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(text.encode("utf-8"))

    def git(self, *arguments: str) -> str:
        return subprocess.run(["git", "-C", str(self.root), *arguments], check=True, capture_output=True, text=True,
                              env={**os.environ, **GIT_ENV}).stdout

    def commit(self, message: str) -> str:
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", message)
        return self.git("rev-parse", "HEAD").strip()

    def run(self, *arguments: str, data: str | None = None) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, "-I", str(self.root / "scripts/graph/fragments.py"), *arguments],
                              capture_output=True, text=True, input=data, env={**os.environ, **GIT_ENV})

    def tree(self) -> fragments.Worktree:
        return fragments.Worktree(self.root)


class Fixture(unittest.TestCase):
    def setUp(self) -> None:
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.temp = Path(temporary.name)
        self.repo = Repository(self.temp / "repo")

    def split(self, repo: "Repository | None" = None) -> str:
        repo = repo or self.repo
        fragments.split(repo.root)
        return repo.commit("split")


class CanonicalForm(unittest.TestCase):
    def test_key_order_separators_and_text(self) -> None:
        value = {"object": 1, "extensions": {"z": 1, "a": 2}, "id": "x", "subject": "é", "b": None}
        self.assertEqual(fragments.dumps(value),
                         '{"subject": "é", "id": "x", "b": null, "extensions": {"z": 1, "a": 2}, "object": 1}\n'
                         .encode())
        self.assertEqual(fragments.dumps({"to": "a", "title": "t"}), b'{"title": "t", "to": "a"}\n')

    def test_refuses_what_json_or_utf8_cannot_hold(self) -> None:
        with self.assertRaises(ValueError):
            fragments.dumps({"x": float("nan")})
        with self.assertRaises(ValueError):
            fragments.dumps({"x": "\ud800"})

    def test_same_tells_json_types_apart(self) -> None:
        row = {"id": "x", "extensions": {"org.atlas-wiki": {"flag": True, "n": [1, 2.5]}}}
        self.assertTrue(fragments.same(row, json.loads(json.dumps(row))))
        self.assertTrue(fragments.same({"a": 1, "b": 2}, {"b": 2, "a": 1}))
        self.assertTrue(fragments.same(None, None))
        alike_to_python = ((True, 1), (False, 0), (1.0, 1), ([True], [1]), ({"a": {"b": False}}, {"a": {"b": 0}}),
                           ((1, "t"), (True, "t")))
        for one, other in (*alike_to_python, ("1", 1), ({"a": 1}, None)):
            with self.subTest(one=one, other=other):
                self.assertEqual(one == other, (one, other) in alike_to_python)
                self.assertFalse(fragments.same(one, other))
                self.assertFalse(fragments.same(other, one))

    def test_strict_loads(self) -> None:
        with self.assertRaisesRegex(ValueError, "given twice"):
            fragments.strict_loads('{"a": 1, "a": 2}')
        with self.assertRaisesRegex(ValueError, "NaN"):
            fragments.strict_loads('{"a": NaN}')

    def test_decode(self) -> None:
        for data in (b"\xef\xbb\xbf{}\n", b"{}\r\n", b"{}", b"{}\n\n", b"\xff\n"):
            with self.assertRaises(ValueError):
                fragments.decode(data)
        self.assertEqual(fragments.decode(b"{}\n"), "{}\n")


class Paths(unittest.TestCase):
    def test_round_trips(self) -> None:
        self.assertEqual(fragments.link_path(A1), f"graph/links/a1/{A1}.json")
        self.assertEqual(fragments.link_id(fragments.link_path(A1)), A1)
        self.assertEqual(fragments.placement_module(fragments.placement_path("A/B_c/D")), "A/B_c/D")
        self.assertEqual(fragments.reference_key(fragments.reference_path("Beta-1")), "Beta-1")
        self.assertEqual(fragments.link_id(f"blueprint/links/a1/{A1}.json", "blueprint"), A1)

    def test_refusals(self) -> None:
        self.assertIsNone(fragments.link_id(f"graph/links/b3/{A1}.json"))  # the wrong id folder
        self.assertIsNone(fragments.link_id(f"graph/links/{A1}.json"))
        self.assertIsNone(fragments.placement_module("graph/taxonomy/Single.json"))
        self.assertIsNone(fragments.reference_key("graph/references/1abc.bib"))
        for call, argument in ((fragments.link_path, "af_1"), (fragments.placement_path, "A/B.c"),
                               (fragments.reference_path, "a b")):
            with self.assertRaises(ValueError):
                call(argument)


class References(unittest.TestCase):
    def test_rebased_one_folder_deeper_and_back(self) -> None:
        row = {"$schema": "../schema.json", "subject": [{"uri": "../roadmap/A/x.md?q#f"}],
               "object": {"uri": "../..", "location": {"profile": "p.json"}}, "citation": {"uri": "../keep"}}
        deeper = fragments.to_fragment(row)
        self.assertEqual(deeper["$schema"], "../../schema.json")
        self.assertEqual(deeper["subject"][0]["uri"], "../../roadmap/A/x.md?q#f")
        self.assertEqual(deeper["object"], {"uri": "../../..", "location": {"profile": "../p.json"}})
        self.assertEqual(deeper["citation"], {"uri": "../keep"})
        self.assertEqual(fragments.to_legacy(deeper), row)

    def test_absolute_references_stay(self) -> None:
        row = {"subject": [{"uri": "https://example.org/x"}, {"uri": "/abs"}, {"uri": ""}]}
        self.assertEqual(fragments.to_fragment(row), row)
        self.assertEqual(fragments.to_legacy(row), row)

    def test_unmappable(self) -> None:
        with self.assertRaises(ValueError):
            fragments.to_fragment({"subject": [{"uri": "#here"}]})
        with self.assertRaises(ValueError):
            fragments.to_legacy({"subject": [{"uri": "roadmap/x.md"}]})

    def test_area(self) -> None:
        self.assertEqual(fragments.area_of(ROW_1), "Algebra")
        self.assertEqual(fragments.area_of(ROW_ROOT), "roadmap")
        self.assertEqual(fragments.area_of({"subject": [{"uri": "../roadmap/A%6Cg/x.md"}]}), "Alg")
        self.assertEqual(fragments.area_of({"id": A1}), "roadmap")


class Split(Fixture):
    def test_split_writes_the_fragments_and_reads_back(self) -> None:
        self.split()
        root = self.repo.root
        self.assertFalse((root / "scripts/taxonomy.json").exists())
        self.assertFalse((root / "docs/references.bib").exists())
        self.assertEqual(sorted(p.name for p in (root / "graph/links").iterdir()), ["_defaults.json", "a1", "a2", "b3",
                                                                                   "c4"])
        self.assertEqual((root / fragments.link_path(A1)).read_bytes(), fragments.dumps(fragments.to_fragment(ROW_1)))
        self.assertTrue((root / fragments.link_path(A1)).read_text().startswith(
            '{"subject": [{"type": "generic", "uri": "../../roadmap/Algebra/one.md"}], "id": '))
        self.assertEqual((root / "graph/taxonomy.json").read_text(), CORE.rstrip(",\n") + ",\n" + EXCLUSIONS)
        self.assertEqual((root / "graph/taxonomy/CSLibExt/Algebra/Bar.json").read_text(),
                         '{"folder": "bar", "module": "CSLibExt/Algebra/Bar", "title": "Bar", "to": "Algebra/rings"}\n')
        self.assertEqual((root / "graph/references/alpha2020.bib").read_text(), ENTRY_A + "\n")
        tree = self.repo.tree()
        self.assertEqual(fragments.rows_by_id(fragments.read_links(tree)),
                         {row["id"]: row for row in (ROW_1, ROW_2, ROW_3, ROW_ROOT)})
        self.assertEqual(fragments.bibliography_text(fragments.read_references(tree)), BIB)
        self.assertEqual(fragments.check(tree), [])

    def test_split_is_a_function_of_head(self) -> None:
        clone = self.temp / "clone"
        subprocess.run(["git", "clone", "-q", str(self.repo.root), str(clone)], check=True, env={**os.environ,
                                                                                               **GIT_ENV})
        other = Repository.__new__(Repository)
        other.root = clone
        self.split()
        self.split(other)
        self.assertEqual(self.repo.git("rev-parse", "HEAD^{tree}"), other.git("rev-parse", "HEAD^{tree}"))

    def test_split_refuses(self) -> None:
        self.repo.write("graph/links/Topology.jsonl", legacy_line(ROW_3) + "\n\n")
        with self.assertRaisesRegex(fragments.LayoutError, "clean checkout"):
            fragments.split(self.repo.root)
        for text, why in ((legacy_line(ROW_3)[:-1] + ', "id": "x"}\n', "not strict JSON"),
                          ('{"subject": [{"uri": "../roadmap/Topology/three.md"}]}\n', "article id"),
                          (legacy_line(ROW_1) + "\n", "two rows"),
                          (legacy_line({**ROW_3, "subject": [{"uri": "../roadmap/Algebra/x.md"}]}) + "\n",
                           "Algebra.jsonl's subject")):
            with self.subTest(why=why):
                self.repo.write("graph/links/Topology.jsonl", text)
                self.repo.commit(why)
                with self.assertRaisesRegex(fragments.LayoutError, why):
                    fragments.split(self.repo.root)
                self.assertTrue((self.repo.root / "scripts/taxonomy.json").exists())

    def test_split_refuses_a_bibliography_it_cannot_give_back(self) -> None:
        self.repo.write("docs/references.bib", BIB.replace(fragments.BIB_HEADER, "% Another header"))
        self.repo.commit("header")
        with self.assertRaisesRegex(fragments.LayoutError, "header"):
            fragments.split(self.repo.root)

    def test_split_refuses_a_bibliography_without_its_last_line_feed(self) -> None:
        # Only the order of the entries is free: a file without the line feed at its end, which export would add, is
        # refused, in key order or not, and the checkout is left as it was.
        for text, why in ((BIB.removesuffix("\n"), "in key order"),
                          (f"{fragments.BIB_HEADER}\n\n{ENTRY_A}\n\n{ENTRY_B}", "out of key order")):
            with self.subTest(why=why):
                self.repo.write("docs/references.bib", text)
                self.repo.commit(why)
                with self.assertRaisesRegex(fragments.LayoutError, "one line feed at its end"):
                    fragments.split(self.repo.root)
                self.assertEqual((self.repo.root / "docs/references.bib").read_text(), text)
                self.assertFalse((self.repo.root / "graph/references").exists())

    def test_split_takes_a_bibliography_in_any_order(self) -> None:
        # Entries out of key order, as a combined file gets them when entries are appended: each comes back byte for
        # byte, in its own file, and export gives them back in key order.
        self.repo.write("docs/references.bib", f"{fragments.BIB_HEADER}\n\n{ENTRY_A}\n\n{ENTRY_B}\n")
        self.repo.commit("entries out of key order")
        self.split()
        root = self.repo.root
        self.assertEqual([(root / f"graph/references/{key}.bib").read_text() for key in ("alpha2020", "Beta-1")],
                         [ENTRY_A + "\n", ENTRY_B + "\n"])
        self.assertEqual(fragments.read_references(self.repo.tree()), {"Beta-1": ENTRY_B, "alpha2020": ENTRY_A})
        self.assertEqual(fragments.check(self.repo.tree()), [])
        out = self.temp / "out"
        result = self.repo.run("export", "--legacy", "--out", str(out))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual((out / "docs/references.bib").read_text(), BIB)

    def test_a_tree_with_both_layouts(self) -> None:
        self.repo.write(fragments.link_path(A1), fragments.dumps(fragments.to_fragment(ROW_1)).decode())
        with self.assertRaises(fragments.LayoutError):
            fragments.read_links(self.repo.tree())
        self.assertEqual(len(fragments.read_links(self.repo.tree(), layout="legacy")), 4)


class Check(Fixture):
    def setUp(self) -> None:
        super().setUp()
        self.base = self.split()

    def problems(self, **options) -> list[str]:
        return fragments.check(self.repo.tree(), **options)

    def test_clean_and_from_git_objects(self) -> None:
        self.assertEqual(self.problems(), [])
        self.assertEqual(fragments.check(fragments.Revision(self.base, self.repo.root)), [])
        result = self.repo.run("check")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_reports_and_fixes_bytes_that_are_not_canonical(self) -> None:
        path = self.repo.root / fragments.link_path(A2)
        path.write_text(json.dumps(fragments.to_fragment(ROW_2)) + "\n")
        self.assertIn("not in canonical form", "\n".join(self.problems()))
        result = self.repo.run("check")
        self.assertEqual(result.returncode, 1)
        self.assertEqual(self.problems(fix=True), [])
        self.assertEqual(path.read_bytes(), fragments.dumps(fragments.to_fragment(ROW_2)))

    def test_each_rule(self) -> None:
        cases = {
            fragments.link_path(A3): (json.dumps({**fragments.to_fragment(ROW_3), "id": A1}), "not its file's name"),
            f"graph/links/a1/{A3}.json": (fragments.dumps(fragments.to_fragment(ROW_3)).decode(), "not a row's file"),
            "graph/links/zz/x.json": ("{}\n", "not a row's file"),
            "graph/links/Algebra.jsonl": ("\n", "legacy layout"),
            fragments.link_path(A2): (fragments.dumps({**ROW_2, "subject": [{"uri": "../../roadmap/Algebra/gone.md"}]})
                                      .decode(), "which is no file"),
            fragments.link_path(A4): (fragments.dumps({"subject": [{"uri": "x.md"}], "id": A4}).decode(),
                                      "does not leave its folder"),
            "graph/taxonomy/MathlibExt/Algebra/foo.json": ('{"module": "MathlibExt/Algebra/foo", "title": "t", "to": '
                                                           '"x"}\n', "only in case"),
            "graph/taxonomy/A/B.json": ('{"module": "A/B", "title": "t"}\n', "not a placement"),
            "graph/taxonomy/A/C.json": ('{"module": "A/B", "title": "t", "to": "x"}\n', "not its file's name"),
            "graph/taxonomy/A/B.txt": ("x\n", "not a placement's file"),
            "graph/references/gamma.bib": (ENTRY_B + "\n", "not its file's name"),
            "graph/references/delta.bib": ("@misc{delta,\n}\r\n", "carriage return"),
            "scripts/taxonomy.json": ("{}\n", "legacy layout"),
            "graph/taxonomy.json": (CORE + PLACEMENTS + EXCLUSIONS, "holds placements"),
        }
        for path, (text, _) in cases.items():
            self.repo.write(path, text)
        self.repo.write("graph/references/ALPHA2020.bib", ENTRY_A.replace("alpha2020", "ALPHA2020") + "\n")
        found = "\n".join(self.problems())
        for path, (_, why) in cases.items():
            with self.subTest(path=path):
                self.assertRegex(found, f"(?m)^{path}: .*{why}")
        self.assertIn("graph/links/zz: neither a folder of two hexadecimal digits", found)
        self.assertIn("graph/references/alpha2020.bib: differs from graph/references/ALPHA2020.bib only in case", found)
        os.symlink("one.md", self.repo.root / "graph/links/a1/link.json")
        self.assertIn("graph/links/a1/link.json: not a regular file", self.problems())

    def test_the_change_since_a_base(self) -> None:
        self.assertEqual(self.problems(base=fragments.Revision(self.base, self.repo.root)), [])
        # A page's row under a new id, with no retirement of the old one; and a ledger row naming an id no row has.
        fragments.remove_link(A2, self.repo.root)
        fragments.write_link({**ROW_2, "id": "af_" + "d5" * 12}, self.repo.root)
        self.repo.write("scripts/card-moves.d/20261202T000000Z-b.jsonl",
                        json.dumps({"page": "Algebra/x", "to": "Algebra/y", "article_id": "af_" + "e6" * 12}) + "\n")
        found = "\n".join(self.problems(base=fragments.Revision(self.base, self.repo.root)))
        self.assertIn(f"had the article id {A2}", found)
        self.assertIn("names af_" + "e6" * 12, found)
        # Retired in the ledger, the old id may go.
        self.repo.write("scripts/card-moves.d/20261202T000000Z-b.jsonl",
                        json.dumps({"statement": A2, "page": "Algebra/two", "replaced_by": "af_" + "d5" * 12}) + "\n")
        self.assertEqual(self.problems(base=fragments.Revision(self.base, self.repo.root)), [])

    def test_a_legacy_base(self) -> None:
        legacy = self.repo.git("rev-parse", "HEAD^").strip()
        self.assertEqual(self.problems(base=fragments.Revision(legacy, self.repo.root)), [])
        result = self.repo.run("check", "--rev", legacy)
        self.assertEqual(result.returncode, 1)
        self.assertIn("legacy layout", result.stdout)


class Merges(Fixture):
    def test_git_carries_no_edit_from_one_module_to_another(self) -> None:
        """A branch that replaces one module's placement by another's with the same place, beside a main that edits the
        first: git pairs the two files as a rename when they are alike, which their modules keep them from being, so
        the edit stays the first module's and the merge stops on it rather than carrying it to the second."""
        repo = self.repo
        self.split()
        value = {"to": "Algebra/rings", "title": "Foo"}
        repo.git("checkout", "-q", "-b", "proof")
        fragments.remove_placement("MathlibExt/Algebra/Foo", repo.root)
        fragments.write_placement("MathlibExt/Algebra/FooProof", value, repo.root)
        repo.commit("the module that proves it")
        repo.git("checkout", "-q", "main")
        fragments.write_placement("MathlibExt/Algebra/Foo", {**value, "title": "Foo, retitled"}, repo.root)
        repo.commit("retitle")
        merged = subprocess.run(["git", "-C", str(repo.root), "-c", "merge.renames=true", "merge", "-q", "proof"],
                                capture_output=True, text=True, env={**os.environ, **GIT_ENV})
        self.assertNotEqual(merged.returncode, 0, merged.stdout)
        self.assertEqual(json.loads((repo.root / "graph/taxonomy/MathlibExt/Algebra/FooProof.json").read_text()),
                         {**value, "module": "MathlibExt/Algebra/FooProof"})


class Export(Fixture):
    def test_export_gives_the_legacy_data_back(self) -> None:
        legacy = fragments.Revision("HEAD", self.repo.root)
        before = (fragments.rows_by_id(fragments.read_links(legacy)), fragments.read_taxonomy(legacy))
        self.split()
        out = self.temp / "out"
        result = self.repo.run("export", "--legacy", "--out", str(out))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual((out / "docs/references.bib").read_text(), BIB)
        taxonomy = (out / "scripts/taxonomy.json").read_text()
        self.assertEqual(json.loads(taxonomy), before[1])
        self.assertEqual(fragments.without_placements(taxonomy), (self.repo.root / "graph/taxonomy.json").read_text())
        self.assertEqual(sorted(p.name for p in (out / "graph/links").iterdir()),
                         ["Algebra.jsonl", "Topology.jsonl", "roadmap.jsonl"])
        # Rows by their subject's uri: one.md before two.md, whatever order the legacy file had.
        self.assertEqual((out / "graph/links/Algebra.jsonl").read_text(),
                         fragments.legacy_text(ROW_1) + "\n" + fragments.legacy_text(ROW_2) + "\n")
        rows = {}
        for path in (out / "graph/links").iterdir():
            rows.update({row["id"]: row for row in map(json.loads, path.read_text().splitlines())})
        self.assertEqual(rows, before[0])
        flat = self.temp / "flat"
        fragments.export(fragments.Revision("HEAD", self.repo.root), flat)
        self.assertEqual(sorted(p.name for p in flat.iterdir()), ["links", "references.bib", "taxonomy.json"])
        self.assertEqual((flat / "links/Topology.jsonl").read_text(), (out / "graph/links/Topology.jsonl").read_text())

    def test_placements_first_or_last(self) -> None:
        for text in ('{\n "placements": {"A/B": {"to": "x", "title": "y"}},\n "schema": "s"\n}\n',
                     '{\n "schema": "s",\n "placements": {}\n}\n'):
            core = fragments.without_placements(text)
            self.assertNotIn("placements", core)
            self.assertEqual(json.loads(core), {"schema": "s"})
            self.assertEqual(json.loads(fragments.legacy_taxonomy(core, json.loads(text)["placements"])),
                             {"schema": "s", "placements": json.loads(text)["placements"]})


class Convert(Fixture):
    """A branch made before the cutover, replayed onto main after it, and the other way round."""

    def setUp(self) -> None:
        super().setUp()
        self.base = self.repo.git("rev-parse", "HEAD").strip()
        repo = self.repo
        # The branch, in the legacy layout: a row changed, one added, one gone (A2, which the ledger names nowhere); a
        # placement and an entry added.
        repo.git("checkout", "-q", "-b", "branch")
        new_row = {"subject": [{"type": "generic", "uri": "../roadmap/Topology/new.md"}], "id": "af_" + "f7" * 12}
        repo.write("graph/roadmap/Topology/new.md", "# New\n")
        repo.write("graph/links/Algebra.jsonl", legacy_line(ROW_1) + "\n")
        repo.write("graph/links/Topology.jsonl", legacy_line({**ROW_3, "extensions": {"x": 1}}) + "\n"
                   + legacy_line(new_row) + "\n")
        repo.write("scripts/taxonomy.json", CORE + PLACEMENTS.replace(
            '  "MathlibExt', '  "WantedExt/Algebra/Baz": {"to": "Algebra/rings", "title": "Baz"},\n  "MathlibExt')
            + EXCLUSIONS)
        repo.write("docs/references.bib", BIB + "\n@misc{gamma,\n  url = {https://example.org/g},\n}\n")
        self.head = repo.commit("branch")
        self.new_row = new_row
        # Main, split, with a change of its own to another row.
        repo.git("checkout", "-q", "main")
        self.split()
        fragments.write_link({**ROW_ROOT, "extensions": {"main": True}}, repo.root)
        self.main = repo.commit("main's own change")

    def test_replays_each_change(self) -> None:
        repo = self.repo
        # The merge stops on the legacy files, which main deleted and the branch changed.
        merged = subprocess.run(["git", "-C", str(repo.root), "merge", "-q", "--no-commit", "branch"],
                                capture_output=True, text=True, env={**os.environ, **GIT_ENV})
        self.assertEqual(merged.returncode, 1, merged.stdout + merged.stderr)
        done = fragments.convert(self.base, root=repo.root)  # the branch is the merge's other side
        self.assertIn(f"removed the row {A2}", done)
        self.assertIn("wrote the placement WantedExt/Algebra/Baz", done)
        self.assertIn("wrote the entry gamma", done)
        tree = repo.tree()
        rows = fragments.rows_by_id(fragments.read_links(tree))
        self.assertEqual(rows[A3]["extensions"], {"x": 1})
        self.assertEqual(rows[self.new_row["id"]], self.new_row)
        self.assertNotIn(A2, rows)
        self.assertEqual(rows[A4]["extensions"], {"main": True})
        self.assertIn("WantedExt/Algebra/Baz", fragments.read_taxonomy(tree)["placements"])
        self.assertIn("gamma", fragments.read_references(tree))
        self.assertFalse((repo.root / "scripts/taxonomy.json").exists())
        self.assertEqual(fragments.check(tree), [])
        repo.commit("merge the branch, converted")
        self.assertEqual(repo.git("status", "--porcelain"), "")

    def test_an_author_merging_main_into_the_branch(self) -> None:
        repo = self.repo
        repo.git("checkout", "-q", "branch")
        merged = subprocess.run(["git", "-C", str(repo.root), "merge", "-q", "--no-commit", "main"],
                                capture_output=True, text=True, env={**os.environ, **GIT_ENV})
        self.assertEqual(merged.returncode, 1, merged.stdout + merged.stderr)
        result = repo.run("convert", "--base", self.base)
        self.assertEqual(result.returncode, 0, result.stderr)
        tree = repo.tree()
        rows = fragments.rows_by_id(fragments.read_links(tree))
        self.assertEqual((rows[A3]["extensions"], rows[A4]["extensions"]), ({"x": 1}, {"main": True}))
        self.assertEqual(fragments.check(tree), [])
        repo.commit("merge main, converted")
        self.assertEqual(fragments.check(fragments.Revision("HEAD", repo.root),
                                         fragments.Revision(self.main, repo.root)), [])

    def test_refuses_without_a_branch_to_replay(self) -> None:
        result = self.repo.run("convert", "--base", self.base)
        self.assertEqual(result.returncode, 1)
        self.assertIn("merge main first", result.stderr)

    def test_refuses_a_row_both_sides_change(self) -> None:
        repo = self.repo
        fragments.write_link({**ROW_3, "extensions": {"y": 2}}, repo.root)
        repo.commit("main changes that row too")
        before = fragments.read_links(repo.tree())
        with self.assertRaisesRegex(fragments.LayoutError, f"the row {A3}"):
            fragments.convert(self.base, "branch", root=repo.root)
        self.assertEqual(fragments.read_links(repo.tree()), before)

    def test_reverse(self) -> None:
        repo = self.repo
        # A branch made on the split main, replayed onto main rolled back to the legacy layout.
        repo.git("checkout", "-q", "-b", "after")
        fragments.remove_placement("CSLibExt/Algebra/Bar", repo.root)
        fragments.write_link({**ROW_2, "extensions": {"z": 3}}, repo.root)
        repo.commit("after")
        repo.git("checkout", "-q", "main")
        out = self.temp / "rolled"
        fragments.export(repo.tree(), out, legacy=True)
        for folder in ("graph/taxonomy", "graph/references"):
            shutil.rmtree(repo.root / folder)
        for shard in ("a1", "a2", "b3", "c4"):
            shutil.rmtree(repo.root / "graph/links" / shard)
        (repo.root / "graph/taxonomy.json").unlink()
        shutil.copytree(out, repo.root, dirs_exist_ok=True)
        repo.commit("rollback")
        result = repo.run("convert", "--reverse", "--base", self.main, "--head", "after")
        self.assertEqual(result.returncode, 0, result.stderr)
        tree = repo.tree()
        self.assertEqual(fragments.links_layout(tree), "legacy")
        rows = fragments.rows_by_id(fragments.read_links(tree))
        self.assertEqual(rows[A2]["extensions"], {"z": 3})
        self.assertNotIn("CSLibExt/Algebra/Bar", fragments.read_taxonomy(tree)["placements"])
        self.assertFalse((repo.root / "graph/taxonomy").exists())


class New(Fixture):
    def setUp(self) -> None:
        super().setUp()
        self.split()

    def test_new_files(self) -> None:
        repo = self.repo
        repo.write("graph/roadmap/Algebra/four.md", "# Four\n")
        result = repo.run("new", "links", "graph/roadmap/Algebra/four.md")
        self.assertEqual(result.returncode, 0, result.stderr)
        row = json.loads((repo.root / result.stdout.strip()).read_text())
        self.assertEqual(row["subject"], [{"type": "generic", "uri": "../../roadmap/Algebra/four.md"}])
        self.assertEqual(repo.run("new", "links", "graph/roadmap/Algebra/four.md").returncode, 1)
        self.assertEqual(repo.run("new", "links", "graph/roadmap/Algebra/none.md").returncode, 1)
        result = repo.run("new", "taxonomy", "PhyslibExt/Mechanics/Spring", "--to", "Physics/mechanics", "--title",
                          "Springs")
        self.assertEqual((repo.root / result.stdout.strip()).read_text(),
                         '{"module": "PhyslibExt/Mechanics/Spring", "title": "Springs", "to": "Physics/mechanics"}\n')
        self.assertEqual(repo.run("new", "taxonomy", "MathlibExt/Algebra/FOO", "--to", "x", "--title", "y").returncode,
                         1)
        self.assertEqual(repo.run("new", "bib", data="@misc{zeta,\r\n  url = {https://example.org/z},\r\n}\r\n")
                         .returncode, 0)
        self.assertEqual((repo.root / "graph/references/zeta.bib").read_text(),
                         "@misc{zeta,\n  url = {https://example.org/z},\n}\n")
        self.assertEqual(repo.run("new", "bib", data=ENTRY_A.replace("alpha2020", "ALPHA2020")).returncode, 1)
        self.assertEqual(repo.run("check").returncode, 0)


class LinksNeverFollowed(Fixture):
    """Every read, write and delete of a checkout reaches its path from the root one folder at a time, through no
    symbolic link: one on the way, or at the file itself, is refused, whatever an earlier operation found, and nothing
    outside the checkout is read, changed or deleted."""

    def setUp(self) -> None:
        super().setUp()
        self.split()
        self.outside = self.temp / "outside"
        self.outside.mkdir()

    def linked(self, path: str) -> None:
        """Move *path* of the checkout out of it, and put a symbolic link to where it went in its place."""
        source = self.repo.root / path
        target = self.outside / source.name
        source.rename(target)
        source.symlink_to(target, target_is_directory=target.is_dir())

    def outside_files(self) -> dict[str, bytes]:
        return {path.relative_to(self.outside).as_posix(): path.read_bytes()
                for path in sorted(self.outside.rglob("*")) if path.is_file()}

    def assertRefused(self, *calls) -> None:
        """Each of *calls* is refused for a symbolic link, and leaves what is outside the checkout as it was."""
        before = self.outside_files()
        for number, call in enumerate(calls):
            with self.subTest(call=number), self.assertRaisesRegex(fragments.LayoutError, "symbolic link"):
                call()
        self.assertEqual(self.outside_files(), before)

    def test_a_linked_shard_folder(self) -> None:
        self.linked("graph/links/a1")
        tree, path, root = self.repo.tree(), fragments.link_path(A1), self.repo.root
        self.assertRefused(lambda: tree.read([path]), lambda: tree.kind(path), lambda: tree.entries("graph/links/a1"),
                           lambda: fragments.write_link({**ROW_1, "extensions": {"x": 1}}, root),
                           lambda: fragments.remove_link(A1, root))
        self.assertIn("graph/links/a1: neither a folder of two hexadecimal digits nor _defaults.json",
                      fragments.check(tree))

    def test_a_linked_file(self) -> None:
        path, root = fragments.link_path(A2), self.repo.root
        self.linked(path)
        tree = self.repo.tree()
        self.assertEqual(tree.kind(path), "link")
        self.assertRefused(lambda: tree.read([path]),
                           lambda: fragments.write_link({**ROW_2, "extensions": {"x": 1}}, root),
                           lambda: fragments.remove_link(A2, root))
        self.assertTrue((root / path).is_symlink())
        self.assertIn(f"{path}: not a regular file", fragments.check(tree))
        # Nor does a commit's link read as the file it points to.
        commit = self.repo.commit("a link")
        self.assertRefused(lambda: fragments.Revision(commit, root).read([path]))

    def test_a_linked_graph_folder(self) -> None:
        self.linked("graph")
        tree, root = self.repo.tree(), self.repo.root
        self.assertRefused(lambda: fragments.read_links(tree), lambda: fragments.read_taxonomy(tree),
                           lambda: fragments.read_references(tree), lambda: fragments.check(tree),
                           lambda: fragments.write_placement("MathlibExt/Brand/New", {"to": "x", "title": "y"}, root),
                           lambda: fragments.remove_placement("MathlibExt/Algebra/Foo", root),
                           lambda: fragments.write_reference("gamma", "@misc{gamma,\n}", root),
                           lambda: fragments.remove_reference("alpha2020", root))
        self.assertFalse((self.outside / "graph/taxonomy/MathlibExt/Brand").exists())
        result = self.repo.run("check")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("error: graph is a symbolic link", result.stderr)
        commit = self.repo.commit("graph/ a link")
        self.assertRefused(lambda: fragments.read_links(fragments.Revision(commit, root)),
                           lambda: fragments.check(fragments.Revision(commit, root)))

    def test_no_finding_outlives_its_operation(self) -> None:
        root, value = self.repo.root, {"to": "Algebra/rings", "title": "Foo"}
        fragments.write_placement("MathlibExt/Algebra/Foo", {**value, "title": "Foo, once"}, root)
        self.linked("graph/taxonomy/MathlibExt")
        self.assertRefused(
            lambda: fragments.write_placement("MathlibExt/Algebra/Foo", {**value, "title": "Foo, twice"}, root))

    def test_a_file_is_replaced_whole(self) -> None:
        # Written beside it and renamed over it: a link to the old file from elsewhere keeps the old bytes.
        path = self.repo.root / fragments.link_path(A2)
        before = path.read_bytes()
        os.link(path, self.outside / "alias.json")
        row = {**ROW_2, "extensions": {"x": 1}}
        fragments.write_link(row, self.repo.root)
        self.assertEqual(path.read_bytes(), fragments.dumps(fragments.to_fragment(row)))
        self.assertEqual((self.outside / "alias.json").read_bytes(), before)
        self.assertEqual([entry.name for entry in path.parent.iterdir()], [path.name])

    def test_a_path_that_leaves_the_root(self) -> None:
        (self.temp / "secret").write_text("kept\n")
        tree = self.repo.tree()
        for path in ("../secret", "graph/../../secret", "graph//links/x"):
            with self.subTest(path=path), self.assertRaisesRegex(fragments.LayoutError, "no path below"):
                tree.read([path])
        with self.assertRaisesRegex(fragments.LayoutError, "no path below"):
            fragments._write(self.repo.root, "graph/../../escaped", b"x\n")
        self.assertFalse((self.temp / "escaped").exists())


class ModesAndCaseAtEveryFolder(Fixture):
    """A checkout and a commit agree on what check finds: an executable data file is a problem in both. Two paths that
    differ only in case are a problem at the first folder where they part, whatever their files."""

    def setUp(self) -> None:
        super().setUp()
        self.split()

    def test_an_executable_data_file(self) -> None:
        paths = sorted([fragments.link_path(A1), "graph/links/_defaults.json", "graph/taxonomy.json",
                        "graph/taxonomy/MathlibExt/Algebra/Foo.json", "graph/references/alpha2020.bib"])
        for path in paths:
            (self.repo.root / path).chmod(0o755)
        found = fragments.check(self.repo.tree())
        self.assertEqual([problem.split(": ")[0] for problem in found], paths)
        self.assertTrue(all(": executable, which a data file is not" in problem for problem in found), found)
        commit = self.repo.commit("executable data")
        self.assertEqual(fragments.check(fragments.Revision(commit, self.repo.root)), found)

    def test_two_spellings_of_one_folder(self) -> None:
        self.repo.write("graph/taxonomy/mathlibext/Algebra/Bar.json",
                        '{"module": "mathlibext/Algebra/Bar", "title": "Bar", "to": "Algebra/rings"}\n')
        problem = ("graph/taxonomy/mathlibext: differs from graph/taxonomy/MathlibExt only in case, which a disk that "
                   "ignores case cannot hold")
        self.assertEqual(fragments.check(self.repo.tree()), [problem])
        commit = self.repo.commit("two spellings")
        self.assertEqual(fragments.check(fragments.Revision(commit, self.repo.root)), [problem])

    def test_new_taxonomy_refuses_another_spelling(self) -> None:
        for module, flags in (("MathlibExt/Algebra/FOO", ["--replace"]), ("mathlibext/Algebra/Baz", []),
                              ("MathlibExt/ALGEBRA/Baz", ["--replace"])):
            with self.subTest(module=module):
                result = self.repo.run("new", "taxonomy", module, "--to", "x", "--title", "y", *flags)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn("only in case", result.stderr)
        result = self.repo.run("new", "taxonomy", "MathlibExt/Algebra/Foo", "--to", "Algebra/fields", "--title", "Foo",
                               "--replace")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(self.repo.run("check").returncode, 0)


class ReferencesRebaseBack(Fixture):
    """Every row check passes reads back as it is written: to_fragment gives back what to_legacy reads, each relative
    reference staying a relative one. new links quotes in a uri what a uri reads otherwise."""

    def setUp(self) -> None:
        super().setUp()
        self.split()

    def test_check_refuses_a_reference_that_would_not_rebase_back(self) -> None:
        path = fragments.link_path(A3)
        for reference in ("../https://example.org/paper", "..//example.org/paper", "../", "../#top", "../?q",
                          "../mailto:someone@example.org"):
            with self.subTest(reference=reference):
                row = {**fragments.to_fragment(ROW_3), "object": [{"type": "lean", "uri": reference}]}
                (self.repo.root / path).write_bytes(fragments.dumps(row))
                self.assertEqual([problem.split(": ")[0] for problem in fragments.check(self.repo.tree())], [path])
                with self.assertRaises(ValueError):
                    fragments.to_legacy(row)

    def test_the_two_forms_give_each_other_back(self) -> None:
        mixed = {"$schema": "../schema.json", "subject": {"uri": "../roadmap/A/x.md?q#f"},
                 "object": [{"uri": "a/b.json", "location": {"profile": "p.json"}}, "text",
                            {"uri": "https://example.org"}]}
        for row in (ROW_1, ROW_3, mixed):
            fragment = fragments.to_fragment(row)
            self.assertEqual(fragments.to_legacy(fragment), row)
            self.assertEqual(fragments.to_fragment(fragments.to_legacy(fragment)), fragment)

    def test_new_links_quotes_what_a_uri_reads_otherwise(self) -> None:
        for name, quoted in (("Résumé #1.md", "Résumé %231.md"), ("50% off?.md", "50%25 off%3F.md")):
            with self.subTest(name=name):
                page = f"graph/roadmap/Algebra/{name}"
                self.repo.write(page, "# Page\n")
                result = self.repo.run("new", "links", page)
                self.assertEqual(result.returncode, 0, result.stderr)
                rows = [link.row for link in fragments.read_links(self.repo.tree())
                        if fragments.subject_page(link.row) == page]
                self.assertEqual([row["subject"] for row in rows],
                                 [[{"type": "generic", "uri": f"../roadmap/Algebra/{quoted}"}]])
                self.assertEqual(self.repo.run("new", "links", page).returncode, 1)
        result = self.repo.run("check")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


ENTRY_NESTED = ('@article{Gamma_2,\n  author = "Erd{\\H o}s, Paul and {Hill, Jr.}",\n'
                '  title = {A {B {C}} "quoted" D},\n  note = "a {"} in quotes",\n  month = apr,\n  year = 2020,\n'
                '  url = {https://example.org/g?a=1%202}\n}')


class OneEntryBibTeX(unittest.TestCase):
    """A bibliography file holds one BibTeX entry as the repository writes one, which bib_entry reads in one pass; a
    combined file holds such entries, which bib_entries reads."""

    def test_an_entry(self) -> None:
        self.assertEqual(fragments.bib_entry(ENTRY_A), ("article", "alpha2020", {
            "author": "A", "title": "T{\\'e}", "url": "https://example.org/a"}))
        kind, key, fields = fragments.bib_entry(ENTRY_NESTED)
        self.assertEqual((kind, key), ("article", "Gamma_2"))
        self.assertEqual(fields, {"author": "Erd{\\H o}s, Paul and {Hill, Jr.}", "title": 'A {B {C}} "quoted" D',
                                  "note": 'a {"} in quotes', "month": "apr", "year": "2020",
                                  "url": "https://example.org/g?a=1%202"})

    def test_what_is_no_one_entry(self) -> None:
        cases = {
            "two entries back to back": f"{ENTRY_A}\n{ENTRY_B}",
            "text after it": f"{ENTRY_A} more",
            "a comment after it": f"{ENTRY_A}\n% note",
            "an unbalanced brace": ENTRY_A.replace("{A}", "{A"),
            "a brace that closes nothing": ENTRY_A.replace("{A}", "{A}}"),
            "quotes that do not close": '@misc{x,\n  title = "A,\n  url = {u},\n}',
            "a brace in quotes that closes nothing": '@misc{x,\n  title = "A}",\n}',
            "no =": "@misc{x,\n  title {A},\n}",
            "no value": "@misc{x,\n  title = ,\n}",
            "no name": "@misc{x,\n  = {A},\n}",
            "no comma between two fields": "@misc{x,\n  title = {A}\n  url = {u},\n}",
            "a field given twice": "@misc{x,\n  url = {a},\n  URL = {b},\n}",
            "a concatenation": '@misc{x,\n  title = {A} # "B",\n}',
            "a blank line": "@misc{x,\n\n  title = {A},\n}",
            "a closing brace not alone on its line": "@misc{x,\n  title = {A}}",
            "an indented closing brace": "@misc{x,\n  title = {A},\n  }",
            "no citation key": "@misc{1x,\n  title = {A},\n}",
            "a field on the first line": "@misc{x, title = {A},\n}",
            "a string, which is no entry": "@string{x,\n  a = {b},\n}",
            "nothing": "",
        }
        for why, text in cases.items():
            with self.subTest(why=why), self.assertRaisesRegex(ValueError, "^line [0-9]+: "):
                fragments.bib_entry(text)

    def test_a_combined_file(self) -> None:
        self.assertEqual(fragments.bib_entries(BIB), {"Beta-1": ENTRY_B, "alpha2020": ENTRY_A})
        self.assertEqual(fragments.parse_bibliography(BIB), {"Beta-1": ENTRY_B, "alpha2020": ENTRY_A})
        # BibTeX reads two entries back to back, as bib_entries does; the legacy file has one blank line between two.
        self.assertEqual(list(fragments.bib_entries(f"{ENTRY_B}\n{ENTRY_A}\n")), ["Beta-1", "alpha2020"])
        with self.assertRaisesRegex(fragments.LayoutError, "one blank line between each"):
            fragments.parse_bibliography(f"{fragments.BIB_HEADER}\n\n{ENTRY_B}\n{ENTRY_A}\n")
        for why, text in (("a key given twice", f"{ENTRY_A}\n\n{ENTRY_A}\n"),
                          ("text between entries", f"{ENTRY_A}\nmore\n{ENTRY_B}\n"),
                          ("an entry that does not close", f"{ENTRY_A}\n\n@misc{{x,\n  title = {{A\n\n{ENTRY_B}\n")):
            with self.subTest(why=why), self.assertRaisesRegex(ValueError, "^line [0-9]+: "):
                fragments.bib_entries(text)


class OneEntryBibTeXFiles(Fixture):
    def setUp(self) -> None:
        super().setUp()
        self.split()

    def test_check_and_new_bib_refuse_a_second_entry(self) -> None:
        path = "graph/references/alpha2020.bib"
        self.repo.write(path, f"{ENTRY_A}\n{ENTRY_B}\n")
        self.assertEqual([problem.split(": ")[0] for problem in fragments.check(self.repo.tree())], [path])
        result = self.repo.run("new", "bib", data=f"@misc{{gamma,\n  url = {{https://example.org/g}},\n}}\n{ENTRY_B}\n")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertFalse((self.repo.root / "graph/references/gamma.bib").exists())

    def test_check_reads_nested_braces_and_quotes(self) -> None:
        self.repo.write("graph/references/Gamma_2.bib", ENTRY_NESTED + "\n")
        self.assertEqual(fragments.check(self.repo.tree()), [])


class StrictReader(unittest.TestCase):
    """strict_loads, the one strict JSON reader of the graph's tools, says why a text is no strict JSON, in one error
    type, and finds a key given twice in one pass."""

    def test_one_error_that_says_why(self) -> None:
        for text, why in (('{"a": 1, "a": 2}', 'the key "a" is given twice'), ('{"a": NaN}', "NaN"),
                          ("[Infinity]", "Infinity"), ("{", "Expecting"),
                          ("[" * 1000000 + "]" * 1000000, "nests too deep"), (b"\xff", "not UTF-8")):
            with self.subTest(why=why), self.assertRaisesRegex(fragments.StrictJSONError, why):
                fragments.strict_loads(text)
        self.assertTrue(issubclass(fragments.StrictJSONError, ValueError))
        self.assertEqual(fragments.strict_loads(b'{"a": [1, "\\u00e9"]}'), {"a": [1, "é"]})

    def test_a_key_given_twice_among_many_is_found_in_one_pass(self) -> None:
        text = "{" + ", ".join(f'"k{number}": {number}' for number in range(40000)) + ', "k39999": 0}'
        started = time.monotonic()
        with self.assertRaisesRegex(ValueError, 'the key "k39999" is given twice'):
            fragments.strict_loads(text)
        self.assertLess(time.monotonic() - started, 2)


class NoWorkTwice(Fixture):
    """What check and the reader leave out on a canonical tree, which on the graph takes seconds: a strict parse beside
    the plain one, a copy of each row, a second walk of the links folder, and a row's text before it is asked for."""

    def setUp(self) -> None:
        super().setUp()
        self.split()

    def calls(self, name: str) -> list:
        """The calls of fragments' function *name* from now on, which still does what it did."""
        made, original = [], getattr(fragments, name)

        def counted(*arguments, **options):
            made.append(arguments)
            return original(*arguments, **options)

        patcher = mock.patch.object(fragments, name, counted)
        patcher.start()
        self.addCleanup(patcher.stop)
        return made

    def test_check_parses_a_canonical_file_once_and_copies_no_row(self) -> None:
        strict, copies = self.calls("strict_loads"), self.calls("to_legacy")
        self.assertEqual(fragments.check(self.repo.tree()), [])
        self.assertEqual((len(strict), copies), (1, []))  # the strict parse of the taxonomy's core alone

    def test_what_check_reports_and_fixes_is_as_it_was(self) -> None:
        root = self.repo.root
        cases = {A1: (b'{"id": "x", "id": "y"}\n', "given twice"), A2: (b'{"a": NaN}\n', "NaN"),
                 A3: (json.dumps(fragments.to_fragment(ROW_3), separators=(",", ":")).encode() + b"\n",
                      "not in canonical form")}
        for article_id, (data, _) in cases.items():
            (root / fragments.link_path(article_id)).write_bytes(data)
        found = "\n".join(fragments.check(self.repo.tree()))
        for article_id, (_, why) in cases.items():
            self.assertRegex(found, f"(?m)^{fragments.link_path(article_id)}: .*{why}")
        self.assertEqual([problem for problem in fragments.check(self.repo.tree(), fix=True) if A3 in problem], [])
        self.assertEqual((root / fragments.link_path(A3)).read_bytes(), fragments.dumps(fragments.to_fragment(ROW_3)))
        self.assertEqual((root / fragments.link_path(A1)).read_bytes(), cases[A1][0])

    def test_the_reader_walks_the_folder_once_and_makes_a_text_when_asked(self) -> None:
        tree, walked = self.repo.tree(), []
        entries = tree.entries
        tree.entries = lambda folder: walked.append(folder) or entries(folder)
        texts = self.calls("legacy_text")
        links = fragments.read_links(tree)
        self.assertEqual((walked, texts), (["graph/links"], []))
        self.assertEqual([link.text for link in links], [fragments.legacy_text(link.row) for link in links])

    def test_a_rebased_row_shares_what_holds_no_reference(self) -> None:
        row = json.loads(json.dumps(ROW_1))
        fragment = fragments.to_fragment(row)
        self.assertIs(fragment["extensions"], row["extensions"])
        self.assertIs(fragment["object"][0], row["object"][0])
        self.assertEqual(fragment["subject"], [{"type": "generic", "uri": "../../roadmap/Algebra/one.md"}])
        self.assertEqual(row, ROW_1)

    def test_a_plain_uri_names_the_page_urlsplit_and_unquote_find(self) -> None:
        pieces = ("../roadmap/", "A", "é", " ", "%", "%20", "%2F", "?", "#", "\t", "\n", "\x7f", ":", "//", "./", "..",
                  "\\", "/")
        for uri in (first + second for first in pieces for second in pieces):
            relative = not fragments.SCHEME.match(uri) and not uri.startswith("/")
            path = fragments.unquote(fragments.urlsplit(uri).path) if relative else ""
            page = fragments.posixpath.normpath(fragments.posixpath.join("graph", "links", path)) if path else None
            self.assertEqual(fragments.subject_page({"subject": [{"uri": uri}]}), page, repr(uri))


class Untouched(Fixture):
    """What the tests of the commands' refusals share: the checkout and Git's index as a refusal must leave them,
    merges, and main rolled back to the legacy layout."""

    def state(self) -> tuple[dict[str, bytes], bytes]:
        """Every file of the checkout outside .git, by path, with its bytes (a link's target), and Git's index."""
        root, files = self.repo.root, {}
        for folder, folders, names in os.walk(root):
            folders[:] = [name for name in folders if name != ".git"]
            for name in names:
                path = Path(folder) / name
                files[path.relative_to(root).as_posix()] = (os.readlink(path).encode() if path.is_symlink()
                                                            else path.read_bytes())
        return files, (root / ".git/index").read_bytes()

    def merge(self, *arguments: str, renames: bool = True) -> subprocess.CompletedProcess:
        return subprocess.run(["git", "-C", str(self.repo.root), "-c", f"merge.renames={str(renames).lower()}", "merge",
                               "-q", *arguments], capture_output=True, text=True, env={**os.environ, **GIT_ENV})

    def roll_back(self) -> str:
        """Main back in the legacy layout, as the rollback's commit makes it: `export --legacy --out .`, the fragments
        deleted."""
        repo = self.repo
        result = subprocess.run([sys.executable, "-I", "scripts/graph/fragments.py", "export", "--legacy", "--out",
                                 "."], cwd=repo.root, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        shards = sorted(path.relative_to(repo.root).as_posix() for path in (repo.root / "graph/links").iterdir()
                        if path.is_dir())
        repo.git("rm", "-rq", "graph/taxonomy", "graph/references", "graph/taxonomy.json", *shards)
        return repo.commit("rollback")


class StrictSources(Untouched):
    """convert reads the base, the branch and main strictly, and refuses a source that reads two ways before it writes
    anything, in both directions: no row it cannot read becomes a deletion."""

    def merged(self, text: str) -> str:
        """The legacy base, a branch from it whose Algebra.jsonl is *text*, merged into main after the split."""
        repo, base = self.repo, self.repo.git("rev-parse", "HEAD").strip()
        repo.git("checkout", "-q", "-b", "branch")
        repo.write("graph/links/Algebra.jsonl", text)
        repo.commit("branch")
        repo.git("checkout", "-q", "main")
        self.split()
        self.assertEqual(self.merge("--no-commit", "branch").returncode, 1)  # the legacy file main deleted
        return base

    def test_a_row_cut_short(self) -> None:
        base = self.merged(legacy_line(ROW_2) + "\n" + legacy_line(ROW_1)[:-9] + "\n")
        before = self.state()
        with self.assertRaisesRegex(fragments.LayoutError, "Algebra.jsonl:2: not strict JSON"):
            fragments.convert(base, root=self.repo.root)
        self.assertEqual(self.state(), before)
        self.assertTrue((self.repo.root / fragments.link_path(A1)).is_file())

    def test_a_key_given_twice(self) -> None:
        line = legacy_line(ROW_2)[:-1] + ', "extensions": {"x": 1}, "extensions": {"x": 2}}'
        base = self.merged(line + "\n" + legacy_line(ROW_1) + "\n")
        before = self.state()
        with self.assertRaisesRegex(fragments.LayoutError, "given twice"):
            fragments.convert(base, root=self.repo.root)
        self.assertEqual(self.state(), before)

    def test_in_reverse(self) -> None:
        repo = self.repo
        main = self.split()
        path = fragments.link_path(A1)
        for text, why in ((fragments.dumps(fragments.to_fragment(ROW_1)).decode()[:-10] + "\n", "not strict JSON"),
                          ('{"subject": [{"uri": "../../roadmap/Algebra/one.md"}], "id": "%s", "id": "%s"}\n'
                           % (A1, A1), "given twice")):
            with self.subTest(why=why):
                repo.git("checkout", "-q", "-f", "-B", "after", main)
                repo.write(path, text)
                repo.commit(why)
                repo.git("checkout", "-q", "-f", "-B", "rolled", main)
                self.roll_back()
                before = self.state()
                result = repo.run("convert", "--reverse", "--base", main, "--head", "after")
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(why, result.stderr)
                self.assertEqual(self.state(), before)


class WorktreeChanges(Untouched):
    """convert checks its whole plan against Git's index before it writes anything: a change of the checkout's own in
    a file it would write or remove refuses, and the checkout and the index stay as they were."""

    def test_an_edit_not_staged(self) -> None:
        repo = self.repo
        base = repo.git("rev-parse", "HEAD").strip()
        repo.git("checkout", "-q", "-b", "branch")
        repo.write("graph/links/Algebra.jsonl", legacy_line(ROW_1) + "\n")  # the row of A2 deleted
        repo.commit("branch")
        repo.git("checkout", "-q", "main")
        self.split()
        path = repo.root / fragments.link_path(A2)
        path.write_bytes(fragments.dumps(fragments.to_fragment({**ROW_2, "extensions": {"edited": True}})))
        before = self.state()
        with self.assertRaisesRegex(fragments.LayoutError, f"{fragments.link_path(A2)} has a change"):
            fragments.convert(base, "branch", root=repo.root)
        self.assertEqual(self.state(), before)
        # Without the edit it replays; run again, it changes nothing.
        repo.git("checkout", "--", fragments.link_path(A2))
        self.assertEqual(fragments.convert(base, "branch", root=repo.root), [f"removed the row {A2}"])
        after = self.state()
        self.assertEqual(fragments.convert(base, "branch", root=repo.root), [f"removed the row {A2}"])
        self.assertEqual(self.state(), after)

    def test_an_untracked_note_in_reverse(self) -> None:
        repo = self.repo
        main = self.split()
        repo.git("checkout", "-q", "-b", "after")
        fragments.write_link({**ROW_2, "extensions": {"z": 3}}, repo.root)
        repo.commit("after")
        repo.git("checkout", "-q", "main")
        self.roll_back()
        for note, text in (("graph/references/notes.md", "Notes.\n"),
                           ("graph/references/draft.bib", "@misc{draft,\n}\n")):
            with self.subTest(note=note):
                repo.write(note, text)
                before = self.state()
                result = repo.run("convert", "--reverse", "--base", main, "--head", "after")
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(note, result.stderr)
                self.assertEqual(self.state(), before)
                (repo.root / note).unlink()
        result = repo.run("convert", "--reverse", "--base", main, "--head", "after")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(fragments.rows_by_id(fragments.read_links(repo.tree()))[A2]["extensions"], {"z": 3})

    def test_a_merge_into_the_rollback(self) -> None:
        """A branch made in the fragment layout, merged into main rolled back: the merge's conflicts are convert's to
        resolve, and no file or folder of the fragments is left, not even an empty one."""
        repo = self.repo
        main = self.split()
        repo.git("checkout", "-q", "-b", "after")
        place = {"folder": "bar", "title": "Bar, retitled", "to": "Algebra/rings"}
        fragments.write_placement("CSLibExt/Algebra/Bar", place, repo.root)
        fragments.write_reference("gamma", "@misc{gamma,\n  url = {https://example.org/g},\n}", repo.root)
        fragments.write_link({**ROW_2, "extensions": {"z": 3}}, repo.root)
        repo.commit("after")
        repo.git("checkout", "-q", "main")
        self.roll_back()
        # On the whole graph git does not look for renames across the cutover, too many files changing.
        self.assertEqual(self.merge("--no-commit", "after", renames=False).returncode, 1)
        result = repo.run("convert", "--reverse", "--base", main)
        self.assertEqual(result.returncode, 0, result.stderr)
        for folder in ("graph/taxonomy", "graph/references", "graph/links/a2"):
            self.assertFalse((repo.root / folder).exists(), folder)
        tree = repo.tree()
        self.assertEqual(fragments.rows_by_id(fragments.read_links(tree))[A2]["extensions"], {"z": 3})
        self.assertEqual(fragments.read_taxonomy(tree)["placements"]["CSLibExt/Algebra/Bar"], place)
        self.assertIn("gamma", fragments.read_references(tree))
        repo.git("add", "-A")
        self.assertEqual(repo.git("ls-files", "--unmerged"), "")


class ExactExport(Untouched):
    """export reads strictly and makes every file before it writes one; without --legacy it writes into an empty or new
    folder, and with it reconciles its own files alone."""

    def setUp(self) -> None:
        super().setUp()
        self.split()
        self.out = self.temp / "out"

    def test_a_corrupt_fragment(self) -> None:
        path = self.repo.root / fragments.link_path(A2)
        path.write_bytes(path.read_bytes()[:-10] + b"\n")
        result = self.repo.run("export", "--legacy", "--out", str(self.out))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("not strict JSON", result.stderr)
        self.assertFalse(self.out.exists())

    def test_a_reused_folder_whose_area_has_no_row_left(self) -> None:
        self.assertEqual(self.repo.run("export", "--legacy", "--out", str(self.out)).returncode, 0)
        self.assertTrue((self.out / "graph/links/Topology.jsonl").is_file())
        fragments.remove_link(A3, self.repo.root)
        result = self.repo.run("export", "--legacy", "--out", str(self.out))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(sorted(path.name for path in (self.out / "graph/links").iterdir()),
                         ["Algebra.jsonl", "roadmap.jsonl"])

    def test_a_folder_that_holds_a_file(self) -> None:
        self.out.mkdir()
        (self.out / "mine.txt").write_text("mine\n")
        result = self.repo.run("export", "--out", str(self.out))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("not an empty folder", result.stderr)
        self.assertEqual(os.listdir(self.out), ["mine.txt"])

    def test_a_file_of_its_own_that_is_a_link(self) -> None:
        (self.out / "scripts").mkdir(parents=True)
        elsewhere = self.temp / "elsewhere.json"
        os.symlink(elsewhere, self.out / "scripts/taxonomy.json")
        result = self.repo.run("export", "--legacy", "--out", str(self.out))
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("scripts/taxonomy.json is no regular file", result.stderr)
        self.assertFalse(elsewhere.exists())
        self.assertFalse((self.out / "graph").exists())

    def test_the_rollback_in_the_checkout(self) -> None:
        repo = self.repo
        rows = fragments.rows_by_id(fragments.read_links(repo.tree()))
        self.roll_back()
        self.assertEqual(fragments.links_layout(repo.tree()), "legacy")
        self.assertEqual(fragments.rows_by_id(fragments.read_links(repo.tree())), rows)
        self.assertEqual((repo.root / "docs/references.bib").read_text(), BIB)
        self.assertEqual(repo.git("status", "--porcelain"), "")


class RecoverableSplit(Untouched):
    """split reads every input and checks every fragment in memory before it writes anything, so that a refusal,
    however late its cause in the data, leaves the checkout and the index as they were."""

    def refuses(self, why: str) -> None:
        before = self.state()
        with self.assertRaisesRegex(fragments.LayoutError, why):
            fragments.split(self.repo.root)
        self.assertEqual(self.state(), before)

    def test_a_late_module_that_is_none(self) -> None:
        self.repo.write("scripts/taxonomy.json", CORE + PLACEMENTS.replace('"CSLibExt/Algebra/Bar"',
                                                                           '"CSLibExt/Algebra/Bar.lean"') + EXCLUSIONS)
        self.repo.commit("a module named with its file's suffix")
        self.refuses("CSLibExt/Algebra/Bar.lean")

    def test_two_keys_that_differ_only_in_case(self) -> None:
        upper = ENTRY_A.replace("alpha2020", "ALPHA2020")
        self.repo.write("docs/references.bib", f"{fragments.BIB_HEADER}\n\n{upper}\n\n{ENTRY_B}\n\n{ENTRY_A}\n")
        self.repo.commit("two keys alike but for case")
        self.refuses("only in case")

    def test_a_row_whose_page_is_none(self) -> None:
        row = {**ROW_3, "subject": [{"type": "generic", "uri": "../roadmap/Topology/gone.md"}]}
        self.repo.write("graph/links/Topology.jsonl", legacy_line(row) + "\n")
        self.repo.commit("a row naming no page")
        self.refuses("which is no file")


class CleanMerges(Untouched):
    """A branch made before the cutover that deleted a whole legacy file merges after it without a conflict: convert
    finds the merge's sides itself, under way or committed, and replays the deletions; the check of the checkout
    refuses the merge until it has."""

    def setUp(self) -> None:
        super().setUp()
        self.base = self.repo.git("rev-parse", "HEAD").strip()

    def deleting(self, path: str) -> None:
        """A branch from the legacy base that deletes *path*, and main split. On the whole graph git does not look for
        renames across the cutover, too many files changing, so these merges go without them."""
        repo = self.repo
        repo.git("checkout", "-q", "-b", "branch")
        repo.git("rm", "-q", path)
        repo.commit("branch")
        repo.git("checkout", "-q", "main")
        self.main = self.split()

    def test_a_committed_merge_of_a_deleted_bibliography(self) -> None:
        self.deleting("docs/references.bib")
        self.assertEqual(self.merge("--no-edit", "branch", renames=False).returncode, 0)  # delete/delete
        self.assertEqual(sorted(fragments.read_references(self.repo.tree())), ["Beta-1", "alpha2020"])
        done = fragments.convert(self.base, root=self.repo.root)
        self.assertEqual(sorted(done), ["removed the entry Beta-1", "removed the entry alpha2020"])
        self.assertEqual(fragments.read_references(self.repo.tree()), {})

    def test_a_merge_under_way_of_a_deleted_area(self) -> None:
        repo = self.repo
        self.deleting("graph/links/Topology.jsonl")
        self.assertEqual(self.merge("--no-commit", "branch", renames=False).returncode, 0)
        result = repo.run("check")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn('convert --base "$(git merge-base HEAD MERGE_HEAD)"', result.stdout)
        result = repo.run("convert")  # the merge base by default
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), f"removed the row {A3}")
        repo.git("add", "-A")
        self.assertEqual(repo.run("check").returncode, 0)
        self.assertEqual(fragments.check(repo.tree(), fragments.Revision(self.main, repo.root)), [])
        merged = repo.commit("merge the branch, converted")
        self.assertEqual(fragments.check(fragments.Revision(merged, repo.root),
                                         fragments.Revision(self.main, repo.root)), [])


class StableIds(Untouched):
    """check --base holds each page's article id against the card move ledger, read and checked as card_moves reads and
    checks it, and reads only the base's rows whose files changed."""

    def setUp(self) -> None:
        super().setUp()
        self.base = fragments.Revision(self.split(), self.repo.root)

    def problems(self) -> list[str]:
        return fragments.check(self.repo.tree(), self.base)

    def test_two_pages_that_swap_their_ids(self) -> None:
        fragments.write_link({**ROW_1, "subject": ROW_2["subject"]}, self.repo.root)
        fragments.write_link({**ROW_2, "subject": ROW_1["subject"]}, self.repo.root)
        found = "\n".join(self.problems())
        self.assertIn(f"{fragments.link_path(A1)}: its page changed from graph/roadmap/Algebra/one.md to "
                      "graph/roadmap/Algebra/two.md", found)
        self.assertIn(f"{fragments.link_path(A2)}: its page changed from graph/roadmap/Algebra/two.md", found)

    def test_a_page_that_moves_with_its_id(self) -> None:
        repo = self.repo
        repo.git("mv", "graph/roadmap/Algebra/one.md", "graph/roadmap/Algebra/uno.md")
        fragments.write_link({**ROW_1, "subject": [{"type": "generic", "uri": "../roadmap/Algebra/uno.md"}]}, repo.root)
        self.assertEqual(self.problems(), [])
        # The old page kept, the move needs the ledger's record.
        repo.write("graph/roadmap/Algebra/one.md", "# Page\n")
        self.assertIn("records no such move", "\n".join(self.problems()))
        repo.write("scripts/card-moves.d/20261203T000000Z-c.jsonl",
                   json.dumps({"page": "Algebra/one", "to": "Algebra/uno", "article_id": A1}) + "\n")
        self.assertEqual(self.problems(), [])

    def test_a_retirement_where_the_id_was(self) -> None:
        repo, new = self.repo, "af_" + "d5" * 12
        fragments.remove_link(A2, repo.root)
        fragments.write_link({**ROW_2, "id": new}, repo.root)
        retired = {"statement": A2, "page": "Topology/elsewhere", "replaced_by": new}
        repo.write("scripts/card-moves.d/20261203T000000Z-c.jsonl", json.dumps(retired) + "\n")
        self.assertIn(f"had the article id {A2}", "\n".join(self.problems()))
        repo.write("scripts/card-moves.d/20261203T000000Z-c.jsonl",
                   json.dumps({**retired, "page": "Algebra/two"}) + "\n")
        self.assertEqual(self.problems(), [])

    def test_a_malformed_ledger(self) -> None:
        repo, fragment = self.repo, "scripts/card-moves.d/20261203T000000Z-c.jsonl"
        for text, why in (("not a row\n", f"{fragment}:1: not JSON"),
                          (json.dumps({"statement": "x", "page": "Algebra/two", "replaced_by": A1}) + "\n",
                           "are article ids"), ("\n", f"{fragment}: no row")):
            with self.subTest(why=why):
                repo.write(fragment, text)
                self.assertIn(why, "\n".join(self.problems()))
        (repo.root / fragment).unlink()
        repo.write("scripts/card-moves.d/later.jsonl", json.dumps({"page": "Algebra/x", "to": "Algebra/y",
                                                                   "article_id": A1}) + "\n")
        self.assertIn("scripts/card-moves.d/later.jsonl: not a fragment", "\n".join(self.problems()))

    def test_only_the_base_s_changed_rows_are_read(self) -> None:
        fragments.write_link({**ROW_2, "extensions": {"x": 1}}, self.repo.root)
        read, original = [], self.base.read

        def recording(paths):
            paths = list(paths)
            read.extend(paths)
            return original(paths)

        self.base.read = recording
        self.assertEqual(self.problems(), [])
        self.assertEqual([path for path in read if path.startswith("graph/links/")], [fragments.link_path(A2)])


class MergeIntent(Untouched):
    """check --base of a merge commit takes each data file from one of the merge's parents, by blob id alone: what
    git's rename detection carries from one entity's file onto another's is found without the merge base."""

    def setUp(self) -> None:
        super().setUp()
        self.main = self.split()

    def problems(self, merge: str = "HEAD") -> list[str]:
        return fragments.check(fragments.Revision(merge, self.repo.root), fragments.Revision(self.main, self.repo.root))

    def branch(self, name: str, change) -> None:
        self.repo.git("checkout", "-q", "-b", name)
        change()
        self.repo.commit(name)
        self.repo.git("checkout", "-q", "main")

    def test_a_bibliography_edit_that_follows_another_key(self) -> None:
        repo = self.repo
        edition = ENTRY_A.replace("alpha2020", "alpha2021")
        self.branch("edition", lambda: (fragments.remove_reference("alpha2020", repo.root),
                                        fragments.write_reference("alpha2021", edition, repo.root)))
        fragments.write_reference("alpha2020", ENTRY_A.replace("title = {", "title = {Revised: "), repo.root)
        self.main = repo.commit("retitle the 2020 edition")
        self.assertEqual(self.merge("--no-edit", "edition").returncode, 0)
        self.assertIn("Revised", (repo.root / "graph/references/alpha2021.bib").read_text())  # carried by a rename
        found = self.problems()
        self.assertEqual(len(found), 1, found)
        self.assertRegex(found[0], r"^graph/references/alpha2021\.bib: the merge [0-9a-f]{12} changes it, which one of "
                                   r"its parents alone has: git's rename detection carried")

    def test_the_placement_analogue_conflicts(self) -> None:
        repo, value = self.repo, {"to": "Algebra/rings", "title": "Foo"}
        self.branch("proof", lambda: (fragments.remove_placement("MathlibExt/Algebra/Foo", repo.root),
                                      fragments.write_placement("MathlibExt/Algebra/FooProof", value, repo.root)))
        fragments.write_placement("MathlibExt/Algebra/Foo", {**value, "title": "Foo, retitled"}, repo.root)
        repo.commit("retitle")
        self.assertNotEqual(self.merge("--no-edit", "proof").returncode, 0)

    def test_disjoint_changes(self) -> None:
        repo = self.repo
        self.branch("other", lambda: fragments.write_placement("WantedExt/Algebra/Baz",
                                                               {"to": "Algebra/rings", "title": "Baz"}, repo.root))
        fragments.write_link({**ROW_3, "extensions": {"main": True}}, repo.root)
        self.main = repo.commit("a row")
        self.assertEqual(self.merge("--no-edit", "other").returncode, 0)
        self.assertEqual(self.problems(), [])

    def test_a_merge_commit_that_edits_a_file_itself(self) -> None:
        repo = self.repo
        self.branch("other", lambda: fragments.write_link({**ROW_3, "extensions": {"other": True}}, repo.root))
        self.assertEqual(self.merge("--no-commit", "--no-ff", "other").returncode, 0)
        fragments.write_link({**ROW_2, "extensions": {"in the merge": True}}, repo.root)
        repo.commit("the merge, and an edit of its own")
        found = self.problems()
        self.assertEqual(len(found), 1, found)
        self.assertRegex(found[0], f"^{fragments.link_path(A2)}: the merge [0-9a-f]{{12}} changes or drops it, which "
                                   "its parents have alike")

    def test_the_merge_of_the_cutover(self) -> None:
        legacy = Repository(self.temp / "other")
        legacy.git("checkout", "-q", "-b", "cutover")
        self.split(legacy)
        legacy.git("checkout", "-q", "main")
        legacy.git("merge", "-q", "--no-ff", "--no-edit", "cutover")
        self.assertEqual(fragments.check(fragments.Revision("HEAD", legacy.root),
                                         fragments.Revision("HEAD^", legacy.root)), [])


class ReplayIndex(Untouched):
    """convert --reverse reads and indexes main's legacy rows once, by id and by uri, however many the changes."""

    def test_each_line_is_read_once(self) -> None:
        repo = self.repo
        rows = [{"subject": [{"type": "generic", "uri": f"../roadmap/Algebra/p{number:03}.md"}],
                 "id": f"af_{number:024x}"} for number in range(200)]
        for number in range(200):
            repo.write(f"graph/roadmap/Algebra/p{number:03}.md", "# Page\n")
        repo.write("graph/links/Algebra.jsonl", "".join(legacy_line(row) + "\n" for row in [ROW_2, ROW_1, *rows]))
        repo.commit("two hundred rows")
        main = self.split()
        repo.git("checkout", "-q", "-b", "after")
        for row in rows[::20]:
            fragments.write_link({**row, "extensions": {"after": True}}, repo.root)
        repo.commit("ten rows changed")
        repo.git("checkout", "-q", "main")
        self.roll_back()
        with mock.patch.object(fragments, "_uri_key", wraps=fragments._uri_key) as uri_key:
            done = fragments.convert(main, "after", reverse=True, root=repo.root)
        self.assertEqual(len(done), 10)
        self.assertLessEqual(uri_key.call_count, len(rows) + 4 + 10)
        self.assertEqual(fragments.rows_by_id(fragments.read_links(repo.tree()))[rows[20]["id"]]["extensions"],
                         {"after": True})



class History(Untouched):
    """check --base checks each merge commit since the base on its own, not only the commit checked: one in the fragment
    layout with its parents takes each file from one of them; one with a parent in the legacy layout holds what convert
    writes, that parent's change since the merge base replayed onto the other, read from the legacy files and compared
    by blob id; and a history the clone lacks refuses, exit 2."""

    def setUp(self) -> None:
        super().setUp()
        for name in ("card_moves.py", "graph_folder.py"):  # what check --base imports
            shutil.copy(HERE / name, self.repo.root / "scripts/graph" / name)
        self.base = self.repo.commit("the card move ledger's reader")

    FIX = ("Run convert in a checkout of the merge (`python3 -I scripts/graph/fragments.py convert`, then "
           "`git add -A`) and amend it (`git commit --amend`)")

    def since(self, base: str, head: str = "HEAD") -> list[str]:
        return fragments.check(fragments.Revision(head, self.repo.root), fragments.Revision(base, self.repo.root))

    def unconverted(self, merge: str, branch: str, main: str, differ: str) -> str:
        """The problem of the merge *merge* of *branch* into *main* that is not what convert writes."""
        return (f"graph: the merge {merge[:12]} of {branch[:12]}, a branch in the legacy layout, is not what convert "
                f"writes, the branch's change since {self.base[:12]} replayed onto {main[:12]}: {differ}. {self.FIX}")

    def branch(self, name: str, change, start: str | None = None) -> str:
        """The branch *name* from *start* (main's tip), with *change* committed; main checked out again."""
        self.repo.git("checkout", "-q", "-b", name, *([start] if start else []))
        change()
        commit = self.repo.commit(name)
        self.repo.git("checkout", "-q", "main")
        return commit

    def legacy_branch(self, name: str, path: str, text: str | None) -> str:
        """A branch made before the cutover that rewrites, or with None deletes, the legacy file *path*."""
        def change():
            if text is None:
                self.repo.git("rm", "-q", path)
            else:
                self.repo.write(path, text)
        return self.branch(name, change, self.base)

    def convert_and_amend(self) -> None:
        """The fix a problem names: convert in a checkout of the merge, then the merge amended."""
        result = self.repo.run("convert")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.repo.git("add", "-A")
        self.repo.git("commit", "-q", "--amend", "--no-edit")

    def test_a_bad_merge_with_a_commit_after_it(self) -> None:
        repo = self.repo
        main = self.split()
        edition = ENTRY_A.replace("alpha2020", "alpha2021")
        self.branch("edition", lambda: (fragments.remove_reference("alpha2020", repo.root),
                                        fragments.write_reference("alpha2021", edition, repo.root)))
        fragments.write_reference("alpha2020", ENTRY_A.replace("title = {", "title = {Revised: "), repo.root)
        before = repo.commit("retitle the 2020 edition")
        self.assertEqual(self.merge("--no-edit", "edition").returncode, 0)
        merge = repo.git("rev-parse", "HEAD").strip()
        repo.write("graph/roadmap/Algebra/one.md", "# One, edited\n")
        repo.commit("an unrelated page")
        found = self.since(before)
        self.assertEqual(found, [f"graph/references/alpha2021.bib: the merge {merge[:12]} changes it, which one of its "
                                 "parents alone has: git's rename detection carried a change of another file onto it, "
                                 "or the merge commit makes the change itself; that change belongs in a commit of its "
                                 "own"])
        # A disjoint merge, and a commit after it, pass; so does the range from before the split.
        repo.git("reset", "-q", "--hard", main)
        self.branch("other", lambda: fragments.write_placement("WantedExt/Algebra/Baz",
                                                               {"to": "Algebra/rings", "title": "Baz"}, repo.root))
        fragments.write_link({**ROW_3, "extensions": {"main": True}}, repo.root)
        before = repo.commit("a row")
        self.assertEqual(self.merge("--no-edit", "other").returncode, 0)
        repo.write("graph/roadmap/Algebra/one.md", "# One, edited\n")
        repo.commit("an unrelated page")
        self.assertEqual(self.since(before), [])
        self.assertEqual(self.since(self.base), [])

    def test_a_committed_merge_of_a_branch_that_deleted_the_bibliography(self) -> None:
        repo = self.repo
        branch = self.legacy_branch("branch", "docs/references.bib", None)
        main = self.split()
        self.assertEqual(self.merge("--no-edit", "branch", renames=False).returncode, 0)  # delete/delete: no conflict
        merge = repo.git("rev-parse", "HEAD").strip()
        self.assertEqual(sorted(fragments.read_references(repo.tree())), ["Beta-1", "alpha2020"])
        problem = self.unconverted(merge, branch, main, "2 differ, the first the entry Beta-1, the entry alpha2020")
        self.assertEqual(self.since(main), [problem])
        result = repo.run("check", "--rev", "HEAD", "--base", main)
        self.assertEqual((result.returncode, result.stdout), (1, problem + "\n"), result.stderr)
        # A commit after it does not hide it.
        repo.write("graph/roadmap/Algebra/one.md", "# One, edited\n")
        repo.commit("an unrelated page")
        self.assertEqual(self.since(main), [problem])
        # The fix the problem names: convert, and the merge amended.
        repo.git("reset", "-q", "--hard", merge)
        self.convert_and_amend()
        self.assertEqual(fragments.read_references(repo.tree()), {})
        self.assertEqual(self.since(main), [])
        self.assertEqual(repo.run("check", "--rev", "HEAD", "--base", main).returncode, 0)

    def test_a_legacy_file_left_behind_and_an_extra_entity(self) -> None:
        repo = self.repo
        gamma = "@misc{gamma,\n  url = {https://example.org/g},\n}"
        branch = self.legacy_branch("branch", "docs/references.bib", BIB + "\n" + gamma + "\n")
        main = self.split()
        self.assertEqual(self.merge("--no-commit", "branch", renames=False).returncode, 1)  # modify/delete
        repo.git("add", "docs/references.bib")  # kept as the branch has it, gamma not replayed
        fragments.write_placement("WantedExt/Algebra/Extra", {"to": "Algebra/rings", "title": "Extra"}, repo.root)
        merge = repo.commit("merge the branch, kept")
        repo.git("rm", "-q", "docs/references.bib")
        repo.commit("the legacy file deleted after it")
        self.assertEqual(self.since(main), [self.unconverted(
            merge, branch, main, "3 differ, the first docs/references.bib, a file of the legacy layout, the entry "
            "gamma, the placement WantedExt/Algebra/Extra")])

    def test_a_change_main_made_too(self) -> None:
        repo = self.repo
        branch = self.legacy_branch("branch", "graph/links/Topology.jsonl",
                                    legacy_line({**ROW_3, "extensions": {"branch": True}}) + "\n")
        main = self.split()
        fragments.write_link({**ROW_3, "extensions": {"main": True}}, repo.root)
        repo.commit("main changes the row too")
        self.assertEqual(self.merge("--no-commit", "branch", renames=False).returncode, 1)
        self.assertEqual(repo.run("convert").returncode, 1)  # convert refuses: the row both sides change
        repo.git("rm", "-q", "--cached", "graph/links/Topology.jsonl")
        (repo.root / "graph/links/Topology.jsonl").unlink()
        merge = repo.commit("merge the branch, main's row kept")
        self.assertEqual(self.since(main), [
            f"graph: the merge {merge[:12]} of {branch[:12]}, a branch in the legacy layout, cannot be what convert "
            f"writes: since {self.base[:12]}, main changed 1 entities that the branch changed too, otherwise, which "
            f"convert does not replay, the first the row {A3}; undo the branch's change of each before the merge, and "
            "make it again after it"])

    def test_a_change_of_type_alone(self) -> None:
        """A branch that changes a value from true to 1: a change, as convert replays it (same), which the merge holds
        or the check refuses it."""
        repo = self.repo
        repo.write("graph/links/Topology.jsonl", legacy_line({**ROW_3, "extensions": {"flag": True}}) + "\n")
        self.base = repo.commit("a flag")
        branch = self.legacy_branch("branch", "graph/links/Topology.jsonl",
                                    legacy_line({**ROW_3, "extensions": {"flag": 1}}) + "\n")
        main = self.split()
        self.assertEqual(self.merge("--no-commit", "branch", renames=False).returncode, 1)
        repo.git("rm", "-q", "--cached", "graph/links/Topology.jsonl")
        (repo.root / "graph/links/Topology.jsonl").unlink()
        merge = repo.commit("merge the branch, the row kept as main has it")
        self.assertEqual(json.loads((repo.root / fragments.link_path(A3)).read_text())["extensions"], {"flag": True})
        self.assertEqual(self.since(main), [self.unconverted(merge, branch, main, f"1 differ, the first the row {A3}")])
        fragments.write_link({**ROW_3, "extensions": {"flag": 1}}, repo.root)  # what convert writes
        repo.git("add", "-A")
        repo.git("commit", "-q", "--amend", "--no-edit")
        self.assertEqual(self.since(main), [])

    def test_the_cutover_s_landing(self) -> None:
        """The cutover lands as a merge of the split branch into main in the legacy layout: with main where the split
        was made, it replays nothing; with main moved on, main's change since is replayed onto the split."""
        repo = self.repo
        split = self.branch("cutover", lambda: fragments.split(repo.root))
        repo.git("merge", "-q", "--no-ff", "--no-edit", "cutover")
        self.assertEqual(self.since(self.base), [])
        repo.git("reset", "-q", "--hard", self.base)
        repo.write("graph/links/Topology.jsonl", legacy_line({**ROW_3, "extensions": {"moved": True}}) + "\n")
        moved = repo.commit("main moves on")
        self.assertEqual(self.merge("--no-commit", "cutover", renames=False).returncode, 1)
        repo.git("rm", "-q", "--cached", "graph/links/Topology.jsonl")  # the split's side, main's change lost
        (repo.root / "graph/links/Topology.jsonl").unlink()
        merge = repo.commit("land the cutover")
        self.assertEqual(self.since(moved), [self.unconverted(merge, moved, split,
                                                              f"1 differ, the first the row {A3}")])
        self.convert_and_amend()
        self.assertEqual(fragments.rows_by_id(fragments.read_links(repo.tree()))[A3]["extensions"], {"moved": True})
        self.assertEqual(self.since(moved), [])

    def test_merges_no_rule_checks(self) -> None:
        repo = self.repo
        main = self.split()
        # An octopus merge.
        for name, row in (("one", ROW_1), ("two", ROW_2)):
            self.branch(name, lambda row=row: fragments.write_link({**row, "extensions": {"x": 1}}, repo.root))
        repo.git("merge", "-q", "--no-ff", "--no-edit", "one", "two")
        octopus = repo.git("rev-parse", "HEAD").strip()
        self.assertEqual(self.since(main), [f"graph: the merge {octopus[:12]} has 3 parents, an octopus merge, whose "
                                            "data no rule here checks: merge one branch at a time"])
        # A branch made before the cutover whose merge base with main is not one: two branches crossed.
        repo.git("reset", "-q", "--hard", self.base)
        first = self.legacy_branch("first", "graph/roadmap/Algebra/one.md", "# One, first\n")
        second = self.legacy_branch("second", "graph/roadmap/Algebra/two.md", "# Two, second\n")
        repo.git("checkout", "-q", "-b", "crossed", first)
        repo.git("merge", "-q", "--no-edit", second)
        repo.git("checkout", "-q", "main")
        repo.git("merge", "-q", "--no-edit", second, first)
        main = self.split()
        self.assertEqual(self.merge("--no-edit", "crossed", renames=False).returncode, 0)
        crossed = repo.git("rev-parse", "HEAD").strip()
        self.assertEqual(self.since(main), [
            f"graph: the merge {crossed[:12]} of {repo.git('rev-parse', 'crossed').strip()[:12]}, a branch in the "
            "legacy layout, cannot be checked: its parents have 2 merge bases, and only a replay of the branch from "
            "one can be"])

    def test_a_branch_that_changed_no_data(self) -> None:
        """A branch made before the cutover that changed no data file: its legacy files are the merge base's, blob for
        blob, so that its replay is empty and none of them is read; a change the merge makes itself is refused."""
        repo = self.repo
        branch = self.legacy_branch("pages", "graph/roadmap/Algebra/one.md", "# One, edited\n")
        main = self.split()
        self.assertEqual(self.merge("--no-edit", "pages", renames=False).returncode, 0)
        with mock.patch.object(fragments, "_data", side_effect=AssertionError("a legacy file read")):
            self.assertEqual(self.since(main), [])
        fragments.write_link({**ROW_2, "extensions": {"merge": True}}, repo.root)
        repo.git("add", "-A")
        repo.git("commit", "-q", "--amend", "--no-edit")
        merge = repo.git("rev-parse", "HEAD").strip()
        self.assertEqual(self.since(main), [self.unconverted(merge, branch, main, f"1 differ, the first the row {A2}")])

    def test_a_branch_s_history_before_it_was_brought_up_to_date(self) -> None:
        """A merge in the legacy layout, of main into a branch made before the cutover, is not checked; the merge that
        brings the branch up to date, converted, passes."""
        repo = self.repo
        self.legacy_branch("branch", "graph/links/Topology.jsonl",
                           legacy_line({**ROW_3, "extensions": {"branch": True}}) + "\n")
        repo.write("graph/roadmap/Algebra/one.md", "# One, edited\n")
        older = repo.commit("main, before the cutover")
        repo.git("checkout", "-q", "branch")
        repo.git("merge", "-q", "--no-edit", older)
        repo.git("checkout", "-q", "main")
        main = self.split()
        self.assertEqual(self.merge("--no-commit", "branch", renames=False).returncode, 1)
        self.assertEqual(repo.run("convert").returncode, 0)
        repo.git("add", "-A")
        repo.commit("merge the branch, converted")
        self.assertEqual(self.since(main), [])



class MissingHistory(Untouched):
    """check --base reads the history from the commit checked to the base, and the legacy files of a merge's branch and
    merge base, from Git's objects, and fetches none: a shallow clone whose history stops on the way, or a partial
    clone that lacks an object it reads, refuses with exit 2 and says what to fetch; check --missing lists the objects,
    which fetched at once let it run."""

    def setUp(self) -> None:
        super().setUp()
        repo = self.repo
        for name in ("card_moves.py", "graph_folder.py"):  # what check --base imports
            shutil.copy(HERE / name, repo.root / "scripts/graph" / name)
        self.base = repo.commit("the card move ledger's reader")
        repo.git("checkout", "-q", "-b", "branch")
        repo.git("rm", "-q", "docs/references.bib")
        self.branch = repo.commit("a branch made before the cutover")
        repo.git("checkout", "-q", "main")
        self.main = self.split()
        self.assertEqual(self.merge("--no-commit", "branch", renames=False).returncode, 0)
        self.assertEqual(repo.run("convert").returncode, 0)
        repo.git("add", "-A")
        self.head = repo.commit("merge the branch, converted")
        repo.git("config", "uploadpack.allowFilter", "true")
        repo.git("config", "uploadpack.allowAnySHA1InWant", "true")

    def clone(self, *options: str) -> Path:
        clone = self.temp / "clone"
        subprocess.run(["git", "clone", "-q", *options, f"file://{self.repo.root}", str(clone)], check=True,
                       env=clone_env())
        return clone

    def check(self, clone: Path, *options: str) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, "-I", str(clone / "scripts/graph/fragments.py"), "check", "--rev",
                               "HEAD", "--base", self.main, *options], capture_output=True, text=True,
                              env={**os.environ, **GIT_ENV})

    def lacks(self, clone: Path, oids) -> list[str]:
        found = subprocess.run(["git", "-C", str(clone), "cat-file", "--batch-check"], input="".join(
            f"{oid}\n" for oid in oids), capture_output=True, text=True, env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})
        return [line.split()[0] for line in found.stdout.splitlines() if line.endswith(" missing")]

    def fetch(self, clone: Path, oids: str) -> None:
        subprocess.run(["git", "-C", str(clone), "-c", "fetch.negotiationAlgorithm=noop", "fetch", "-q", "--no-tags",
                        "--no-write-fetch-head", "--filter=blob:none", "--stdin", "origin"], input=oids, check=True,
                       capture_output=True, text=True, env={**os.environ, **GIT_ENV})

    def test_a_shallow_clone(self) -> None:
        clone = self.clone("--depth=1")
        subprocess.run(["git", "-C", str(clone), "fetch", "-q", "--depth=1", "origin", self.main], check=True,
                       env={**os.environ, **GIT_ENV})
        for options in ((), ("--missing",)):
            with self.subTest(options=options):
                result = self.check(clone, *options)
                self.assertEqual((result.returncode, result.stdout), (2, ""))
                self.assertIn(f"error: this clone is shallow: its history stops at {self.head[:12]}, on the way from "
                              f"{self.head[:12]} down to {self.main[:12]}: fetch the rest (`git fetch --unshallow`",
                              result.stderr)
        subprocess.run(["git", "-C", str(clone), "fetch", "-q", "--unshallow"], check=True,
                       env={**os.environ, **GIT_ENV})
        result = self.check(clone)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_partial_clone(self) -> None:
        clone = self.clone("--filter=blob:none")  # the checkout fetched HEAD's blobs, and no older commit's
        legacy = sorted({line.split()[2] for commit in (self.base, self.branch) for line in self.repo.git(
            "ls-tree", commit, "--", "graph/links/", "scripts/taxonomy.json", "docs/references.bib").splitlines()
            if line.endswith((".jsonl", "scripts/taxonomy.json", "docs/references.bib"))})
        self.assertEqual(self.lacks(clone, legacy), legacy)
        result = self.check(clone)
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn(f"error: this clone lacks {len(legacy)} of the objects the check of the merge {self.head[:12]} "
                      "reads, the legacy files of its branch and of their merge base, the first ", result.stderr)
        self.assertEqual(self.lacks(clone, legacy), legacy)  # and fetched none
        listed = self.check(clone, "--missing")
        self.assertEqual((listed.returncode, sorted(listed.stdout.splitlines())), (0, legacy), listed.stderr)
        self.fetch(clone, listed.stdout)
        self.assertEqual(self.check(clone, "--missing").stdout, "")
        result = self.check(clone)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_clone_of_the_commits_alone(self) -> None:
        """A clone of the history's commits alone, whose checkout fetched HEAD's trees: check --missing names first, and
        apart from any file, the root trees of the commits whose files the check compares, the base's, then the
        merges' and their parents', then the merge base's, and then the files. Fetched in one request a round, each
        round brings all it names, and the check stops, exit 2, until it has them all."""
        clone = self.clone("--filter=tree:0", "--no-checkout")
        for arguments in (("sparse-checkout", "set", "--no-cone", "/scripts/"), ("checkout", "-q", "main")):
            subprocess.run(["git", "-C", str(clone), *arguments], check=True,
                           env={**os.environ, **GIT_ENV, "GIT_NO_LAZY_FETCH": "0"})
        repo = self.repo
        tree = {name: repo.git("rev-parse", f"{commit}^{{tree}}").strip() for name, commit in (
            ("head", self.head), ("main", self.main), ("branch", self.branch), ("base", self.base))}
        self.assertEqual(self.lacks(clone, tree.values()), [tree["main"], tree["branch"], tree["base"]])
        # HEAD's data files, which this checkout leaves out: all but the ledger's.
        data = {line.split()[2] for line in repo.git("ls-tree", "-r", "HEAD", "--", "graph/links", "graph/taxonomy",
                                                     "graph/taxonomy.json", "graph/references").splitlines()}
        legacy = {line.split()[2] for commit in (self.base, self.branch) for line in repo.git(
            "ls-tree", commit, "--", "graph/links/", "scripts/taxonomy.json", "docs/references.bib").splitlines()
            if line.endswith((".jsonl", "scripts/taxonomy.json", "docs/references.bib"))}
        self.assertTrue(data & {line.split()[2] for line in repo.git("ls-tree", "-r", self.branch).splitlines()})
        for number, wanted in enumerate(({tree["main"]}, {tree["branch"]}, {tree["base"]}, data | legacy), 1):
            with self.subTest(round=number):
                self.assertEqual(self.check(clone).returncode, 2)
                listed = self.check(clone, "--missing")
                self.assertEqual((listed.returncode, listed.stderr), (0, ""))
                self.assertEqual(sorted(listed.stdout.splitlines()), sorted(wanted))
                self.fetch(clone, listed.stdout)
        self.assertEqual(self.check(clone, "--missing").stdout, "")
        result = self.check(clone)
        self.assertEqual((result.returncode, result.stdout), (0, ""), result.stderr)
        # With HEAD's files there and the base's, but not the trees of a merge's parent, then not the merge base's, the
        # check says which it lacks.
        other = self.temp / "other"
        subprocess.run(["git", "clone", "-q", "--filter=tree:0", "--no-checkout", f"file://{repo.root}", str(other)],
                       check=True, env={**os.environ, **GIT_ENV})
        self.fetch(other, f"{tree['head']}\n{tree['main']}\n")
        self.fetch(other, "".join(f"{line.split()[2]}\n" for line in repo.git("ls-tree", "-r", "HEAD").splitlines()))
        checked = fragments.Revision(self.head, other), fragments.Revision(self.main, other)
        with self.assertRaisesRegex(fragments.MissingObjects, "^" + re.escape(
                f"this clone lacks 1 of the trees of the merges since {self.main[:12]} and of their parents, the first "
                f"{tree['branch']}, and nothing here fetches one: fetch them first, as `fragments.py check --missing` "
                "lists them") + "$"):
            fragments.check(*checked)
        self.fetch(other, f"{tree['branch']}\n")
        with self.assertRaisesRegex(fragments.MissingObjects, "^" + re.escape(
                f"this clone lacks the tree {tree['base']} of {self.base[:12]}, the merge base of the parents of the "
                f"merge {self.head[:12]}, and nothing here fetches it: fetch it first, as `fragments.py check "
                "--missing` lists it") + "$"):
            fragments.check(*checked)

    def test_missing_checks_nothing(self) -> None:
        repo = self.repo
        repo.write(fragments.link_path(A1), "not a row\n")
        repo.commit("a row that is no JSON")
        for options in (("--missing",), ("--missing", "--rev", "HEAD")):
            result = repo.run("check", "--base", self.main, *options)
            self.assertEqual((result.returncode, result.stdout), (0, ""), result.stderr)
        self.assertEqual(repo.run("check", "--base", self.main).returncode, 1)
        self.assertEqual(repo.run("check", "--fix", "--missing").returncode, 2)

    def test_the_base_s_pages_are_read_from_its_trees(self) -> None:
        """Whether a row's new page was one at the base is read from the base's trees, which a partial clone has
        whole, and not from the page's blob, which it may lack."""
        repo = self.repo
        repo.write("graph/roadmap/Algebra/four.md", "# Four\n")
        base = repo.commit("a page with no row")
        repo.git("rm", "-q", "graph/roadmap/Algebra/one.md")
        repo.write("graph/roadmap/Algebra/four.md", "# Four, now the first's\n")
        fragments.write_link({**ROW_1, "subject": [{"type": "generic", "uri": "../roadmap/Algebra/four.md"}]},
                             repo.root)
        repo.commit("the first row moves to it, with no record in the ledger")
        clone = self.clone("--filter=blob:none")
        page = repo.git("rev-parse", f"{base}:graph/roadmap/Algebra/four.md").strip()
        self.assertEqual(self.lacks(clone, [page]), [page])
        self.fetch(clone, repo.git("rev-parse", f"{base}:{fragments.link_path(A1)}"))  # the base's row, which it reads
        found = fragments.check(fragments.Revision("HEAD", clone), fragments.Revision(base, clone))
        self.assertIn(f"{fragments.link_path(A1)}: its page changed from graph/roadmap/Algebra/one.md to "
                      "graph/roadmap/Algebra/four.md, but graph/roadmap/Algebra/one.md is still a page or "
                      "graph/roadmap/Algebra/four.md was one already", "\n".join(found))
        self.assertEqual(self.lacks(clone, [page]), [page])


class MergeLeftAsItWas(Untouched):
    """convert writes or removes a file only as Git's own merge of the two sides left it, in Git's index and on disk,
    or as convert itself writes it: a change of the checkout's own to a file in a conflict, or one in Git's index,
    refuses before anything is written, in both directions, while the merge is under way and once it is committed.
    Conflicts and merges as Git left them still convert, its rename detection's among them."""

    def branch(self, change) -> str:
        """The legacy base, after a branch from it that makes *change*, and main split."""
        repo, base = self.repo, self.repo.git("rev-parse", "HEAD").strip()
        repo.git("checkout", "-q", "-b", "branch")
        change()
        repo.commit("branch")
        repo.git("checkout", "-q", "main")
        self.split()
        return base

    def deleting_a2(self) -> str:
        """The legacy base of a branch that deletes the row of A2, merged into main after the split, its file in the
        legacy layout in conflict."""
        base = self.branch(lambda: self.repo.write("graph/links/Algebra.jsonl", legacy_line(ROW_1) + "\n"))
        self.assertEqual(self.merge("--no-commit", "branch", renames=False).returncode, 1)  # modify/delete
        return base

    def test_a_note_in_the_file_a_conflict_left(self) -> None:
        repo = self.repo
        base = self.deleting_a2()
        path = repo.root / "graph/links/Algebra.jsonl"
        left = path.read_bytes()
        path.write_bytes(left + b"A note of mine.\n")
        before = self.state()
        with self.assertRaisesRegex(fragments.LayoutError, "graph/links/Algebra.jsonl has a change of its own"):
            fragments.convert(base, root=repo.root)
        self.assertEqual(self.state(), before)
        path.write_bytes(left)  # as Git's merge left it, it converts
        self.assertEqual(fragments.convert(base, root=repo.root), [f"removed the row {A2}"])
        self.assertFalse(path.exists())
        after = self.state()  # and run again, before git add, it changes nothing
        self.assertEqual(fragments.convert(base, root=repo.root), [f"removed the row {A2}"])
        self.assertEqual(self.state(), after)

    def test_a_staged_edit_of_a_row_the_branch_deletes(self) -> None:
        repo = self.repo
        base = self.deleting_a2()
        fragments.write_link({**ROW_2, "extensions": {"mine": True}}, repo.root)
        repo.git("add", fragments.link_path(A2))
        before = self.state()
        with self.assertRaisesRegex(fragments.LayoutError, f"{fragments.link_path(A2)} has a change in Git's index"):
            fragments.convert(base, root=repo.root)
        self.assertEqual(self.state(), before)

    def test_once_committed_a_conflict_resolved_by_hand(self) -> None:
        repo = self.repo
        base = self.deleting_a2()
        path = repo.root / "graph/links/Algebra.jsonl"
        left = path.read_bytes()
        path.write_bytes(left + b"A note of mine.\n")
        repo.commit("the merge, its conflict resolved by hand")
        before = self.state()
        with self.assertRaisesRegex(fragments.LayoutError, "graph/links/Algebra.jsonl has a change in Git's index"):
            fragments.convert(base, root=repo.root)
        self.assertEqual(self.state(), before)
        path.write_bytes(left)  # the merge committed with the file Git left, it converts
        repo.git("commit", "-q", "--amend", "-a", "--no-edit")
        self.assertEqual(fragments.convert(base, root=repo.root), [f"removed the row {A2}"])

    def test_in_reverse_a_note_in_the_file_a_conflict_left(self) -> None:
        repo = self.repo
        main = self.split()
        repo.git("checkout", "-q", "-b", "after")
        fragments.write_link({**ROW_2, "extensions": {"z": 3}}, repo.root)
        repo.commit("after")
        repo.git("checkout", "-q", "main")
        self.roll_back()
        self.assertEqual(self.merge("--no-commit", "after", renames=False).returncode, 1)  # modify/delete
        path = repo.root / fragments.link_path(A2)
        left = path.read_bytes()
        path.write_bytes(left + b"A note of mine.\n")
        before = self.state()
        result = repo.run("convert", "--reverse", "--base", main)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"{fragments.link_path(A2)} has a change of its own", result.stderr)
        self.assertEqual(self.state(), before)
        path.write_bytes(left)
        result = repo.run("convert", "--reverse", "--base", main)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(fragments.rows_by_id(fragments.read_links(repo.tree()))[A2]["extensions"], {"z": 3})

    def test_once_committed_in_reverse_a_conflict_resolved_by_hand(self) -> None:
        repo = self.repo
        main = self.split()
        repo.git("checkout", "-q", "-b", "after")
        fragments.write_link({**ROW_2, "extensions": {"z": 3}}, repo.root)
        repo.commit("after")
        repo.git("checkout", "-q", "main")
        self.roll_back()
        self.assertEqual(self.merge("--no-commit", "after", renames=False).returncode, 1)  # modify/delete
        path = repo.root / fragments.link_path(A2)
        path.write_bytes(path.read_bytes() + b"A note of mine.\n")
        repo.commit("the merge, its conflict resolved by hand")
        before = self.state()
        result = repo.run("convert", "--reverse", "--base", main)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"{fragments.link_path(A2)} has a change in Git's index", result.stderr)
        self.assertEqual(self.state(), before)

    def test_in_reverse_a_staged_edit_of_a_legacy_file(self) -> None:
        repo = self.repo
        main = self.split()
        repo.git("checkout", "-q", "-b", "after")
        fragments.remove_link(A2, repo.root)
        repo.commit("after")
        repo.git("checkout", "-q", "main")
        self.roll_back()
        self.assertEqual(self.merge("--no-commit", "after", renames=False).returncode, 0)
        path = "graph/links/Algebra.jsonl"
        repo.write(path, (repo.root / path).read_text() + "A note of mine.\n")
        repo.git("add", path)
        before = self.state()
        result = repo.run("convert", "--reverse", "--base", main)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"{path} has a change in Git's index", result.stderr)
        self.assertEqual(self.state(), before)

    def test_the_output_of_a_conflict_git_s_rename_detection_made(self) -> None:
        """A bibliography of one entry reads, to git's rename detection, as that entry's file: the branch's edit of the
        entry's first line meets there the header line's deletion, a conflict whose output names the sides as git
        merge does, not as git merge-tree, in each style of merge.conflictStyle."""
        repo = self.repo
        repo.write("docs/references.bib", f"{fragments.BIB_HEADER}\n\n{ENTRY_A}\n")
        repo.commit("one entry")
        book = ENTRY_A.replace("@article", "@book")
        base = self.branch(lambda: repo.write("docs/references.bib", f"{fragments.BIB_HEADER}\n\n{book}\n"))
        for style in ("merge", "diff3", "zdiff3"):
            with self.subTest(style=style):
                repo.git("reset", "-q", "--hard")
                repo.git("config", "merge.conflictStyle", style)
                self.assertEqual(self.merge("--no-commit", "branch").returncode, 1)
                self.assertIn("<<<<<<< HEAD", (repo.root / "graph/references/alpha2020.bib").read_text())
                result = repo.run("convert", "--base", base)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout.strip(), "wrote the entry alpha2020")
                self.assertEqual(fragments.read_references(repo.tree()), {"alpha2020": book})

    def test_an_edit_git_s_rename_detection_carried_onto_another_entry(self) -> None:
        """The branch's new entry, after the one entry of its bibliography, lands in that entry's file, which the
        branch did not change: convert puts the file back as main has it."""
        repo = self.repo
        repo.write("docs/references.bib", f"{fragments.BIB_HEADER}\n\n{ENTRY_A}\n")
        repo.commit("one entry")
        gamma = "@misc{gamma,\n  url = {https://example.org/g},\n}"
        base = self.branch(lambda: repo.write("docs/references.bib",
                                              f"{fragments.BIB_HEADER}\n\n{ENTRY_A}\n\n{gamma}\n"))
        self.assertEqual(self.merge("--no-commit", "branch").returncode, 0)
        self.assertIn("gamma", (repo.root / "graph/references/alpha2020.bib").read_text())
        result = repo.run("convert", "--base", base)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.splitlines(), [
            "wrote the entry gamma", "put the entry alpha2020 back as main has it, which Git's merge changed"])
        self.assertEqual(fragments.read_references(repo.tree()), {"alpha2020": ENTRY_A, "gamma": gamma})
        self.assertEqual(repo.run("check").returncode, 0)


class JsonTypes(Untouched):
    """A value's JSON type is part of it: a branch that changes a nested true to 1, 1 to true, false to 0 or 0 to false
    is replayed with the new type, in both directions, and check reports a merge under way whose checkout holds the old
    one."""

    OLD = {"org.autoform": {"flags": {"a": True, "b": 1, "c": False, "d": 0}}}
    NEW = {"org.autoform": {"flags": {"a": 1, "b": True, "c": 0, "d": False}}}

    def setUp(self) -> None:
        super().setUp()
        self.repo.write("graph/links/Topology.jsonl", legacy_line({**ROW_3, "extensions": self.OLD}) + "\n")
        self.base = self.repo.commit("the old types")

    def merged(self) -> None:
        """A branch from the base in the legacy layout that gives A3's row the new types, merged into main split."""
        repo = self.repo
        repo.git("checkout", "-q", "-b", "branch")
        repo.write("graph/links/Topology.jsonl", legacy_line({**ROW_3, "extensions": self.NEW}) + "\n")
        repo.commit("the new types")
        repo.git("checkout", "-q", "main")
        self.split()
        self.assertEqual(self.merge("--no-commit", "branch", renames=False).returncode, 1)  # modify/delete

    def test_replayed_with_the_new_types(self) -> None:
        self.merged()
        self.assertEqual(fragments.convert(self.base, root=self.repo.root), [f"wrote the row {A3}"])
        row = fragments.strict_loads((self.repo.root / fragments.link_path(A3)).read_bytes())
        self.assertTrue(fragments.same(row["extensions"], self.NEW), row)

    def test_replayed_with_the_new_types_in_reverse(self) -> None:
        repo = self.repo
        main = self.split()
        repo.git("checkout", "-q", "-b", "after")
        fragments.write_link({**ROW_3, "extensions": self.NEW}, repo.root)
        repo.commit("the new types")
        repo.git("checkout", "-q", "main")
        self.roll_back()
        result = repo.run("convert", "--reverse", "--base", main, "--head", "after")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout.strip(), f"wrote the row {A3}")
        row = fragments.strict_loads((repo.root / "graph/links/Topology.jsonl").read_text())
        self.assertTrue(fragments.same(row["extensions"], self.NEW), row)

    def test_check_reports_a_checkout_that_holds_the_old_types(self) -> None:
        self.merged()
        self.repo.git("rm", "-q", "graph/links/Topology.jsonl")  # the conflict resolved with main's row as it was
        found = "\n".join(fragments.check(self.repo.tree()))
        self.assertIn(f"is not that branch replayed onto main (1 entities differ, the first the row {A3})", found)


class CombinedOutput(Untouched):
    """convert checks the data as its plan would leave it before it writes anything: the branch's key and main's that
    differ only in case, at a file or at a folder on the way to one, are a conflict, and any other problem of the data
    combined refuses; a replay of the data alone writes rows whose pages come separately."""

    def setUp(self) -> None:
        super().setUp()
        self.base = self.repo.git("rev-parse", "HEAD").strip()

    def branched(self, change) -> None:
        """A branch from the legacy base that makes *change*, and main split."""
        repo = self.repo
        repo.git("checkout", "-q", "-b", "branch")
        change()
        repo.commit("branch")
        repo.git("checkout", "-q", "main")
        self.split()

    def refused(self, why: str) -> None:
        """Main, merged with the branch, after main's own commit: convert refuses for *why*, writing nothing."""
        repo = self.repo
        self.assertEqual(fragments.check(repo.tree()), [])  # main alone is fine
        self.assertEqual(self.merge("--no-commit", "branch", renames=False).returncode, 1)
        before = self.state()
        with self.assertRaisesRegex(fragments.LayoutError, why):
            fragments.convert(self.base, root=repo.root)
        self.assertEqual(self.state(), before)

    def placing(self, module: str) -> None:
        """A branch that places *module* in scripts/taxonomy.json, and main split."""
        place = f'  "{module}": {{"to": "Algebra/rings", "title": "Delta"}},\n  "MathlibExt'
        self.branched(lambda: self.repo.write("scripts/taxonomy.json",
                                              CORE + PLACEMENTS.replace('  "MathlibExt', place) + EXCLUSIONS))

    def test_a_placement_whose_module_differs_only_in_case_from_main_s(self) -> None:
        self.placing("WantedExt/Algebra/Delta")
        fragments.write_placement("WantedExt/Algebra/delta", {"to": "Algebra/rings", "title": "delta"}, self.repo.root)
        self.repo.commit("main places delta")
        self.refused("the placement WantedExt/Algebra/Delta, whose path graph/taxonomy/WantedExt/Algebra/Delta.json "
                     "differs only in case from main's graph/taxonomy/WantedExt/Algebra/delta.json, which a disk that "
                     "ignores case holds as one: a conflict")

    def test_a_placement_in_a_folder_spelled_in_another_case(self) -> None:
        self.placing("MathlibExt/algebra/Delta")
        self.repo.commit("main as split")
        self.refused("the placement MathlibExt/algebra/Delta, whose path graph/taxonomy/MathlibExt/algebra differs "
                     "only in case from main's graph/taxonomy/MathlibExt/Algebra, .*: a conflict")

    def test_an_entry_whose_key_differs_only_in_case_from_main_s(self) -> None:
        repo = self.repo
        self.branched(lambda: repo.write("docs/references.bib",
                                         BIB + "\n@misc{Delta,\n  url = {https://example.org/d},\n}\n"))
        fragments.write_reference("delta", "@misc{delta,\n  url = {https://example.org/e},\n}", repo.root)
        repo.commit("main cites delta")
        self.refused("the entry Delta, whose path graph/references/Delta.bib differs only in case from main's "
                     "graph/references/delta.bib, .*: a conflict")

    def test_a_row_whose_page_the_merge_does_not_bring(self) -> None:
        lost = {"subject": [{"type": "generic", "uri": "../roadmap/Topology/lost.md"}], "id": "af_" + "f8" * 12}
        self.branched(lambda: self.repo.write("graph/links/Topology.jsonl",
                                              legacy_line(ROW_3) + "\n" + legacy_line(lost) + "\n"))
        self.refused(f"{fragments.link_path(lost['id'])}: its subject names graph/roadmap/Topology/lost.md, which is "
                     "no file")

    def test_a_replay_of_the_data_alone_whose_pages_come_separately(self) -> None:
        repo = self.repo
        new = {"subject": [{"type": "generic", "uri": "../roadmap/Topology/new.md"}], "id": "af_" + "f7" * 12}

        def change() -> None:
            repo.write("graph/roadmap/Topology/new.md", "# New\n")
            repo.write("graph/links/Topology.jsonl", legacy_line(ROW_3) + "\n" + legacy_line(new) + "\n")

        self.branched(change)
        self.assertEqual(fragments.convert(self.base, "branch", root=repo.root), [f"wrote the row {new['id']}"])
        self.assertFalse((repo.root / "graph/roadmap/Topology/new.md").exists())
        self.assertEqual(fragments.rows_by_id(fragments.read_links(repo.tree()))[new["id"]], new)

    def test_a_module_moved_to_a_folder_spelled_in_another_case(self) -> None:
        repo = self.repo
        moved = PLACEMENTS.replace('"MathlibExt/Algebra/Foo"', '"MathlibExt/algebra/Foo"')
        self.branched(lambda: repo.write("scripts/taxonomy.json", CORE + moved + EXCLUSIONS))
        self.assertEqual(self.merge("--no-commit", "branch", renames=False).returncode, 1)
        self.assertEqual(sorted(fragments.convert(self.base, root=repo.root)), [
            "removed the placement MathlibExt/Algebra/Foo", "wrote the placement MathlibExt/algebra/Foo"])
        self.assertFalse((repo.root / "graph/taxonomy/MathlibExt/Algebra").exists())
        self.assertEqual(fragments.check(repo.tree()), [])


class ValuesInOtherBytes(Untouched):
    """The check of a committed merge of a branch made before the cutover decides as convert does, by value: main's file
    of an entity the branch changed that is the bytes of neither the merge base's value nor the branch's, as when main
    wrote a nested object's members in another order, is read and its value compared, types and all. The merge holds
    the bytes convert writes for the branch's value, or main's file as it is where convert leaves it; check --missing
    names such a file of main's once the legacy files it lists first are fetched."""

    RED, YELLOW, GREEN = ({"apple": colour, "pear": "green"} for colour in ("red", "yellow", "green"))

    @staticmethod
    def row(review: dict) -> dict:
        """A2's row with *review*, a nested object of its extensions."""
        return {**ROW_2, "extensions": {"review": review}}

    def start(self, base: dict, branch: dict | None) -> None:
        """A2's row with the review *base* on main in the legacy layout; a branch from it whose row has the review
        *branch*, or that deletes the row (None); and main split (the cutover)."""
        repo = self.repo
        for name in ("card_moves.py", "graph_folder.py"):  # what check --base imports
            shutil.copy(HERE / name, repo.root / "scripts/graph" / name)
        repo.write("graph/links/Algebra.jsonl", f"{legacy_line(ROW_1)}\n{legacy_line(self.row(base))}\n")
        self.base = repo.commit("a nested object")
        repo.git("checkout", "-q", "-b", "branch")
        rows = [ROW_1, *([] if branch is None else [self.row(branch)])]
        repo.write("graph/links/Algebra.jsonl", "".join(f"{legacy_line(row)}\n" for row in rows))
        self.legacy = repo.commit("the branch's change")
        repo.git("checkout", "-q", "main")
        self.cutover = self.split()

    def merging(self, review: dict) -> str:
        """Main from the cutover, its row of A2 given *review*, its members in that order, and the branch's merge into
        it under way as git leaves it; returns main's commit."""
        repo = self.repo
        repo.git("reset", "-q", "--hard", self.cutover)
        fragments.write_link(self.row(review), repo.root)
        main = repo.commit("main's own bytes")
        self.assertEqual(self.merge("--no-commit", "branch", renames=False).returncode, 1)  # modify/delete
        return main

    def converted(self, done: str = "") -> str:
        """The merge under way, converted (*done* what convert says it did) and committed."""
        result = self.repo.run("convert")
        self.assertEqual((result.returncode, result.stdout.strip()), (0, done or "nothing to replay"), result.stderr)
        self.repo.git("add", "-A")
        return self.repo.commit("the merge, converted")

    def kept(self) -> str:
        """The merge under way, committed with main's row of A2 as it is: the legacy file deleted, nothing replayed."""
        self.repo.git("rm", "-q", "graph/links/Algebra.jsonl")
        return self.repo.commit("the merge, main's row kept")

    def problems(self, base: str) -> list[str]:
        return fragments.check(fragments.Revision("HEAD", self.repo.root), fragments.Revision(base, self.repo.root))

    def differ(self, merge: str, main: str) -> str:
        return (f"graph: the merge {merge[:12]} of {self.legacy[:12]}, a branch in the legacy layout, is not what "
                f"convert writes, the branch's change since {self.base[:12]} replayed onto {main[:12]}: 1 differ, the "
                f"first the row {A2}. {History.FIX}")

    def test_main_s_nested_object_in_another_order(self) -> None:
        """The review's scenario: the branch changes one value of a nested object whose members main wrote in another
        order. convert replays the change, and the merge it makes passes check --base under way, as the commit
        checked, and under a commit after it; a merge that keeps main's row, which convert replays the change onto, is
        refused as one convert does not make."""
        repo = self.repo
        self.start(self.RED, self.YELLOW)
        main = self.merging({"pear": "green", "apple": "red"})
        result = repo.run("convert")
        self.assertEqual(result.returncode, 0, result.stderr)
        held = fragments.decode_link((repo.root / fragments.link_path(A2)).read_bytes())
        self.assertTrue(fragments.same(held, self.row(self.YELLOW)), held)
        repo.git("add", "-A")
        self.assertEqual(repo.run("check", "--base", main).returncode, 0)
        merge = repo.commit("the merge, converted")
        result = repo.run("check", "--rev", merge, "--base", main)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        repo.write("graph/roadmap/Algebra/one.md", "# One, edited\n")
        repo.commit("an unrelated page")
        self.assertEqual(self.problems(main), [])
        main = self.merging({"pear": "green", "apple": "red"})
        kept = self.kept()
        self.assertEqual(self.problems(main), [self.differ(kept, main)])

    def test_main_changed_the_value_too(self) -> None:
        """A real divergent edit, in main's own order or the base's: a conflict, which convert refuses and no merge
        passes."""
        repo = self.repo
        self.start(self.RED, self.YELLOW)
        for review in ({"pear": "green", "apple": "green"}, self.GREEN):
            with self.subTest(main=review):
                main = self.merging(review)
                result = repo.run("convert")
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(f"the row {A2}, which main changes too, otherwise", result.stderr)
                kept = self.kept()
                self.assertEqual(self.problems(main), [
                    f"graph: the merge {kept[:12]} of {self.legacy[:12]}, a branch in the legacy layout, cannot be "
                    f"what convert writes: since {self.base[:12]}, main changed 1 entities that the branch changed "
                    f"too, otherwise, which convert does not replay, the first the row {A2}; undo the branch's change "
                    "of each before the merge, and make it again after it"])

    def test_a_deletion_of_the_row(self) -> None:
        """The branch deletes the row whose nested object main wrote in another order: convert replays the deletion,
        and a merge that keeps the row is refused."""
        self.start(self.RED, None)
        main = self.merging({"pear": "green", "apple": "red"})
        self.converted(f"removed the row {A2}")
        self.assertFalse((self.repo.root / fragments.link_path(A2)).exists())
        self.assertEqual(self.problems(main), [])
        main = self.merging({"pear": "green", "apple": "red"})
        kept = self.kept()
        self.assertEqual(self.problems(main), [self.differ(kept, main)])

    def test_a_change_of_type_alone(self) -> None:
        """The branch turns a nested true into 1. Main's object in another order holds true: the merge holds 1, as
        convert writes it, and one that keeps main's true is refused. Main's object that holds 1 already, in other
        bytes than the branch's, is left as it is, by convert and by the merge. Main's object whose other member
        changed type is a conflict."""
        repo = self.repo
        self.start({"apple": True, "pear": 1}, {"apple": 1, "pear": 1})
        main = self.merging({"pear": 1, "apple": True})
        self.converted(f"wrote the row {A2}")
        apple = fragments.strict_loads((repo.root / fragments.link_path(A2)).read_bytes())["extensions"]["review"]
        self.assertIs(type(apple["apple"]), int)
        self.assertEqual(self.problems(main), [])
        main = self.merging({"pear": 1, "apple": True})
        kept = self.kept()
        self.assertEqual(self.problems(main), [self.differ(kept, main)])
        main = self.merging({"pear": 1, "apple": 1})
        own = (repo.root / fragments.link_path(A2)).read_bytes()
        self.converted()
        self.assertEqual((repo.root / fragments.link_path(A2)).read_bytes(), own)
        self.assertEqual(self.problems(main), [])
        main = self.merging({"pear": 1, "apple": 1})
        repo.git("rm", "-q", "graph/links/Algebra.jsonl")
        fragments.write_link(self.row({"apple": 1, "pear": 1}), repo.root)  # the branch's bytes, not main's file
        merge = repo.commit("the merge, the branch's bytes")
        self.assertEqual(self.problems(main), [self.differ(merge, main)])
        main = self.merging({"pear": True, "apple": True})
        self.assertEqual(repo.run("convert").returncode, 1)
        self.kept()
        self.assertIn("main changed 1 entities that the branch changed too, otherwise", "\n".join(self.problems(main)))

    def test_check_missing_names_main_s_file_once_the_legacy_files_are_there(self) -> None:
        """A partial clone that lacks main's file in its own order, which the check of the converted merge reads:
        check --missing names it only once the legacy files it lists first are fetched, then nothing, and the check
        passes. Before that the check stops, exit 2, saying what to fetch."""
        repo = self.repo
        self.start(self.RED, self.YELLOW)
        main = self.merging({"pear": "green", "apple": "red"})
        self.converted(f"wrote the row {A2}")
        repo.git("config", "uploadpack.allowFilter", "true")
        repo.git("config", "uploadpack.allowAnySHA1InWant", "true")
        clone = self.temp / "clone"
        subprocess.run(["git", "clone", "-q", "--filter=blob:none", f"file://{repo.root}", str(clone)], check=True,
                       env=clone_env())
        mains = repo.git("rev-parse", f"{main}:{fragments.link_path(A2)}").strip()
        command = [sys.executable, "-I", str(clone / "scripts/graph/fragments.py"), "check", "--rev", "HEAD", "--base",
                   self.cutover]

        def run(*options: str) -> subprocess.CompletedProcess:
            return subprocess.run([*command, *options], capture_output=True, text=True, env={**os.environ, **GIT_ENV})

        def fetch(oids: str) -> None:
            subprocess.run(["git", "-C", str(clone), "-c", "fetch.negotiationAlgorithm=noop", "fetch", "-q",
                            "--no-tags", "--no-write-fetch-head", "--filter=blob:none", "--stdin", "origin"],
                           input=oids, check=True, capture_output=True, text=True, env={**os.environ, **GIT_ENV})

        first = run("--missing")
        self.assertEqual(first.returncode, 0, first.stderr)
        self.assertNotIn(mains, first.stdout.split())
        fetch(first.stdout)
        second = run("--missing")
        self.assertEqual((second.returncode, second.stdout), (0, mains + "\n"), second.stderr)
        result = run()
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn(f"error: this clone lacks 1 of the files of commit {main[:12]} that the check reads",
                      result.stderr)
        fetch(second.stdout)
        self.assertEqual(run("--missing").stdout, "")
        result = run()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


class ModesLeftAsWritten(Untouched):
    """convert holds each file it writes or removes to the mode Git's index holds for it, and checks the data with each
    file it writes as it is keeping its mode: an executable bit the index does not hold, set or cleared, on a file it
    would write, refuses before anything is written, in both directions."""

    def pending(self) -> tuple[str, str]:
        """The legacy base and a branch from it that cites a new entry, Gamma, then main split: the review's
        scenario."""
        repo = self.repo
        base = repo.git("rev-parse", "HEAD").strip()
        repo.git("checkout", "-q", "-b", "pending")
        repo.write("docs/references.bib", BIB + "\n@book{Gamma,\n  title = {Example},\n}\n")
        head = repo.commit("add a reference")
        repo.git("checkout", "-q", "main")
        self.split()
        return base, head

    def assertRefused(self, why: str, *arguments: str) -> None:
        """convert with *arguments* refuses for *why*, leaving the checkout, its modes and Git's index as they were."""
        repo = self.repo
        modes = {path: os.stat(path).st_mode for path in repo.root.rglob("*") if ".git" not in path.parts}
        before = self.state()
        result = repo.run("convert", *arguments)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(why, result.stderr)
        self.assertEqual(self.state(), before)
        self.assertEqual({path: os.stat(path).st_mode for path in repo.root.rglob("*") if ".git" not in path.parts},
                         modes)

    def test_an_executable_core_the_replay_leaves_as_it_is(self) -> None:
        """The review's scenario: graph/taxonomy.json made executable, not staged, a file convert writes with the bytes
        it holds. convert refuses, Gamma's file is not written, and the core keeps its mode."""
        repo = self.repo
        base, head = self.pending()
        core = repo.root / "graph/taxonomy.json"
        core.chmod(0o755)
        self.assertNotEqual(repo.run("check").returncode, 0)
        self.assertRefused("graph/taxonomy.json has a change of mode Git's index does not hold: it is executable",
                           "--base", base, "--head", head)
        self.assertFalse((repo.root / "graph/references/Gamma.bib").exists())
        self.assertEqual(core.stat().st_mode & 0o777, 0o755)
        core.chmod(0o644)
        result = repo.run("convert", "--base", base, "--head", head)
        self.assertEqual((result.returncode, result.stdout), (0, "wrote the entry Gamma\n"), result.stderr)
        self.assertEqual(repo.run("check").returncode, 0)

    def test_the_plan_s_check_sees_the_mode_a_file_written_as_it_is_keeps(self) -> None:
        """The check of the data as convert would leave it holds a file it writes with the bytes it holds already to
        the mode it keeps: so even past the preflight's refusal, the executable core refuses."""
        base, head = self.pending()
        (self.repo.root / "graph/taxonomy.json").chmod(0o755)
        before = self.state()
        why = "graph/taxonomy.json: executable, which a data file is not"
        with mock.patch.object(fragments, "_preflight"), self.assertRaisesRegex(fragments.LayoutError, why):
            fragments.convert(base, head, root=self.repo.root)
        self.assertEqual(self.state(), before)

    def test_a_planned_write_of_an_executable_fragment(self) -> None:
        """A row the branch changed, whose file convert writes, made executable and not staged: refused, whether the
        file holds main's bytes, which convert would replace with a new file that is not executable, or the bytes
        convert writes already (staged by an earlier run), which it would leave executable."""
        repo = self.repo
        base = repo.git("rev-parse", "HEAD").strip()
        repo.git("checkout", "-q", "-b", "branch")
        repo.write("graph/links/Topology.jsonl", legacy_line({**ROW_3, "extensions": {"branch": True}}) + "\n")
        repo.commit("branch")
        repo.git("checkout", "-q", "main")
        self.split()
        self.assertEqual(self.merge("--no-commit", "branch", renames=False).returncode, 1)  # modify/delete
        path = repo.root / fragments.link_path(A3)
        why = f"{fragments.link_path(A3)} has a change of mode Git's index does not hold: it is executable"
        path.chmod(0o755)
        self.assertRefused(why, "--base", base)
        path.chmod(0o644)
        self.assertEqual(fragments.convert(base, root=repo.root), [f"wrote the row {A3}"])
        repo.git("add", fragments.link_path(A3))
        path.chmod(0o755)
        self.assertRefused(why, "--base", base)
        path.chmod(0o644)
        self.assertEqual(fragments.convert(base, root=repo.root), [f"wrote the row {A3}"])
        repo.git("add", "-A")
        self.assertEqual(repo.run("check").returncode, 0)

    def test_in_reverse(self) -> None:
        """After a rollback, a legacy file convert --reverse writes, scripts/taxonomy.json, made executable and not
        staged, or committed executable and its bit cleared on disk alone: refused either way, the file's mode kept."""
        repo = self.repo
        main = self.split()
        repo.git("checkout", "-q", "-b", "after")
        fragments.write_placement("MathlibExt/Algebra/Foo", {"to": "Algebra/fields", "title": "Foo"}, repo.root)
        repo.commit("after")
        repo.git("checkout", "-q", "main")
        self.roll_back()
        taxonomy = repo.root / "scripts/taxonomy.json"
        taxonomy.chmod(0o755)
        self.assertRefused("scripts/taxonomy.json has a change of mode Git's index does not hold: it is executable",
                           "--reverse", "--base", main, "--head", "after")
        repo.commit("an executable taxonomy")  # Git's index holds it executable now
        taxonomy.chmod(0o644)
        self.assertRefused("scripts/taxonomy.json has a change of mode Git's index does not hold: it is not "
                           "executable", "--reverse", "--base", main, "--head", "after")
        taxonomy.chmod(0o755)
        result = repo.run("convert", "--reverse", "--base", main, "--head", "after")
        self.assertEqual((result.returncode, result.stdout), (0, "wrote the placement MathlibExt/Algebra/Foo\n"),
                         result.stderr)


class ModeOfAResolvedConflict(Untouched):
    """A modify/delete conflict on a file convert removes, resolved with the bytes Git left there and an executable bit
    neither side set, on disk alone, staged or committed in the merge: convert refuses before anything is written, in
    both directions, and leaves the file, its mode and Git's index as they were. Resolved as Git left it, mode and all,
    the conflict converts. The output of a conflict counts as Git's only in the mode Git's merge gave it."""

    def conflict(self, reverse: bool) -> tuple[Path, tuple[str, ...]]:
        """A merge under way whose modify/delete conflict, none of its stages executable, is on a file convert removes:
        forward, the combined file from which the branch removed a row, which main's split deleted; in reverse, after
        main's rollback, the file of a row the branch changed. Returns the file and convert's arguments."""
        repo = self.repo
        if reverse:
            main = self.split()
            repo.git("checkout", "-q", "-b", "branch")
            fragments.write_link({**ROW_2, "extensions": {"z": 3}}, repo.root)
            repo.commit("branch")
            repo.git("checkout", "-q", "main")
            self.roll_back()
            path, arguments = fragments.link_path(A2), ("--reverse", "--base", main)
        else:
            base = repo.git("rev-parse", "HEAD").strip()
            repo.git("checkout", "-q", "-b", "branch")
            repo.write("graph/links/Algebra.jsonl", legacy_line(ROW_1) + "\n")
            repo.commit("branch")
            repo.git("checkout", "-q", "main")
            self.split()
            path, arguments = "graph/links/Algebra.jsonl", ("--base", base)
        self.assertEqual(self.merge("--no-commit", "branch", renames=False).returncode, 1)  # modify/delete
        self.assertEqual({entry.split()[0] for entry in repo.git("ls-files", "--stage", path).splitlines()}, {"100644"})
        return repo.root / path, arguments

    def resolved(self, how: str, reverse: bool = False) -> None:
        """The conflict resolved with the bytes Git left there and the executable bit, *how*: on disk alone, staged, or
        committed in the merge. convert refuses, the checkout, the file's mode and Git's index left as they were; so
        resolved in the mode Git left, the conflict converts, the file removed and Git's index as it was."""
        repo = self.repo
        path, arguments = self.conflict(reverse)
        name = path.relative_to(repo.root).as_posix()

        def resolve(mode: int, amend: bool = False) -> None:
            path.chmod(mode)
            if how != "on disk":
                repo.git("add", "--", name)
                self.assertEqual(repo.git("ls-files", "--stage", name).split()[0],
                                 "100755" if mode == 0o755 else "100644")
            if how == "committed":
                repo.git("commit", "-q", "--no-edit", *(["--amend"] if amend else []))

        resolve(0o755)
        before, mode = self.state(), path.stat().st_mode
        result = repo.run("convert", *arguments)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"{name} has a change of mode Git's index does not hold: it is executable" if how == "on disk"
                      else f"{name} has a change in Git's index, staged or committed, that Git's merge does not have",
                      result.stderr)
        self.assertEqual((self.state(), path.stat().st_mode), (before, mode))
        resolve(0o644, amend=True)
        index = (repo.root / ".git/index").read_bytes()
        result = repo.run("convert", *arguments)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertFalse(path.exists())
        self.assertEqual((repo.root / ".git/index").read_bytes(), index)

    def test_an_executable_bit_on_disk_alone(self) -> None:
        self.resolved("on disk")

    def test_an_executable_bit_staged(self) -> None:
        self.resolved("staged")

    def test_once_committed_an_executable_bit(self) -> None:
        self.resolved("committed")

    def test_in_reverse_an_executable_bit_on_disk_alone(self) -> None:
        self.resolved("on disk", reverse=True)

    def test_in_reverse_an_executable_bit_staged(self) -> None:
        self.resolved("staged", reverse=True)

    def test_once_committed_in_reverse_an_executable_bit(self) -> None:
        self.resolved("committed", reverse=True)

    def test_the_output_of_a_conflict_in_a_mode_git_s_merge_did_not_give_it(self) -> None:
        """The branch makes the bibliography of one entry executable as it edits the entry: the output of the conflict
        git's rename detection makes in the entry's file is executable, as Git's merge leaves it, though two of the
        conflict's stages are not. That output with its bit cleared refuses, on disk alone or staged; staged as Git's
        merge left it, mode and all, it converts."""
        repo = self.repo
        repo.write("docs/references.bib", f"{fragments.BIB_HEADER}\n\n{ENTRY_A}\n")
        base = repo.commit("one entry")
        repo.git("checkout", "-q", "-b", "branch")
        repo.write("docs/references.bib", f"{fragments.BIB_HEADER}\n\n{ENTRY_A.replace('@article', '@book')}\n")
        (repo.root / "docs/references.bib").chmod(0o755)
        repo.commit("branch")
        repo.git("checkout", "-q", "main")
        self.split()
        self.assertEqual(self.merge("--no-commit", "branch").returncode, 1)
        name = "graph/references/alpha2020.bib"
        path = repo.root / name
        self.assertEqual(sorted(entry.split()[0] for entry in repo.git("ls-files", "--stage", name).splitlines()),
                         ["100644", "100644", "100755"])
        self.assertTrue(path.stat().st_mode & 0o100)
        path.chmod(0o644)
        for staged in (False, True):
            with self.subTest(staged=staged):
                if staged:
                    repo.git("add", name)
                before = self.state()
                result = repo.run("convert", "--base", base)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(f"convert would lose what the checkout holds: {name} ", result.stderr)
                self.assertEqual((self.state(), path.stat().st_mode & 0o777), (before, 0o644))
        path.chmod(0o755)
        repo.git("add", name)
        result = repo.run("convert", "--base", base)
        self.assertEqual((result.returncode, result.stdout), (0, "wrote the entry alpha2020\n"), result.stderr)


class BytesAndModeOfOneStage(Untouched):
    """An unresolved modify/delete conflict whose two stages differ in bytes and in mode: the branch removes a row from
    a combined file and sets or clears its executable bit, and main's split deletes the file. The file Git leaves, the
    branch's bytes in the branch's mode, given back the base's mode on disk alone, holds the bytes of one stage in the
    mode of the other, which no stage holds: convert refuses before anything is written, leaving the checkout, the
    file's mode and Git's index as they were. In the mode Git left, the conflict converts."""

    def flipped(self, executable: bool) -> None:
        """The conflict, the combined file *executable* at the base and the other way on the branch, the file Git left
        given the base's mode on disk alone: refused; given back the mode Git left, converted."""
        repo = self.repo
        name = "graph/links/Algebra.jsonl"
        path = repo.root / name
        path.chmod(0o755 if executable else 0o644)
        base = repo.commit("base")
        repo.git("checkout", "-q", "-b", "branch")
        repo.write(name, legacy_line(ROW_1) + "\n")
        path.chmod(0o644 if executable else 0o755)
        repo.commit("branch")
        repo.git("checkout", "-q", "main")
        self.split()
        self.assertEqual(self.merge("--no-commit", "branch", renames=False).returncode, 1)  # modify/delete
        stages = [line.split()[:3] for line in repo.git("ls-files", "--stage", name).splitlines()]
        self.assertEqual([(stage, mode) for mode, _, stage in stages],
                         [("1", "100755" if executable else "100644"), ("3", "100644" if executable else "100755")])
        self.assertEqual((repo.git("hash-object", name).strip(), bool(path.stat().st_mode & 0o100)),
                         (stages[1][1], not executable))  # the branch's stage, bytes and mode
        path.chmod(0o755 if executable else 0o644)
        before, mode = self.state(), path.stat().st_mode
        result = repo.run("convert", "--base", base)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"{name} has a change of its own beside the conflict Git's merge left", result.stderr)
        self.assertEqual((self.state(), path.stat().st_mode), (before, mode))
        path.chmod(0o644 if executable else 0o755)
        result = repo.run("convert", "--base", base)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertFalse(path.exists())
        self.assertFalse((repo.root / fragments.link_path(A2)).exists())

    def test_the_executable_bit_cleared(self) -> None:
        self.flipped(executable=False)

    def test_the_executable_bit_set(self) -> None:
        self.flipped(executable=True)


class PlacementsNameTheirModule(Fixture):
    """`fragments.py check`, on a checkout and on a commit, refuses a placement whose `module` is not the module its
    path names, a letter's case included, and two placements whose paths differ only in case, at the file or at any
    folder on the way to it, where the two part."""

    def setUp(self) -> None:
        super().setUp()
        probe = self.temp / "Case"
        probe.touch()
        if (self.temp / "case").exists():
            self.skipTest("the temporary folder's disk ignores case")
        self.base = self.split()

    def refused(self, path: str, text: str, problem: str) -> None:
        """With *path* written as *text* on the split, check exits 1 naming *problem*, on the checkout and then on the
        commit of it; the data are put back after."""
        self.repo.write(path, text)
        for arguments in ((), ("--rev", self.repo.commit(f"write {path}"))):
            with self.subTest(path=path, arguments=arguments):
                result = self.repo.run("check", *arguments)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(problem, result.stdout.splitlines())
        self.repo.git("reset", "-q", "--hard", self.base)
        self.repo.git("clean", "-q", "-fd")
        self.assertEqual(self.repo.run("check").returncode, 0)

    def test_a_module_other_than_its_path_s(self) -> None:
        foo = "graph/taxonomy/MathlibExt/Algebra/Foo.json"
        for path, module in ((foo, "MathlibExt/Algebra/Bar"), (foo, "MathlibExt/Algebra/foo"),
                             (foo, "mathlibext/algebra/foo"), (foo, "CSLibExt/Algebra/Foo"),
                             ("graph/taxonomy/MathlibExt/Algebra/Baz.json", "MathlibExt/Algebra/Foo")):
            self.refused(path, f'{{"module": "{module}", "title": "Foo", "to": "Algebra/rings"}}\n',
                         f"{path}: holds the module {module}, not its file's name")

    def test_two_modules_that_differ_only_in_case(self) -> None:
        ignored = "only in case, which a disk that ignores case cannot hold"
        for module, first, other in (
                ("MathlibExt/Algebra/foo", "MathlibExt/Algebra/foo.json", "MathlibExt/Algebra/Foo.json"),
                ("MathlibExt/algebra/Baz", "MathlibExt/algebra", "MathlibExt/Algebra"),
                ("mathlibext/Algebra/Baz", "mathlibext", "MathlibExt"),
                ("CSLibExt/ALGEBRA/Bar", "CSLibExt/Algebra", "CSLibExt/ALGEBRA")):  # named in sorted order
            self.refused(fragments.placement_path(module),
                         f'{{"module": "{module}", "title": "Foo", "to": "Algebra/rings"}}\n',
                         f"graph/taxonomy/{first}: differs from graph/taxonomy/{other} {ignored}")


if __name__ == "__main__":
    unittest.main()
