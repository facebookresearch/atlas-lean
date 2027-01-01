#!/usr/bin/env python3
"""Tests for scripts/graph/regroup_folder.py: its parts on their own, then each mode applied to a small repository with
copies of the real scripts, checked with card_moves.py check, the cards' check of every move since the base and
autoform check. Run with a Python that has Autoform installed."""

from __future__ import annotations

import copy
import gzip
import io
import json
from datetime import datetime, timedelta, timezone
import os
import shutil
import signal
import subprocess
import sys
import tempfile
import unittest
import unittest.mock
from argparse import Namespace
from pathlib import Path

if __package__:
    from . import fragments
    from . import generate_wiki as wiki
    from . import regroup_folder as regroup
    from . import sync_wiki as sync
else:
    import fragments
    import generate_wiki as wiki
    import regroup_folder as regroup
    import sync_wiki as sync

SCRIPTS = Path(__file__).resolve().parent  # scripts/graph/
ROOT = SCRIPTS.parents[1]
COPIED = ("regroup_folder.py", "sync_wiki.py", "card_moves.py", "generate_wiki.py", "extract_v2_lean_dependencies.py",
          "cards.py", "graph_folder.py", "fragments.py")

TAXONOMY = {
    "schema": "atlas-wiki-taxonomy/v1",
    "regions": {"Algebra & Number Theory": ["Algebra"]},
    "subjects": {"Algebra": {"title": "Algebra", "description": "Operations.", "fields": [
        {"slug": "polynomials", "title": "Polynomials", "description": "Polynomials.", "msc": ["12"], "subfields": []},
        {"slug": "groups", "title": "Groups", "description": "Groups.", "msc": ["20"], "subfields": [
            {"slug": "finite-groups", "title": "Finite groups", "description": "Finite groups."}]}]}},
    "placements": {
        "MathlibExt/Algebra/First": {"to": "Algebra/groups", "title": "Big topic"},
        "MathlibExt/Algebra/PolyA": {"to": "Algebra/polynomials", "title": "Topic A"},
        "MathlibExt/Algebra/PolyB": {"to": "Algebra/polynomials", "title": "Topic B"},
        "MathlibExt/Algebra/Second": {"to": "Algebra/groups", "title": "Big topic"},
        "MathlibExt/Algebra/Single": {"to": "Algebra/polynomials", "title": "Single"},
        "WantedExt/Algebra/PolyAWanted": {"to": "Algebra/polynomials", "title": "Topic A"}},
    "mathlib_exclusions": {}}

FIRST = [f"first_{number}" for number in range(1, 13)]
SECOND = [f"second_{number}" for number in range(1, 10)]


def module(names: list[str], heading: str = "") -> str:
    head = f"/-! # {heading} -/\n\n" if heading else ""
    body = "".join(f"/-- The statement {name}. -/\ntheorem {name} : True := trivial\n\n" for name in names)
    return f"{head}namespace Ext\n\n{body}end Ext\n"


LEAN = {
    "library/MathlibExt/Algebra/First.lean": module(FIRST, "Results of the first module"),
    "library/MathlibExt/Algebra/Second.lean": module(SECOND),
    "library/MathlibExt/Algebra/PolyA.lean": module(["poly_a1", "poly_a2"]),
    "library/MathlibExt/Algebra/PolyB.lean": module(["poly_b1"]),
    "library/MathlibExt/Algebra/Single.lean": module(["single"]),
}


def title(name: str) -> str:
    return name.replace("_", " ").capitalize()


def big_topic() -> dict[str, str]:
    """A topic folder of 24 entries: 12 pages of one module, a planned page, 9 of another, and a subfolder."""
    pages = {}
    items = []
    names = FIRST + ["planned"] + SECOND
    for name in names:
        slug = name.replace("_", "-")
        pages[f"Algebra/groups/big-topic/{slug}.md"] = f"# {title(name)}\n\nThe statement {name}.\n"
        items.append(f"- [{title(name)}]({slug}.md)")
    pages["Algebra/groups/big-topic/first-2.md"] = "# First 2\n\nThe statement first_2, which uses [First 1](first-1.md).\n"
    pages["Algebra/groups/big-topic/planned.md"] = ("# Planned\n\nA planned statement.\n\n## Depends on\n\n"
                                                    "- [First 1](first-1.md)\n")
    pages["Algebra/groups/big-topic/sub/README.md"] = "# Sub\n\n- [Inner one](inner-one.md)\n- [Inner two](inner-two.md)\n"
    pages["Algebra/groups/big-topic/sub/inner-one.md"] = "# Inner one\n\nPlanned.\n"
    pages["Algebra/groups/big-topic/sub/inner-two.md"] = "# Inner two\n\nPlanned.\n"
    items.append("- [Sub](sub/README.md)")
    # An unlisted page: the folder page does not list it.
    pages["Algebra/groups/big-topic/stray.md"] = "# Stray\n\nPlanned.\n"
    pages["Algebra/groups/big-topic/README.md"] = "# Big topic\n\nMany results.\n\n" + "\n".join(items) + "\n"
    return pages


PAGES = {
    "README.md": "# ATLAS roadmap\n\n## Algebra & Number Theory\n\n- [Algebra](Algebra/README.md)\n",
    "Algebra/README.md": "# Algebra\n\nOperations.\n\n- [Polynomials](polynomials/README.md)\n- [Groups](groups/README.md)\n",
    "Algebra/polynomials/README.md": ("# Polynomials\n\nPolynomials.\n\n- [Topic A](topic-a/README.md)\n"
                                      "- [Single](single.md)\n- [Topic B](topic-b/README.md)\n"
                                      "- [Planned topic](planned-topic/README.md)\n"),
    "Algebra/polynomials/topic-a/README.md": "# Topic A\n\n- [Poly a1](poly-a1.md)\n- [Poly a2](poly-a2.md)\n",
    "Algebra/polynomials/topic-a/poly-a1.md": "# Poly a1\n\nThe statement poly_a1.\n",
    "Algebra/polynomials/topic-a/poly-a2.md": "# Poly a2\n\nThe statement poly_a2.\n",
    "Algebra/polynomials/topic-b/README.md": "# Topic B\n\n- [Poly b1](poly-b1.md)\n",
    "Algebra/polynomials/topic-b/poly-b1.md": "# Poly b1\n\nThe statement poly_b1.\n",
    "Algebra/polynomials/single.md": "# Single\n\nThe statement single.\n",
    "Algebra/polynomials/planned-topic/README.md": "# Planned topic\n\n- [Wish](wish.md)\n",
    "Algebra/polynomials/planned-topic/wish.md": ("# Wish\n\nA planned statement.\n\n## Depends on\n\n"
                                                  "- [Poly a1](../topic-a/poly-a1.md)\n"),
    "Algebra/groups/README.md": ("# Groups\n\nGroups.\n\n- [Finite groups](finite-groups/README.md)\n"
                                 "- [Big topic](big-topic/README.md)\n"),
    "Algebra/groups/finite-groups/README.md": "# Finite groups\n\nFinite groups.\n\n- [Far](far.md)\n",
    "Algebra/groups/finite-groups/far.md": ("# Far\n\nA planned statement.\n\n## Depends on\n\n"
                                            "- [Second 3](../big-topic/second-3.md)\n- [Inner one](../big-topic/sub/inner-one.md)\n"),
    **big_topic(),
}

DECLARATIONS = {
    **{f"Algebra/groups/big-topic/{name.replace('_', '-')}.md": f"Ext.{name}" for name in FIRST + SECOND},
    "Algebra/polynomials/topic-a/poly-a1.md": "Ext.poly_a1",
    "Algebra/polynomials/topic-a/poly-a2.md": "Ext.poly_a2",
    "Algebra/polynomials/topic-b/poly-b1.md": "Ext.poly_b1",
    "Algebra/polynomials/single.md": "Ext.single",
}
NAVIGATION = {"Algebra/polynomials/topic-a/README.md": "module", "Algebra/polynomials/topic-b/README.md": "module"}


def taxonomy_text(taxonomy: dict) -> str:
    """The taxonomy's core as the repository writes it, graph/taxonomy.json: a field or subfield a line, and no
    placement, each a file of its own (Fixture.write_taxonomy)."""
    lines = ["{", f' "schema": {json.dumps(taxonomy["schema"])},', " \"regions\": {"]
    regions = list(taxonomy["regions"].items())
    lines += [f"  {json.dumps(key)}: {json.dumps(value)}" + ("," if number < len(regions) - 1 else "")
              for number, (key, value) in enumerate(regions)]
    lines += [" },", " \"subjects\": {"]
    subjects = list(taxonomy["subjects"].items())
    for number, (subject, entry) in enumerate(subjects):
        lines.append(f"  {json.dumps(subject)}: {{")
        lines.append(f'   "title": {json.dumps(entry["title"])}, "description": {json.dumps(entry["description"])}, '
                     '"fields": [')
        for index, spec in enumerate(entry["fields"]):
            comma = "," if index < len(entry["fields"]) - 1 else ""
            head = json.dumps({key: value for key, value in spec.items() if key != "subfields"})[:-1]
            if not spec["subfields"]:
                lines.append(f'    {head}, "subfields": []}}{comma}')
                continue
            lines.append(f'    {head}, "subfields": [')
            lines += [f"     {json.dumps(sub)}" + ("," if place < len(spec["subfields"]) - 1 else "")
                      for place, sub in enumerate(spec["subfields"])]
            lines.append(f"    ]}}{comma}")
        lines.append("   ]")
        lines.append("  }" + ("," if number < len(subjects) - 1 else ""))
    lines += [" },", ' "mathlib_exclusions": {}', "}"]
    text = "\n".join(lines) + "\n"
    assert json.loads(text) == {key: value for key, value in taxonomy.items() if key != "placements"}
    return text


class Fixture:
    """A repository of a few files, with copies of the real scripts, committed. A test that makes one reads nothing else
    committed: CI leaves it out of a push that touches no tool (ci.yml, `Test the slow graph scripts`)."""

    def __init__(self, case: unittest.TestCase) -> None:
        if os.environ.get("ATLAS_TOOL_TESTS") == "skip":
            case.skipTest("no tool changed (ATLAS_TOOL_TESTS=skip)")
        self.root = Path(tempfile.mkdtemp(prefix="regroup-fixture-")).resolve()
        case.addCleanup(shutil.rmtree, self.root, True)
        for name in COPIED:
            self.write(f"scripts/graph/{name}", (SCRIPTS / name).read_text())
        self.write(".gitignore", "__pycache__/\nclaims/\n")
        self.write_taxonomy(TAXONOMY)
        self.write("scripts/card-moves.jsonl", "")
        for path, text in LEAN.items():
            self.write(path, text)
        for number, (page, text) in enumerate(sorted(PAGES.items()), 1):
            self.write(f"graph/roadmap/{page}", text)
            row: dict = {"subject": [{"type": "generic", "uri": f"../roadmap/{page}"}], "id": f"af_{number:024x}"}
            if page in DECLARATIONS:
                row["object"] = [{"location": {"declaration": DECLARATIONS[page]}}]
                row["extensions"] = {"org.atlas-wiki": {"from": "docstring"}}
            if page in NAVIGATION:
                row["extensions"] = {"org.autoform": {"navigation": NAVIGATION[page]}}
            self.write_row(row)
        self.write("graph/links/_defaults.json", json.dumps(sync.DEFAULTS) + "\n")
        self.git("init", "-q", "-b", "main")
        self.base = self.commit("base")
        self.claim()

    def claim(self, *ids: str) -> None:
        """A fresh claims/claims-public.json.gz, ignored by Git, listing *ids* as claimed by a pull request: every run
        of the tool reads it through `--claims claims`, a folder of the checkout, which the moves in the scratch copy
        find only once the tool resolves it."""
        listing = {"schema": "atlas-public-claims/v1", "generated_at": datetime.now(timezone.utc).isoformat(),
                   "claimed_ids": {i: {"by": "pr#7", "state": "in_work"} for i in ids}}
        (self.root / "claims").mkdir(exist_ok=True)
        (self.root / "claims" / "claims-public.json.gz").write_bytes(gzip.compress(json.dumps(listing).encode()))

    def write(self, path: str, text: str) -> None:
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8")

    def read(self, path: str) -> str:
        return (self.root / path).read_text(encoding="utf-8")

    def git(self, *args: str) -> str:
        return subprocess.run(["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@t", *args],
                              check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, message: str) -> str:
        """Commit everything, and make the commit origin/main too, the tool's default base, as if it had merged."""
        self.git("add", "-A")
        self.git("commit", "-q", "-m", message)
        head = self.git("rev-parse", "HEAD")
        self.git("update-ref", "refs/remotes/origin/main", head)
        return head

    def tool(self, *args: str) -> subprocess.CompletedProcess:
        env = {**os.environ, "TMPDIR": str(self.root.parent)}
        return subprocess.run([sys.executable, str(self.root / "scripts" / "graph" / "regroup_folder.py"), *args,
                               "--claims", "claims"], cwd=self.root, capture_output=True, text=True, env=env)

    def hooked(self, setup: str, *args: str) -> subprocess.CompletedProcess:
        """The tool run in-process after *setup*, Python run on its module `r` (patches, say)."""
        env = {**os.environ, "TMPDIR": str(self.root.parent)}
        code = f"import sys; sys.path.insert(0, 'scripts/graph'); import regroup_folder as r\n{setup}\nsys.exit(r.main(sys.argv[1:]))"
        return subprocess.run([sys.executable, "-c", code, *args, "--claims", "claims"], cwd=self.root,
                              capture_output=True, text=True, env=env)

    def add_page(self, page: str, text: str, declaration: str | None = None) -> str:
        """A page below the roadmap and its row, with a fresh id; the id."""
        self.write(f"graph/roadmap/{page}", text)
        taken, number = {row["id"] for row in self.rows(None)}, 0xa00
        while (article := f"af_{number:024x}") in taken:
            number += 1
        row: dict = {"subject": [{"type": "generic", "uri": f"../roadmap/{page}"}], "id": article}
        if declaration:
            row["object"] = [{"location": {"declaration": declaration}}]
        self.write_row(row)
        return article

    def write_row(self, row: dict) -> str:
        """*row*, in the legacy form, written as its own file (fragments.write_link); its path."""
        return fragments.write_link(row, self.root)

    def row_id(self, page: str) -> str:
        """The article id of the row of *page*, below the roadmap."""
        return next(row["id"] for row in self.rows(None) if row["subject"][0]["uri"] == f"../roadmap/{page}")

    def graph_files(self, new: str | None = None) -> dict[str, str]:
        """Every file of graph/ by its path from the root; with *new*, a page below the roadmap whose row a run makes with
        a fresh article id, that id read as `af_new`, in the path of the row's file too."""
        article = self.row_id(new) if new else None
        found = {}
        for path in sorted((self.root / "graph").rglob("*")):
            if path.is_file():
                relative, text = path.relative_to(self.root).as_posix(), path.read_text()
                if article:
                    relative, text = (relative.replace(fragments.link_name(article), "af_new.json"),
                                      text.replace(article, "af_new"))
                found[relative] = text
        return found

    def taxonomy(self) -> dict:
        """The taxonomy as one dict, its core's keys with `placements` (fragments.read_taxonomy)."""
        return fragments.read_taxonomy(fragments.Worktree(self.root))

    def write_taxonomy(self, taxonomy: dict) -> None:
        """*taxonomy* in its files: its core, graph/taxonomy.json (taxonomy_text), and a file a placement."""
        self.write("graph/taxonomy.json", taxonomy_text(taxonomy))
        shutil.rmtree(self.root / "graph" / "taxonomy", ignore_errors=True)
        for module, value in taxonomy["placements"].items():
            fragments.write_placement(module, value, self.root)

    def status(self) -> str:
        return self.git("status", "--porcelain", "--untracked-files=all")

    def rows(self, subject: str | None = "Algebra", revision: str | None = None) -> list[dict]:
        """The rows, in the legacy form, about the pages of *subject* (fragments.area_of), or every row: the checkout's,
        or *revision*'s."""
        return [link.row for link in fragments.read_links(fragments.tree_of(revision, self.root))
                if subject is None or fragments.area_of(link.row) == subject]

    def fragment(self) -> list[dict]:
        names = sorted((self.root / "scripts" / "card-moves.d").glob("*.jsonl"))
        assert len(names) == 1, names
        return [json.loads(line) for line in names[0].read_text().splitlines()]

    def cards_check(self) -> subprocess.CompletedProcess:
        """The cards' check of every change since the base against the new fragment's rows."""
        base = self.root.parent / f"{self.root.name}-base"
        shutil.rmtree(base, ignore_errors=True)
        (base / "ledger").mkdir(parents=True)
        # git show's output, stripped of its last line feed by self.git, is the ledger's text without it: put it back.
        ledger = self.git("show", f"{self.base}:scripts/card-moves.jsonl")
        (base / "ledger" / "card-moves.jsonl").write_text(ledger + "\n" if ledger else "")
        archive = subprocess.run(["git", "-C", str(self.root), "archive", self.base, "graph/links"], check=True,
                                 capture_output=True).stdout
        subprocess.run(["tar", "-x", "-C", str(base)], input=archive, check=True)
        links = base / "graph" / "links"
        self.git("add", "-A")
        renames = base / "renames.txt"
        renames.write_text(self.git("diff", "--cached", "--name-status", "-M", self.base, "--", "graph/roadmap") + "\n")
        try:
            return subprocess.run([sys.executable, "scripts/graph/cards.py", "check", "--base-ledger", str(base / "ledger"),
                                   "--base-links", str(links), "--renames", str(renames)],
                                  cwd=self.root, capture_output=True, text=True)
        finally:
            self.git("reset", "-q")
            shutil.rmtree(base, ignore_errors=True)


def options(**given) -> Namespace:
    values = {"entries": [], "title": "", "name": None, "description": None, "navigation": None, "part_titles": None,
              "base_sha": "0" * 40}
    values.update(given)
    return Namespace(**values)


@unittest.skipUnless(shutil.which("git") and shutil.which("grep"), "git and grep are needed")
class Parts(unittest.TestCase):
    """The pieces, on a fixture read in place (sync_wiki.relocated)."""

    def setUp(self) -> None:
        self.fixture = Fixture(self)
        self.relocated = sync.relocated(root=self.fixture.root, vault=self.fixture.root / "graph")
        self.relocated.__enter__()
        self.addCleanup(self.relocated.__exit__, None, None, None)
        for name, path in (("TAXONOMY", "graph/taxonomy.json"), ("PLACEMENTS", "graph/taxonomy")):
            patched = unittest.mock.patch.object(wiki, name, self.fixture.root / path)
            patched.start()
            self.addCleanup(patched.stop)

    def test_folder_arguments_are_read_from_the_root_or_the_roadmap(self) -> None:
        self.assertEqual(regroup.roadmap_id("graph/roadmap/Algebra/groups/"), "Algebra/groups")
        self.assertEqual(regroup.roadmap_id("Algebra/groups"), "Algebra/groups")

    def test_levels_follow_the_taxonomy(self) -> None:
        taxonomy = json.loads(taxonomy_text(TAXONOMY))
        self.assertEqual(regroup.level("Algebra", taxonomy), "subject")
        self.assertEqual(regroup.level("Algebra/polynomials", taxonomy), "field")
        self.assertEqual(regroup.level("Algebra/not-yet-classified", taxonomy), "unplaced")
        self.assertEqual(regroup.level("Algebra/groups/finite-groups", taxonomy), "subfield")
        self.assertEqual(regroup.level("Algebra/groups/big-topic", taxonomy), "topic")

    def test_levels_follow_subfields_at_any_depth(self) -> None:
        taxonomy = json.loads(taxonomy_text(TAXONOMY))
        finite = taxonomy["subjects"]["Algebra"]["fields"][1]["subfields"][0]
        finite["subfields"] = [{"slug": "sylow", "title": "Sylow", "description": "",
                                "subfields": [{"slug": "p-groups", "title": "p-groups", "description": ""}]}]
        self.assertEqual(regroup.level("Algebra/groups/finite-groups/sylow", taxonomy), "subfield")
        self.assertEqual(regroup.level("Algebra/groups/finite-groups/sylow/p-groups", taxonomy), "subfield")
        self.assertEqual(regroup.level("Algebra/groups/finite-groups/sylow/p-groups/topic", taxonomy), "topic")
        self.assertEqual(regroup.level("Algebra/groups/finite-groups/far", taxonomy), "topic")
        self.assertEqual(regroup.level("Algebra/groups/sylow", taxonomy), "topic")

    def test_a_subfield_nest_makes_a_subfield_inside_it(self) -> None:
        plan = regroup.plan("nest", "Algebra/groups/finite-groups",
                            options(entries=["far.md"], title="Sylow theory", description="Sylow subgroups."))
        taxonomy = json.loads(plan.taxonomy)
        self.assertEqual(taxonomy["subjects"]["Algebra"]["fields"][1]["subfields"],
                         [{"slug": "finite-groups", "title": "Finite groups", "description": "Finite groups.",
                           "subfields": [{"slug": "sylow-theory", "title": "Sylow theory",
                                          "description": "Sylow subgroups."}]}])
        self.assertEqual(plan.groups[0].path, "Algebra/groups/finite-groups/sylow-theory")
        before, after = taxonomy_text(TAXONOMY).split("\n"), plan.taxonomy.split("\n")
        # Only the subfield's own line changes: it holds its subfields. No placement places what it moves.
        self.assertEqual(len(after), len(before))
        self.assertEqual(sum(a != b for a, b in zip(before, after)), 1)
        self.assertEqual(plan.placements, {})

    def test_parts_follow_generate_wiki_chunk(self) -> None:
        plan = regroup.plan("parts", "Algebra/groups/big-topic", options())
        entries = [child.name for group in plan.groups for _, child in regroup.leaves(group)]
        # The listed entries in their order, then the unlisted one.
        self.assertEqual(entries[:3], ["first-1.md", "first-2.md", "first-3.md"])
        self.assertEqual(entries[-2:], ["sub", "stray.md"])
        self.assertEqual([(group.slug, group.title, group.navigation, len(group.children)) for group in plan.groups],
                         [("part-01", "Part 1 of 2", "transparent", 20), ("part-02", "Part 2 of 2", "transparent", 4)])
        chunked = wiki.chunk("", "", [wiki.Container(str(number), str(number), []) for number in range(24)], False)
        self.assertEqual([len(part.children) for part in chunked.children], [20, 4])
        many = wiki.chunk("", "", [wiki.Container(str(number), str(number), []) for number in range(450)], False)
        self.assertEqual([len(part.children) for part in many.children], [20, 3])
        ranged = regroup.plan("parts", "Algebra/groups/big-topic", options(part_titles="ranges"))
        self.assertEqual([group.title for group in ranged.groups], ["First 1 to Second 7", "Second 8 to Stray"])

    def test_the_folder_page_lists_the_parts_as_generate_wiki_renders_them(self) -> None:
        plan = regroup.plan("parts", "Algebra/groups/big-topic", options())
        page = plan.pages["Algebra/groups/big-topic/README.md"]
        self.assertTrue(page.startswith("# Big topic\n\nMany results.\n\n## [Part 1 of 2](part-01/README.md)\n\n"
                                        "- [First 1](part-01/first-1.md)\n"))
        self.assertIn("\n\n## [Part 2 of 2](part-02/README.md)\n\n- [Second 8](part-02/second-8.md)\n", page)
        self.assertTrue(page.endswith("- [Sub](part-02/sub/README.md)\n- [Stray](part-02/stray.md)\n"))
        # generate_wiki's own rendering of the same parts, folder for folder.
        targets = [wiki.Container(child.title, child.name, []) if child.folder else
                   wiki.Target("", 0, child.title, child.name.removesuffix(".md"), "", "", "", None, False, False, [])
                   for group in plan.groups for _, child in regroup.leaves(group)]
        node = wiki.chunk("Big topic", "big-topic", targets, False)
        node.prose = "Many results."
        wiki.assign_paths(node, wiki.ROADMAP / "Algebra/groups/big-topic")
        for part in node.children:
            for child in part.children:
                if isinstance(child, wiki.Container):
                    child.path = child.path.parent / "README.md"
        rendered = sync.split_frontmatter(wiki.render_container(node, None))[1]
        self.assertEqual(page.replace("sub/README.md", "sub/README.md"), rendered.replace("/sub/README.md/README.md",
                                                                                          "/sub/README.md"))
        part = plan.pages["Algebra/groups/big-topic/part-02/README.md"]
        self.assertEqual(part, sync.split_frontmatter(wiki.render_container(node.children[1], None))[1])

    def test_nest_takes_the_items_off_and_lists_the_folder_in_place_of_the_first(self) -> None:
        plan = regroup.plan("nest", "Algebra/groups/big-topic",
                            options(entries=["second-2.md", "first-3.md", "sub/"], title="A few results"))
        page = plan.pages["Algebra/groups/big-topic/README.md"]
        self.assertIn("- [First 2](first-2.md)\n- [A few results](a-few-results/README.md)\n- [First 4](first-4.md)\n",
                      page)
        self.assertNotIn("second-2.md", page)
        self.assertNotIn("sub/README.md", page)
        self.assertEqual(plan.pages["Algebra/groups/big-topic/a-few-results/README.md"],
                         "# A few results\n\n- [First 3](first-3.md)\n- [Second 2](second-2.md)\n- [Sub](sub/README.md)\n")
        self.assertIsNone(plan.taxonomy)
        self.assertEqual(plan.placements, {})
        self.assertEqual(plan.rows, [{"subject": [{"type": "generic",
                                                   "uri": "../roadmap/Algebra/groups/big-topic/a-few-results/README.md"}],
                                      "id": None}])

    def test_a_folder_page_whose_labels_keep_brackets_is_regrouped(self) -> None:
        # Labels keep the brackets of their formulas and code (generate_wiki.link_text); the folder page stays simple
        # (sync_wiki.simple_item), so a regroup takes it, and each item it moves keeps its label as written.
        readme = "graph/roadmap/Algebra/groups/big-topic/README.md"
        labels = {"First 3": "On $(0,1]$", "Second 2": "Below $[0, n)$",
                  "First 4": r"Agreement of $[\Gamma_0(N) \begin{pmatrix}1 & 0\\ 0 & p\end{pmatrix} \Gamma_0(N)]_k$",
                  "First 5": "In `C([0,1])`"}
        text = (self.fixture.root / readme).read_text()
        for old, new in labels.items():
            text = text.replace(f"- [{old}](", f"- [{new}](")
        self.fixture.write(readme, text)
        plan = regroup.plan("nest", "Algebra/groups/big-topic",
                            options(entries=["second-2.md", "first-3.md"], title="A few results"))
        page = plan.pages["Algebra/groups/big-topic/README.md"]
        self.assertIn(f"- [First 2](first-2.md)\n- [A few results](a-few-results/README.md)\n- [{labels['First 4']}]"
                      "(first-4.md)\n- [In `C([0,1])`](first-5.md)\n", page)
        self.assertEqual(plan.pages["Algebra/groups/big-topic/a-few-results/README.md"],
                         "# A few results\n\n- [On $(0,1]$](first-3.md)\n- [Below $[0, n)$](second-2.md)\n")

    def test_a_blank_line_between_items_does_not_double(self) -> None:
        folder = regroup.read_folder("Algebra/groups/big-topic", json.loads(taxonomy_text(TAXONOMY)))
        body = "# T\n\n- [A](a.md)\n\n- [B](b.md)\n\n- [C](c.md)\n"
        folder.body, folder.items = body, [(number, match.group(2), match) for number, row in enumerate(body.split("\n"))
                                           if (match := sync.simple_item(row))]
        group = regroup.Group("Algebra/groups/big-topic/g", "G", None)
        group.children = [regroup.Entry("b.md", False, "B", "- [B](b.md)", group.path),
                          regroup.Entry("c.md", False, "C", "- [C](c.md)", group.path)]
        self.assertEqual(regroup.edited_body(folder, body, [group], False), "# T\n\n- [A](a.md)\n\n- [G](g/README.md)\n")
        # As autoform move leaves it: the items link the moved pages.
        moved = body.replace("(b.md)", "(g/b.md)").replace("(c.md)", "(g/c.md)")
        self.assertEqual(regroup.edited_body(folder, moved, [group], False), "# T\n\n- [A](a.md)\n\n- [G](g/README.md)\n")

    def test_ledger_rows_move_each_page_and_folder_on_its_own(self) -> None:
        plan = regroup.plan("nest", "Algebra/groups/big-topic", options(entries=["sub", "first-1.md"], title="Nested"))
        ids = {row["subject"][0]["uri"].removeprefix("../roadmap/"): row["id"] for row in self.fixture.rows()}
        old = "Algebra/groups/big-topic"
        self.assertEqual(plan.ledger, [
            {"page": f"{old}/first-1", "to": f"{old}/nested/first-1", "article_id": ids[f"{old}/first-1.md"]},
            {"folder": f"{old}/sub", "to": f"{old}/nested/sub", "article_id": ids[f"{old}/sub/README.md"]},
            {"page": f"{old}/sub/inner-one", "to": f"{old}/nested/sub/inner-one",
             "article_id": ids[f"{old}/sub/inner-one.md"]},
            {"page": f"{old}/sub/inner-two", "to": f"{old}/nested/sub/inner-two",
             "article_id": ids[f"{old}/sub/inner-two.md"]}])
        self.assertEqual(plan.moves, [(f"{old}/first-1.md", f"{old}/nested/first-1.md"),
                                      (f"{old}/sub/README.md", f"{old}/nested/sub/README.md")])

    def test_by_module_makes_a_folder_per_module_with_two_pages(self) -> None:
        plan = regroup.plan("by-module", "Algebra/groups/big-topic", options())
        self.assertEqual([(group.slug, group.title, group.navigation, len(group.children)) for group in plan.groups],
                         [("results-of-the-first-module", "Results of the first module", "module", 12),
                          ("second", "Second", "module", 9)])
        self.assertTrue(any("planned.md" in note and "stray.md" in note for note in plan.notes))
        page = plan.pages["Algebra/groups/big-topic/README.md"]
        # The two module folders, the planned page and the subfolder; the unlisted page stays unlisted.
        self.assertEqual(page.count("\n- ["), 4)

    def test_a_field_nest_makes_a_subfield_and_moves_the_placements(self) -> None:
        plan = regroup.plan("nest", "Algebra/polynomials",
                            options(entries=["topic-a", "single.md"], title="Several variables",
                                    description="Polynomials in several variables."))
        taxonomy = json.loads(plan.taxonomy)
        self.assertEqual(taxonomy["subjects"]["Algebra"]["fields"][0]["subfields"],
                         [{"slug": "several-variables", "title": "Several variables",
                           "description": "Polynomials in several variables."}])
        self.assertNotIn("placements", taxonomy)
        # Three placements move, each written over its own file as the plan read it.
        moved = {"MathlibExt/Algebra/PolyA", "WantedExt/Algebra/PolyAWanted", "MathlibExt/Algebra/Single"}
        self.assertEqual(plan.placements, {key: (fragments.placement_bytes(key, TAXONOMY["placements"][key]),
                                                 {**TAXONOMY["placements"][key],
                                                  "to": "Algebra/polynomials/several-variables"}) for key in moved})
        before = taxonomy_text(TAXONOMY).split("\n")
        after = plan.taxonomy.split("\n")
        # The field's line opens a subfield list of one line; every other line of the core is kept.
        self.assertEqual(len(after), len(before) + 2)
        self.assertEqual(sum(line not in before for line in after), 3)

    def test_refusals_write_nothing(self) -> None:
        cases = [
            (("nest", "Algebra/polynomials", options(entries=["topic-a"], title="Topic B")), "the folder of the topic"),
            (("nest", "Algebra/groups", options(entries=["finite-groups"], title="X")), "nest does not move"),
            (("nest", "Algebra/groups/big-topic", options(entries=["first-1.md"], title="X", name="a--b")), "not a folder name"),
            (("parts", "Algebra/polynomials/topic-a", options()), "leaves in one folder"),
            (("nest", "Algebra/groups/big-topic", options(entries=["missing.md"], title="X")), "no page"),
            (("nest", "Algebra/groups/big-topic", options(entries=["first-1.md"], title="Sub", name="sub")),
             "exists already"),
            (("parts", "Algebra/polynomials", options()), "leaves in one folder"),
            (("by-module", "Algebra/polynomials", options()), "a field"),
            (("parts", "Algebra", options()), "a subject"),
        ]
        for arguments, message in cases:
            with self.subTest(arguments[:2]):
                with self.assertRaises(regroup.Refused) as raised:
                    regroup.plan(*arguments)
                self.assertIn(message, str(raised.exception))

    def test_a_retired_address_is_never_taken(self) -> None:
        self.fixture.write("scripts/card-moves.jsonl", json.dumps(
            {"page": "Algebra/groups/big-topic/nested", "to": "Algebra/groups/finite-groups/far",
             "article_id": "af_" + "f" * 24}) + "\n")
        with self.assertRaises(regroup.Refused) as raised:
            regroup.plan("nest", "Algebra/groups/big-topic", options(entries=["first-1.md"], title="Nested"))
        self.assertIn("records that address as left", str(raised.exception))

    def test_a_page_without_a_row_or_an_id_has_no_ledger_row(self) -> None:
        page = "Algebra/groups/big-topic/first-1.md"
        path = self.fixture.root / fragments.link_path(self.fixture.row_id(page))
        row = json.loads(path.read_text())
        path.write_text(json.dumps({key: value for key, value in row.items() if key != "id"}) + "\n")
        with self.assertRaises(regroup.Refused) as raised:
            regroup.plan("nest", "Algebra/groups/big-topic", options(entries=["first-1.md"], title="Nested"))
        self.assertEqual(str(raised.exception), f"{page}: its row has no article id, so its move has no ledger row; "
                         "fix its file as `python3 -I scripts/graph/fragments.py check` says")
        path.unlink()
        with self.assertRaises(regroup.Refused) as raised:
            regroup.plan("nest", "Algebra/groups/big-topic", options(entries=["first-1.md"], title="Nested"))
        self.assertEqual(str(raised.exception), f"{page}: no row, so its move has no ledger row; give it one first "
                         f"(python3 -I scripts/graph/fragments.py new links graph/roadmap/{page})")

    def test_folders_split_into_parts_and_cards_are_refused(self) -> None:
        self.fixture.write("graph/roadmap/Algebra/groups/big-topic/part-01/README.md", "# Part 1 of 1\n")
        with self.assertRaises(regroup.Refused) as raised:
            regroup.plan("parts", "Algebra/groups/big-topic", options())
        self.assertIn("split into parts already", str(raised.exception))
        row = next(row for row in self.fixture.rows() if row["subject"][0]["uri"].endswith("topic-a/README.md"))
        self.fixture.write_row({**row, "extensions": {"org.atlas-wiki": {"card": {"kind": "concept"}}}})
        with self.assertRaises(regroup.Refused) as raised:
            regroup.plan("nest", "Algebra/polynomials/topic-a", options(entries=["poly-a1.md"], title="X"))
        self.assertIn("a card", str(raised.exception))

    def outside(self, data: bytes) -> Path:
        """A file holding *data* outside the fixture's checkout."""
        folder = Path(tempfile.mkdtemp(prefix="regroup-outside-")).resolve()
        self.addCleanup(shutil.rmtree, folder, True)
        (folder / "outside").write_bytes(data)
        return folder / "outside"

    def test_the_copy_reads_each_file_through_no_symbolic_link(self) -> None:
        # The narrowed copy (build_scratch) reads each file it copies as fragments.Worktree reads one, through no
        # symbolic link: the links folder's defaults file, replaced by a link to a file outside the checkout once its
        # stat was taken and just before it is opened, is refused as a link there already is, and never copied.
        from scripts.graph.test_sync_wiki import swapped_when_opened

        plan = regroup.plan("nest", "Algebra/groups/big-topic", options(entries=["first-1.md"], title="Nested"))
        defaults = self.fixture.root / "graph/links/_defaults.json"
        outside = self.outside(b'{"object": {"type": "lean", "uri": "https://example.org/outside"}}\n')
        scratch = Path(tempfile.mkdtemp(prefix="regroup-scratch-")).resolve()
        self.addCleanup(shutil.rmtree, scratch, True)

        def swap() -> None:
            defaults.unlink()
            defaults.symlink_to(outside)

        with unittest.mock.patch.object(regroup, "move_map", lambda *_: ({}, [])), \
                unittest.mock.patch.object(regroup, "affected", lambda *_: ([], {})), \
                swapped_when_opened(defaults.name, swap) as swapped, self.assertRaises(regroup.Refused) as refused:
            regroup.build_scratch(plan, scratch)
        self.assertEqual(swapped, [defaults.name])
        self.assertIn("links/_defaults.json: not a regular file (a symbolic link, say)", str(refused.exception))
        self.assertFalse((scratch / "graph/links/_defaults.json").exists())

    def test_the_rows_autoform_move_would_rebase_are_read_through_no_symbolic_link(self) -> None:
        # affected reads each annotation file `autoform move` lists (move._annotation_files) as fragments.Worktree
        # reads one: a row's file, replaced by a link to a file outside the checkout once listed and just before it
        # is opened, is refused (SymbolicLinkError), never read through.
        from scripts.graph.test_sync_wiki import swapped_when_opened

        plan = regroup.plan("nest", "Algebra/groups/big-topic", options(entries=["first-1.md"], title="Nested"))
        maps = regroup.move_map(plan, wiki.VAULT)
        row = sync.row_file(self.fixture.row_id("Algebra/groups/big-topic/first-1.md"))
        outside = self.outside(row.read_bytes())

        def swap() -> None:
            row.unlink()
            row.symlink_to(outside)

        with swapped_when_opened(row.name, swap) as swapped, self.assertRaises(fragments.SymbolicLinkError):
            regroup.affected(plan, workers=1, maps=maps)
        self.assertEqual(swapped, [row.name])

    def test_a_moved_row_s_file_that_is_a_symbolic_link_is_named(self) -> None:
        # After the moves, each moved page's row is read as the sync reads it, through no symbolic link: a row's file
        # that is a link to a file outside the checkout, there holding the very row the move leaves, is named rather
        # than read through.
        page = "Algebra/groups/big-topic/first-1.md"
        article_id = self.fixture.row_id(page)
        row = sync.row_file(article_id)
        outside = self.outside(row.read_bytes())
        self.assertEqual(regroup.moved_rows_problems(Namespace(moved=[(page, page, article_id)])), [])
        row.unlink()
        row.symlink_to(outside)
        self.assertEqual(regroup.moved_rows_problems(Namespace(moved=[(page, page, article_id)])),
                         [f"{page}: the file of its row ({article_id}) is a symbolic link, which the sync refuses"])


class CommittedTaxonomy(unittest.TestCase):
    @unittest.skipUnless((ROOT / "graph" / "taxonomy.json").is_file(), "this checkout has no graph/taxonomy.json")
    def test_taxonomy_edits_keep_every_other_line(self) -> None:
        # On the checkout's own taxonomy core, as it is written.
        text = (ROOT / "graph" / "taxonomy.json").read_text(encoding="utf-8")
        taxonomy = json.loads(text)
        subject, spec = next((subject, spec) for subject, entry in taxonomy["subjects"].items()
                             for spec in entry["fields"] if not spec["subfields"])
        sub = {"slug": "zz-new", "title": "New", "description": "New."}
        edited = regroup.with_subfield(text, subject, spec["slug"], sub)
        self.assertEqual(len(edited.split("\n")), len(text.split("\n")) + 2)
        subject, spec = next((subject, spec) for subject, entry in taxonomy["subjects"].items()
                             for spec in entry["fields"] if spec["subfields"])
        edited = regroup.with_subfield(text, subject, spec["slug"], sub)
        self.assertEqual(len(edited.split("\n")), len(text.split("\n")) + 1)
        # A subfield's subfields at depth 3, then 4: each time only the line of its depth-2 ancestor changes.
        subject, spec, sub2 = next((subject, spec, sub2) for subject, entry in taxonomy["subjects"].items()
                                   for spec in entry["fields"] for sub2 in spec["subfields"])
        deeper = regroup.with_subfield(text, subject, f"{spec['slug']}/{sub2['slug']}", sub)
        self.assertEqual(len(deeper.split("\n")), len(text.split("\n")))
        self.assertEqual(sum(a != b for a, b in zip(text.split("\n"), deeper.split("\n"))), 1)
        deepest = regroup.with_subfield(deeper, subject, f"{spec['slug']}/{sub2['slug']}/zz-new",
                                        {"slug": "zz-newer", "title": "Newer", "description": ""})
        self.assertEqual(sum(a != b for a, b in zip(text.split("\n"), deepest.split("\n"))), 1)
        levels = dict(wiki.taxonomy_folders(json.loads(deepest)["subjects"][subject]["fields"]))
        self.assertIn(f"{spec['slug']}/{sub2['slug']}/zz-new/zz-newer", levels)


@unittest.skipUnless(shutil.which("git") and shutil.which("grep"), "git and grep are needed")
class EndToEnd(unittest.TestCase):
    """Each mode applied to the fixture, then the ledger check, the cards' check of every move and autoform check."""

    def apply(self, *args: str) -> Fixture:
        fixture = Fixture(self)
        result = fixture.tool(*args)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("card_moves.py check: exit 0", result.stdout)
        self.assertIn("fragments.py check: exit 0", result.stdout)
        self.assertIn("autoform check: exit 0", result.stdout)
        cards = fixture.cards_check()
        self.assertEqual(cards.returncode, 0, cards.stdout + cards.stderr)
        self.assertNotIn("no row moves it", cards.stdout + cards.stderr)
        self.result = result
        return fixture

    def assert_moved_rows(self, fixture: Fixture) -> None:
        """Every row names a page that exists, and every page has its row, with the id it had; a row that moved keeps
        its file, which `autoform move` rewrote in place, in canonical form, its page named from the file's folder."""
        before = {row["id"]: row for row in fixture.rows(revision=fixture.base)}
        pages = {path.relative_to(fixture.root / "graph/roadmap").as_posix()
                 for path in (fixture.root / "graph/roadmap/Algebra").rglob("*.md")}
        named = {}
        for row in fixture.rows():
            page = row["subject"][0]["uri"].removeprefix("../roadmap/")
            self.assertIn(page, pages)
            named[page] = row["id"]
            data = (fixture.root / fragments.link_path(row["id"])).read_bytes()
            self.assertEqual(data, fragments.dumps(fragments.to_fragment(row)))
            self.assertIn(f'"uri": "../../roadmap/{page}"'.encode(), data)
            if row["id"] in before:
                self.assertEqual(row, {**before[row["id"]], "subject": row["subject"]})
        self.assertEqual(set(named), pages)
        self.assertTrue(set(before) <= set(named.values()))

    def test_parts(self) -> None:
        fixture = self.apply("parts", "graph/roadmap/Algebra/groups/big-topic")
        folder = "graph/roadmap/Algebra/groups/big-topic"
        self.assertTrue((fixture.root / folder / "part-01/first-1.md").is_file())
        self.assertTrue((fixture.root / folder / "part-02/sub/inner-two.md").is_file())
        self.assertFalse((fixture.root / folder / "first-1.md").exists())
        self.assert_moved_rows(fixture)
        rows = {row["subject"][0]["uri"]: row for row in fixture.rows()}
        part = rows["../roadmap/Algebra/groups/big-topic/part-01/README.md"]
        self.assertEqual(part["extensions"], {"org.autoform": {"navigation": "transparent"}})
        # Links into the moved pages were rewritten, inside and outside the folder.
        self.assertIn("- [Second 3](../big-topic/part-01/second-3.md)", fixture.read("graph/roadmap/Algebra/groups/finite-groups/far.md"))
        self.assertIn("(../big-topic/part-02/sub/inner-one.md)", fixture.read("graph/roadmap/Algebra/groups/finite-groups/far.md"))
        self.assertIn("[First 1](first-1.md)", fixture.read(f"{folder}/part-01/first-2.md"))
        # The folder page's copies of the parts' lists are what sync_wiki would refresh them to.
        readme = fixture.root / folder / "README.md"
        with sync.relocated(root=fixture.root, vault=fixture.root / "graph"):
            text, unrefreshed, dropped = sync.with_part_lists(readme, readme.read_text())
        self.assertEqual((text, unrefreshed, dropped), (readme.read_text(), [], []))
        ledger = fixture.fragment()
        # 24 entries, 22 pages and a folder holding two pages: 24 + 2 rows, one each.
        self.assertEqual(len(ledger), 26)
        self.assertIn({"folder": "Algebra/groups/big-topic/sub", "to": "Algebra/groups/big-topic/part-02/sub",
                       "article_id": next(row["id"] for row in fixture.rows()
                                          if row["subject"][0]["uri"].endswith("part-02/sub/README.md"))}, ledger)

    def test_by_module(self) -> None:
        fixture = self.apply("by-module", "Algebra/groups/big-topic")
        folder = fixture.root / "graph/roadmap/Algebra/groups/big-topic"
        self.assertEqual(sorted(path.name for path in folder.iterdir()),
                         ["README.md", "planned.md", "results-of-the-first-module", "second", "stray.md", "sub"])
        self.assert_moved_rows(fixture)
        self.assertIn("[First 1](results-of-the-first-module/first-1.md)", (folder / "planned.md").read_text())
        rows = {row["subject"][0]["uri"]: row for row in fixture.rows()}
        self.assertEqual(rows["../roadmap/Algebra/groups/big-topic/second/README.md"]["extensions"],
                         {"org.autoform": {"navigation": "module"}})
        self.assertEqual(len(fixture.fragment()), 21)

    def test_nest_in_a_field(self) -> None:
        fixture = self.apply("nest", "Algebra/polynomials", "topic-a", "single.md", "--title", "Several variables",
                             "--description", "Polynomials in several variables.")
        self.assert_moved_rows(fixture)
        self.assertIn("(../several-variables/topic-a/poly-a1.md)",
                      fixture.read("graph/roadmap/Algebra/polynomials/planned-topic/wish.md"))
        taxonomy = fixture.taxonomy()
        self.assertEqual(taxonomy["placements"]["MathlibExt/Algebra/Single"]["to"], "Algebra/polynomials/several-variables")
        # The placements it moved, each its own file, in canonical form.
        self.assertEqual(fixture.read("graph/taxonomy/MathlibExt/Algebra/Single.json"),
                         '{"module": "MathlibExt/Algebra/Single", "title": "Single", '
                         '"to": "Algebra/polynomials/several-variables"}\n')
        self.assertEqual(fixture.read("graph/roadmap/Algebra/polynomials/README.md"),
                         "# Polynomials\n\nPolynomials.\n\n- [Several variables](several-variables/README.md)\n"
                         "- [Topic B](topic-b/README.md)\n- [Planned topic](planned-topic/README.md)\n")
        self.assertEqual(fixture.read("graph/roadmap/Algebra/polynomials/several-variables/README.md"),
                         "# Several variables\n\nPolynomials in several variables.\n\n- [Topic A](topic-a/README.md)\n"
                         "- [Single](single.md)\n")
        self.assertEqual(len(fixture.fragment()), 4)
        # The generator places the moved topics in the new subfield.
        with sync.relocated(root=fixture.root, vault=fixture.root / "graph"), \
                unittest.mock.patch.object(wiki, "TAXONOMY", fixture.root / "graph" / "taxonomy.json"):
            spot = wiki.placement(("MathlibExt", "Algebra", "PolyA"), wiki.load_taxonomy()["placements"])
        self.assertEqual(spot[1]["to"], "Algebra/polynomials/several-variables")

    def test_nest_in_a_subfield_then_below_it(self) -> None:
        # A subfield's nest makes a subfield at depth 3, and a nest in that one a subfield at depth 4.
        fixture = self.apply("nest", "Algebra/groups/finite-groups", "far.md", "--title", "Sylow theory",
                             "--description", "Sylow subgroups.")
        self.assert_moved_rows(fixture)
        self.assertTrue((fixture.root / "graph/roadmap/Algebra/groups/finite-groups/sylow-theory/far.md").is_file())
        # The same pull request: its second run adds to its fragment.
        (fragment,) = (fixture.root / "scripts" / "card-moves.d").glob("*.jsonl")
        result = fixture.tool("nest", "Algebra/groups/finite-groups/sylow-theory", "far.md", "--title", "p-subgroups",
                              "--fragment", fragment.name)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("card_moves.py check: exit 0", result.stdout)
        self.assertIn("fragments.py check: exit 0", result.stdout)
        self.assertIn("autoform check: exit 0", result.stdout)
        cards = fixture.cards_check()
        self.assertEqual(cards.returncode, 0, cards.stdout + cards.stderr)
        far = "graph/roadmap/Algebra/groups/finite-groups/sylow-theory/p-subgroups/far.md"
        self.assertIn("(../../../big-topic/second-3.md)", fixture.read(far))
        taxonomy = fixture.taxonomy()
        levels = dict(wiki.taxonomy_folders(taxonomy["subjects"]["Algebra"]["fields"]))
        self.assertEqual(levels["groups/finite-groups/sylow-theory/p-subgroups"],
                         {"slug": "p-subgroups", "title": "p-subgroups", "description": ""})
        self.assertEqual(fixture.read("graph/roadmap/Algebra/groups/finite-groups/sylow-theory/README.md"),
                         "# Sylow theory\n\nSylow subgroups.\n\n- [p-subgroups](p-subgroups/README.md)\n")

    def test_dry_run_writes_nothing(self) -> None:
        fixture = Fixture(self)
        result = fixture.tool("parts", "Algebra/groups/big-topic", "--dry-run")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("dry run: nothing written in the checkout", result.stdout)
        self.assertIn("autoform move: 24 moves", result.stdout)
        self.assertEqual(fixture.git("status", "--porcelain"), "")

    def test_the_narrowed_copy_writes_what_the_whole_vault_does(self) -> None:
        arguments = ("nest", "Algebra/groups/big-topic", "first-1.md", "sub", "second-3.md", "--title", "Nested",
                     "--skip-checks")
        narrowed, whole = Fixture(self), Fixture(self)
        for fixture, extra in ((narrowed, ()), (whole, ("--whole-vault",))):
            result = fixture.tool(*arguments, *extra)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

        new = "Algebra/groups/big-topic/nested/README.md"
        self.assertEqual(narrowed.graph_files(new), whole.graph_files(new))
        self.assertEqual(narrowed.fragment(), whole.fragment())

    def test_nest_writes_ledger_rows_only_for_what_the_base_has(self) -> None:
        # The branch adds a page and a folder holding one after its base; nest moves them with pages the base has.
        fixture = Fixture(self)
        topic = "Algebra/groups/big-topic"
        added = {"fresh.md": "# Fresh\n\nPlanned.\n", "newer/README.md": "# Newer\n\n- [Inside](inside.md)\n",
                 "newer/inside.md": "# Inside\n\nPlanned.\n"}
        for page, text in added.items():
            fixture.add_page(f"{topic}/{page}", text)
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "pages new since the base")
        result = fixture.tool("nest", topic, "first-1.md", "fresh.md", "sub", "newer", "--title", "Nested")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for check in ("card_moves.py check", "fragments.py check", "autoform check"):
            self.assertIn(f"{check}: exit 0", result.stdout)
        self.assertTrue((fixture.root / f"graph/roadmap/{topic}/nested/newer/inside.md").is_file())
        moved = {(kind, row[kind]) for row in fixture.fragment() for kind in ("page", "folder") if kind in row}
        self.assertEqual(moved, {("page", f"{topic}/first-1"), ("folder", f"{topic}/sub"),
                                 ("page", f"{topic}/sub/inner-one"), ("page", f"{topic}/sub/inner-two")})
        # Main's page check of the change, the ledger's reconciliation with the base included, passes.
        for name in ("graph/check_pages.py", "graph/graph_batch.py", "graph/page_markup.py", "graph/site_markdown.yml",
                     "landing/merged_list.py"):
            fixture.write(f"scripts/{name}", (SCRIPTS.parent / name).read_text())
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "nest")
        check = subprocess.run([sys.executable, "scripts/graph/check_pages.py", "--base", fixture.base],
                               cwd=fixture.root, capture_output=True, text=True)
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        self.assertNotIn("when this row moves it", check.stdout + check.stderr)

    def test_nest_of_added_pages_alone_writes_no_fragment(self) -> None:
        fixture = Fixture(self)
        fixture.add_page("Algebra/groups/big-topic/fresh.md", "# Fresh\n\nPlanned.\n")
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "a page new since the base")
        result = fixture.tool("nest", "Algebra/groups/big-topic", "fresh.md", "--title", "Nested")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("ledger: 1 of the rows left out, for what the branch added, which has no old address: "
                      "Algebra/groups/big-topic/fresh\n", result.stdout)
        self.assertIn("ledger: no rows", result.stdout)
        self.assertIn("card_moves.py check: exit 0", result.stdout)
        self.assertFalse(list((fixture.root / "scripts/card-moves.d").glob("*.jsonl")))

    def test_nest_on_a_base_newer_than_main_leaves_out_what_main_lacks(self) -> None:
        # A branch stacked on unmerged work, given that work as --base: what has an old address is what main has.
        fixture = Fixture(self)
        fixture.add_page("Algebra/groups/big-topic/fresh.md", "# Fresh\n\nPlanned.\n")
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "a page new since main")
        result = fixture.tool("nest", "Algebra/groups/big-topic", "first-1.md", "fresh.md", "--title", "Nested",
                              "--base", fixture.git("rev-parse", "HEAD"))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual([row["page"] for row in fixture.fragment()], ["Algebra/groups/big-topic/first-1"])

    def test_nest_refuses_when_main_cannot_be_found(self) -> None:
        # Which pages have an old address is read from main alone: without origin/main, or with no merge base Git can
        # find, nest refuses and writes nothing, never taking --base or HEAD for main.
        fixture = Fixture(self)
        fixture.add_page("Algebra/groups/big-topic/fresh.md", "# Fresh\n\nPlanned.\n")
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "a page new since main")
        fixture.git("update-ref", "-d", "refs/remotes/origin/main")
        nest = ("nest", "Algebra/groups/big-topic", "first-1.md", "fresh.md", "--title", "Nested")
        for extra in ((), ("--plan-only",), ("--dry-run",)):
            for base in (fixture.base, fixture.git("rev-parse", "HEAD")):
                with self.subTest(extra=extra, base=base):
                    result = fixture.tool(*nest, "--base", base, *extra)
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    self.assertIn("there is no origin/main here: fetch origin/main first (nothing written)",
                                  result.stderr)
                    self.assertEqual(fixture.status(), "")
        # Another remote's main is never taken for main, whether stale (it lacks late.md, which main has: its move would
        # be left out) or ahead (it has fresh.md, which main lacks: a move from nowhere would be written).
        fixture = Fixture(self)
        fixture.add_page("Algebra/groups/big-topic/late.md", "# Late\n\nPlanned.\n")
        stale = fixture.base
        fixture.base = fixture.commit("main adds late.md")
        fixture.add_page("Algebra/groups/big-topic/fresh.md", "# Fresh\n\nPlanned.\n")
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "a page new since main")
        both = ("nest", "Algebra/groups/big-topic", "first-1.md", "late.md", "fresh.md", "--title", "Nested",
                "--base", "HEAD")
        fixture.git("update-ref", "-d", "refs/remotes/origin/main")
        for upstream in (stale, fixture.git("rev-parse", "HEAD")):
            for extra in ((), ("--plan-only",), ("--dry-run",)):
                with self.subTest(upstream=upstream, extra=extra):
                    fixture.git("update-ref", "refs/remotes/upstream/main", upstream)
                    result = fixture.tool(*both, *extra)
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    self.assertIn("there is no origin/main here: fetch origin/main first (nothing written)",
                                  result.stderr)
                    self.assertEqual(fixture.status(), "")
        fixture.git("update-ref", "refs/remotes/origin/main", fixture.base)
        result = fixture.tool(*both)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual([row["page"] for row in fixture.fragment()],
                         ["Algebra/groups/big-topic/first-1", "Algebra/groups/big-topic/late"])
        # A shallow clone holding both tips, the branch's and main's, but not their merge base.
        source = Fixture(self)
        source.git("checkout", "-q", "-b", "topic")
        source.add_page("Algebra/groups/big-topic/fresh.md", "# Fresh\n\nPlanned.\n")
        source.git("add", "-A")
        source.git("commit", "-q", "-m", "a page new since main")
        source.git("checkout", "-q", "main")
        source.write("notes.txt", "Main moves on.\n")
        source.git("add", "-A")
        source.git("commit", "-q", "-m", "main moves on")
        clone = copy.copy(source)
        clone.root = Path(tempfile.mkdtemp(prefix="regroup-shallow-")).resolve() / "clone"
        self.addCleanup(shutil.rmtree, clone.root.parent, True)
        subprocess.run(["git", "clone", "-q", "--depth=1", "--no-single-branch", "--branch", "topic",
                        source.root.as_uri(), str(clone.root)], check=True, capture_output=True)
        clone.claim()
        self.assertEqual(subprocess.run(["git", "-C", str(clone.root), "merge-base", "HEAD", "origin/main"],
                                        capture_output=True).returncode, 1)
        for extra in ((), ("--plan-only",), ("--dry-run",)):
            with self.subTest(extra=extra, clone="shallow"):
                result = clone.tool(*nest, "--base", "HEAD", *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn("and HEAD have no merge base Git can find here (a shallow clone?): fetch their history "
                              "first (nothing written)", result.stderr)
                self.assertEqual(clone.status(), "")

    def test_nest_adds_to_a_fragment_that_retires_a_statement(self) -> None:
        # The branch removed stray.md and retired it to planned.md in its own fragment: a retirement row names a page
        # but moves nothing. A nest that adds its rows to that fragment reads it, and main's page check passes.
        fixture = Fixture(self)
        topic = "Algebra/groups/big-topic"
        stray, planned = fixture.row_id(f"{topic}/stray.md"), fixture.row_id(f"{topic}/planned.md")
        (fixture.root / f"graph/roadmap/{topic}/stray.md").unlink()
        (fixture.root / fragments.link_path(stray)).unlink()
        name = f"{datetime.now(timezone.utc) - timedelta(hours=1):%Y%m%dT%H%M%S}Z-retire-stray.jsonl"
        fixture.write(f"scripts/card-moves.d/{name}", json.dumps({"statement": stray, "page": f"{topic}/stray",
                                                                  "replaced_by": planned}) + "\n")
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "retire stray")
        result = fixture.tool(*NEST, "--fragment", name)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("card_moves.py check: exit 0", result.stdout)
        rows = [json.loads(line) for line in fixture.read(f"scripts/card-moves.d/{name}").splitlines()]
        self.assertEqual([row.get("page") for row in rows], [f"{topic}/stray", f"{topic}/first-1"])
        for script in ("graph/check_pages.py", "graph/graph_batch.py", "graph/page_markup.py",
                       "graph/site_markdown.yml", "landing/merged_list.py"):
            fixture.write(f"scripts/{script}", (SCRIPTS.parent / script).read_text())
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "nest")
        check = subprocess.run([sys.executable, "scripts/graph/check_pages.py", "--base", fixture.base],
                               cwd=fixture.root, capture_output=True, text=True)
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

    def test_a_malformed_row_is_no_evidence_of_a_move(self) -> None:
        # The reviewer's rows: a "move" into the branch's fresh.md with a null article id, one with an id that is no
        # article id, one from an address outside the roadmap. None is a ledger row, so none stands for a prior move of
        # fresh.md: whether the fragment is named (--fragment) or already in --base (--base HEAD), nest refuses in every
        # mode, --skip-checks included, and nothing changes.
        fresh = "Algebra/groups/big-topic/fresh"
        rows = {"null id": {"page": "Algebra/other", "to": fresh, "article_id": None},
                "bad id": {"page": "Algebra/other", "to": fresh, "article_id": "af_bad"},
                "outside": {"page": "../outside", "to": fresh, "article_id": "af_000000000000000000000fff"}}
        for what, row in rows.items():
            fixture = Fixture(self)
            fixture.add_page(f"{fresh}.md", "# Fresh\n\nPlanned.\n")
            name = f"{datetime.now(timezone.utc) - timedelta(hours=1):%Y%m%dT%H%M%S}Z-mine.jsonl"
            fixture.write(f"scripts/card-moves.d/{name}", json.dumps(row) + "\n")
            fixture.git("add", "-A")
            fixture.git("commit", "-q", "-m", "a page new since main, and a malformed row")
            before = {path: path.read_bytes() for path in fixture.root.rglob("*")
                      if path.is_file() and not {".git", "__pycache__"} & set(path.parts)}
            for source in (("--fragment", name), ("--base", "HEAD")):
                for extra in ((), ("--skip-checks",), ("--plan-only",), ("--dry-run",)):
                    with self.subTest(what=what, source=source[0], extra=extra):
                        result = fixture.tool("nest", "Algebra/groups/big-topic", "fresh.md", "--title", "Nested",
                                              *source, *extra)
                        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                        self.assertIn(f"error: the ledger cannot be read: scripts/card-moves.d/{name} line 1: ",
                                      result.stderr)
                        self.assertIn("(nothing written)", result.stderr)
                        self.assertEqual({path: path.read_bytes() for path in fixture.root.rglob("*")
                                          if path.is_file() and not {".git", "__pycache__"} & set(path.parts)},
                                         before)
                        self.assertEqual(fixture.status(), "")

    def test_a_malformed_row_of_the_branch_s_fragment_refuses_before_anything_is_written(self) -> None:
        # Every row of the branch's own fragments is read whole before anything is planned: a row of the wrong shape or
        # type, a line that is no JSON, or a JSON array refuses, by file and line, with nothing written.
        page = "Algebra/groups/big-topic/first-2"
        lines = {"missing keys": json.dumps({"page": page}),
                 "null article id": json.dumps({"page": page, "to": f"{page}-moved", "article_id": None}),
                 "not JSON": '{"page": ' + json.dumps(page),
                 "array": json.dumps([page, f"{page}-moved", "af_000000000000000000000001"])}
        for (what, line), mode in zip(lines.items(), (NEST, NEST, NEST, PARTS)):
            for extra in ((), ("--dry-run",)):
                with self.subTest(what=what, mode=mode[0], extra=extra):
                    fixture = Fixture(self)
                    name = f"{datetime.now(timezone.utc) - timedelta(hours=1):%Y%m%dT%H%M%S}Z-mine.jsonl"
                    fixture.write(f"scripts/card-moves.d/{name}", line + "\n")
                    fixture.git("add", "-A")
                    fixture.git("commit", "-q", "-m", "a malformed row")
                    result = fixture.tool(*mode, "--fragment", name, *extra)
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    self.assertIn(f"error: the ledger cannot be read: scripts/card-moves.d/{name} line 1: ",
                                  result.stderr)
                    self.assertIn("(nothing written)", result.stderr)
                    self.assertNotIn("Traceback", result.stderr)
                    self.assertEqual(fixture.status(), "")


FIRST_1 = "Algebra/groups/big-topic/first-1"
FAR = "graph/roadmap/Algebra/groups/finite-groups/far.md"
NEST = ("nest", "Algebra/groups/big-topic", "first-1.md", "--title", "Nested")
PARTS = ("parts", "Algebra/groups/big-topic")


@unittest.skipUnless(shutil.which("git"), "git is needed")
def bad_base_fixture(case: unittest.TestCase) -> Fixture:
    """A fixture whose branch holds, after its base, a commit without the frozen ledger (`bad`), a base new-moves
    refuses, then the ledger back."""
    fixture = Fixture(case)
    fixture.git("rm", "-q", "scripts/card-moves.jsonl")
    fixture.bad = fixture.commit("a commit without the frozen ledger")
    fixture.write("scripts/card-moves.jsonl", "")
    fixture.commit("the frozen ledger back")
    return fixture


class PlanningAndMoves(unittest.TestCase):
    """What a regroup moves and refuses, on the fixture: links in any spelling and the files named by id, split
    placements, rows copied back whole, folder rows, the claims, list text, module splits, the base, and a stop part
    way."""

    def referrers(self, fixture: Fixture) -> None:
        """Links to first-1.md spelt otherwise than by its name, and an implementation note named by its node id,
        committed."""
        fixture.write(FAR, fixture.read(FAR).replace(
            "## Depends on", "Compare [the first result](../big-topic/%66irst-1.md) and [again](./../big-topic/"
            "first\\-1.md).\n\n## Depends on") + "- [First 1](../big-topic/%66irst%2D1.md)\n")
        fixture.write(f"graph/.implementation-notes/{FIRST_1}.md", "# Working note\n\nHandoff text.\n")
        fixture.base = fixture.commit("referrers")

    def test_links_in_any_spelling_and_files_named_by_id_move_as_autoform_moves_them(self) -> None:
        narrowed, whole = Fixture(self), Fixture(self)
        for fixture, extra in ((narrowed, ()), (whole, ("--whole-vault",))):
            self.referrers(fixture)
            result = fixture.tool(*NEST, *extra)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("autoform check: exit 0", result.stdout)
        far = narrowed.read(FAR)
        self.assertNotIn("../big-topic/%66irst", far)
        self.assertEqual(far.count("../big-topic/nested/first-1.md"), 3, far)
        self.assertFalse((narrowed.root / f"graph/.implementation-notes/{FIRST_1}.md").exists())
        self.assertTrue((narrowed.root / "graph/.implementation-notes/Algebra/groups/big-topic/nested/first-1.md").is_file())

        new = "Algebra/groups/big-topic/nested/README.md"
        self.assertEqual(narrowed.graph_files(new), whole.graph_files(new))
        self.assertEqual(narrowed.fragment(), whole.fragment())

    def test_a_field_nest_that_would_split_a_placement_is_refused(self) -> None:
        fixture = Fixture(self)
        fixture.write("library/MathlibExt/Algebra/Single.lean", module(["single", "single_two"]))
        fixture.add_page("Algebra/polynomials/single-two.md", "# Single two\n\nThe statement single_two.\n",
                         "Ext.single_two")
        fixture.write("graph/roadmap/Algebra/polynomials/README.md",
                      fixture.read("graph/roadmap/Algebra/polynomials/README.md") + "- [Single two](single-two.md)\n")
        fixture.base = fixture.commit("a second page of the module Single")
        result = fixture.tool("nest", "Algebra/polynomials", "single.md", "--title", "Alone", "--plan-only")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("MathlibExt/Algebra/Single", result.stderr)
        self.assertIn("Algebra/polynomials/single-two.md", result.stderr)
        both = fixture.tool("nest", "Algebra/polynomials", "single.md", "single-two.md", "--title", "Together")
        self.assertEqual(both.returncode, 0, both.stdout + both.stderr)
        self.assertEqual(fixture.taxonomy()["placements"]["MathlibExt/Algebra/Single"]["to"], "Algebra/polynomials/together")

    def test_rows_are_copied_back_whole_over_what_was_copied(self) -> None:
        # An editor changes another row's file while the copy is busy: the run writes only the files the copy changed,
        # and the editor's row stays.
        fixture = Fixture(self)
        other = fragments.link_path(fixture.row_id("Algebra/groups/finite-groups/README.md"))
        edit = (f"import fragments, json; p = Path({other!r}); row = json.loads(p.read_text()); "
                "row['extensions'] = {'org.autoform': {'navigation': 'topic'}}; p.write_bytes(fragments.dumps(row))")
        setup = ("from pathlib import Path\ncopy = r.copy_back\n"
                 f"def editor_then_copy(*args):\n    {edit}\n    copy(*args)\n"
                 "r.copy_back = editor_then_copy")
        result = fixture.hooked(setup, *NEST)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('"navigation": "topic"', fixture.read(other))
        self.assertIn(f"../roadmap/{FIRST_1.replace('first-1', 'nested/first-1')}.md",
                      [row["subject"][0]["uri"] for row in fixture.rows()])
        # An editor changes the very row that moves: an error, and the checkout keeps only the editor's change.
        fixture = Fixture(self)
        own = fragments.link_path(fixture.row_id(f"{FIRST_1}.md"))
        edit = f"p = Path({own!r}); p.write_text(p.read_text().replace('first-1.md\"}}]', 'first-1.md\", \"location\": {{}}}}]'))"
        setup = ("from pathlib import Path\ncopy = r.copy_back\n"
                 f"def editor_then_copy(*args):\n    {edit}\n    copy(*args)\n"
                 "r.copy_back = editor_then_copy")
        result = fixture.hooked(setup, *NEST)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("changed in the checkout", result.stderr)
        self.assertEqual(fixture.status().split(), ["M", own])

    def test_a_folder_page_below_a_folder_without_one_gets_a_folder_row(self) -> None:
        fixture = Fixture(self)
        article = fixture.add_page("Algebra/groups/big-topic/sub/wrapper/inner/README.md", "# Inner\n")
        fixture.base = fixture.commit("a folder page below a folder without one")
        result = fixture.tool("nest", "Algebra/groups/big-topic", "sub", "--title", "Nested")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn({"folder": "Algebra/groups/big-topic/sub/wrapper/inner",
                       "to": "Algebra/groups/big-topic/nested/sub/wrapper/inner", "article_id": article},
                      fixture.fragment())
        self.assertFalse([row for row in fixture.fragment() if row.get("page", "").endswith("/README")])
        cards = fixture.cards_check()
        self.assertEqual(cards.returncode, 0, cards.stdout + cards.stderr)

    def test_a_claimed_page_refuses_the_moves_unless_allowed(self) -> None:
        for extra in ((), ("--whole-vault",)):
            with self.subTest(extra):
                fixture = Fixture(self)
                fixture.claim(FIRST_1)
                result = fixture.tool(*NEST, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(f'{FIRST_1}: claimed ({{"by": "pr#7", "state": "in_work"}})', result.stderr)
                self.assertEqual(fixture.status(), "")
                result = fixture.tool(*NEST, *extra, "--allow-claimed")
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("claims checked", result.stdout)

    def test_parts_refuses_a_list_that_holds_other_lines(self) -> None:
        fixture = Fixture(self)
        readme = "graph/roadmap/Algebra/groups/big-topic/README.md"
        fixture.write(readme, fixture.read(readme).replace(
            "- [First 1](first-1.md)\n", "- [First 1](first-1.md)\n- [Companion](../finite-groups/far.md)\n"))
        fixture.base = fixture.commit("a companion link in the list")
        result = fixture.tool("parts", "Algebra/groups/big-topic")
        self.assertEqual(result.returncode, 1)
        self.assertIn("Companion", result.stderr)
        self.assertEqual(fixture.status(), "")

    def test_list_text_keeps_its_code(self) -> None:
        fixture = Fixture(self)
        readme = "graph/roadmap/Algebra/groups/big-topic/README.md"
        fixture.write(readme, fixture.read(readme).replace("- [First 1](first-1.md)",
                                                           "- [The `foo` lemma](first-1.md) about `bar`."))
        fixture.base = fixture.commit("code in the list")
        result = fixture.tool("parts", "Algebra/groups/big-topic", "--skip-checks")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        part = fixture.read("graph/roadmap/Algebra/groups/big-topic/part-01/README.md")
        self.assertIn("- [The `foo` lemma](first-1.md) about `bar`.", part)
        self.assertIn("- [The `foo` lemma](part-01/first-1.md) about `bar`.",
                      fixture.read(readme))

    def test_a_module_past_120_pages_is_split_as_generate_wiki_splits_it(self) -> None:
        fixture = Fixture(self)
        names = FIRST + [f"first_{number}" for number in range(13, 122)]
        fixture.write("library/MathlibExt/Algebra/First.lean", module(names, "Results of the first module"))
        readme = "graph/roadmap/Algebra/groups/big-topic/README.md"
        body = fixture.read(readme)
        for name in names[len(FIRST):]:
            slug = name.replace("_", "-")
            fixture.add_page(f"Algebra/groups/big-topic/{slug}.md", f"# {title(name)}\n", f"Ext.{name}")
            body += f"- [{title(name)}]({slug}.md)\n"
        fixture.write(readme, body)
        fixture.base = fixture.commit("a module of 121 pages")
        result = fixture.tool("by-module", "Algebra/groups/big-topic", "--plan-only")
        self.assertEqual(result.returncode, 0, result.stderr)
        made = [line.split()[1] for line in result.stdout.splitlines() if line.startswith("  + ")]
        generated = wiki.module_page("Results of the first module",
                                     [wiki.Container(title(name), name, []) for name in names], None)
        parts = [part.slug for part in generated.children]
        self.assertEqual(len(parts), 7)
        self.assertEqual(made[:8], ["Algebra/groups/big-topic/results-of-the-first-module/"] +
                         [f"Algebra/groups/big-topic/results-of-the-first-module/{slug}/" for slug in parts])
        self.assertIn("'First 1 to First 20'  navigation: transparent  (20 entries)", result.stdout)
        self.assertIn("'Part 7 of 7'  navigation: transparent  (1 entries)", result.stdout)

    def test_a_base_new_moves_refuses_is_refused_before_anything_is_written(self) -> None:
        fixture = bad_base_fixture(self)
        for extra in (("--dry-run",), ()):
            result = fixture.tool(*NEST, "--base", fixture.bad, *extra)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn("new-moves would refuse", result.stderr)
            self.assertEqual(fixture.status(), "")
        result = fixture.tool(*NEST, "--base", fixture.base)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_stop_part_way_puts_the_checkout_back(self) -> None:
        for extra, at in (((), "insert_new_rows"), ((), "write_fragment"), (("--whole-vault",), "fix_subjects")):
            with self.subTest(extra=extra, at=at):
                fixture = Fixture(self)
                result = fixture.hooked(f"def stop(*args, **kwargs):\n    raise KeyboardInterrupt\nr.{at} = stop",
                                        *NEST, *extra)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("every file this run wrote is as it was before the run", result.stderr)
                self.assertEqual(fixture.status(), "")
                retry = fixture.tool(*NEST, *extra)
                self.assertEqual(retry.returncode, 0, retry.stdout + retry.stderr)


NOTES = "graph/.implementation-notes"
NESTED_1 = "Algebra/groups/big-topic/nested/first-1"


@unittest.skipUnless(shutil.which("git"), "git is needed")
class CarriedFilesAndPlacements(unittest.TestCase):
    """The implementation notes a move carries, links to them, a rollback of only what the run wrote, and the
    placements a field nest moves."""

    def test_a_note_at_the_destination_is_refused_before_anything_is_written(self) -> None:
        for extra in ((), ("--dry-run",), ("--whole-vault",), ("--whole-vault", "--dry-run"), ("--plan-only",)):
            with self.subTest(extra):
                fixture = Fixture(self)
                fixture.write(f"{NOTES}/{FIRST_1}.md", "# Old note\n")
                fixture.write(f"{NOTES}/{NESTED_1}.md", "# A different note, already at the destination\n")
                fixture.base = fixture.commit("two notes")
                result = fixture.tool(*NEST, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn("exists, so", result.stderr)
                self.assertEqual(fixture.status(), "")
                self.assertEqual(fixture.read(f"{NOTES}/{NESTED_1}.md"),
                                 "# A different note, already at the destination\n")

    def test_a_rollback_puts_back_only_what_the_run_wrote(self) -> None:
        cases = [(extra, at, dirty) for extra, at in ((("--whole-vault",), None), ((), None),
                                                      (("--whole-vault",), "fix_subjects"), ((), "write_fragment"))
                 for dirty in (False, True)]
        for extra, at, dirty in cases:
            with self.subTest(extra=extra, at=at, dirty=dirty):
                fixture = Fixture(self)
                fixture.git("config", "status.showUntrackedFiles", "no")
                draft = fixture.root / "graph/roadmap/Algebra/unrelated-editor-draft.txt"
                draft.write_text("An editor's draft, never committed.\n")
                # An uncommitted edit of a page the move rewrites, which the rollback must keep as the editor left it.
                if dirty:
                    planned = "graph/roadmap/Algebra/groups/big-topic/planned.md"
                    fixture.write(planned, fixture.read(planned) + "\nAn uncommitted line.\n")
                before = {path: path.read_bytes() for path in (fixture.root / "graph").rglob("*") if path.is_file()}
                if at is None:
                    fixture.claim(FIRST_1)
                    result = fixture.tool(*NEST, *extra)
                    self.assertIn(f"{FIRST_1}: claimed", result.stderr)
                else:
                    result = fixture.hooked(f"def stop(*args, **kwargs):\n    raise KeyboardInterrupt\nr.{at} = stop",
                                            *NEST, *extra)
                self.assertNotEqual(result.returncode, 0)
                after = {path: path.read_bytes() for path in (fixture.root / "graph").rglob("*") if path.is_file()}
                self.assertEqual(after, before)
                self.assertEqual(sorted(path.name for path in (fixture.root / "scripts").glob("card-moves.d/*")), [])
                self.assertFalse((fixture.root / "graph/roadmap/Algebra/groups/big-topic/nested").exists())

    def test_links_to_the_notes_a_move_carries_are_rewritten(self) -> None:
        narrowed, whole = Fixture(self), Fixture(self)
        for fixture, extra in ((narrowed, ()), (whole, ("--whole-vault",))):
            fixture.write(f"{NOTES}/{FIRST_1}.md", "# Working note\n")
            fixture.write(FAR, fixture.read(FAR).replace(
                "## Depends on", "See [the note](../../../../.implementation-notes/Algebra/groups/big-topic/first-1.md)."
                "\n\n## Depends on"))
            fixture.base = fixture.commit("a link to a note")
            result = fixture.tool(*NEST, *extra)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        far = narrowed.read(FAR)
        self.assertIn("(../../../../.implementation-notes/Algebra/groups/big-topic/nested/first-1.md)", far)
        self.assertEqual(far, whole.read(FAR))

    def test_the_placements_a_nest_moves_come_from_what_its_pages_credit(self) -> None:
        def fixture_with_a_titled_module() -> Fixture:
            fixture = Fixture(self)
            taxonomy = fixture.taxonomy()
            taxonomy["placements"]["MathlibExt/Algebra/Shifted"] = {
                "to": "Algebra/polynomials", "title": "Shifted resolvents and row-sum bounds"}
            fixture.write_taxonomy(taxonomy)
            fixture.write("library/MathlibExt/Algebra/Shifted.lean", module(["shifted_one", "shifted_two"]))
            for folder, name in (("row-sum-bounds", "shifted_one"), ("other-card", "shifted_two")):
                slug = name.replace("_", "-")
                fixture.add_page(f"Algebra/polynomials/{folder}/README.md", f"# {folder}\n\n- [{title(name)}]({slug}.md)\n")
                fixture.add_page(f"Algebra/polynomials/{folder}/{slug}.md", f"# {title(name)}\n", f"Ext.{name}")
            readme = "graph/roadmap/Algebra/polynomials/README.md"
            fixture.write(readme, fixture.read(readme) + "- [Row-sum bounds](row-sum-bounds/README.md)\n"
                          "- [Other card](other-card/README.md)\n")
            fixture.base = fixture.commit("a module placed under a title no folder has")
            return fixture

        fixture = fixture_with_a_titled_module()
        result = fixture.tool("nest", "Algebra/polynomials", "row-sum-bounds", "--title", "Spectral bounds",
                              "--plan-only")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("MathlibExt/Algebra/Shifted", result.stderr)
        self.assertIn("Algebra/polynomials/other-card/shifted-two.md", result.stderr)
        result = fixture.tool("nest", "Algebra/polynomials", "row-sum-bounds", "other-card", "--title",
                              "Spectral bounds")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(fixture.taxonomy()["placements"]["MathlibExt/Algebra/Shifted"]["to"],
                         "Algebra/polynomials/spectral-bounds")


@unittest.skipUnless(shutil.which("git"), "git is needed")
class WholeVaultAndFragment(unittest.TestCase):
    """--whole-vault moves through the journal, a link written after the moves read the pages, the fragment made
    through the journal, and the --whole-vault preview."""

    def snapshot(self, fixture: Fixture) -> dict[str, bytes]:
        return {path.relative_to(fixture.root).as_posix(): path.read_bytes()
                for path in sorted(fixture.root.rglob("*")) if path.is_file() and ".git" not in path.parts
                and "__pycache__" not in path.parts}

    def test_whole_vault_moves_write_only_what_the_journal_kept(self) -> None:
        link = "\nSee also [First 1](../big-topic/first-1.md).\n"
        # An editor adds a link to the moved page on an outside page after the move's plan was read: the move writes
        # only its plan's files, so the page keeps the editor's text, and the rollback puts back every file the run
        # wrote, all of which the journal kept.
        fixture = Fixture(self)
        before = self.snapshot(fixture)
        setup = ("from pathlib import Path\nimport autoform_cli.move as m\nreal = m.plan_move\n"
                 "def plan_then_edit(*args, **kwargs):\n"
                 "    planned = real(*args, **kwargs)\n"
                 f"    far = Path({FAR!r}); far.write_text(far.read_text() + {link!r})\n"
                 "    return planned\n"
                 "m.plan_move = plan_then_edit\n"
                 "def stop(*args, **kwargs):\n    raise KeyboardInterrupt\n"
                 "r.fix_subjects = stop")
        result = fixture.hooked(setup, *NEST, "--whole-vault")
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("every file this run wrote is as it was before the run", result.stderr)
        after = self.snapshot(fixture)
        self.assertEqual(after.pop(FAR), before.pop(FAR) + link.encode())
        self.assertEqual(after, before)
        # An editor changes a file the plan changes, after the plan read it: refused before the move writes anything,
        # and the editor's change stays.
        fixture = Fixture(self)
        planned = "graph/roadmap/Algebra/groups/big-topic/planned.md"
        before = self.snapshot(fixture)
        setup = ("from pathlib import Path\nimport autoform_cli.move as m\nreal = m.plan_move\n"
                 "def plan_then_edit(*args, **kwargs):\n"
                 "    planned = real(*args, **kwargs)\n"
                 f"    page = Path({planned!r}); page.write_text(page.read_text() + 'An edit.\\n')\n"
                 "    return planned\n"
                 "m.plan_move = plan_then_edit")
        result = fixture.hooked(setup, *NEST, "--whole-vault")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("changed after the move read it", result.stderr)
        after = self.snapshot(fixture)
        self.assertEqual(after.pop(planned), before.pop(planned) + b"An edit.\n")
        self.assertEqual(after, before)

    def test_a_link_written_after_the_moves_read_the_pages_undoes_the_apply(self) -> None:
        # A prose link, before the dependency section.
        link = "See also [First 1](../big-topic/first-1.md).\n\n"
        edit = f"far = Path({FAR!r}); far.write_text(far.read_text().replace('## Depends on', {link!r} + '## Depends on'))"
        hooks = {
            # --whole-vault: right after the move's plan is read, before apply_move.
            ("--whole-vault",): ("from pathlib import Path\nimport autoform_cli.move as m\nreal = m.plan_move\n"
                                 "def plan_then_edit(*args, **kwargs):\n"
                                 "    planned = real(*args, **kwargs)\n"
                                 f"    {edit}\n"
                                 "    return planned\n"
                                 "m.plan_move = plan_then_edit"),
            # The default mode: after the copy read the pages and moved them, before the copy is written back.
            (): ("from pathlib import Path\nreal = r.copy_back\n"
                 "def edit_then_copy(*args):\n"
                 f"    {edit}\n"
                 "    real(*args)\n"
                 "r.copy_back = edit_then_copy"),
        }
        for extra, setup in hooks.items():
            with self.subTest(extra):
                fixture = Fixture(self)
                before = self.snapshot(fixture)
                result = fixture.hooked(setup, *NEST, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn("still name what moved by its old path", result.stderr)
                self.assertIn("every file this run wrote is as it was before the run", result.stderr)
                after = self.snapshot(fixture)
                self.assertEqual(after.pop(FAR), before.pop(FAR).replace(b"## Depends on", link.encode() + b"## Depends on"))
                self.assertEqual(after, before)
                # The editor's link resolves again, as the moved page is back.
                self.assertTrue((fixture.root / FAR).parent.joinpath("../big-topic/first-1.md").resolve().is_file())

    def test_an_interrupt_while_the_fragment_is_made_leaves_no_fragment(self) -> None:
        during = ("import os\nreal = r.write_fragment\n"
                  "def interrupted(*args, **kwargs):\n"
                  "    def stop(*a, **k):\n        raise KeyboardInterrupt\n"
                  "    fdopen, os.fdopen = os.fdopen, stop\n"
                  "    try:\n        return real(*args, **kwargs)\n"
                  "    finally:\n        os.fdopen = fdopen\n"
                  "r.write_fragment = interrupted")
        after = ("real = r.write_fragment\n"
                 "def interrupted(*args, **kwargs):\n"
                 "    real(*args, **kwargs)\n"
                 "    raise KeyboardInterrupt\n"
                 "r.write_fragment = interrupted")
        for extra, setup in (((), during), (("--whole-vault",), during), ((), after)):
            with self.subTest(extra=extra, after_return=setup is after):
                fixture = Fixture(self)
                before = self.snapshot(fixture)
                result = fixture.hooked(setup, *NEST, *extra)
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("every file this run wrote is as it was before the run", result.stderr)
                self.assertEqual(self.snapshot(fixture), before)
                self.assertFalse((fixture.root / "scripts/card-moves.d").exists())
                check = subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check", "--base", fixture.base],
                                       cwd=fixture.root, capture_output=True, text=True)
                self.assertEqual(check.returncode, 0, check.stderr)

    def test_a_whole_vault_dry_run_previews_what_the_default_dry_run_does(self) -> None:
        fixture = Fixture(self)
        default = fixture.tool(*NEST, "--dry-run")
        whole = fixture.tool(*NEST, "--dry-run", "--whole-vault")
        self.assertEqual(default.returncode, 0, default.stderr)
        self.assertEqual(whole.returncode, 0, whole.stderr)
        self.assertEqual([line for line in default.stdout.splitlines() if not line.startswith("dry run with")],
                         [line for line in whole.stdout.splitlines() if not line.startswith("dry run with")])
        self.assertEqual(fixture.status(), "")


PLANNED = "graph/roadmap/Algebra/groups/big-topic/planned.md"


@unittest.skipUnless(shutil.which("git"), "git is needed")
class SavesDuringTheRun(unittest.TestCase):
    """A save by someone else during the run, which the rollback leaves and names, and read-back cards, which keep
    their bytes."""

    def snapshot(self, fixture: Fixture) -> dict[str, bytes]:
        return {path.relative_to(fixture.root).as_posix(): path.read_bytes()
                for path in sorted(fixture.root.rglob("*")) if path.is_file() and ".git" not in path.parts
                and "__pycache__" not in path.parts}

    def test_a_rollback_leaves_a_file_someone_else_changed_during_the_run(self) -> None:
        # --whole-vault: the editor saves planned.md after the journal read it, just before apply_move, which refuses
        # it; the rollback must not put the old bytes over the editor's.
        fixture = Fixture(self)
        before = self.snapshot(fixture)
        setup = ("from pathlib import Path\nimport autoform_cli.move as m\nreal = m.apply_move\n"
                 "def edit_then_apply(plan):\n"
                 f"    page = Path({PLANNED!r}); page.write_text(page.read_text() + 'An editor line.\\n')\n"
                 "    return real(plan)\n"
                 "m.apply_move = edit_then_apply")
        result = fixture.hooked(setup, *NEST, "--whole-vault")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("changed after it was read", result.stderr)
        after = self.snapshot(fixture)
        self.assertEqual(after.pop(PLANNED), before.pop(PLANNED) + b"An editor line.\n")
        self.assertEqual(after, before)
        # The default mode: the editor changes planned.md, which this run rewrote, while the moves are checked; the
        # change, an old-path link, undoes the apply, and planned.md is left as the editor left it, and named.
        fixture = Fixture(self)
        before = self.snapshot(fixture)
        setup = ("from pathlib import Path\nreal = r.affected\n"
                 "def edit_then_check(*args, **kwargs):\n"
                 "    if kwargs.get('left'):\n"
                 f"        page = Path({PLANNED!r}); page.write_text(page.read_text() + 'See [First 1](first-1.md).\\n')\n"
                 "    return real(*args, **kwargs)\n"
                 "r.affected = edit_then_check")
        result = fixture.hooked(setup, *NEST)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("changed during the run by someone else and were not restored", result.stderr)
        self.assertIn(PLANNED.split("graph/", 1)[1], result.stderr)
        self.assertNotIn("every file this run wrote is as it was before the run", result.stderr)
        after = self.snapshot(fixture)
        edited = after.pop(PLANNED)
        self.assertTrue(edited.endswith(b"See [First 1](first-1.md).\n"))
        self.assertIn(b"(nested/first-1.md)", edited)
        before.pop(PLANNED)
        self.assertEqual(after, before)

    def test_the_journal_restores_only_what_this_run_left(self) -> None:
        root = Path(tempfile.mkdtemp(prefix="regroup-journal-")).resolve()
        self.addCleanup(shutil.rmtree, root, True)
        (root / "mine.md").write_bytes(b"before\n")
        (root / "theirs.md").write_bytes(b"before\n")
        (root / "kept.md").write_bytes(b"before\n")
        journal = regroup.Journal()
        journal.write(root / "mine.md", b"this run\n", base=b"before\n")
        journal.write(root / "theirs.md", b"this run\n", base=b"before\n")
        journal.write(root / "new" / "made.md", b"this run\n", base=None)
        journal.keep(root / "kept.md")
        (root / "theirs.md").write_bytes(b"someone else\n")
        (root / "kept.md").write_bytes(b"someone else\n")
        left, changed, kept = journal.undo()
        self.assertEqual((left, changed, kept), ([], [str(root / "theirs.md")], []))
        self.assertEqual((root / "mine.md").read_bytes(), b"before\n")
        self.assertEqual((root / "theirs.md").read_bytes(), b"someone else\n")
        self.assertEqual((root / "kept.md").read_bytes(), b"someone else\n")
        self.assertFalse((root / "new").exists())

    def test_the_journal_never_puts_back_whole_a_write_made_over_someone_else_s_change(self) -> None:
        # The run writes a file, someone else changes it, and the run writes it again, over that change: the rollback
        # leaves it as it is, named, rather than put back the bytes from before over the change.
        root = Path(tempfile.mkdtemp(prefix="regroup-journal-")).resolve()
        self.addCleanup(shutil.rmtree, root, True)
        page = root / "page.md"
        page.write_bytes(b"before\n")
        journal = regroup.Journal()
        journal.write(page, b"this run\n", base=b"before\n")
        page.write_bytes(b"this run, and someone else\n")
        journal.write(page, b"this run again, over someone else\n", base=b"this run, and someone else\n")
        self.assertEqual(journal.undo(), ([], [str(page)], []))
        self.assertEqual(page.read_bytes(), b"this run again, over someone else\n")

    def test_a_read_back_card_linking_to_a_moved_page_is_reported_not_refused(self) -> None:
        card = "graph/readbacks/Algebra/groups/finite-groups/far/Ext.far.md"
        text = "# Reading\n\nIt reads [First 1](../../../../../roadmap/Algebra/groups/big-topic/first-1.md).\n"
        trees = []
        for extra in ((), ("--whole-vault",)):
            with self.subTest(extra):
                fixture = Fixture(self)
                fixture.write(card, text)
                fixture.base = fixture.commit("a read-back card linking to first-1")
                result = fixture.tool(*NEST, *extra)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("links to what this moves; read-backs keep their bytes", result.stdout)
                self.assertEqual(fixture.read(card), text)
                trees.append(fixture.graph_files("Algebra/groups/big-topic/nested/README.md"))
        self.assertEqual(trees[:1], trees[1:])


@unittest.skipUnless(shutil.which("git"), "git is needed")
class WholeWrites(unittest.TestCase):
    """Every write whole or not at all, and a stop right after any write of the run, apply_move's included."""

    def snapshot(self, fixture: Fixture) -> dict[str, bytes]:
        return {path.relative_to(fixture.root).as_posix(): path.read_bytes()
                for path in sorted(fixture.root.rglob("*")) if path.is_file() and ".git" not in path.parts
                and "__pycache__" not in path.parts}

    def assert_restored(self, fixture: Fixture, before: dict[str, bytes], result) -> None:
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("every file this run wrote is as it was before the run", result.stderr)
        self.assertEqual(self.snapshot(fixture), before)
        self.assertEqual(fixture.status(), "")

    def test_a_short_write_leaves_the_file_whole(self) -> None:
        # A real short write: the file size limit set, for the first write of a row's own file (the moved row's, copied
        # back, or the new folder's), one byte short of its data. Every write of the run stages its file first (stage),
        # so the limit is set around that.
        setup = ("import resource, signal\nfrom pathlib import Path\nreal = r.stage\nlimited_once = []\n"
                 "def limited(path, data, mode=None):\n"
                 "    if limited_once or 'links' not in Path(path).parts:\n        return real(path, data, mode)\n"
                 "    limited_once.append(path)\n"
                 "    signal.signal(signal.SIGXFSZ, signal.SIG_IGN)\n"
                 "    soft, hard = resource.getrlimit(resource.RLIMIT_FSIZE)\n"
                 "    resource.setrlimit(resource.RLIMIT_FSIZE, (len(data) - 1, hard))\n"
                 "    try:\n        return real(path, data, mode)\n"
                 "    finally:\n        resource.setrlimit(resource.RLIMIT_FSIZE, (soft, hard))\n"
                 "r.stage = limited")
        for extra in ((), ("--whole-vault",)):
            with self.subTest(extra):
                fixture = Fixture(self)
                before = self.snapshot(fixture)
                result = fixture.hooked(setup, *NEST, *extra)
                self.assertIn("File too large", result.stderr)
                self.assert_restored(fixture, before, result)
                self.assertFalse(list((fixture.root / "graph/links").rglob(".*partial")))

    def test_a_stop_right_after_any_write_is_undone(self) -> None:
        # Right after apply_move succeeded, before anything else of the run.
        fixture = Fixture(self)
        before = self.snapshot(fixture)
        result = fixture.hooked("import autoform_cli.move as m\nreal = m.apply_move\n"
                                "def applied_then_stop(plan):\n    real(plan)\n    raise KeyboardInterrupt\n"
                                "m.apply_move = applied_then_stop", *NEST, "--whole-vault")
        self.assert_restored(fixture, before, result)
        # And right after each of the run's own writes in turn, in both modes, until the run finishes.
        for extra in ((), ("--whole-vault",)):
            for number in range(1, 30):
                with self.subTest(extra=extra, after_write=number):
                    fixture = Fixture(self)
                    before = self.snapshot(fixture)
                    # Each write or removal of the run goes through Journal._act, once the file is checked.
                    setup = ("real = r.Journal._act\ncount = [0]\n"
                             "def act_then_stop(*args, **kwargs):\n"
                             "    real(*args, **kwargs)\n"
                             "    count[0] += 1\n"
                             f"    if count[0] == {number}:\n        raise KeyboardInterrupt\n"
                             "r.Journal._act = act_then_stop\n"
                             "r.run_checks = lambda *args, **kwargs: []")
                    result = fixture.hooked(setup, *NEST, *extra)
                    if result.returncode == 0:
                        break
                    self.assert_restored(fixture, before, result)
            self.assertGreater(number, 3, "the run makes several writes of its own")

    def test_the_journal_counts_a_planned_write_as_the_run_s_own(self) -> None:
        root = Path(tempfile.mkdtemp(prefix="regroup-journal-")).resolve()
        self.addCleanup(shutil.rmtree, root, True)
        (root / "moved.md").write_bytes(b"page\n")
        (root / "edited.md").write_bytes(b"before\n")
        (root / "untouched.md").write_bytes(b"before\n")
        journal = regroup.Journal()
        # As run_moves_journaled marks a move's plan before apply_move: a removal, a new file and an edit.
        journal.mark(root / "moved.md", None)
        journal.parents(root / "new" / "moved.md")
        journal.mark(root / "new" / "moved.md", b"page\n")
        journal.mark(root / "edited.md", b"after\n")
        journal.mark(root / "untouched.md", b"after\n")
        # apply_move then writes them all but the last.
        (root / "new").mkdir()
        (root / "moved.md").rename(root / "new" / "moved.md")
        (root / "edited.md").write_bytes(b"after\n")
        self.assertEqual(journal.undo(), ([], [], []))
        self.assertEqual((root / "moved.md").read_bytes(), b"page\n")
        self.assertEqual((root / "edited.md").read_bytes(), b"before\n")
        self.assertEqual((root / "untouched.md").read_bytes(), b"before\n")
        self.assertFalse((root / "new").exists())


@unittest.skipUnless(shutil.which("git"), "git is needed")
class RefusedMoves(unittest.TestCase):
    """Autoform refuses a move because an editor deleted its source or made its destination: the rollback leaves the
    editor's change."""

    SOURCE = f"graph/roadmap/{FIRST_1}.md"
    DESTINATION = f"graph/roadmap/{NESTED_1}.md"

    def snapshot(self, fixture: Fixture) -> dict[str, bytes]:
        return {path.relative_to(fixture.root).as_posix(): path.read_bytes()
                for path in sorted(fixture.root.rglob("*")) if path.is_file() and ".git" not in path.parts
                and "__pycache__" not in path.parts}

    def test_an_editor_s_change_that_makes_the_move_refused_stays(self) -> None:
        edits = {
            "delete-source": f"Path({self.SOURCE!r}).unlink()",
            # A copy of the source at the destination: the very bytes the move would have written there.
            "create-destination": (f"Path({self.DESTINATION!r}).parent.mkdir(parents=True, exist_ok=True); "
                                   f"Path({self.DESTINATION!r}).write_bytes(Path({self.SOURCE!r}).read_bytes())"),
        }
        hooks = {
            # --whole-vault: after the journal recorded the move, just before apply_move, which refuses it.
            ("--whole-vault",): ("from pathlib import Path\nimport autoform_cli.move as m\nreal = m.apply_move\n"
                                 "def edit_then_apply(plan):\n    EDIT\n    return real(plan)\n"
                                 "m.apply_move = edit_then_apply"),
            # The default mode: after the copy moved, before it is copied back, which refuses it.
            (): ("from pathlib import Path\nreal = r.copy_back\n"
                 "def edit_then_copy(*args):\n    EDIT\n    real(*args)\n"
                 "r.copy_back = edit_then_copy"),
        }
        for name, edit in edits.items():
            for extra, setup in hooks.items():
                with self.subTest(edit=name, extra=extra):
                    fixture = Fixture(self)
                    before = self.snapshot(fixture)
                    result = fixture.hooked(setup.replace("EDIT", edit), *NEST, *extra)
                    self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                    self.assertIn("every file this run wrote is as it was before the run", result.stderr)
                    after = self.snapshot(fixture)
                    expected = dict(before)
                    if name == "delete-source":
                        del expected[self.SOURCE]
                    else:
                        expected[self.DESTINATION] = before[self.SOURCE]
                    self.assertEqual(after, expected)
                    self.assertFalse((fixture.root / "scripts/card-moves.d").exists())


@unittest.skipUnless(shutil.which("git"), "git is needed")
class KeptCopies(unittest.TestCase):
    """Autoform cannot put a file back and keeps a new copy of it, as in its own
    test_a_file_the_undo_cannot_put_back_keeps_its_new_copy: the rollback puts the source back and the copy goes."""

    def snapshot(self, fixture: Fixture) -> dict[str, bytes]:
        return {path.relative_to(fixture.root).as_posix(): path.read_bytes()
                for path in sorted(fixture.root.rglob("*")) if path.is_file() and ".git" not in path.parts
                and "__pycache__" not in path.parts}

    def test_a_copy_autoform_keeps_when_its_undo_cannot_put_the_source_back_is_rolled_back(self) -> None:
        # As in Autoform's test: the read-back fails, and the source's old path cannot take it back, as on a full disk,
        # so apply_move keeps the new copy and names the source in MoveError.left.
        source = f"graph/roadmap/{FIRST_1}.md"
        setup = ("from pathlib import Path\nimport autoform_cli.move as m\nimport autoform_cli.annotation_writer as w\n"
                 f"m._read_back = lambda *args, **kwargs: [{NESTED_1!r} + ': reads back otherwise']\n"
                 "real = w.atomic_write\n"
                 "def full_disk(path, *args, **kwargs):\n"
                 f"    if Path(path).resolve() == Path({source!r}).resolve():\n"
                 "        raise OSError('No space left on device')\n"
                 "    return real(path, *args, **kwargs)\n"
                 "w.atomic_write = full_disk")
        fixture = Fixture(self)
        before = self.snapshot(fixture)
        result = fixture.hooked(setup, *NEST, "--whole-vault")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(f"autoform move could not restore roadmap/{FIRST_1}.md", result.stderr)
        self.assertIn("kept, since", result.stderr)
        self.assertIn("every file this run wrote is as it was before the run", result.stderr)
        self.assertEqual(self.snapshot(fixture), before)
        self.assertEqual(fixture.status(), "")


@unittest.skipUnless(shutil.which("git"), "git is needed")
class OnlyCopies(unittest.TestCase):
    """A rollback never deletes the only copy left of a file's bytes from before the run."""

    SOURCE = f"graph/roadmap/{FIRST_1}.md"
    DESTINATION = f"graph/roadmap/{NESTED_1}.md"
    EDITOR = b"# First 1\n\nAn editor's version, saved at the old path.\n"

    def snapshot(self, fixture: Fixture) -> dict[str, bytes]:
        return {path.relative_to(fixture.root).as_posix(): path.read_bytes()
                for path in sorted(fixture.root.rglob("*")) if path.is_file() and ".git" not in path.parts
                and "__pycache__" not in path.parts}

    def test_the_copy_of_an_uncommitted_page_is_kept_while_its_old_path_holds_another_version(self) -> None:
        hooks = {
            # The editor saves another version at the old path just before apply_move's read-back, which
            # refuses; Autoform cannot put the page back over the editor's version and keeps its new copy.
            ("--whole-vault",): ("from pathlib import Path\nimport autoform_cli.move as m\nreal = m._read_back\n"
                                 "def edit_then_read(*args, **kwargs):\n"
                                 f"    Path({self.SOURCE!r}).write_bytes({self.EDITOR!r})\n"
                                 "    return real(*args, **kwargs)\n"
                                 "m._read_back = edit_then_read"),
            # The default mode: the editor saves at the old path once the copy is written back, and the run is stopped.
            (): ("from pathlib import Path\nreal = r.copy_back\n"
                 "def copy_then_edit(*args):\n"
                 "    real(*args)\n"
                 f"    Path({self.SOURCE!r}).write_bytes({self.EDITOR!r})\n"
                 "    raise KeyboardInterrupt\n"
                 "r.copy_back = copy_then_edit"),
        }
        sentences = {
            # The page's new copy holds its very bytes, and, with a link the move rewrites, a copy with other bytes.
            "same bytes": "An uncommitted sentence.\n",
            "rewritten copy": "An uncommitted sentence, after [First 2](first-2.md).\n",
        }
        for case, sentence in sentences.items():
            for extra, setup in hooks.items():
                with self.subTest(case=case, extra=extra):
                    fixture = Fixture(self)
                    fixture.write(self.SOURCE, fixture.read(self.SOURCE) + sentence)
                    before = self.snapshot(fixture)
                    result = fixture.hooked(setup, *NEST, *extra)
                    self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                    self.assertNotIn("every file this run wrote is as it was before the run", result.stderr)
                    self.assertRegex(result.stderr, r"original of \S*/big-topic/first-1\.md kept at "
                                                    r"\S*/big-topic/nested/first-1\.md; \S*/big-topic/first-1\.md "
                                                    r"holds someone else's version")
                    after = self.snapshot(fixture)
                    self.assertEqual(after.pop(self.SOURCE), self.EDITOR)
                    copy = after.pop(self.DESTINATION).decode()
                    self.assertIn("An uncommitted sentence", copy)
                    before.pop(self.SOURCE)
                    self.assertEqual(after, before)

    def test_the_journal_never_removes_the_only_copy_of_a_file_s_bytes_from_before(self) -> None:
        root = Path(tempfile.mkdtemp(prefix="regroup-journal-")).resolve()
        self.addCleanup(shutil.rmtree, root, True)
        for paired in (True, False):
            with self.subTest(paired=paired):
                source, copy = root / f"page-{paired}.md", root / "new" / f"page-{paired}.md"
                source.write_bytes(b"original\n")
                journal = regroup.Journal()
                if paired:
                    journal.copies[copy.resolve()] = source.resolve()
                journal.mark(source, None)
                journal.parents(copy)
                # The copy as the move rewrote it, or with the very bytes (found without the pair).
                moved = b"original, rewritten\n" if paired else b"original\n"
                journal.mark(copy, moved)
                copy.parent.mkdir(exist_ok=True)
                copy.write_bytes(moved)
                source.unlink()
                source.write_bytes(b"someone else\n")
                left, changed, kept = journal.undo()
                self.assertEqual(left, [])
                self.assertEqual(changed, [str(source)])
                self.assertEqual(kept, [f"original of {source} kept at {copy}; {source} holds someone else's version"])
                self.assertEqual(copy.read_bytes(), moved)
                # Once the old path holds its bytes again, the copy goes.
                source.write_bytes(b"original\n")
                journal = regroup.Journal()
                if paired:
                    journal.copies[copy.resolve()] = source.resolve()
                journal.saved[source], journal.wrote[source] = (b"original\n", 0o100644), [None]
                journal.saved[copy], journal.wrote[copy] = (None, None), [moved]
                source.unlink()
                self.assertEqual(journal.undo(), ([], [], []))
                self.assertEqual(source.read_bytes(), b"original\n")
                self.assertFalse(copy.exists())


@unittest.skipUnless(shutil.which("git"), "git is needed")
class LiveJudgement(unittest.TestCase):
    """Every step of the rollback judges a file on its live bytes: a save to a file the rollback has not yet removed,
    made while it puts back another file, stays."""

    SOURCE = f"graph/roadmap/{FIRST_1}.md"
    DESTINATION = f"graph/roadmap/{NESTED_1}.md"
    SENTENCE = b"An editor's sentence, saved during the rollback.\n"

    def snapshot(self, fixture: Fixture) -> dict[str, bytes]:
        return {path.relative_to(fixture.root).as_posix(): path.read_bytes()
                for path in sorted(fixture.root.rglob("*")) if path.is_file() and ".git" not in path.parts
                and "__pycache__" not in path.parts}

    def test_a_save_while_the_rollback_puts_back_another_file_stays(self) -> None:
        # The run is stopped once the ledger fragment is written. While the rollback puts back one file (DURING), the
        # editor saves the new copy of first-1.md, if it is still there. DURING is first-2.md or the folder's README.md, and the old
        # path first-1.md itself, after which the copy is always still to be judged. The hook wraps whichever of install
        # and stage the rollback writes through.
        during = [((), "first-2.md"), (("--whole-vault",), "README.md"), ((), "first-1.md"),
                  (("--whole-vault",), "first-1.md")]
        for extra, name in during:
            with self.subTest(extra=extra, during=name):
                fixture = Fixture(self)
                before = self.snapshot(fixture)
                setup = ("from pathlib import Path\nundoing = [False]\nreal_undo = r.Journal.undo\n"
                         "def undo(self):\n    undoing[0] = True\n    return real_undo(self)\n"
                         "r.Journal.undo = undo\n"
                         f"destination, marker = Path({self.DESTINATION!r}), Path('editor-saved')\n"
                         "def editor_saves(path):\n"
                         f"    if (undoing[0] and not marker.exists() and Path(path).name == {name!r} "
                         "and Path(path).parent.name == 'big-topic' and destination.exists()):\n"
                         f"        destination.write_bytes(destination.read_bytes() + {self.SENTENCE!r})\n"
                         "        marker.write_text('')\n"
                         "for name in ('install', 'stage'):\n"
                         "    if hasattr(r, name):\n"
                         "        def wrapped(path, *args, real=getattr(r, name), **kwargs):\n"
                         "            editor_saves(path)\n"
                         "            return real(path, *args, **kwargs)\n"
                         "        setattr(r, name, wrapped)\n"
                         "real_fragment = r.write_fragment\n"
                         "def fragment_then_stop(*args, **kwargs):\n"
                         "    real_fragment(*args, **kwargs)\n    raise KeyboardInterrupt\n"
                         "r.write_fragment = fragment_then_stop")
                result = fixture.hooked(setup, *NEST, *extra)
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                after = self.snapshot(fixture)
                saved = after.pop("editor-saved", None) is not None
                if name == "first-1.md":
                    self.assertTrue(saved, "the copy is still to be judged when the old path is put back")
                if not saved:
                    # At this head the copy was already judged and removed when DURING was put back: nothing to keep.
                    self.assertIn("every file this run wrote is as it was before the run", result.stderr)
                    self.assertEqual(after, before)
                    continue
                self.assertNotIn("every file this run wrote is as it was before the run", result.stderr)
                self.assertIn("changed during the run by someone else and were not restored", result.stderr)
                self.assertIn(self.DESTINATION.removeprefix("graph/"), result.stderr)
                self.assertTrue(after.pop(self.DESTINATION).endswith(self.SENTENCE))
                self.assertEqual(after, before)

    def test_the_journal_judges_a_waiting_copy_again_just_before_removing_it(self) -> None:
        # A copy journaled after its old path waits for it; while the old path is put back, the editor saves the copy.
        # The copy is judged again on its live bytes before anything removes it: it is someone else's now, and stays.
        root = Path(tempfile.mkdtemp(prefix="regroup-journal-")).resolve()
        self.addCleanup(shutil.rmtree, root, True)
        source, copy = root / "page.md", root / "new" / "page.md"
        source.write_bytes(b"original\n")
        journal = regroup.Journal()
        journal.copies[copy.resolve()] = source.resolve()
        journal.mark(source, None)
        journal.parents(copy)
        journal.mark(copy, b"original, moved\n")
        copy.parent.mkdir()
        copy.write_bytes(b"original, moved\n")
        source.unlink()
        # The journal lists the old path first, so the rollback meets the copy first, while the old path is empty.
        name = "stage" if hasattr(regroup, "stage") else "install"
        real = getattr(regroup, name)

        def editor_saves_the_copy(path, *args, **kwargs):
            if Path(path) == source:
                copy.write_bytes(copy.read_bytes() + b"An editor's sentence.\n")
            return real(path, *args, **kwargs)

        with unittest.mock.patch.object(regroup, name, editor_saves_the_copy):
            outcome = journal.undo()
        self.assertEqual(source.read_bytes(), b"original\n")
        self.assertEqual(copy.read_bytes(), b"original, moved\nAn editor's sentence.\n")
        self.assertEqual(outcome, ([], [str(copy)], []))


@unittest.skipUnless(shutil.which("git"), "git is needed")
class WritesOverTheVersionRead(unittest.TestCase):
    """A save during a run that would otherwise succeed is never written over: every write of the apply checks the
    file still holds the version it was made from."""

    def snapshot(self, fixture: Fixture) -> dict[str, bytes]:
        return {path.relative_to(fixture.root).as_posix(): path.read_bytes()
                for path in sorted(fixture.root.rglob("*")) if path.is_file() and ".git" not in path.parts
                and "__pycache__" not in path.parts}

    def test_a_save_to_a_later_source_while_the_moves_are_written_stays(self) -> None:
        # Nest two pages; right after the first one's new copy appears in the checkout, the editor saves new prose in the
        # second page, still at its old path.
        second = "graph/roadmap/Algebra/groups/big-topic/first-2.md"
        prose = b"New prose, saved while the regroup ran.\n"
        setup = ("import os\nfrom pathlib import Path\nreal = os.replace\nsaved = []\n"
                 "def replace_then_edit(source, target, *args, **kwargs):\n"
                 "    real(source, target, *args, **kwargs)\n"
                 "    if not saved and str(target).endswith('big-topic/nested/first-1.md'):\n"
                 f"        page = Path({second!r}); page.write_bytes(page.read_bytes() + {prose!r})\n"
                 "        saved.append(True)\n"
                 "os.replace = replace_then_edit")
        arguments = ("nest", "Algebra/groups/big-topic", "first-1.md", "first-2.md", "--title", "Nested")
        for extra in ((), ("--whole-vault",)):
            with self.subTest(extra=extra):
                fixture = Fixture(self)
                before = self.snapshot(fixture)
                result = fixture.hooked(setup, *arguments, *extra)
                after = self.snapshot(fixture)
                # The prose is somewhere, whole: never written over by the text the run read before.
                holding = [path for path, data in after.items() if prose in data]
                self.assertEqual(len(holding), 1, (holding, result.stdout + result.stderr))
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                # Refused by this run's own check before the old path's removal, or, with --whole-vault, by apply_move's
                # (first-2.md links to first-1.md, so the first move rewrites it, and finds it changed).
                self.assertRegex(result.stderr, r"big-topic/first-2\.md: (changed during the run|not written: it "
                                                r"changed after it was read)")
                self.assertEqual(after.pop(second), before.pop(second) + prose)
                self.assertEqual(after, before)

    def test_a_save_to_the_taxonomy_before_it_is_written_stays(self) -> None:
        # A field nest edits the taxonomy's core and the placements it moves; once the plan is made, another field's
        # description is saved in the core, or a title in one of those placements.
        edits = {"graph/taxonomy.json": ('"description": "Groups."', '"description": "Groups, as someone else wrote."'),
                 "graph/taxonomy/MathlibExt/Algebra/Single.json": ('"title": "Single"', '"title": "Single, retitled"')}
        arguments = ("nest", "Algebra/polynomials", "topic-a", "single.md", "--title", "Several variables",
                     "--description", "Polynomials in several variables.")
        for path, (old, new) in edits.items():
            setup = ("from pathlib import Path\nreal = r.move_map\n"
                     "def plan_then_edit(*args, **kwargs):\n"
                     "    maps = real(*args, **kwargs)\n"
                     f"    path = Path({path!r})\n"
                     f"    path.write_text(path.read_text().replace({old!r}, {new!r}, 1))\n"
                     "    return maps\n"
                     "r.move_map = plan_then_edit")
            for extra in ((), ("--whole-vault",)):
                with self.subTest(path=path, extra=extra):
                    fixture = Fixture(self)
                    before = self.snapshot(fixture)
                    result = fixture.hooked(setup, *arguments, *extra)
                    self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                    self.assertIn(f"{path}: changed during the run", result.stderr)
                    after = self.snapshot(fixture)
                    edited = after.pop(path)
                    self.assertIn(new.encode(), edited)
                    self.assertNotIn(b"several-variables", edited)
                    before.pop(path)
                    self.assertEqual(after, before)

    def test_the_journal_writes_only_over_the_version_it_was_given(self) -> None:
        root = Path(tempfile.mkdtemp(prefix="regroup-journal-")).resolve()
        self.addCleanup(shutil.rmtree, root, True)
        page = root / "page.md"
        page.write_bytes(b"someone else\n")
        journal = regroup.Journal()
        with self.assertRaises(regroup.Changed):
            journal.write(page, b"this run\n", base=b"as read\n")
        with self.assertRaises(regroup.Changed):
            journal.remove(page, base=b"as read\n")
        with self.assertRaises(regroup.Changed):
            journal.write(page, b"this run\n", base=None)
        self.assertEqual(page.read_bytes(), b"someone else\n")
        self.assertEqual(journal.undo(), ([], [], []))
        self.assertEqual(page.read_bytes(), b"someone else\n")
        self.assertEqual(list(root.iterdir()), [page])


@unittest.skipUnless(shutil.which("git"), "git is needed")
class FolderPageAbsorbedEditsAndChecks(unittest.TestCase):
    """The folder page edited only as the plan read it, someone else's change to a row the run does not write kept
    through a rollback, and the rollback armed through the final checks."""

    README = "graph/roadmap/Algebra/groups/big-topic/README.md"

    def snapshot(self, fixture: Fixture) -> dict[str, bytes]:
        return {path.relative_to(fixture.root).as_posix(): path.read_bytes()
                for path in sorted(fixture.root.rglob("*")) if path.is_file() and ".git" not in path.parts
                and "__pycache__" not in path.parts}

    def test_a_folder_page_edited_after_the_plan_is_never_edited_by_old_line_numbers(self) -> None:
        # Once the plan is made, the editor swaps the folder page's first two items and describes the second, which
        # the nest leaves in place. The page edit reads line numbers from the plan: the run must stop, not apply them.
        setup = ("from pathlib import Path\nreal = r.move_map\n"
                 "def plan_then_edit(*args, **kwargs):\n"
                 "    maps = real(*args, **kwargs)\n"
                 f"    page = Path({self.README!r})\n"
                 "    page.write_text(page.read_text().replace('- [First 1](first-1.md)\\n- [First 2](first-2.md)\\n', "
                 "'- [First 2](first-2.md): the statement first_2, described.\\n- [First 1](first-1.md)\\n', 1))\n"
                 "    return maps\n"
                 "r.move_map = plan_then_edit")
        for extra in ((), ("--whole-vault",)):
            with self.subTest(extra=extra):
                fixture = Fixture(self)
                before = self.snapshot(fixture)
                result = fixture.hooked(setup, *NEST, *extra)
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("big-topic/README.md: changed during the run", result.stderr)
                after = self.snapshot(fixture)
                page = after.pop(self.README).decode()
                self.assertTrue(page.split("Many results.\n\n", 1)[1].startswith(
                    "- [First 2](first-2.md): the statement first_2, described.\n- [First 1](first-1.md)\n"))
                before.pop(self.README)
                self.assertEqual(after, before)

    def test_a_change_to_a_row_the_run_does_not_write_survives_its_rollback(self) -> None:
        # After the moves, the editor changes the row of a page the regroup does not touch, just before the new rows are
        # written; the run is then stopped during the post-move scan. A row is a file of its own, which no write of the
        # run takes in: the rollback puts back every file the run wrote, and the editor's row stays.
        for extra in ((), ("--whole-vault",)):
            with self.subTest(extra=extra):
                fixture = Fixture(self)
                other = fragments.link_path(fixture.row_id("Algebra/groups/big-topic/second-1.md"))
                setup = ("import fragments, json\nfrom pathlib import Path\nreal_rows = r.insert_new_rows\n"
                         "def edit_then_insert(*args, **kwargs):\n"
                         f"    path = Path({other!r})\n"
                         "    row = json.loads(path.read_text()); row['note'] = 'Edited by someone else.'\n"
                         "    path.write_bytes(fragments.dumps(row))\n"
                         "    return real_rows(*args, **kwargs)\n"
                         "r.insert_new_rows = edit_then_insert\n"
                         "real_scan = r.affected\n"
                         "def stop_during_scan(*args, **kwargs):\n"
                         "    if kwargs.get('left'):\n        raise KeyboardInterrupt\n"
                         "    return real_scan(*args, **kwargs)\n"
                         "r.affected = stop_during_scan")
                before = self.snapshot(fixture)
                result = fixture.hooked(setup, *NEST, *extra)
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("every file this run wrote is as it was before the run", result.stderr)
                after = self.snapshot(fixture)
                self.assertIn(b"Edited by someone else.", after.pop(other))
                before.pop(other)
                self.assertEqual(after, before)
                self.assertEqual(fixture.status(), f"M {other}")

    def test_an_interrupt_during_the_final_checks_undoes_the_apply(self) -> None:
        setup = ("def stop(*args, **kwargs):\n    raise KeyboardInterrupt\nr.run_checks = stop")
        for extra in ((), ("--whole-vault",)):
            with self.subTest(extra=extra):
                fixture = Fixture(self)
                before = self.snapshot(fixture)
                result = fixture.hooked(setup, *NEST, *extra)
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("every file this run wrote is as it was before the run", result.stderr)
                self.assertEqual(self.snapshot(fixture), before)
                self.assertEqual(fixture.status(), "")


@unittest.skipUnless(shutil.which("git"), "git is needed")
class AbsorbedEditMarks(unittest.TestCase):
    """A real SIGINT right after the new row's file is installed, someone else having changed another row."""

    def test_a_sigint_right_after_the_new_row_is_written_leaves_someone_else_s_row(self) -> None:
        # The editor sets navigation on the row of finite-groups, which the regroup does not touch, just before the new
        # rows are written; a real SIGINT lands as soon as the os.replace that installs the new row's file returns.
        for extra in ((), ("--whole-vault",)):
            with self.subTest(extra=extra):
                fixture = Fixture(self)
                other = fragments.link_path(fixture.row_id("Algebra/groups/finite-groups/README.md"))
                setup = ("import fragments, json, os, signal\nfrom pathlib import Path\nreal_rows = r.insert_new_rows\n"
                         "inserting = []\n"
                         "def edit_then_insert(*args, **kwargs):\n"
                         f"    path = Path({other!r})\n"
                         "    row = json.loads(path.read_text())\n"
                         "    row.setdefault('extensions', {}).setdefault('org.autoform', {})['navigation'] = 'topic'\n"
                         "    path.write_bytes(fragments.dumps(row))\n"
                         "    inserting.append(True)\n"
                         "    return real_rows(*args, **kwargs)\n"
                         "r.insert_new_rows = edit_then_insert\n"
                         "real_replace = os.replace\n"
                         "def replace_then_sigint(source, target, *args, **kwargs):\n"
                         "    real_replace(source, target, *args, **kwargs)\n"
                         "    if inserting and '/links/' in str(target):\n"
                         "        inserting.clear()\n"
                         "        signal.raise_signal(signal.SIGINT)\n"
                         "os.replace = replace_then_sigint")
                result = fixture.hooked(setup, *NEST, *extra)
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("KeyboardInterrupt", result.stderr)
                self.assertIn("every file this run wrote is as it was before the run", result.stderr)
                self.assertIn('"navigation": "topic"', fixture.read(other))
                self.assertEqual(fixture.status(), f"M {other}")


@unittest.skipUnless(shutil.which("git"), "git is needed")
class LinksSignalsAndLedger(unittest.TestCase):
    """Symbolic links, SIGTERM and SIGHUP, the ledger fragment and its base, the shared files, and the plan's notes."""

    TOPIC = "graph/roadmap/Algebra/groups/big-topic"

    def snapshot(self, fixture: Fixture) -> dict[str, bytes]:
        return {path.relative_to(fixture.root).as_posix(): path.read_bytes()
                for path in sorted(fixture.root.rglob("*")) if path.is_file() and not path.is_symlink()
                and ".git" not in path.parts and "__pycache__" not in path.parts}

    def test_a_symbolic_link_in_a_moved_folder_refuses_the_plan(self) -> None:
        fixture = Fixture(self)
        secret = fixture.root.parent / f"{fixture.root.name}-secret.txt"
        secret.write_text("A secret outside the repository.\n")
        self.addCleanup(secret.unlink)
        (fixture.root / self.TOPIC / "sub" / "leak.md").symlink_to(secret)
        fixture.base = fixture.commit("a symbolic link in sub/")
        before = self.snapshot(fixture)
        arguments = ("nest", "Algebra/groups/big-topic", "sub", "--title", "Nested")
        for extra in (("--plan-only",), ("--dry-run",), (), ("--whole-vault",)):
            with self.subTest(extra=extra):
                result = fixture.tool(*arguments, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn("sub/leak.md: not a regular file or folder, which a move cannot carry", result.stderr)
                self.assertIn("(nothing written)", result.stderr)
                self.assertEqual(self.snapshot(fixture), before)
                self.assertEqual(fixture.status(), "")
                self.assertFalse([path for path, data in self.snapshot(fixture).items() if b"A secret" in data])

    def test_a_moved_folder_s_own_page_as_a_symbolic_link_is_refused_in_every_mode(self) -> None:
        # sub/README.md, a link to sub/inner-one.md, inside the tree: resolved first, it would read as a page move.
        fixture = Fixture(self)
        page = fixture.root / self.TOPIC / "sub" / "README.md"
        page.unlink()
        page.symlink_to("inner-one.md")
        fixture.base = fixture.commit("sub's page a symbolic link to inner-one.md")
        before = self.snapshot(fixture)
        arguments = ("nest", "Algebra/groups/big-topic", "sub", "--title", "Nested")
        for extra in (("--plan-only",), ("--dry-run",), ("--whole-vault", "--dry-run"), (), ("--whole-vault",)):
            with self.subTest(extra=extra):
                result = fixture.tool(*arguments, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn("big-topic/sub/README.md: not a regular file or folder, which a move cannot carry",
                              result.stderr)
                self.assertIn("(nothing written)", result.stderr)
                self.assertNotIn("autoform move, on the checkout", result.stdout)
                self.assertEqual(self.snapshot(fixture), before)
                self.assertEqual(fixture.status(), "")

    def test_a_folder_the_copy_takes_through_a_symbolic_link_is_refused(self) -> None:
        # The moved page's folder of implementation notes, .implementation-notes/<its node id>/, is a symbolic link to a
        # folder outside the repository that holds a note, or to an empty folder inside the vault; or
        # .implementation-notes itself is a link to that empty folder, so that the page's notes are a missing path
        # behind a link. `autoform move` carries no such folder for a page, but the narrowed copy takes it whole: every
        # run that makes the copy refuses before it reads anything behind the link, nothing written, and no byte from
        # behind it reaches the checkout. --whole-vault, which makes no copy, moves as `autoform move` does and leaves
        # the link as it is.
        for case in ("outside", "empty", "parent"):
            with self.subTest(case=case):
                fixture = Fixture(self)
                outside = fixture.root.parent / f"{fixture.root.name}-outside"
                outside.mkdir()
                self.addCleanup(shutil.rmtree, outside, True)
                (outside / "note.md").write_text("A secret outside the repository.\n")
                (fixture.root / "graph" / "empty").mkdir()
                notes = fixture.root / NOTES
                if case == "parent":
                    notes.symlink_to("empty", target_is_directory=True)
                else:
                    (notes / FIRST_1).parent.mkdir(parents=True)
                    target = outside if case == "outside" else os.path.relpath(fixture.root / "graph" / "empty",
                                                                                 (notes / FIRST_1).parent)
                    (notes / FIRST_1).symlink_to(target, target_is_directory=True)
                fixture.base = fixture.commit(f"a linked folder of notes ({case})")
                before = self.snapshot(fixture)
                for extra in (("--dry-run",), ("--whole-vault", "--dry-run"), ()):
                    result = fixture.tool(*NEST, *extra)
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    self.assertRegex(result.stderr, r"\.implementation-notes/\S+: a symbolic link or reached through "
                                                    "one, which the copy will not follow")
                    self.assertIn("(nothing written in the checkout)", result.stderr)
                    self.assertEqual(self.snapshot(fixture), before)
                    self.assertEqual(fixture.status(), "")
                if case == "outside":
                    result = fixture.tool(*NEST, "--whole-vault", "--skip-checks")
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    self.assertTrue((notes / FIRST_1).is_symlink())
                    self.assertFalse([path for path, data in self.snapshot(fixture).items() if b"A secret" in data])

    def test_sigterm_and_sighup_roll_the_apply_back(self) -> None:
        for name in ("SIGTERM", "SIGHUP"):
            for extra in ((), ("--whole-vault",)):
                with self.subTest(signal=name, extra=extra):
                    fixture = Fixture(self)
                    before = self.snapshot(fixture)
                    setup = ("import os, signal\nreal = r.insert_new_rows\n"
                             "def insert_then_signal(*args, **kwargs):\n"
                             "    rows = real(*args, **kwargs)\n"
                             f"    os.kill(os.getpid(), signal.{name})\n"
                             "    return rows\n"
                             "r.insert_new_rows = insert_then_signal")
                    result = fixture.hooked(setup, *NEST, *extra)
                    self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
                    self.assertIn(f"KeyboardInterrupt: {name}", result.stderr)
                    self.assertIn("every file this run wrote is as it was before the run", result.stderr)
                    self.assertEqual(self.snapshot(fixture), before)
                    self.assertEqual(fixture.status(), "")

    def test_the_handlers_are_put_back_and_no_partial_file_sits_among_the_fragments(self) -> None:
        setup = ("import os, signal\nfrom pathlib import Path\n"
                 "real_link = os.link\n"
                 "def link(source, target, *args, **kwargs):\n"
                 "    print('ledger folder when the fragment is linked:', sorted(os.listdir('scripts/card-moves.d')))\n"
                 "    return real_link(source, target, *args, **kwargs)\n"
                 "os.link = link\n"
                 "real_main = r.main\n"
                 "def main(argv):\n"
                 "    before = signal.getsignal(signal.SIGTERM), signal.getsignal(signal.SIGHUP)\n"
                 "    code = real_main(argv)\n"
                 "    print('handlers put back:', (signal.getsignal(signal.SIGTERM), signal.getsignal(signal.SIGHUP)) == before)\n"
                 "    return code\n"
                 "r.main = main")
        fixture = Fixture(self)
        result = fixture.hooked(setup, *NEST, "--skip-checks")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("ledger folder when the fragment is linked: []", result.stdout)
        self.assertIn("handlers put back: True", result.stdout)
        # A SIGTERM once the fragment's temporary file is written, just before it is linked in: nothing is left.
        fixture = Fixture(self)
        before = self.snapshot(fixture)
        setup = ("import os, signal\nreal_link = os.link\n"
                 "def link(*args, **kwargs):\n"
                 "    os.kill(os.getpid(), signal.SIGTERM)\n"
                 "    return real_link(*args, **kwargs)\n"
                 "os.link = link")
        result = fixture.hooked(setup, *NEST)
        self.assertIn("every file this run wrote is as it was before the run", result.stderr)
        self.assertEqual(self.snapshot(fixture), before)
        self.assertEqual(fixture.status(), "")

    def test_two_runs_in_one_branch_keep_one_fragment(self) -> None:
        # A run writes its own fragment; a second run in the same pull request adds to it only when it is named
        # (--fragment), whether the first run's fragment is committed or not, and refuses without it.
        second = ("nest", "Algebra/groups/big-topic", "first-2.md", "first-3.md", "--title", "Other")
        for first_extra, second_extra in (((), ("--whole-vault",)), (("--whole-vault",), ())):
            for commit in (False, True):
                with self.subTest(first=first_extra, second=second_extra, commit=commit):
                    fixture = Fixture(self)
                    one = fixture.tool(*NEST, *first_extra)
                    self.assertEqual(one.returncode, 0, one.stdout + one.stderr)
                    self.assertIn("ledger: the rows go to a new fragment (new beside origin/main)", one.stdout)
                    fragments = sorted((fixture.root / "scripts/card-moves.d").iterdir())
                    self.assertEqual(len(fragments), 1)
                    first_bytes = fragments[0].read_bytes()
                    if commit:
                        fixture.git("add", "-A")
                        fixture.git("commit", "-q", "-m", "first regroup")
                    before = self.snapshot(fixture)
                    refused = fixture.tool(*second, *second_extra)
                    self.assertEqual(refused.returncode, 1, refused.stdout + refused.stderr)
                    self.assertIn("the branch already has fragments that origin/main lacks: "
                                  f"scripts/card-moves.d/{fragments[0].name}.", refused.stderr)
                    self.assertIn("pass --fragment NAME to add the rows to the branch's own", refused.stderr)
                    self.assertEqual(self.snapshot(fixture), before)
                    self.assertEqual(fragments[0].read_bytes(), first_bytes)
                    two = fixture.tool(*second, *second_extra, "--fragment", fragments[0].name)
                    self.assertEqual(two.returncode, 0, two.stdout + two.stderr)
                    self.assertIn("ledger: the rows go to the fragment named by --fragment, "
                                  f"scripts/card-moves.d/{fragments[0].name},", two.stdout)
                    self.assertIn("card_moves.py check: exit 0", two.stdout)
                    self.assertEqual(sorted((fixture.root / "scripts/card-moves.d").iterdir()), fragments)
                    rows = [json.loads(line) for line in fragments[0].read_text().splitlines()]
                    self.assertEqual([row["to"].rsplit("/", 2)[-2:] for row in rows],
                                     [["nested", "first-1"], ["other", "first-2"], ["other", "first-3"]])
                    check = subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check", "--base", "origin/main"],
                                           cwd=fixture.root, capture_output=True, text=True)
                    self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

    def test_a_branch_with_several_new_fragments_is_refused(self) -> None:
        fixture = Fixture(self)
        one = fixture.tool(*NEST, "--skip-checks")
        self.assertEqual(one.returncode, 0, one.stdout + one.stderr)
        made = next((fixture.root / "scripts/card-moves.d").iterdir())
        other = made.with_name(made.name.replace("regroup-nest-big-topic", "another-change"))
        other.write_text('{"page": "Algebra/groups/big-topic/first-4", "to": "Algebra/groups/big-topic/fourth", '
                         '"article_id": "af_000000000000000000000004"}\n')
        before = self.snapshot(fixture)
        second = ("nest", "Algebra/groups/big-topic", "first-2.md", "--title", "Other")
        for extra in (("--plan-only",), ("--dry-run",), ()):
            with self.subTest(extra=extra):
                result = fixture.tool(*second, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn("the branch already has fragments that origin/main lacks: ", result.stderr)
                self.assertNotIn("merge", result.stderr)
                self.assertIn(made.name, result.stderr)
                self.assertIn(other.name, result.stderr)
                self.assertEqual(self.snapshot(fixture), before)
        # Named, one of them is still refused: the other would be left beside it.
        result = fixture.tool(*second, "--plan-only", "--fragment", made.name)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(f"--fragment {made.name}: the branch also has fragments that origin/main lacks "
                      f"(scripts/card-moves.d/{other.name})", result.stderr)

    def test_plan_only_checks_the_slug_and_the_base(self) -> None:
        fixture = Fixture(self)
        result = fixture.tool(*NEST, "--plan-only", "--slug", "Not_A_Slug")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        fixture = bad_base_fixture(self)
        result = fixture.tool(*NEST, "--plan-only", "--base", fixture.bad)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("new-moves would refuse", result.stderr)

    def test_an_unreadable_page_is_never_called_clean(self) -> None:
        regroup._SCAN = ({}, [])
        self.addCleanup(setattr, regroup, "_SCAN", ())
        self.assertTrue(regroup._scan_page("/no/such/page.md").startswith(regroup.UNREADABLE))
        # And the scan refuses it, in a dry run and in the post-move check of an apply.
        setup = ("import autoform_cli.move as m\nfrom pathlib import Path\nreal = m._pages\n"
                 "def pages(vault, *args, **kwargs):\n"
                 "    return real(vault, *args, **kwargs) + [Path(vault) / 'roadmap/Algebra/gone.md']\n"
                 "m._pages = pages")
        for extra in (("--dry-run",), (), ("--whole-vault",)):
            with self.subTest(extra=extra):
                fixture = Fixture(self)
                before = self.snapshot(fixture)
                result = fixture.hooked(setup, *NEST, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn("these pages cannot be read, so whether they link to what moves is not known: "
                              "roadmap/Algebra/gone.md", result.stderr)
                self.assertEqual(self.snapshot(fixture), before)

    def test_the_title_is_one_line_not_empty(self) -> None:
        fixture = Fixture(self)
        for title in ("", "  ", "Two\nlines"):
            with self.subTest(title=title):
                result = fixture.tool("nest", "Algebra/groups/big-topic", "first-1.md", "--title", title, "--plan-only")
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn("--title: the new folder's title, on one line, not empty", result.stderr)

    def test_a_base_the_branch_has_not_merged_is_refused_in_every_mode(self) -> None:
        # main moves on with a fragment of its own; the branch, back at the old base, has not merged it.
        fixture = Fixture(self)
        old = fixture.base
        fixture.write("scripts/card-moves.d/20261201T000000Z-elsewhere.jsonl",
                      '{"page": "Algebra/elsewhere/old", "to": "Algebra/elsewhere/new", '
                      '"article_id": "af_000000000000000000000fff"}\n')
        newer = fixture.commit("main merges another change")
        fixture.git("checkout", "-q", "--detach", old)
        before = self.snapshot(fixture)
        for extra in (("--plan-only",), ("--dry-run",), (), ("--whole-vault",)):
            with self.subTest(extra=extra):
                result = fixture.tool(*NEST, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(f"--base origin/main ({newer[:12]}) is not in this branch's history: merge origin/main "
                              "into the branch first, or pass a --base the branch contains (nothing written)",
                              result.stderr)
                self.assertEqual(self.snapshot(fixture), before)
                self.assertEqual(fixture.status(), "")
        # A base the branch contains is taken; and once the branch has merged main, main is.
        result = fixture.tool(*NEST, "--plan-only", "--base", old)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        fixture.git("merge", "-q", "--ff-only", "origin/main")
        result = fixture.tool(*NEST, "--skip-checks")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("ledger: the rows go to a new fragment (new beside origin/main)", result.stdout)

    def test_a_fragment_merged_from_main_is_never_appended_to(self) -> None:
        # The branch merges a newer main that carries two fragments of its own, merged one after the other, the second
        # moving on what the first moved; --base names the older commit, which the branch contains. Those fragments are
        # new beside --base, but origin/main has them: they are main's, never the branch's, and the final ledger check
        # compares with the main the branch holds (beside the older base, the two would meet in the check's guard).
        day = datetime.now(timezone.utc) - timedelta(days=1)
        main = {f"{day:%Y%m%dT%H%M%S}Z-elsewhere.jsonl": ('{"page": "Algebra/elsewhere/old", "to": "Algebra/elsewhere/new", '
                                                         '"article_id": "af_000000000000000000000fff"}\n'),
                f"{day + timedelta(hours=1):%Y%m%dT%H%M%S}Z-elsewhere-again.jsonl": (
                    '{"page": "Algebra/elsewhere/new", "to": "Algebra/elsewhere/newer", '
                    '"article_id": "af_000000000000000000000fff"}\n')}
        for extra in ((), ("--whole-vault",)):
            with self.subTest(extra=extra):
                fixture = Fixture(self)
                old = fixture.base
                fixture.write("notes.txt", "A change of the branch.\n")
                fixture.git("add", "-A")
                fixture.git("commit", "-q", "-m", "the branch's own change")
                fixture.git("checkout", "-q", "-b", "mainline", old)
                for name, text in main.items():
                    fixture.write(f"scripts/card-moves.d/{name}", text)
                    fixture.git("add", "-A")
                    fixture.git("commit", "-q", "-m", f"main merges {name}")
                newest = fixture.git("rev-parse", "HEAD").strip()
                fixture.git("update-ref", "refs/remotes/origin/main", newest)
                fixture.git("checkout", "-q", "main")
                fixture.git("merge", "-q", "--no-edit", "origin/main")
                result = fixture.tool(*NEST, "--base", old, *extra)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn(f"ledger: the rows go to a new fragment (new beside {old})", result.stdout)
                self.assertIn(f"the ledger check compares with {newest}, the newest commit of origin/main this branch "
                              f"holds (--base {old} is older)", result.stdout)
                self.assertIn("card_moves.py check: exit 0", result.stdout)
                fragments = sorted(path.name for path in (fixture.root / "scripts/card-moves.d").iterdir())
                self.assertEqual(len(fragments), 3)
                for name, text in main.items():
                    self.assertEqual(fixture.read(f"scripts/card-moves.d/{name}"), text)
                ours = next(other for other in fragments if other not in main)
                self.assertIn('"to": "Algebra/groups/big-topic/nested/first-1"', fixture.read(f"scripts/card-moves.d/{ours}"))
                check = subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check", "--base", "origin/main"],
                                       cwd=fixture.root, capture_output=True, text=True)
                self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

    def test_without_origin_main_a_run_never_adds_to_an_existing_fragment(self) -> None:
        fixture = Fixture(self)
        one = fixture.tool(*NEST, "--skip-checks")
        self.assertEqual(one.returncode, 0, one.stdout + one.stderr)
        made = next((fixture.root / "scripts/card-moves.d").iterdir())
        fixture.git("update-ref", "-d", "refs/remotes/origin/main")
        before = self.snapshot(fixture)
        # Without --fragment, the branch's fragment refuses the run; with it, no origin/main to check it against.
        second = ("nest", "Algebra/groups/big-topic", "first-2.md", "--title", "Other", "--base", fixture.base)
        for extra in (("--plan-only",), ("--dry-run",), (), ("--fragment", made.name)):
            with self.subTest(extra=extra):
                result = fixture.tool(*second, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn("there is no origin/main here" if extra[:1] == ("--fragment",)
                              else f"the branch already has fragments that {fixture.base} lacks", result.stderr)
                self.assertEqual(self.snapshot(fixture), before)
        # With no fragment new beside the base, a new one is made, origin/main or not; but nest, whose ledger rows are
        # only for what main has, refuses without origin/main, writing nothing.
        fixture = Fixture(self)
        fixture.git("update-ref", "-d", "refs/remotes/origin/main")
        result = fixture.tool("parts", "Algebra/groups/big-topic", "--base", fixture.base, "--skip-checks")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(len(list((fixture.root / "scripts/card-moves.d").iterdir())), 1)
        fixture = Fixture(self)
        fixture.git("update-ref", "-d", "refs/remotes/origin/main")
        result = fixture.tool(*NEST, "--base", fixture.base, "--skip-checks")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("there is no origin/main here: fetch origin/main first (nothing written)", result.stderr)
        self.assertEqual(fixture.status(), "")

    def test_a_default_run_never_adds_to_an_uncommitted_fragment(self) -> None:
        # An uncommitted fragment the branch made (or that an editor left) is never written to without --fragment:
        # one fragment holds a pull request's rows, so the run refuses, naming it, and the fragment keeps its bytes.
        for extra in ((), ("--whole-vault",)):
            with self.subTest(extra=extra):
                fixture = Fixture(self)
                name = f"{datetime.now(timezone.utc) - timedelta(hours=1):%Y%m%dT%H%M%S}Z-editor.jsonl"
                text = ('{"page": "Algebra/elsewhere/old", "to": "Algebra/elsewhere/new", '
                        '"article_id": "af_000000000000000000000fff"}\n')
                fixture.write(f"scripts/card-moves.d/{name}", text)
                before = self.snapshot(fixture)
                result = fixture.tool(*NEST, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(f"the branch already has fragments that origin/main lacks: scripts/card-moves.d/{name}.",
                              result.stderr)
                self.assertEqual(fixture.read(f"scripts/card-moves.d/{name}"), text)
                self.assertEqual(self.snapshot(fixture), before)

    def test_fragment_refuses_a_name_any_publication_source_has(self) -> None:
        # The fragment, committed on the branch, is also in origin/main; or in the branch's configured @{upstream}
        # (origin/main lacking it): --fragment refuses it, naming the source, in every mode.
        for source in ("origin/main", "@{upstream}"):
            with self.subTest(source=source):
                fixture = Fixture(self)
                old = fixture.base
                made = fixture.tool(*NEST, "--skip-checks")
                self.assertEqual(made.returncode, 0, made.stderr)
                published = fixture.commit("a fragment that is also published")
                name = next((fixture.root / "scripts/card-moves.d").iterdir()).name
                if source == "origin/main":
                    fixture.git("update-ref", "refs/remotes/origin/main", published)
                    said = f"--fragment {name}: a fragment origin/main has, published, which is never edited"
                else:
                    fixture.git("update-ref", "refs/remotes/origin/main", old)
                    fixture.git("update-ref", "refs/remotes/upstream/main", published)
                    fixture.git("config", "remote.upstream.url", str(fixture.root))
                    fixture.git("config", "remote.upstream.fetch", "+refs/heads/*:refs/remotes/upstream/*")
                    fixture.git("config", "branch.main.remote", "upstream")
                    fixture.git("config", "branch.main.merge", "refs/heads/main")
                    self.assertEqual(fixture.git("rev-parse", "--symbolic-full-name", "@{upstream}").strip(),
                                     "refs/remotes/upstream/main")
                    said = f"--fragment {name}: a fragment upstream/main has, published"
                before = self.snapshot(fixture)
                for extra in (("--plan-only",), ("--dry-run",), (), ("--whole-vault",)):
                    result = fixture.tool("nest", "Algebra/groups/big-topic", "first-2.md", "--title", "Other",
                                          "--base", old, "--fragment", name, *extra)
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    self.assertIn(said, result.stderr)
                    self.assertEqual(self.snapshot(fixture), before)

    def test_an_origin_main_that_exists_but_cannot_be_read_refuses(self) -> None:
        # refs/remotes/origin/main names a commit whose object is gone: never taken for an absent origin/main. Every
        # mode refuses, with an explicit valid --base too, nothing written.
        fixture = Fixture(self)
        old = fixture.base
        fixture.git("checkout", "-q", "-b", "mainline", old)
        fixture.write("notes.txt", "Main moves on.\n")
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "main moves on")
        tip = fixture.git("rev-parse", "HEAD").strip()
        fixture.git("checkout", "-q", "main")
        fixture.git("branch", "-D", "mainline")
        fixture.git("update-ref", "refs/remotes/origin/main", tip)
        (fixture.root / ".git" / "objects" / tip[:2] / tip[2:]).unlink()
        self.assertNotEqual(subprocess.run(["git", "cat-file", "-e", f"{tip}^{{commit}}"], cwd=fixture.root).returncode, 0)
        before = self.snapshot(fixture)
        for extra in (("--plan-only",), ("--dry-run",), (), ("--whole-vault",)):
            with self.subTest(extra=extra):
                result = fixture.tool(*NEST, "--base", old, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(f"origin/main ({tip[:12]}): its commit cannot be read from Git", result.stderr)
                self.assertIn("(nothing written)", result.stderr)
                self.assertEqual(self.snapshot(fixture), before)

    def test_a_merge_begun_during_the_run_never_gets_the_rows(self) -> None:
        # After planning and before the run's first write in the checkout, a real `git merge --no-ff --no-commit
        # upstream/main` stages a published fragment. The default run writes its own new fragment; with --fragment
        # the selection, made again before the ledger write, refuses and the run rolls back. The staged fragment
        # keeps its bytes either way.
        start = ("import subprocess\nfirst = []\n"
                 "def once():\n"
                 "    if not first:\n"
                 "        first.append(1)\n"
                 "        subprocess.run(['git', '-c', 'user.name=Editor', '-c', 'user.email=editor@example.com', 'merge',\n"
                 "                        '--no-ff', '--no-commit', '-q', 'upstream/main'], check=True)\n"
                 "for method in ('keep', 'mark', 'write', 'remove'):\n"
                 "    real = getattr(r.Journal, method)\n"
                 "    def hooked(self, *args, _real=real, **kwargs):\n"
                 "        once()\n"
                 "        return _real(self, *args, **kwargs)\n"
                 "    setattr(r.Journal, method, hooked)")
        for named in (False, True):
            for mode in ((), ("--whole-vault",)):
                with self.subTest(named=named, mode=mode):
                    fixture = Fixture(self)
                    name, text, upstream = self.upstream_with_a_fragment(fixture)
                    fixture.git("update-ref", "refs/remotes/origin/main", fixture.base)
                    args = list(NEST) + list(mode)
                    if named:
                        mine = f"{datetime.now(timezone.utc) - timedelta(hours=2):%Y%m%dT%H%M%S}Z-mine.jsonl"
                        fixture.write(f"scripts/card-moves.d/{mine}", '{"page": "Algebra/mine/old", "to": '
                                      '"Algebra/mine/new", "article_id": "af_000000000000000000000ffe"}\n')
                        fixture.commit("the branch's own fragment")
                        fixture.git("update-ref", "refs/remotes/origin/main", fixture.base)
                        args += ["--base", fixture.base, "--fragment", mine]
                        mine_bytes = fixture.read(f"scripts/card-moves.d/{mine}")
                    result = fixture.hooked(start, *args)
                    self.assertTrue((fixture.root / ".git" / "MERGE_HEAD").exists())
                    self.assertEqual(fixture.read(f"scripts/card-moves.d/{name}"), text)
                    if named:
                        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                        self.assertIn(f"--fragment {mine}: a merge is in progress (MERGE_HEAD): finish or abort it first",
                                      result.stderr)
                        self.assertIn("every file this run wrote is as it was before the run", result.stderr)
                        self.assertEqual(fixture.read(f"scripts/card-moves.d/{mine}"), mine_bytes)
                    else:
                        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                        self.assertEqual(len(list((fixture.root / "scripts/card-moves.d").iterdir())), 2)

    def test_a_fragment_merged_from_main_while_origin_main_is_stale_is_never_appended_to(self) -> None:
        # The branch has merged a newer main carrying exactly one published fragment, but the local origin/main still
        # names the older commit: the default --base passes the ancestry check, and the fragment looks new beside it.
        fixture = Fixture(self)
        old = fixture.base
        name = f"{datetime.now(timezone.utc) - timedelta(days=1):%Y%m%dT%H%M%S}Z-elsewhere.jsonl"
        text = ('{"page": "Algebra/elsewhere/old", "to": "Algebra/elsewhere/new", '
                '"article_id": "af_000000000000000000000fff"}\n')
        fixture.git("checkout", "-q", "-b", "mainline", old)
        fixture.write(f"scripts/card-moves.d/{name}", text)
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "main merges another change")
        newer = fixture.git("rev-parse", "HEAD").strip()
        fixture.git("checkout", "-q", "main")
        fixture.git("merge", "-q", "--no-edit", newer)
        self.assertEqual(fixture.git("rev-parse", "refs/remotes/origin/main").strip(), old)
        before = self.snapshot(fixture)
        for extra in (("--plan-only",), ("--dry-run",), (), ("--whole-vault",)):
            with self.subTest(extra=extra):
                result = fixture.tool(*NEST, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(f"the branch already has fragments that origin/main lacks: scripts/card-moves.d/{name}.",
                              result.stderr)
                self.assertEqual(fixture.read(f"scripts/card-moves.d/{name}"), text)
                self.assertEqual(self.snapshot(fixture), before)
                self.assertEqual(fixture.status(), "")
        # Once origin/main is current, that fragment is main's, and the rows go to a new fragment.
        fixture.git("update-ref", "refs/remotes/origin/main", newer)
        result = fixture.tool(*NEST, "--skip-checks")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("ledger: the rows go to a new fragment", result.stdout)
        self.assertEqual(fixture.read(f"scripts/card-moves.d/{name}"), text)
        # And --fragment never names a fragment origin/main has, nor one that is not there.
        for named, why in ((name, "a fragment origin/main has, published, which is never edited"),
                           ("20261201T000000Z-nowhere.jsonl", "no such fragment")):
            result = fixture.tool("nest", "Algebra/groups/big-topic", "first-2.md", "--title", "Other", "--plan-only",
                                  "--base", old, "--fragment", named)
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertIn(f"--fragment {named}: ", result.stderr)
            self.assertIn(why, result.stderr)

    def test_fragment_refuses_a_fragment_a_merge_brought_in_while_origin_main_lags(self) -> None:
        # The branch merges a newer main that carries a fragment, but the local origin/main still names the older
        # commit, so nothing marks that fragment as published and it is the only one the base lacks. --fragment naming
        # it is refused in every mode, naming the merge that brought it in and saying to fetch origin/main first, and
        # the run without --fragment says so too. Once origin/main is current, the run writes the branch's own
        # fragment, and a later run names that one, which a commit of the branch added.
        fixture = Fixture(self)
        old = fixture.base
        fixture.write("notes.txt", "A change of the branch.\n")
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "the branch's own change")
        name = f"{datetime.now(timezone.utc) - timedelta(days=1):%Y%m%dT%H%M%S}Z-elsewhere.jsonl"
        text = ('{"page": "Algebra/elsewhere/old", "to": "Algebra/elsewhere/new", '
                '"article_id": "af_000000000000000000000fff"}\n')
        fixture.git("checkout", "-q", "-b", "mainline", old)
        fixture.write(f"scripts/card-moves.d/{name}", text)
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "main merges another change")
        newer = fixture.git("rev-parse", "HEAD")
        fixture.git("checkout", "-q", "main")
        fixture.git("merge", "-q", "--no-edit", newer)
        merge = fixture.git("rev-parse", "HEAD")
        self.assertEqual(fixture.git("rev-parse", "refs/remotes/origin/main"), old)
        before = self.snapshot(fixture)
        for extra in (("--plan-only",), ("--dry-run",), (), ("--whole-vault",)):
            with self.subTest(extra=extra):
                result = fixture.tool(*NEST, "--fragment", name, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(f"--fragment {name}: the merge {merge[:12]} merged in {newer[:12]}, which has it",
                              result.stderr)
                self.assertIn("fetch origin/main first", result.stderr)
                self.assertEqual(self.snapshot(fixture), before)
                self.assertEqual(fixture.status(), "")
        default = fixture.tool(*NEST, "--plan-only")
        self.assertEqual(default.returncode, 1, default.stdout + default.stderr)
        self.assertIn("if they came from main, fetch origin/main first", default.stderr)
        fixture.git("update-ref", "refs/remotes/origin/main", newer)
        made = fixture.tool(*NEST, "--skip-checks")
        self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
        ours = next(path.name for path in (fixture.root / "scripts/card-moves.d").iterdir() if path.name != name)
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "the branch's first regroup")
        named = fixture.tool("nest", "Algebra/groups/big-topic", "first-2.md", "--title", "Other", "--fragment", ours,
                             "--plan-only")
        self.assertEqual(named.returncode, 0, named.stdout + named.stderr)
        self.assertIn(f"the fragment named by --fragment, scripts/card-moves.d/{ours},", named.stdout)
        self.assertEqual(fixture.read(f"scripts/card-moves.d/{name}"), text)

    def test_the_branch_s_fragment_that_main_merged_is_never_named_while_origin_main_lags(self) -> None:
        # A regroup commit of the topic branch adds its fragment, and main takes the branch in by a pull request's
        # merge; the branch goes on, then merges that main while origin/main still names the older commit. The fragment
        # is one the branch's own line added, but the main it merged has it, published: --fragment naming it is refused
        # in every mode, saying to fetch origin/main first, and the fragment keeps its rows. Before that merge, the
        # topic line, which merged nothing holding the fragment, names it.
        fixture = Fixture(self)
        old = fixture.base
        fixture.git("switch", "-qc", "topic")
        made = fixture.tool(*NEST, "--skip-checks")
        self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
        fragment = next((fixture.root / "scripts/card-moves.d").iterdir())
        rows = fragment.read_bytes()
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "the branch's first regroup")
        second = ("nest", "Algebra/groups/big-topic", "first-2.md", "--title", "Other", "--fragment", fragment.name)
        own = fixture.tool(*second, "--plan-only")
        self.assertEqual(own.returncode, 0, own.stdout + own.stderr)
        fixture.git("switch", "-q", "main")
        fixture.git("merge", "-q", "--no-ff", "-m", "Merge pull request: the first regroup", "topic")
        published = fixture.git("rev-parse", "HEAD")
        fixture.git("switch", "-q", "topic")
        fixture.write("notes.txt", "More work on the branch.\n")
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "more work on the branch")
        fixture.git("merge", "-q", "--no-ff", "--no-edit", published)
        merge = fixture.git("rev-parse", "HEAD")
        self.assertEqual(fixture.git("rev-parse", "refs/remotes/origin/main"), old)
        before = self.snapshot(fixture)
        for extra in (("--plan-only",), ("--dry-run",), (), ("--whole-vault",)):
            with self.subTest(extra=extra):
                result = fixture.tool(*second, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(f"--fragment {fragment.name}: the merge {merge[:12]} merged in {published[:12]}, which "
                              "has it", result.stderr)
                self.assertIn("fetch origin/main first", result.stderr)
                self.assertEqual(self.snapshot(fixture), before)
                self.assertEqual(fixture.status(), "")
        self.assertEqual(fragment.read_bytes(), rows)
        check = subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check", "--base", published],
                               cwd=fixture.root, capture_output=True, text=True)
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        # Once origin/main is current, the fragment is refused as published, beside the older base too.
        fixture.git("update-ref", "refs/remotes/origin/main", published)
        result = fixture.tool(*second, "--base", old, "--plan-only")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(f"--fragment {fragment.name}: a fragment origin/main has, published, which is never edited",
                      result.stderr)

    def test_a_pulled_merge_of_the_branch_s_pushed_fragment_is_refused_until_rebased(self) -> None:
        # The topic branch's first regroup is committed and pushed to origin/topic; a co-author adds a commit there, and
        # the branch, with a commit of its own, pulls it by a merge, as `git pull` does by default. That merge brings
        # the branch's fragment back from origin/topic, so --fragment naming it is refused in every mode, saying to
        # rebase onto that line instead (git pull --rebase). Pulled by a rebase instead, the branch has no such merge,
        # and --fragment names its fragment; the fragment keeps its rows throughout.
        fixture = Fixture(self)
        old = fixture.base
        fixture.git("checkout", "-q", "-b", "topic")
        made = fixture.tool(*NEST, "--skip-checks")
        self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
        fragment = next((fixture.root / "scripts/card-moves.d").iterdir())
        rows = fragment.read_bytes()
        pushed = fixture.commit("the branch's first regroup")
        fixture.git("update-ref", "refs/remotes/origin/main", old)
        fixture.git("checkout", "-q", "-b", "coauthor", pushed)
        fixture.write("coauthor.txt", "A co-author's change.\n")
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "a co-author's change")
        theirs = fixture.git("rev-parse", "HEAD")
        fixture.git("update-ref", "refs/remotes/origin/topic", theirs)
        fixture.git("checkout", "-q", "topic")
        fixture.git("branch", "-q", "-D", "coauthor")
        fixture.write("notes.txt", "More work on the branch.\n")
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "more work on the branch")
        own = fixture.git("rev-parse", "HEAD")
        fixture.git("merge", "-q", "--no-edit", "refs/remotes/origin/topic")
        merge = fixture.git("rev-parse", "HEAD")
        second = ("nest", "Algebra/groups/big-topic", "first-2.md", "--title", "Other", "--fragment", fragment.name)
        before = self.snapshot(fixture)
        for extra in (("--plan-only",), ("--dry-run",), (), ("--whole-vault",)):
            with self.subTest(extra=extra):
                result = fixture.tool(*second, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(f"--fragment {fragment.name}: the merge {merge[:12]} merged in {theirs[:12]}, which has "
                              "it", result.stderr)
                self.assertIn("rebase onto that line instead (git pull --rebase)", result.stderr)
                self.assertEqual(self.snapshot(fixture), before)
                self.assertEqual(fixture.status(), "")
        # The same pull as a rebase: the branch's own commit replayed on origin/topic.
        fixture.git("reset", "-q", "--hard", own)
        fixture.git("rebase", "-q", "refs/remotes/origin/topic")
        named = fixture.tool(*second, "--plan-only")
        self.assertEqual(named.returncode, 0, named.stdout + named.stderr)
        self.assertIn(f"ledger: the rows go to the fragment named by --fragment, scripts/card-moves.d/{fragment.name},",
                      named.stdout)
        self.assertEqual(fragment.read_bytes(), rows)

    def test_a_ledger_tree_git_cannot_read_is_refused_never_taken_for_an_absence(self) -> None:
        # origin/main resolves, but the tree of its scripts/card-moves.d is gone from the object store: git exits
        # non-zero. That is no confirmed absence of fragments; every mode refuses, naming the ref.
        fixture = Fixture(self)
        old = fixture.base
        name = f"{datetime.now(timezone.utc) - timedelta(days=1):%Y%m%dT%H%M%S}Z-elsewhere.jsonl"
        fixture.write("notes.txt", "A change of the branch.\n")
        fixture.write("scripts/card-moves.d/" + f"{datetime.now(timezone.utc) - timedelta(hours=2):%Y%m%dT%H%M%S}Z-mine.jsonl",
                      '{"page": "Algebra/mine/old", "to": "Algebra/mine/new", "article_id": "af_000000000000000000000ffe"}\n')
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "the branch's own change, with a fragment")
        fixture.git("checkout", "-q", "-b", "mainline", old)
        fixture.write(f"scripts/card-moves.d/{name}", '{"page": "Algebra/elsewhere/old", "to": "Algebra/elsewhere/new", '
                                                     '"article_id": "af_000000000000000000000fff"}\n')
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "main merges another change")
        newer = fixture.git("rev-parse", "HEAD").strip()
        fixture.git("update-ref", "refs/remotes/origin/main", newer)
        fixture.git("checkout", "-q", "main")
        fixture.git("merge", "-q", "--no-edit", "origin/main")
        tree = fixture.git("rev-parse", "origin/main:scripts/card-moves.d").strip()
        self.assertNotEqual(tree, fixture.git("rev-parse", "HEAD:scripts/card-moves.d").strip())
        (fixture.root / ".git" / "objects" / tree[:2] / tree[2:]).unlink()
        before = self.snapshot(fixture)
        for extra in (("--plan-only",), ("--dry-run",), (), ("--whole-vault",)):
            with self.subTest(extra=extra):
                result = fixture.tool(*NEST, "--base", old, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(f"origin/main ({newer[:12]}): its scripts/card-moves.d cannot be read from Git", result.stderr)
                self.assertIn("(nothing written)", result.stderr)
                self.assertEqual(self.snapshot(fixture), before)
                self.assertEqual(fixture.status(), "")

    def test_a_published_regroup_fragment_merged_while_origin_main_lags_keeps_its_bytes(self) -> None:
        # A regroup's fragment lands on main (upstream/main); a fork's origin/main still names the older commit; the
        # topic branch gets a real merge of the newer main; then a second regroup with the default --base. upstream/main
        # is a remote's main, so the fragment is published: the run writes its own beside it, and the published fragment
        # keeps its bytes and passes the check against that main. With no ref holding it (upstream/main removed), the
        # run is refused instead.
        fixture = Fixture(self)
        old = fixture.base
        fixture.git("branch", "topic", old)
        first = fixture.tool(*NEST)
        self.assertEqual(first.returncode, 0, first.stdout + first.stderr)
        published = fixture.commit("main publishes first regroup")
        fragment = next((fixture.root / "scripts/card-moves.d").glob("*.jsonl"))
        before = fragment.read_bytes()
        fixture.git("update-ref", "refs/remotes/upstream/main", published)
        fixture.git("update-ref", "refs/remotes/origin/main", old)
        fixture.git("switch", "-q", "topic")
        fixture.git("commit", "--allow-empty", "-qm", "topic work")
        fixture.git("merge", "--no-ff", "-qm", "update topic with main", published)
        second = ("nest", "Algebra/groups/big-topic", "first-2.md", "first-3.md", "--title", "Other")
        fixture.git("update-ref", "-d", "refs/remotes/upstream/main")
        refused = fixture.tool(*second, "--plan-only")
        self.assertEqual(refused.returncode, 1, refused.stdout + refused.stderr)
        self.assertIn(f"lacks: scripts/card-moves.d/{fragment.name}.", refused.stderr)
        fixture.git("update-ref", "refs/remotes/upstream/main", published)
        result = fixture.tool(*second)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("ledger: the rows go to a new fragment", result.stdout)
        self.assertEqual(fragment.read_bytes(), before)
        self.assertEqual(len(list(fragment.parent.iterdir())), 2)
        check = subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check", "--base", published], cwd=fixture.root,
                               capture_output=True, text=True)
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

    def test_an_unreadable_ledger_tree_of_a_newer_main_refuses_plan_and_apply(self) -> None:
        # Main publishes a fragment, the topic branch starts there, main then adds another; origin/main resolves to that
        # tip, whose scripts/card-moves.d tree object is held away, so git ls-tree exits 128. With --base the older
        # commit, --plan-only and the apply refuse, writing nothing.
        fixture = Fixture(self)
        old = fixture.base
        made = fixture.tool(*NEST)
        self.assertEqual(made.returncode, 0, made.stderr)
        main1 = fixture.commit("main publishes fragment")
        fragment = next((fixture.root / "scripts/card-moves.d").glob("*.jsonl"))
        before = fragment.read_bytes()
        fixture.git("branch", "topic", main1)
        extra = fragment.with_name("20200101T000000Z-main2.jsonl")
        extra.write_text('{"page":"Algebra/a","to":"Algebra/b","article_id":"af_000000000000000000000ffe"}\n')
        tip = fixture.commit("later main snapshot")
        tree = fixture.git("rev-parse", f"{tip}:scripts/card-moves.d").strip()
        fixture.git("switch", "-q", "topic")
        self.assertEqual(fixture.git("rev-parse", "origin/main").strip(), tip)
        held = fixture.root / ".git" / "objects" / tree[:2] / tree[2:]
        held.rename(held.with_suffix(".held"))
        self.addCleanup(lambda: held.with_suffix(".held").rename(held))
        snapshot = self.snapshot(fixture)
        for extra_args in (("--plan-only",), ()):
            with self.subTest(extra=extra_args):
                result = fixture.tool("nest", "Algebra/groups/big-topic", "first-2.md", "first-3.md", "--title", "Other",
                                      "--base", old, *extra_args)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(f"origin/main ({tip[:12]}): its scripts/card-moves.d cannot be read from Git",
                              result.stderr)
                self.assertNotIn("ledger: the rows go to", result.stdout)
                self.assertEqual(fragment.read_bytes(), before)
                self.assertEqual(self.snapshot(fixture), snapshot)

    def test_a_section_holding_only_an_emptied_subsection_loses_its_heading(self) -> None:
        # A section, "## Late", holds only "### Its only subsection", whose one item moves.
        readme = "graph/roadmap/Algebra/groups/big-topic/README.md"
        for extra in ((), ("--whole-vault",)):
            with self.subTest(extra=extra):
                fixture = Fixture(self)
                items = fixture.read(readme).split("Many results.\n\n", 1)[1].splitlines()
                early = [item for item in items if "(first-1.md)" in item or "(first-3.md)" in item]
                late = [item for item in items if "(first-2.md)" in item]
                rest = [item for item in items if item not in early + late]
                fixture.write(readme, "# Big topic\n\n## Early\n\n" + "\n".join(early) + "\n\n## Late\n\n"
                              "### Its only subsection\n\n" + "\n".join(late) + "\n\n## Rest\n\n" + "\n".join(rest) + "\n")
                fixture.commit("two nested affected sections")
                result = fixture.tool("nest", "Algebra/groups/big-topic", "first-1.md", "first-2.md", "--title", "Nested",
                                      *extra)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                page = fixture.read(readme)
                self.assertNotIn("## Late", page)
                self.assertNotIn("### Its only subsection", page)
                self.assertEqual(sync.without_empty_headings(page), page)

    def upstream_with_a_fragment(self, fixture: Fixture) -> tuple[str, str, str]:
        """An upstream/main one commit past the fixture's base, adding a published fragment; origin/main removed. The
        fragment's name, its text and upstream/main's commit."""
        name = f"{datetime.now(timezone.utc) - timedelta(days=1):%Y%m%dT%H%M%S}Z-elsewhere.jsonl"
        text = ('{"page": "Algebra/elsewhere/old", "to": "Algebra/elsewhere/new", '
                '"article_id": "af_000000000000000000000fff"}\n')
        fixture.git("checkout", "-q", "-b", "upstream-main", fixture.base)
        fixture.write(f"scripts/card-moves.d/{name}", text)
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "upstream main publishes a fragment")
        upstream = fixture.git("rev-parse", "HEAD").strip()
        fixture.git("update-ref", "refs/remotes/upstream/main", upstream)
        fixture.git("update-ref", "-d", "refs/remotes/origin/main")
        fixture.git("checkout", "-q", "main")
        return name, text, upstream

    def test_a_run_is_refused_while_a_merge_cherry_pick_revert_or_rebase_is_in_progress(self) -> None:
        # A real `git merge --no-ff --no-commit upstream/main`, and an octopus one (`... notes upstream/main`, two ids
        # in MERGE_HEAD, the published fragment in the second), each with --base upstream/main~1 and no origin/main. The
        # staged fragment is published, never the branch's: every mode refuses, nothing written, the staged bytes kept.
        for octopus in (False, True):
            with self.subTest(octopus=octopus):
                fixture = Fixture(self)
                name, text, upstream = self.upstream_with_a_fragment(fixture)
                heads = ["upstream/main"]
                if octopus:
                    fixture.git("checkout", "-q", "-b", "notes", fixture.base)
                    fixture.write("notes.txt", "Notes.\n")
                    fixture.git("add", "-A")
                    fixture.git("commit", "-q", "-m", "notes")
                    fixture.git("checkout", "-q", "main")
                    heads = ["notes", "upstream/main"]
                fixture.git("merge", "--no-ff", "--no-commit", "-q", *heads)
                merge_head = (fixture.root / ".git" / "MERGE_HEAD").read_text().split()
                self.assertEqual(len(merge_head), len(heads))
                self.assertEqual(merge_head[-1], upstream)
                before = self.snapshot(fixture)
                for extra in (("--plan-only",), ("--dry-run",), (), ("--whole-vault",)):
                    result = fixture.tool(*NEST, "--base", "upstream/main~1", *extra)
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    self.assertIn("error: a merge is in progress (MERGE_HEAD): finish or abort it first (nothing written)",
                                  result.stderr)
                    self.assertEqual(fixture.read(f"scripts/card-moves.d/{name}"), text)
                    self.assertEqual(self.snapshot(fixture), before)
        # A cherry-pick, a rebase: told from Git's own files for them, whatever they hold.
        for make, said in ((lambda root: (root / ".git" / "CHERRY_PICK_HEAD").write_text("not even an id\n"),
                            "a cherry-pick is in progress (CHERRY_PICK_HEAD)"),
                           (lambda root: (root / ".git" / "rebase-merge").mkdir(), "a rebase is in progress (rebase-merge)")):
            with self.subTest(said=said):
                fixture = Fixture(self)
                make(fixture.root)
                result = fixture.tool(*NEST, "--plan-only")
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(said, result.stderr)

    def test_without_origin_main_an_upstream_main_still_marks_its_fragments_as_published(self) -> None:
        # (A regroup other than nest, which refuses without origin/main: test_nest_refuses_when_main_cannot_be_found.)
        # origin/main absent, the branch's @{upstream} configured to upstream/main, --base upstream/main~1 (or its
        # shorthand '@{upstream}~1', which names the same commit): the published fragment, whether only staged or
        # committed by a merge, is upstream's, never the branch's. A new fragment takes the rows; the published one
        # keeps its bytes. Without the upstream configured, the same fragment refuses the run instead.
        for committed, base in ((False, "upstream/main~1"), (False, "@{upstream}~1"), (True, "upstream/main~1"),
                                (True, "@{upstream}~1")):
            with self.subTest(committed=committed, base=base):
                fixture = Fixture(self)
                name, text, upstream = self.upstream_with_a_fragment(fixture)
                fixture.git("config", "remote.upstream.url", str(fixture.root))
                fixture.git("config", "remote.upstream.fetch", "+refs/heads/*:refs/remotes/upstream/*")
                fixture.git("config", "branch.main.remote", "upstream")
                fixture.git("config", "branch.main.merge", "refs/heads/main")
                if committed:
                    fixture.git("merge", "--no-ff", "-q", "-m", "update with upstream main", "upstream/main")
                else:
                    fixture.git("checkout", "upstream/main", "--", f"scripts/card-moves.d/{name}")
                result = fixture.tool(*PARTS, "--base", base)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("ledger: the rows go to a new fragment", result.stdout)
                self.assertIn("card_moves.py check: exit 0", result.stdout)
                self.assertEqual(fixture.read(f"scripts/card-moves.d/{name}"), text)
                self.assertEqual(len(list((fixture.root / "scripts/card-moves.d").iterdir())), 2)
                check = subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check", "--base", upstream],
                                       cwd=fixture.root, capture_output=True, text=True)
                self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        # Without the upstream configured, upstream/main is still a remote's main: the same. Only with no ref holding
        # the fragment (upstream/main removed, --base its commit) does it count as the branch's, and refuse the run.
        fixture = Fixture(self)
        name, text, upstream = self.upstream_with_a_fragment(fixture)
        fixture.git("checkout", "upstream/main", "--", f"scripts/card-moves.d/{name}")
        result = fixture.tool(*PARTS, "--base", "upstream/main~1", "--plan-only")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("ledger: the rows go to a new fragment", result.stdout)
        old = fixture.git("rev-parse", "upstream/main~1").strip()
        fixture.git("update-ref", "-d", "refs/remotes/upstream/main")
        result = fixture.tool(*PARTS, "--base", old)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(f"the branch already has fragments that {old} lacks: scripts/card-moves.d/{name}.",
                      result.stderr)
        self.assertEqual(fixture.read(f"scripts/card-moves.d/{name}"), text)

    def test_a_process_forked_from_the_run_ends_on_sigterm_as_by_default(self) -> None:
        # A forked process (the scan pool's workers, which the pool ends with SIGTERM) inherits the run's handler: it
        # must end as SIGTERM's default would, never raise into a copy of the run (which would roll it back there).
        setup = ("import os, signal\nreal = r.insert_new_rows\n"
                 "def insert_then_fork(*args, **kwargs):\n"
                 "    rows = real(*args, **kwargs)\n"
                 "    child = os.fork()\n"
                 "    if child == 0:\n"
                 "        os.kill(os.getpid(), signal.SIGTERM)\n"
                 "        os._exit(7)\n"
                 "    _, status = os.waitpid(child, 0)\n"
                 "    print('forked process ended by signal', os.WTERMSIG(status) if os.WIFSIGNALED(status) else None)\n"
                 "    return rows\n"
                 "r.insert_new_rows = insert_then_fork")
        fixture = Fixture(self)
        result = fixture.hooked(setup, *NEST, "--skip-checks")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"forked process ended by signal {int(signal.SIGTERM)}", result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        self.assertNotIn("every file this run wrote is as it was", result.stderr)
        self.assertEqual(len(list((fixture.root / "scripts/card-moves.d").iterdir())), 1)

    def test_a_pending_merge_of_upstream_is_refused_whether_origin_main_is_stale_or_absent(self) -> None:
        # Upstream publishes a regroup's fragment; the topic branch diverges, then `git merge --no-ff --no-commit
        # upstream/main` stages that fragment, absent from HEAD; origin/main is stale (the old base) or absent; --base
        # upstream/main~1. Plan and apply refuse; the fragment keeps its bytes.
        for origin in ("present", "absent"):
            with self.subTest(origin=origin):
                fixture = Fixture(self)
                old = fixture.base
                fixture.git("branch", "topic", old)
                made = fixture.tool(*NEST)
                self.assertEqual(made.returncode, 0, made.stderr)
                published = fixture.commit("upstream publishes first regroup")
                fragment = next((fixture.root / "scripts/card-moves.d").glob("*.jsonl"))
                before = fragment.read_bytes()
                fixture.git("update-ref", "refs/remotes/upstream/main", published)
                if origin == "present":
                    fixture.git("update-ref", "refs/remotes/origin/main", old)
                else:
                    fixture.git("update-ref", "-d", "refs/remotes/origin/main")
                fixture.git("switch", "-q", "topic")
                fixture.git("commit", "--allow-empty", "-qm", "topic diverges")
                fixture.git("merge", "--no-ff", "--no-commit", "-q", "upstream/main")
                self.assertEqual(fixture.git("rev-parse", "MERGE_HEAD").strip(), published)
                self.assertEqual(fixture.git("ls-tree", "--name-only", "HEAD", "--",
                                             fragment.relative_to(fixture.root).as_posix()).strip(), "")
                args = ("nest", "Algebra/groups/big-topic", "first-2.md", "first-3.md", "--title", "Other",
                        "--base", "upstream/main~1")
                for extra in (("--plan-only",), ()):
                    result = fixture.tool(*args, *extra)
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    self.assertIn("a merge is in progress (MERGE_HEAD): finish or abort it first", result.stderr)
                    self.assertEqual(fragment.read_bytes(), before)
                check = subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check", "--base", published],
                                       cwd=fixture.root, capture_output=True, text=True)
                self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

    def test_a_pending_octopus_merge_is_refused_whichever_parent_carries_the_fragment(self) -> None:
        # `git merge --no-ff --no-commit notes upstream/main` writes two ids to MERGE_HEAD, the published fragment in
        # the second; origin/main is the old base; default --base. The run refuses; the fragment keeps its bytes.
        fixture = Fixture(self)
        base = fixture.base
        fixture.git("branch", "topic", base)
        fixture.git("branch", "notes", base)
        made = fixture.tool(*NEST)
        self.assertEqual(made.returncode, 0, made.stderr)
        tip = fixture.commit("upstream publishes first regroup")
        fragment = next((fixture.root / "scripts/card-moves.d").glob("*.jsonl"))
        before = fragment.read_bytes()
        fixture.git("update-ref", "refs/remotes/origin/main", base)
        fixture.git("update-ref", "refs/remotes/upstream/main", tip)
        fixture.git("switch", "-q", "notes")
        fixture.write("notes.txt", "Other work.\n")
        fixture.git("add", "notes.txt")
        fixture.git("commit", "-qm", "independent notes")
        notes = fixture.git("rev-parse", "HEAD").strip()
        fixture.git("switch", "-q", "topic")
        fixture.write("topic.txt", "Topic work.\n")
        fixture.git("add", "topic.txt")
        fixture.git("commit", "-qm", "independent topic")
        fixture.git("merge", "--no-ff", "--no-commit", "-q", "notes", "upstream/main")
        self.assertEqual((fixture.root / ".git/MERGE_HEAD").read_text().splitlines(), [notes, tip])
        result = fixture.tool("nest", "Algebra/groups/big-topic", "first-2.md", "first-3.md", "--title", "Other")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("a merge is in progress (MERGE_HEAD): finish or abort it first (nothing written)", result.stderr)
        self.assertEqual(fragment.read_bytes(), before)
        check = subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check", "--base", tip], cwd=fixture.root,
                               capture_output=True, text=True)
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

    def test_a_staged_published_fragment_with_a_literal_or_tracking_base_gets_a_new_fragment_beside_it(self) -> None:
        # Upstream's fragment checked out (staged, no operation in progress), the branch's upstream set to
        # upstream/main, --base upstream/main~1 or its shorthand @{upstream}~1. Both spellings plan and apply alike: a
        # new fragment; the staged one keeps its bytes. (A regroup other than nest, which refuses without origin/main:
        # test_nest_refuses_when_main_cannot_be_found.)
        for base in ("upstream/main~1", "@{upstream}~1"):
            with self.subTest(base=base):
                fixture = Fixture(self)
                old = fixture.base
                name, text, tip = self.upstream_with_a_fragment(fixture)
                fixture.git("remote", "add", "upstream", str(fixture.root))
                fixture.git("branch", "--set-upstream-to", "upstream/main", "main")
                self.assertEqual(fixture.git("rev-parse", base).strip(), old)
                fragment = fixture.root / "scripts/card-moves.d" / name
                fixture.git("checkout", "upstream/main", "--", fragment.relative_to(fixture.root).as_posix())
                plan = fixture.tool(*PARTS, "--base", base, "--plan-only")
                self.assertEqual(plan.returncode, 0, plan.stdout + plan.stderr)
                self.assertIn("ledger: the rows go to a new fragment", plan.stdout)
                run = fixture.tool(*PARTS, "--base", base)
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
                self.assertEqual(fragment.read_text(), text)
                check = subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check", "--base", tip],
                                       cwd=fixture.root, capture_output=True, text=True)
                self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

    def test_an_origin_main_commit_that_cannot_be_read_refuses_plan_and_apply(self) -> None:
        # origin/main names upstream's tip, whose commit object is held away (ref, trees, file and base intact); its
        # fragment is staged; --base the older commit. Plan and apply refuse; the staged fragment keeps its bytes.
        fixture = Fixture(self)
        old = fixture.base
        name, text, tip = self.upstream_with_a_fragment(fixture)
        fixture.git("update-ref", "refs/remotes/origin/main", tip)
        fixture.git("checkout", "upstream/main", "--", f"scripts/card-moves.d/{name}")
        fragment = fixture.root / "scripts/card-moves.d" / name
        held = fixture.root / ".git" / "objects" / tip[:2] / tip[2:]
        held.rename(held.with_suffix(".held"))
        self.addCleanup(lambda: held.with_suffix(".held").rename(held))
        for extra in (("--plan-only",), ()):
            with self.subTest(extra=extra):
                result = fixture.tool(*NEST, "--base", old, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(f"origin/main ({tip[:12]}): its commit cannot be read from Git", result.stderr)
                self.assertNotIn("ledger: the rows go to", result.stdout)
                self.assertEqual(fragment.read_text(), text)

    def test_a_merge_begun_after_preflight_leaves_the_published_fragment_alone(self) -> None:
        # After preflight, right as build_scratch (narrow) or placeholders (--whole-vault) starts, `git merge --no-ff
        # --no-commit upstream/main` stages a published fragment. Without --fragment the run writes its own new
        # fragment; with --fragment naming the branch's own, it refuses at the ledger write and rolls back. The
        # published fragment keeps its bytes.
        for named in (False, True):
            for extra, function in (((), "build_scratch"), (("--whole-vault",), "placeholders")):
                with self.subTest(named=named, extra=extra):
                    fixture = Fixture(self)
                    old = fixture.base
                    name, content, published = self.upstream_with_a_fragment(fixture)
                    fixture.git("update-ref", "refs/remotes/origin/main", old)
                    args = list(NEST) + list(extra)
                    if named:
                        mine = f"{datetime.now(timezone.utc) - timedelta(hours=2):%Y%m%dT%H%M%S}Z-mine.jsonl"
                        fixture.write(f"scripts/card-moves.d/{mine}", '{"page": "Algebra/mine/old", "to": '
                                      '"Algebra/mine/new", "article_id": "af_000000000000000000000ffe"}\n')
                        fixture.git("add", "-A")
                        fixture.git("commit", "-qm", "the branch's own fragment")
                        args += ["--base", old, "--fragment", mine]
                    else:
                        fixture.git("commit", "--allow-empty", "-qm", "independent topic change")
                    fragment = fixture.root / "scripts/card-moves.d" / name
                    hook = (f"import subprocess, pathlib\noriginal = r.{function}\n"
                            "def begin(*args, **kw):\n"
                            f"    r.{function} = original\n"
                            "    subprocess.run(['git', '-c', 'user.name=t', '-c', 'user.email=t@t', 'merge', '--no-ff',\n"
                            "                    '--no-commit', '-q', 'upstream/main'], check=True)\n"
                            "    print('MERGE NOW PENDING', flush=True)\n"
                            "    return original(*args, **kw)\n"
                            f"r.{function} = begin")
                    result = fixture.hooked(hook, *args)
                    self.assertIn("MERGE NOW PENDING", result.stdout)
                    self.assertEqual(fragment.read_text(), content)
                    if named:
                        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                        self.assertIn(f"--fragment {mine}: a merge is in progress (MERGE_HEAD)", result.stderr)
                        self.assertIn("every file this run wrote is as it was before the run", result.stderr)
                    else:
                        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                        self.assertIn("ledger: the rows go to a new fragment", result.stdout)
                        self.assertEqual(len(list(fragment.parent.iterdir())), 2)
                        check = subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check", "--base", published],
                                               cwd=fixture.root, capture_output=True, text=True)
                        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

    def test_a_pull_request_s_own_pushed_branch_is_no_publication(self) -> None:
        # The topic branch tracks origin/topic; the first regroup is committed and pushed there, not on main. A second
        # default run refuses (one fragment per pull request); with --fragment it adds to the pushed fragment, and
        # card_moves.py check --base origin/main passes.
        for extra in ((), ("--whole-vault",)):
            with self.subTest(extra=extra):
                fixture = Fixture(self)
                old = fixture.base
                fixture.git("checkout", "-q", "-b", "topic")
                fixture.git("config", "remote.origin.url", str(fixture.root))
                fixture.git("config", "remote.origin.fetch", "+refs/heads/*:refs/remotes/origin/*")
                one = fixture.tool(*NEST, *extra)
                self.assertEqual(one.returncode, 0, one.stdout + one.stderr)
                fragment = next((fixture.root / "scripts/card-moves.d").iterdir())
                pushed = fixture.commit("first regroup")
                fixture.git("update-ref", "refs/remotes/origin/main", old)
                fixture.git("update-ref", "refs/remotes/origin/topic", pushed)
                fixture.git("branch", "--set-upstream-to", "origin/topic", "topic")
                self.assertEqual(fixture.git("rev-parse", "--symbolic-full-name", "@{upstream}").strip(),
                                 "refs/remotes/origin/topic")
                second = ("nest", "Algebra/groups/big-topic", "first-2.md", "first-3.md", "--title", "Other", *extra)
                before = self.snapshot(fixture)
                refused = fixture.tool(*second)
                self.assertEqual(refused.returncode, 1, refused.stdout + refused.stderr)
                self.assertIn(f"the branch already has fragments that origin/main lacks: "
                              f"scripts/card-moves.d/{fragment.name}.", refused.stderr)
                self.assertEqual(self.snapshot(fixture), before)
                two = fixture.tool(*second, "--fragment", fragment.name)
                self.assertEqual(two.returncode, 0, two.stdout + two.stderr)
                self.assertIn(f"ledger: the rows go to the fragment named by --fragment, "
                              f"scripts/card-moves.d/{fragment.name},", two.stdout)
                self.assertEqual(len(list(fragment.parent.iterdir())), 1)
                self.assertEqual(len(fragment.read_text().splitlines()), 3)
                check = subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check", "--base", "origin/main"],
                                       cwd=fixture.root, capture_output=True, text=True)
                self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

    def test_a_fork_s_upstream_main_is_still_a_publication(self) -> None:
        # A fork: the branch tracks upstream/main (a main branch of another remote); origin/main is the fork's own,
        # behind. A fragment upstream/main published, merged into the branch, is never the branch's: a default run
        # writes a new fragment beside it, and --fragment naming it is refused. Likewise when only --base is taken
        # from upstream (upstream/main~1) and the branch tracks a topic of origin.
        for tracking in ("upstream/main", "origin/topic"):
            with self.subTest(tracking=tracking):
                fixture = Fixture(self)
                old = fixture.base
                name, text, upstream = self.upstream_with_a_fragment(fixture)
                fixture.git("update-ref", "refs/remotes/origin/main", old)
                fixture.git("remote", "add", "upstream", str(fixture.root))
                fixture.git("config", "remote.origin.url", str(fixture.root))
                fixture.git("config", "remote.origin.fetch", "+refs/heads/*:refs/remotes/origin/*")
                fixture.git("merge", "--no-ff", "-q", "-m", "update with upstream main", "upstream/main")
                if tracking == "origin/topic":
                    fixture.git("update-ref", "refs/remotes/origin/topic", fixture.git("rev-parse", "HEAD").strip())
                fixture.git("branch", "--set-upstream-to", tracking, "main")
                base = ("--base", "upstream/main~1") if tracking == "origin/topic" else ("--base", old)
                result = fixture.tool(*NEST, *base)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn("ledger: the rows go to a new fragment", result.stdout)
                self.assertEqual(fixture.read(f"scripts/card-moves.d/{name}"), text)
                self.assertEqual(len(list((fixture.root / "scripts/card-moves.d").iterdir())), 2)
                fixture.git("checkout", "-q", "--", ".")
                fixture.git("clean", "-q", "-fd")
                named = fixture.tool("nest", "Algebra/groups/big-topic", "first-2.md", "--title", "Other", "--plan-only",
                                     *base, "--fragment", name)
                self.assertEqual(named.returncode, 1, named.stdout + named.stderr)
                self.assertIn(f"--fragment {name}: a fragment upstream/main has, published", named.stderr)

    def test_a_second_regroup_on_a_pushed_pull_request_names_its_fragment(self) -> None:
        # The topic branch tracks origin/topic, the first regroup committed and pushed there, origin/main unchanged. A
        # follow-up regroup, independent of the first or nested inside its new folder, is refused by default and plans
        # with --fragment; the fragment keeps its bytes and the check against main passes.
        for follow in (("nest", "Algebra/groups/big-topic", "first-3.md", "--title", "Other"),
                       ("nest", "Algebra/groups/big-topic/nested", "first-1.md", "--title", "Deeper")):
            with self.subTest(follow=follow):
                fixture = Fixture(self)
                main = fixture.base
                fixture.git("switch", "-qc", "topic")
                made = fixture.tool(*NEST)
                self.assertEqual(made.returncode, 0, made.stderr)
                fragment = next((fixture.root / "scripts/card-moves.d").glob("*.jsonl"))
                before = fragment.read_bytes()
                fixture.git("add", "-A")
                fixture.git("commit", "-qm", "first regroup on PR")
                fixture.git("remote", "add", "origin", str(fixture.root))
                fixture.git("update-ref", "refs/remotes/origin/topic", fixture.git("rev-parse", "HEAD").strip())
                fixture.git("branch", "--set-upstream-to", "origin/topic", "topic")
                self.assertEqual(fixture.git("rev-parse", "origin/main").strip(), main)
                named = fixture.tool(*follow, "--fragment", fragment.name, "--plan-only")
                self.assertEqual(named.returncode, 0, named.stdout + named.stderr)
                self.assertIn(f"the fragment named by --fragment, scripts/card-moves.d/{fragment.name},", named.stdout)
                plan = fixture.tool(*follow, "--plan-only")
                self.assertEqual(plan.returncode, 1, plan.stdout + plan.stderr)
                self.assertIn(f"lacks: scripts/card-moves.d/{fragment.name}.", plan.stderr)
                apply = fixture.tool(*follow)
                self.assertEqual(apply.returncode, 1, apply.stdout + apply.stderr)
                self.assertEqual(len(list(fragment.parent.glob("*.jsonl"))), 1)
                self.assertEqual(fragment.read_bytes(), before)
                check = subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check", "--base", main],
                                       cwd=fixture.root, capture_output=True, text=True)
                self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

    def test_an_unreadable_upstream_main_refuses_by_default_and_named(self) -> None:
        # The branch tracks upstream/main, whose commit object is held away while the ref stays; its fragment is staged.
        # The default plan and a named apply both refuse, naming upstream/main; the staged bytes stay.
        fixture = Fixture(self)
        base = fixture.base
        name, text, tip = self.upstream_with_a_fragment(fixture)
        fixture.git("update-ref", "refs/remotes/origin/main", base)
        fixture.git("remote", "add", "upstream", str(fixture.root))
        fixture.git("branch", "--set-upstream-to", "upstream/main", "main")
        fixture.git("checkout", "upstream/main", "--", f"scripts/card-moves.d/{name}")
        held = fixture.root / ".git" / "objects" / tip[:2] / tip[2:]
        held.rename(held.with_suffix(".held"))
        self.addCleanup(lambda: held.with_suffix(".held").rename(held))
        for extra in (("--plan-only",), ("--fragment", name)):
            with self.subTest(extra=extra):
                result = fixture.tool(*NEST, "--base", base, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(f"upstream/main ({tip[:12]}): its commit cannot be read from Git", result.stderr)
                self.assertEqual(fixture.read(f"scripts/card-moves.d/{name}"), text)

    def test_every_remote_s_main_is_a_publication_however_the_base_is_spelt(self) -> None:
        # The publication sources no longer come from the --base text: with --base a reflog entry
        # ('upstream/main@{1}'), a raw commit id or '~1', upstream/main's fragment, staged, gets a new fragment beside
        # it by default, and --fragment naming it is refused, the published bytes kept.
        fixture = Fixture(self)
        old = fixture.base
        fixture.git("update-ref", "refs/remotes/upstream/main", old)
        name, text, tip = self.upstream_with_a_fragment(fixture)
        fixture.git("update-ref", "refs/remotes/origin/main", old)
        self.assertEqual(fixture.git("rev-parse", "upstream/main@{1}").strip(), old)
        fixture.git("checkout", "upstream/main", "--", f"scripts/card-moves.d/{name}")
        fragment = fixture.root / "scripts/card-moves.d" / name
        for base in ("upstream/main@{1}", old, "upstream/main~1"):
            with self.subTest(base=base):
                named = fixture.tool(*NEST, "--base", base, "--fragment", name)
                self.assertEqual(named.returncode, 1, named.stdout + named.stderr)
                self.assertIn(f"--fragment {name}: a fragment upstream/main has, published", named.stderr)
                self.assertEqual(fragment.read_text(), text)
                plan = fixture.tool(*NEST, "--base", base, "--plan-only")
                self.assertEqual(plan.returncode, 0, plan.stdout + plan.stderr)
                self.assertIn("ledger: the rows go to a new fragment", plan.stdout)
        result = fixture.tool(*NEST, "--base", "upstream/main@{1}")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(fragment.read_text(), text)
        check = subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check", "--base", tip], cwd=fixture.root,
                               capture_output=True, text=True)
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

    def test_a_remote_without_a_main_branch_makes_appending_refuse(self) -> None:
        # A remote whose only branch is trunk (its HEAD names it, and the branch tracks upstream/trunk): what it
        # publishes cannot be told. With trunk's fragment merged in, a default run refuses, saying so, and --fragment
        # naming it refuses too; trunk's bytes stay. With no fragment the base lacks, a default run writes its own.
        fixture = Fixture(self)
        old = fixture.base
        fixture.git("update-ref", "refs/remotes/upstream/trunk", old)
        fixture.git("symbolic-ref", "refs/remotes/upstream/HEAD", "refs/remotes/upstream/trunk")
        fresh = fixture.tool(*NEST, "--base", old, "--plan-only")
        self.assertEqual(fresh.returncode, 0, fresh.stdout + fresh.stderr)
        self.assertIn("ledger: the rows go to a new fragment", fresh.stdout)
        name = f"{datetime.now(timezone.utc) - timedelta(days=1):%Y%m%dT%H%M%S}Z-elsewhere.jsonl"
        text = ('{"page": "Algebra/elsewhere/old", "to": "Algebra/elsewhere/new", '
                '"article_id": "af_000000000000000000000fff"}\n')
        fixture.git("checkout", "-q", "-b", "trunk", old)
        fixture.write(f"scripts/card-moves.d/{name}", text)
        fixture.git("add", "-A")
        fixture.git("commit", "-q", "-m", "trunk publishes a fragment")
        fixture.git("update-ref", "refs/remotes/upstream/trunk", fixture.git("rev-parse", "HEAD").strip())
        fixture.git("checkout", "-q", "main")
        fixture.git("merge", "--no-ff", "-q", "-m", "update with upstream trunk", "upstream/trunk")
        fixture.git("config", "remote.upstream.url", str(fixture.root))
        fixture.git("config", "remote.upstream.fetch", "+refs/heads/*:refs/remotes/upstream/*")
        fixture.git("branch", "--set-upstream-to", "upstream/trunk", "main")
        for extra in ((), ("--whole-vault",)):
            with self.subTest(extra=extra):
                refused = fixture.tool(*NEST, "--base", old, *extra)
                self.assertEqual(refused.returncode, 1, refused.stdout + refused.stderr)
                self.assertIn(f"remote upstream has no main branch: cannot tell whether "
                              f"scripts/card-moves.d/{name} is published", refused.stderr)
                named = fixture.tool(*NEST, "--base", old, "--fragment", name, *extra)
                self.assertEqual(named.returncode, 1, named.stdout + named.stderr)
                self.assertIn(f"--fragment {name}: remote upstream has no main branch: cannot tell whether {name} "
                              "is published", named.stderr)
                self.assertEqual(fixture.read(f"scripts/card-moves.d/{name}"), text)
                self.assertEqual(fixture.status(), "")

    def test_a_fork_base_by_parent_or_reflog_protects_upstream_s_merged_fragment(self) -> None:
        # A fork: upstream/main advances (with a reflog) to a commit carrying a fragment; topic merges it and tracks its
        # own pushed origin/topic; --base names the older upstream commit as upstream/main~1 or as upstream/main@{1}.
        # The default plan writes a new fragment; the named apply is refused; the published bytes stay and the check
        # against upstream passes.
        for expr in ("upstream/main~1", "upstream/main@{1}"):
            with self.subTest(expr=expr):
                fixture = Fixture(self)
                old = fixture.base
                name, text, published = self.upstream_with_a_fragment(fixture)
                fixture.git("remote", "add", "upstream", str(fixture.root))
                fixture.git("remote", "add", "origin", str(fixture.root))
                fixture.git("update-ref", "refs/remotes/origin/main", old)
                fixture.git("update-ref", "-d", "refs/remotes/upstream/main")
                fixture.git("update-ref", "--create-reflog", "refs/remotes/upstream/main", old)
                fixture.git("update-ref", "-m", "upstream advances", "refs/remotes/upstream/main", published)
                fixture.git("switch", "-qc", "topic")
                fixture.git("merge", "--no-ff", "-q", "-m", "integrate newer upstream", "upstream/main")
                fixture.git("update-ref", "refs/remotes/origin/topic", fixture.git("rev-parse", "HEAD").strip())
                fixture.git("branch", "--set-upstream-to", "origin/topic", "topic")
                self.assertEqual(fixture.git("rev-parse", expr).strip(), old)
                path = fixture.root / "scripts/card-moves.d" / name
                plan = fixture.tool(*NEST, "--base", expr, "--plan-only")
                self.assertEqual(plan.returncode, 0, plan.stdout + plan.stderr)
                self.assertIn("ledger: the rows go to a new fragment", plan.stdout)
                named = fixture.tool(*NEST, "--base", expr, "--fragment", name)
                self.assertEqual(named.returncode, 1, named.stdout + named.stderr)
                self.assertIn(f"--fragment {name}: a fragment upstream/main has, published", named.stderr)
                self.assertEqual(path.read_text(), text)
                check = subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check", "--base", published],
                                       cwd=fixture.root, capture_output=True, text=True)
                self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

    def test_a_remote_head_naming_the_pull_request_s_branch_is_no_publication(self) -> None:
        # A clone of a local checkout that was on the topic: its refs/remotes/origin/HEAD names the pull request's own
        # branch (origin/topic). A remote's HEAD is never followed: beside an origin/main, the first regroup's fragment,
        # pushed to origin/topic, is still the branch's, so a second default run refuses and --fragment adds to it.
        # With no origin/main, whether it is published cannot be told: both refuse.
        for has_main in (True, False):
            with self.subTest(has_main=has_main):
                fixture = Fixture(self)
                old = fixture.base
                fixture.git("checkout", "-q", "-b", "topic")
                made = fixture.tool(*NEST)
                self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
                fragment = next((fixture.root / "scripts/card-moves.d").iterdir())
                pushed = fixture.commit("first regroup")
                if has_main:
                    fixture.git("update-ref", "refs/remotes/origin/main", old)
                else:
                    fixture.git("update-ref", "-d", "refs/remotes/origin/main")
                fixture.git("update-ref", "refs/remotes/origin/topic", pushed)
                fixture.git("symbolic-ref", "refs/remotes/origin/HEAD", "refs/remotes/origin/topic")
                fixture.git("config", "remote.origin.url", str(fixture.root))
                fixture.git("config", "remote.origin.fetch", "+refs/heads/*:refs/remotes/origin/*")
                fixture.git("branch", "--set-upstream-to", "origin/topic", "topic")
                self.assertEqual(fixture.git("rev-parse", "--symbolic-full-name", "@{upstream}").strip(),
                                 "refs/remotes/origin/topic")
                second = ("nest", "Algebra/groups/big-topic", "first-2.md", "first-3.md", "--title", "Other",
                          "--base", old)
                refused = fixture.tool(*second, "--plan-only")
                self.assertEqual(refused.returncode, 1, refused.stdout + refused.stderr)
                self.assertIn(f"lacks: scripts/card-moves.d/{fragment.name}." if has_main else
                              f"remote origin has no main branch: cannot tell whether "
                              f"scripts/card-moves.d/{fragment.name} is published", refused.stderr)
                if not has_main:
                    named = fixture.tool(*second, "--plan-only", "--fragment", fragment.name)
                    self.assertEqual(named.returncode, 1, named.stdout + named.stderr)
                    self.assertIn("there is no origin/main here", named.stderr)
                if has_main:
                    two = fixture.tool(*second, "--fragment", fragment.name)
                    self.assertEqual(two.returncode, 0, two.stdout + two.stderr)
                    self.assertEqual(len(list(fragment.parent.iterdir())), 1)
                    self.assertEqual(len(fragment.read_text().splitlines()), 3)

    def test_a_trunk_only_upstream_and_a_single_branch_topic_clone_refuse_appending(self) -> None:
        # Two checkouts. A: a real upstream whose only branch, and default, is trunk, publishing the first regroup's
        # fragment; the PR branches from upstream/trunk, untracked and then tracking it. B: a `clone --shared
        # --single-branch` of a checkout on the PR's topic, whose origin/HEAD names origin/topic and which has no
        # origin/main, tracked and then with its tracking unset. Neither can tell what is published: every default run
        # and every --fragment refuses, the fragment keeps its bytes, and the published ledger still checks.
        follow = ("nest", "Algebra/groups/big-topic", "first-2.md", "--title", "Other")
        again = ("nest", "Algebra/groups/big-topic/nested", "first-1.md", "--title", "Deeper")
        scratch = Path(tempfile.mkdtemp(prefix="regroup-remotes-"))
        self.addCleanup(shutil.rmtree, scratch, True)

        def git(where: Path, *args: str) -> str:
            return subprocess.run(["git", "-C", str(where), *args], capture_output=True, text=True, check=True).stdout

        def tool(where: Path, *args: str) -> subprocess.CompletedProcess:
            return subprocess.run([sys.executable, "scripts/graph/regroup_folder.py", *args], cwd=where, capture_output=True,
                                  text=True)

        def check(where: Path, base: str) -> subprocess.CompletedProcess:
            return subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check", "--base", base], cwd=where,
                                  capture_output=True, text=True)

        fixture = Fixture(self)
        fixture.git("switch", "-qc", "trunk")
        self.assertEqual(fixture.tool(*NEST).returncode, 0)
        fixture.git("add", "-A")
        fixture.git("commit", "-qm", "publish first regroup on trunk")
        published = fixture.git("rev-parse", "HEAD").strip()
        fragment = next((fixture.root / "scripts/card-moves.d").glob("*.jsonl"))
        before = fragment.read_bytes()
        bare = scratch / "upstream.git"
        subprocess.run(["git", "init", "--bare", "-q", "-b", "trunk", str(bare)], check=True)
        git(bare, "fetch", "-q", str(fixture.root), "refs/heads/trunk:refs/heads/trunk")
        fixture.git("remote", "add", "upstream", str(bare))
        fixture.git("fetch", "-q", "upstream")
        fixture.git("remote", "set-head", "upstream", "--auto")
        self.assertEqual(fixture.git("symbolic-ref", "refs/remotes/upstream/HEAD").strip(), "refs/remotes/upstream/trunk")
        fixture.git("switch", "--no-track", "-qc", "pr-topic", "upstream/trunk")
        said = "remote upstream has no main branch: cannot tell whether"
        untracked = fixture.tool(*follow, "--fragment", fragment.name, "--plan-only")
        self.assertEqual(untracked.returncode, 1, untracked.stdout + untracked.stderr)
        self.assertIn(said, untracked.stderr)
        fixture.git("branch", "--set-upstream-to", "upstream/trunk", "pr-topic")
        fixture.git("commit", "--allow-empty", "-qm", "topic work on top of published trunk")
        for extra in (("--plan-only",), ("--fragment", fragment.name)):
            with self.subTest(case="trunk", extra=extra):
                result = fixture.tool(*follow, *extra)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(said, result.stderr)
        self.assertEqual(fragment.read_bytes(), before)
        self.assertEqual(check(fixture.root, published).returncode, 0)

        topic = Fixture(self)
        base = topic.base
        topic.git("switch", "-qc", "topic")
        self.assertEqual(topic.tool(*NEST).returncode, 0)
        topic.git("add", "-A")
        topic.git("commit", "-qm", "first regroup on pushed topic")
        clone = scratch / "pr"
        subprocess.run(["git", "clone", "-q", "--shared", "--single-branch", str(topic.root), str(clone)], check=True)
        self.assertEqual(git(clone, "symbolic-ref", "refs/remotes/origin/HEAD").strip(), "refs/remotes/origin/topic")
        fragment = next((clone / "scripts/card-moves.d").glob("*.jsonl"))
        before = fragment.read_bytes()
        said = "remote origin has no main branch: cannot tell whether"
        for tracked in (True, False):
            if not tracked:
                git(clone, "branch", "--unset-upstream", "topic")
            for extra in (("--plan-only",), ()):
                with self.subTest(case="single-branch clone", tracked=tracked, extra=extra):
                    result = tool(clone, *again, "--base", base, *extra)
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    self.assertIn(said, result.stderr)
            named = tool(clone, *again, "--base", base, "--fragment", fragment.name, "--plan-only")
            self.assertEqual(named.returncode, 1, named.stdout + named.stderr)
            self.assertIn("there is no origin/main here", named.stderr)
        self.assertEqual(len(list(fragment.parent.glob("*.jsonl"))), 1)
        self.assertEqual(fragment.read_bytes(), before)
        self.assertEqual(git(clone, "status", "--porcelain"), "")
        self.assertEqual(check(clone, base).returncode, 0)

    def test_a_module_folder_up_to_120_entries_is_not_warned_about(self) -> None:
        fixture = Fixture(self)
        names = FIRST + [f"first_{number}" for number in range(13, 31)]
        fixture.write("library/MathlibExt/Algebra/First.lean", module(names, "Results of the first module"))
        readme = "graph/roadmap/Algebra/groups/big-topic/README.md"
        body = fixture.read(readme)
        for name in names[len(FIRST):]:
            slug = name.replace("_", "-")
            fixture.add_page(f"Algebra/groups/big-topic/{slug}.md", f"# {title(name)}\n", f"Ext.{name}")
            body += f"- [{title(name)}]({slug}.md)\n"
        fixture.write(readme, body)
        fixture.base = fixture.commit("a module of 30 pages")
        result = fixture.tool("by-module", "Algebra/groups/big-topic", "--plan-only")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("'Results of the first module'  navigation: module  (30 entries)", result.stdout)
        self.assertNotIn("warning:", result.stdout)
        # A nest of 25 pages into a folder: with navigation module no warning, without one the warning.
        entries = [f"{name.replace('_', '-')}.md" for name in names[:25]]
        for navigation, warned in ((("--navigation", "module"), False), ((), True)):
            with self.subTest(navigation=navigation):
                result = fixture.tool("nest", "Algebra/groups/big-topic", *entries, "--title", "Nested", *navigation,
                                      "--plan-only")
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertEqual("Algebra/groups/big-topic/nested holds 25 entries once regrouped, more than 24"
                                 in result.stdout, warned)

    def test_a_links_or_taxonomy_file_that_is_a_symbolic_link_is_refused(self) -> None:
        # A row's own file, a placement's file, the taxonomy's core, and a folder of rows, each a link to a copy.
        for shared, said in ((None, "not a regular file or folder"),
                             ("graph/taxonomy/MathlibExt/Algebra/Single.json", "not a regular file or folder"),
                             ("graph/taxonomy.json", "not a regular file"), ("FOLDER", "not a regular file or folder")):
            with self.subTest(shared=shared):
                fixture = Fixture(self)
                row = fragments.link_path(fixture.row_id(f"{FIRST_1}.md"))
                shared = {None: row, "FOLDER": row.rsplit("/", 1)[0]}.get(shared, shared)
                path = fixture.root / shared
                target = fixture.root / "elsewhere" / path.name
                target.parent.mkdir()
                if path.is_dir():
                    shutil.copytree(path, target)
                    shutil.rmtree(path)
                else:
                    target.write_bytes(path.read_bytes())
                    path.unlink()
                path.symlink_to(os.path.relpath(target, path.parent))
                fixture.base = fixture.commit(f"{shared} a symbolic link")
                before = self.snapshot(fixture)
                for extra in (("--plan-only",), ("--dry-run",), (), ("--whole-vault",)):
                    result = fixture.tool(*NEST, *extra)
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    self.assertIn(f"{shared}: {said} (a symbolic link, say)", result.stderr)
                    self.assertEqual(self.snapshot(fixture), before)
                    self.assertTrue(path.is_symlink())
                    self.assertEqual(fixture.status(), "")

    def test_a_taxonomy_core_with_a_carriage_return_is_refused_before_anything_is_written(self) -> None:
        # graph/taxonomy.json written with CRLF throughout, or with one line ending in CRLF. The graph's data files hold
        # line feeds alone (fragments.decode): a field nest, which edits the core, refuses it while planning, in every
        # mode, nothing written, rather than rolling the apply back at its end as a file changed during the run.
        arguments = ("nest", "Algebra/polynomials", "topic-a", "single.md", "--title", "Several variables",
                     "--description", "Polynomials in several variables.", "--skip-checks")
        for count in (-1, 1):
            with self.subTest(count=count):
                fixture = Fixture(self)
                path = fixture.root / "graph" / "taxonomy.json"
                path.write_bytes(path.read_bytes().replace(b"\n", b"\r\n", count))
                fixture.base = fixture.commit("the taxonomy's core with a carriage return")
                before = self.snapshot(fixture)
                for extra in (("--plan-only",), ("--dry-run",), (), ("--whole-vault",)):
                    result = fixture.tool(*arguments, *extra)
                    self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                    self.assertIn("graph/taxonomy.json: it holds a carriage return; the graph's data files are UTF-8 "
                                  "with line feeds alone", result.stderr)
                    self.assertIn("(nothing written)", result.stderr)
                    self.assertEqual(self.snapshot(fixture), before)
                    self.assertEqual(fixture.status(), "")

    def test_data_in_the_legacy_layout_is_refused(self) -> None:
        # The rows in one links file and the taxonomy in scripts/taxonomy.json, as before the cutover: this writes the
        # files of each row and placement alone, so it refuses, and a links folder holding both layouts too.
        fixture = Fixture(self)
        rows = fixture.rows(None)
        taxonomy = fixture.taxonomy()
        shutil.rmtree(fixture.root / "graph" / "taxonomy")
        (fixture.root / "graph" / "taxonomy.json").unlink()
        fixture.write("scripts/taxonomy.json", fragments.legacy_taxonomy(taxonomy_text(taxonomy), taxonomy["placements"]))
        fixture.write("graph/links/Algebra.jsonl", "".join(fragments.legacy_text(row) + "\n" for row in rows))
        fixture.base = fixture.commit("both layouts of the rows, the legacy one of the taxonomy")
        result = fixture.tool(*NEST, "--plan-only")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("holds rows both in graph/links/*.jsonl and in its id folders", result.stderr)
        for path in sorted((fixture.root / "graph" / "links").iterdir()):
            if path.is_dir():
                shutil.rmtree(path)
        fixture.base = fixture.commit("the legacy layout alone")
        result = fixture.tool(*NEST, "--plan-only")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("the links and the taxonomy of this checkout are in the layout from before the cutover, which "
                      "this no longer writes", result.stderr)
        self.assertEqual(fixture.status(), "")

    def test_a_signal_ignored_when_the_run_starts_stays_ignored(self) -> None:
        # As under nohup: SIGHUP ignored before the run. A hangup during the apply does not stop it.
        setup = ("import os, signal\nsignal.signal(signal.SIGHUP, signal.SIG_IGN)\nreal = r.insert_new_rows\n"
                 "def insert_then_hangup(*args, **kwargs):\n"
                 "    rows = real(*args, **kwargs)\n"
                 "    os.kill(os.getpid(), signal.SIGHUP)\n"
                 "    return rows\n"
                 "r.insert_new_rows = insert_then_hangup\n"
                 "real_main = r.main\n"
                 "def main(argv):\n"
                 "    code = real_main(argv)\n"
                 "    print('SIGHUP still ignored:', signal.getsignal(signal.SIGHUP) is signal.SIG_IGN)\n"
                 "    return code\n"
                 "r.main = main")
        fixture = Fixture(self)
        result = fixture.hooked(setup, *NEST, "--skip-checks")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("SIGHUP still ignored: True", result.stdout)
        self.assertEqual(len(list((fixture.root / "scripts/card-moves.d").iterdir())), 1)
        # And while a rollback runs (here after a SIGTERM), it stays ignored.
        setup = ("import os, signal\nsignal.signal(signal.SIGHUP, signal.SIG_IGN)\nreal = r.insert_new_rows\n"
                 "def insert_then_term(*args, **kwargs):\n"
                 "    rows = real(*args, **kwargs)\n"
                 "    os.kill(os.getpid(), signal.SIGTERM)\n"
                 "    return rows\n"
                 "r.insert_new_rows = insert_then_term\n"
                 "real_undo = r.Journal.undo\n"
                 "def undo(self):\n"
                 "    print('SIGHUP ignored during the rollback:', signal.getsignal(signal.SIGHUP) is signal.SIG_IGN)\n"
                 "    os.kill(os.getpid(), signal.SIGHUP)\n"
                 "    return real_undo(self)\n"
                 "r.Journal.undo = undo")
        fixture = Fixture(self)
        before = self.snapshot(fixture)
        result = fixture.hooked(setup, *NEST)
        self.assertIn("SIGHUP ignored during the rollback: True", result.stdout)
        self.assertIn("every file this run wrote is as it was before the run", result.stderr)
        self.assertEqual(self.snapshot(fixture), before)

    def test_a_section_the_nest_empties_loses_its_heading(self) -> None:
        readme = "graph/roadmap/Algebra/groups/big-topic/README.md"
        for extra in ((), ("--whole-vault",)):
            with self.subTest(extra=extra):
                fixture = Fixture(self)
                items = fixture.read(readme).split("Many results.\n\n", 1)[1].splitlines()
                early = [item for item in items if "(first-1.md)" in item or "(first-3.md)" in item]
                late = [item for item in items if "(first-2.md)" in item]
                rest = [item for item in items if item not in early + late]
                fixture.write(readme, "# Big topic\n\nMany results.\n\n## Early\n\n" + "\n".join(early)
                              + "\n\n## Late\n\n" + "\n".join(late) + "\n\n## Rest\n\n" + "\n".join(rest) + "\n")
                fixture.base = fixture.commit("a folder page in sections")
                result = fixture.tool("nest", "Algebra/groups/big-topic", "first-1.md", "first-2.md", "--title",
                                      "Nested", *extra)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                page = fixture.read(readme)
                self.assertTrue(page.startswith("# Big topic\n\nMany results.\n\n## Early\n\n- [Nested](nested/README.md)\n"
                                                "- [First 3](first-3.md)\n\n## Rest\n\n"), page)
                self.assertNotIn("## Late", page)
                self.assertEqual(sync.without_empty_headings(page), page)

    def test_a_section_left_holding_only_emptied_subsections_loses_its_heading_too(self) -> None:
        # "## Late" holds only "### Its only subsection", whose one item moves: both headings go, to a fixed point of
        # the sync's rule, at every level; "## Rest", with its own "### Kept" subsection, stays.
        readme = "graph/roadmap/Algebra/groups/big-topic/README.md"
        for extra in ((), ("--whole-vault",)):
            with self.subTest(extra=extra):
                fixture = Fixture(self)
                items = fixture.read(readme).split("Many results.\n\n", 1)[1].splitlines()
                early = [item for item in items if "(first-1.md)" in item or "(first-3.md)" in item]
                late = [item for item in items if "(first-2.md)" in item]
                kept = [item for item in items if "(first-4.md)" in item]
                rest = [item for item in items if item not in early + late + kept]
                fixture.write(readme, "# Big topic\n\nMany results.\n\n## Early\n\n" + "\n".join(early)
                              + "\n\n## Late\n\n### Its only subsection\n\n#### Deeper still\n\n" + "\n".join(late)
                              + "\n\n## Rest\n\n" + "\n".join(rest) + "\n\n### Kept\n\n" + "\n".join(kept) + "\n")
                fixture.base = fixture.commit("a folder page in nested sections")
                result = fixture.tool("nest", "Algebra/groups/big-topic", "first-1.md", "first-2.md", "--title",
                                      "Nested", *extra)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                page = fixture.read(readme)
                for gone in ("## Late", "### Its only subsection", "#### Deeper still"):
                    self.assertNotIn(gone, page)
                self.assertIn("## Rest\n\n", page)
                self.assertIn("### Kept\n\n- [First 4](first-4.md)\n", page)
                self.assertEqual(sync.without_empty_headings(page), page)

    def test_a_folder_still_above_24_entries_is_warned_about(self) -> None:
        fixture = Fixture(self)
        for number in (13, 14):
            fixture.add_page(f"Algebra/groups/big-topic/first-{number}.md", f"# First {number}\n\nPlanned.\n")
        fixture.base = fixture.commit("two more pages")
        result = fixture.tool(*NEST, "--plan-only")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("note: warning: Algebra/groups/big-topic holds 26 entries once regrouped, more than 24", result.stdout)
        result = fixture.tool("nest", "Algebra/groups/big-topic", "first-1.md", "first-2.md", "first-3.md", "--title",
                              "Nested", "--plan-only")
        self.assertNotIn("more than 24", result.stdout)


HOLDING = "Algebra/not-yet-classified"


def holding(fixture: Fixture) -> dict[str, str]:
    """A not-yet-classified folder in Algebra, which the subject's page lists: a page right in it, and a part holding a
    topic folder of two pages and a topic page, whose modules (LooseOne, LooseTwo, LooseThree) the taxonomy does not
    place. The article id of each page, by page."""
    fixture.write("library/MathlibExt/Algebra/LooseOne.lean", module(["loose_one_a", "loose_one_b", "loose_one_c"]))
    fixture.write("library/MathlibExt/Algebra/LooseTwo.lean", module(["loose_two"]))
    fixture.write("library/MathlibExt/Algebra/LooseThree.lean", module(["loose_three"]))
    # The graph's copy of the site's Markdown extensions, which the sync renders a folder page's edit with
    # (verify_edit); where an emptied folder's old address leads, the cards' check asks autoform_cli.moved.
    fixture.write("scripts/graph/site_markdown.yml",
                  (ROOT / "scripts" / "graph" / "site_markdown.yml").read_text(encoding="utf-8"))
    fixture.write("graph/roadmap/Algebra/README.md", "# Algebra\n\nOperations.\n\n- [Polynomials](polynomials/README.md)\n"
                  "- [Groups](groups/README.md)\n- [Unsorted yet](not-yet-classified/README.md)\n")
    pages = {
        f"{HOLDING}/README.md": ("# Unsorted yet\n\nTopics listed here until an editor places them.\n\n"
                                 "- [Loose three](loose-three.md)\n\n## [Part 2 of 2](part-02/README.md)\n\n"
                                 "- [Loose one](part-02/loose-one/README.md)\n- [Loose two](part-02/loose-two.md)\n", None),
        f"{HOLDING}/loose-three.md": ("# Loose three\n\nThe statement loose_three.\n", "Ext.loose_three"),
        f"{HOLDING}/part-02/README.md": ("# Part 2 of 2\n\n- [Loose one](loose-one/README.md)\n"
                                         "- [Loose two](loose-two.md)\n", None),
        f"{HOLDING}/part-02/loose-one/README.md": ("# Loose one\n\n- [Loose one a](loose-one-a.md)\n"
                                                   "- [Loose one b](loose-one-b.md)\n", None),
        f"{HOLDING}/part-02/loose-one/loose-one-a.md": ("# Loose one a\n\nThe statement loose_one_a.\n", "Ext.loose_one_a"),
        f"{HOLDING}/part-02/loose-one/loose-one-b.md": ("# Loose one b\n\nThe statement loose_one_b.\n", "Ext.loose_one_b"),
        f"{HOLDING}/part-02/loose-two.md": ("# Loose two\n\nThe statement loose_two.\n", "Ext.loose_two"),
    }
    ids = {page: fixture.add_page(page, text, declaration) for page, (text, declaration) in pages.items()}
    fixture.base = fixture.commit("a not-yet-classified folder")
    return ids


PLACED = [{"topic": f"{HOLDING}/part-02/loose-one", "to": "Algebra/groups", "title": "Loose ones", "reason": "groups"},
          {"topic": f"graph/roadmap/{HOLDING}/part-02/loose-two.md", "to": "Algebra/polynomials", "title": "Loose two"}]

GEOMETRY = {"title": "Geometry", "description": "Shapes.", "fields": [
    {"slug": "convexity", "title": "Convexity", "description": "Convex sets.", "msc": ["52"], "subfields": []}]}


def geometry(fixture: Fixture) -> dict[str, str]:
    """A second subject, Geometry, in its own area, whose one field (convexity) lists a page: where a place across
    subjects goes. The article id of each of its pages, by page."""
    taxonomy = fixture.taxonomy()
    taxonomy["regions"]["Geometry & Topology"] = ["Geometry"]
    taxonomy["subjects"]["Geometry"] = GEOMETRY
    fixture.write_taxonomy(taxonomy)
    fixture.write("graph/roadmap/README.md",
                  PAGES["README.md"] + "\n## Geometry & Topology\n\n- [Geometry](Geometry/README.md)\n")
    pages = {"Geometry/README.md": "# Geometry\n\nShapes.\n\n- [Convexity](convexity/README.md)\n",
             "Geometry/convexity/README.md": "# Convexity\n\nConvex sets.\n\n- [Hull](hull.md)\n",
             "Geometry/convexity/hull.md": "# Hull\n\nA planned statement.\n"}
    ids = {page: fixture.add_page(page, text) for page, text in pages.items()}
    fixture.base = fixture.commit("a second subject")
    return ids


@unittest.skipUnless(shutil.which("git") and shutil.which("grep"), "git and grep are needed")
class Place(unittest.TestCase):
    """place: the plan of moving topics out of a not-yet-classified folder into fields, and what it refuses."""

    def setUp(self) -> None:
        self.fixture = Fixture(self)
        self.ids = holding(self.fixture)

    def place(self, lines: list, *flags: str, held: list[str] | None = None) -> subprocess.CompletedProcess:
        plan = self.fixture.root.parent / f"{self.fixture.root.name}-plan.jsonl"
        plan.write_text("".join((line if isinstance(line, str) else json.dumps(line)) + "\n" for line in lines))
        self.addCleanup(plan.unlink, True)
        extra = []
        if held is not None:
            ids = self.fixture.root.parent / f"{self.fixture.root.name}-held.txt"
            ids.write_text("# live holds\n" + "".join(f"{article}\n" for article in held))
            self.addCleanup(ids.unlink, True)
            extra = ["--held", str(ids)]
        return self.fixture.tool("place", HOLDING, "--plan", str(plan), *extra, *flags)

    def refused(self, lines: list, message: str, held: list[str] | None = None) -> None:
        result = self.place(lines, "--plan-only", held=held)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(message, result.stderr)
        self.assertIn("(nothing written)", result.stderr)
        self.assertEqual(self.fixture.status(), "")

    def test_the_plan_moves_each_topic_into_its_field_and_places_its_modules(self) -> None:
        result = self.place(PLACED, "--plan-only")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        out = result.stdout
        self.assertIn(f"  {HOLDING}/part-02/loose-one/README.md -> Algebra/groups/loose-one/README.md\n", out)
        self.assertIn(f"  {HOLDING}/part-02/loose-two.md -> Algebra/polynomials/loose-two.md\n", out)
        folder, page = f"{HOLDING}/part-02/loose-one", f"{HOLDING}/part-02/loose-two"
        for row in ({"folder": folder, "to": "Algebra/groups/loose-one", "article_id": self.ids[f"{folder}/README.md"]},
                    {"page": f"{folder}/loose-one-a", "to": "Algebra/groups/loose-one/loose-one-a",
                     "article_id": self.ids[f"{folder}/loose-one-a.md"]},
                    {"page": f"{folder}/loose-one-b", "to": "Algebra/groups/loose-one/loose-one-b",
                     "article_id": self.ids[f"{folder}/loose-one-b.md"]},
                    {"page": page, "to": "Algebra/polynomials/loose-two", "article_id": self.ids[f"{page}.md"]}):
            self.assertIn(f"  {json.dumps(row)}\n", out)
        self.assertIn('ledger rows (4):', out)
        # A topic folder whose name is not its title's slug keeps it with a "folder" key; a topic page needs none.
        # Each placement is a file of its own.
        self.assertIn('graph/taxonomy/MathlibExt/Algebra/LooseOne.json: + {"folder": "loose-one", "title": "Loose ones", '
                      '"to": "Algebra/groups"}\n', out)
        self.assertIn('graph/taxonomy/MathlibExt/Algebra/LooseTwo.json: + {"title": "Loose two", "to": '
                      '"Algebra/polynomials"}\n', out)
        self.assertIn(f"  line 1: {folder} -> Algebra/groups/loose-one  title 'Loose ones'  (groups)\n", out)
        self.assertIn("    moves 2 pages and 1 folders (the topic's own folder included)\n", out)
        self.assertIn(f"  line 2: {page}.md -> Algebra/polynomials/loose-two.md  title 'Loose two'\n", out)
        self.assertIn("    moves 1 pages and 0 folders\n", out)
        self.assertIn("    Algebra/groups: 3 entries once placed\n", out)
        self.assertIn("    Algebra/polynomials: 5 entries once placed\n", out)
        # The part both topics leave is emptied; the folder keeps its own page, so it stays.
        self.assertIn(f"  emptied, and removed with their folder pages and rows: {HOLDING}/part-02\n", out)
        self.assertEqual(self.fixture.status(), "")

    def test_a_plan_that_empties_the_folder_reports_its_item_on_the_subject_s_page(self) -> None:
        lines = [*PLACED, {"topic": f"{HOLDING}/loose-three.md", "to": "Algebra/polynomials", "title": "Loose three"}]
        result = self.place(lines, "--plan-only")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"  emptied, and removed with their folder pages and rows: {HOLDING}/part-02, {HOLDING}\n",
                      result.stdout)
        self.assertIn(f"    {HOLDING}: its item on Algebra/README.md goes too\n", result.stdout)
        self.assertIn("    Algebra/polynomials: 6 entries once placed\n", result.stdout)

    def test_a_title_keeps_its_en_dash_and_its_letters(self) -> None:
        # Printable Unicode is no Markdown: the heading and the list item take the title as given; so is math that
        # pairs, and an ampersand that names no character.
        title = "Loose ones – Théorie des ensembles & level $N$ and $M$"
        result = self.place([{**PLACED[0], "title": title}])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue(self.fixture.read("graph/roadmap/Algebra/groups/loose-one/README.md").startswith(f"# {title}\n"))
        self.assertIn(f"- [{title}](loose-one/README.md)\n", self.fixture.read("graph/roadmap/Algebra/groups/README.md"))

    def test_held_pages_move_only_where_the_line_says_so(self) -> None:
        held = self.ids[f"{HOLDING}/part-02/loose-one/loose-one-b.md"]
        self.refused(PLACED[:1], f"it moves held pages ({held}); a line that moves a held page says", held=[held])
        result = self.place([{**PLACED[0], "held_ok": True}], "--plan-only", held=[held])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"    held pages it moves (held_ok): {held}\n", result.stdout)
        self.refused(PLACED[:1], "--held", held=["af_not-an-id"])

    def test_a_dry_run_runs_the_moves_and_writes_nothing(self) -> None:
        result = self.place(PLACED, "--dry-run")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("autoform move: 2 moves", result.stdout)
        self.assertIn("dry run: nothing written in the checkout", result.stdout)
        self.assertEqual(self.fixture.status(), "")

    def files(self, fixture: Fixture) -> dict[str, str]:
        """Every file of the wiki, its rows and its taxonomy, by path from the repository's root."""
        return fixture.graph_files()

    def test_an_apply_moves_the_topics_lists_them_and_places_their_modules(self) -> None:
        fixture = self.fixture
        result = self.place(PLACED)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        roadmap = fixture.root / "graph" / "roadmap"
        self.assertTrue((roadmap / "Algebra/groups/loose-one/loose-one-a.md").is_file())
        self.assertTrue((roadmap / "Algebra/polynomials/loose-two.md").is_file())
        # The part both topics left is gone, page, folder and row.
        self.assertFalse((roadmap / HOLDING / "part-02").exists())
        self.assertEqual(fixture.read("graph/roadmap/Algebra/groups/loose-one/README.md"),
                         "# Loose ones\n\n- [Loose one a](loose-one-a.md)\n- [Loose one b](loose-one-b.md)\n")
        self.assertEqual(fixture.read(f"graph/roadmap/{HOLDING}/README.md"),
                         "# Unsorted yet\n\nTopics listed here until an editor places them.\n\n"
                         "- [Loose three](loose-three.md)\n")
        self.assertEqual(fixture.read("graph/roadmap/Algebra/groups/README.md"),
                         PAGES["Algebra/groups/README.md"] + "- [Loose ones](loose-one/README.md)\n")
        self.assertEqual(fixture.read("graph/roadmap/Algebra/polynomials/README.md"),
                         PAGES["Algebra/polynomials/README.md"] + "- [Loose two](loose-two.md)\n")
        uris = {row["id"]: row["subject"][0]["uri"] for row in fixture.rows()}
        for page, new in ((f"{HOLDING}/part-02/loose-one/README.md", "Algebra/groups/loose-one/README.md"),
                          (f"{HOLDING}/part-02/loose-one/loose-one-a.md", "Algebra/groups/loose-one/loose-one-a.md"),
                          (f"{HOLDING}/part-02/loose-two.md", "Algebra/polynomials/loose-two.md")):
            self.assertEqual(uris[self.ids[page]], f"../roadmap/{new}")
        self.assertNotIn(self.ids[f"{HOLDING}/part-02/README.md"], uris)
        self.assertFalse((fixture.root / fragments.link_path(self.ids[f"{HOLDING}/part-02/README.md"])).exists())
        self.assertEqual(len(fixture.fragment()), 4)
        placements = fixture.taxonomy()["placements"]
        self.assertEqual(placements["MathlibExt/Algebra/LooseOne"],
                         {"to": "Algebra/groups", "title": "Loose ones", "folder": "loose-one"})
        self.assertEqual(placements["MathlibExt/Algebra/LooseTwo"], {"to": "Algebra/polynomials", "title": "Loose two"})
        # Each a file of its own, in canonical form.
        self.assertEqual(fixture.read("graph/taxonomy/MathlibExt/Algebra/LooseOne.json"),
                         '{"folder": "loose-one", "module": "MathlibExt/Algebra/LooseOne", "title": "Loose ones", '
                         '"to": "Algebra/groups"}\n')
        self.assertIn("fragments.py check: exit 0", result.stdout)
        self.assertIn(f"rows of the removed folder pages, removed: {self.ids[f'{HOLDING}/part-02/README.md']}",
                      result.stdout)
        check = fixture.cards_check()
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        # The moves, the pages and the rows are those of a whole-vault apply.
        other = Fixture(self)
        holding(other)
        plan = other.root.parent / f"{other.root.name}-plan.jsonl"
        plan.write_text("".join(json.dumps(line) + "\n" for line in PLACED))
        self.addCleanup(plan.unlink, True)
        whole = other.tool("place", HOLDING, "--plan", str(plan), "--whole-vault")
        self.assertEqual(whole.returncode, 0, whole.stdout + whole.stderr)
        self.assertEqual(self.files(other), self.files(fixture))
        self.assertEqual(other.fragment(), fixture.fragment())

    def test_an_apply_that_empties_the_folder_removes_it_and_its_item(self) -> None:
        fixture = self.fixture
        lines = [*PLACED, {"topic": f"{HOLDING}/loose-three.md", "to": "Algebra/polynomials", "title": "Loose three"}]
        result = self.place(lines)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertFalse((fixture.root / "graph" / "roadmap" / HOLDING).exists())
        self.assertEqual(fixture.read("graph/roadmap/Algebra/README.md"), PAGES["Algebra/README.md"])
        self.assertEqual(fixture.read("graph/roadmap/Algebra/polynomials/README.md"),
                         PAGES["Algebra/polynomials/README.md"]
                         + "- [Loose two](loose-two.md)\n- [Loose three](loose-three.md)\n")
        ids = {row["id"] for row in fixture.rows()}
        self.assertFalse({self.ids[f"{HOLDING}/README.md"], self.ids[f"{HOLDING}/part-02/README.md"]} & ids)
        check = fixture.cards_check()
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

    def test_a_topic_goes_into_the_last_part_of_a_split_field(self) -> None:
        fixture = self.fixture
        finite = "Algebra/groups/finite-groups"
        for page, text in ((f"{finite}/part-01/README.md", "# Part 1 of 2\n\n- [Near](near.md)\n"),
                           (f"{finite}/part-01/near.md", "# Near\n\nPlanned.\n"),
                           (f"{finite}/part-02/README.md", "# Part 2 of 2\n\n- [Nearer](nearer.md)\n"),
                           (f"{finite}/part-02/nearer.md", "# Nearer\n\nPlanned.\n")):
            fixture.add_page(page, text)
        fixture.write(f"graph/roadmap/{finite}/README.md", "# Finite groups\n\nFinite groups.\n\n- [Far](far.md)\n\n"
                      "## [Part 1 of 2](part-01/README.md)\n\n- [Near](part-01/near.md)\n\n"
                      "## [Part 2 of 2](part-02/README.md)\n\n- [Nearer](part-02/nearer.md)\n")
        fixture.base = fixture.commit("a split subfield")
        line = {"topic": f"{HOLDING}/part-02/loose-one", "to": finite, "title": "Loose ones"}
        self.refused([line], f"{finite} is split into parts, and a topic in a part takes its title's slug")
        result = self.place([{**line, "title": "Loose one"}])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(fixture.read(f"graph/roadmap/{finite}/part-02/README.md"),
                         "# Part 2 of 2\n\n- [Nearer](nearer.md)\n- [Loose one](loose-one/README.md)\n")
        self.assertEqual(fixture.read(f"graph/roadmap/{finite}/README.md"),
                         "# Finite groups\n\nFinite groups.\n\n- [Far](far.md)\n\n"
                         "## [Part 1 of 2](part-01/README.md)\n\n- [Near](part-01/near.md)\n\n"
                         "## [Part 2 of 2](part-02/README.md)\n\n- [Nearer](part-02/nearer.md)\n"
                         "- [Loose one](part-02/loose-one/README.md)\n")
        placements = fixture.taxonomy()["placements"]
        self.assertEqual(placements["MathlibExt/Algebra/LooseOne"], {"to": finite, "title": "Loose one"})

    def test_what_a_plan_line_cannot_say_is_refused(self) -> None:
        line = PLACED[0]
        self.refused(["{not json"], "not a JSON object")
        self.refused([{**line, "where": "x"}], "unknown keys where")
        self.refused([{key: value for key, value in line.items() if key != "title"}], "'title' must be a non-empty string")
        self.refused([{**line, "held_ok": "yes"}], "'held_ok' must be true or false")
        self.refused([{**line, "title": "Two\nlines"}], "the title must be one line")
        # A title is written into a heading and a list item as given: nothing Markdown or HTML would read there.
        for title in ("[Loose](x.md)", "`Loose`", "<b>Loose</b>", "Loose_ones", "Loose *ones*", "Loose\\ones",
                      "#Loose", "Loose {ones}", "Loose | ones", "see https://example.test", "Loose\tones", "Loose ~~ones~~"):
            self.refused([{**line, "title": title}], "the title must be printable, free of addresses and of the")
        for title in ("Loose &lt;ones&gt;", "Loose &amp; ones", "Th&eacute;orie"):
            self.refused([{**line, "title": title}], "the title holds an HTML character reference")
        # A numeric reference holds `#`, refused with the other markup.
        self.refused([{**line, "title": "Loose &#60;"}], "the title must be printable, free of addresses and of the")
        for title, why in (("Level $N", "a math delimiter `$` that pairs with no other"), ("Level $$N$$", "`$$`"),
                           ("Level $ N$", "a math span that opens or closes on a space"),
                           ("Level $N$ and $M $", "a math span that opens or closes on a space")):
            self.refused([{**line, "title": title}], f"the title's math would not show as written: it holds {why}")
        self.refused([], "no line to place")

    def test_a_topic_or_a_destination_out_of_bounds_is_refused(self) -> None:
        line = PLACED[0]
        self.refused([{**line, "topic": "Algebra/groups/big-topic"}], "not a topic of Algebra/not-yet-classified")
        self.refused([{**line, "topic": f"{HOLDING}/part-02"}], "a part of the folder")
        self.refused([{**line, "topic": f"{HOLDING}/.."}], "without '.' or '..'")
        self.refused([{**line, "topic": f"{HOLDING}/part-02/nothing"}], "no topic folder (with its README.md) or page")
        self.refused([line, {**line, "title": "Other"}], "placed by line 1 already")
        self.refused([{**line, "to": "Algebra/groups/big-topic"}], "is not a field or subfield of Algebra")
        self.refused([{**line, "to": "Geometry/plane"}], "is not in Algebra; place moves a topic within its subject only")
        self.refused([{**line, "folder": "big-topic"}], "Algebra/groups/big-topic exists already")
        self.refused([{**line, "folder": "part-03"}], "is no name for a folder or page there")
        self.refused([{**line, "title": "Big topic"}], "a topic titled 'Big topic' is placed in Algebra/groups already")
        self.refused([line, {**PLACED[1], "to": "Algebra/groups", "title": "Loose ones"}],
                     "line 1 places a topic of the same title in Algebra/groups")
        self.refused([{**line, "title": "Groups"}], "'Groups' is the title of Algebra/groups itself")
        # A folder name that another topic of the field would be numbered to (generate_wiki.topic_folders).
        self.refused([{**line, "folder": "big-topic-2"}], "the placements would not hold")

    def test_a_module_a_placement_could_not_place_as_planned_is_refused(self) -> None:
        # A page of LooseOne right in the folder stays when only its topic folder goes, and the taxonomy places PolyA.
        self.fixture.write("library/MathlibExt/Algebra/PolyA.lean", module(["poly_a1", "poly_a2", "poly_a3"]))
        self.fixture.add_page(f"{HOLDING}/loose-one-c.md", "# Loose one c\n\nThe statement loose_one_c.\n",
                              "Ext.loose_one_c")
        self.fixture.add_page(f"{HOLDING}/poly-a3.md", "# Poly a3\n\nThe statement poly_a3.\n", "Ext.poly_a3")
        self.fixture.base = self.fixture.commit("two more pages")
        self.refused(PLACED[:1], f"MathlibExt/Algebra/LooseOne: its pages {HOLDING}/loose-one-c.md stay in {HOLDING}")
        self.refused([PLACED[0], {"topic": f"{HOLDING}/loose-one-c.md", "to": "Algebra/polynomials", "title": "C"}],
                     "MathlibExt/Algebra/LooseOne: its pages go to two places")
        self.refused([{"topic": f"{HOLDING}/poly-a3.md", "to": "Algebra/groups", "title": "A3"}],
                     "MathlibExt/Algebra/PolyA: placed already by MathlibExt/Algebra/PolyA (Algebra/polynomials)")

    def across(self, fixture: Fixture) -> tuple[dict[str, str], str]:
        """The setup of a move across subjects: a second subject (geometry), the row of a page that moves written as the
        sync writes a docstring's page (`"from": "docstring"`), and a retirement in the move ledger whose replacement is
        that page. The second subject's pages' ids, and the moving page's id."""
        ids = geometry(fixture)
        moving = self.ids[f"{HOLDING}/part-02/loose-one/loose-one-a.md"]
        row = next(row for row in fixture.rows() if row["id"] == moving)
        fixture.write_row({**row, "extensions": {"org.atlas-wiki": {"from": "docstring"}}})
        retired = {"statement": "af_" + "e" * 24, "page": "Algebra/polynomials/old-wish", "replaced_by": moving}
        fixture.write("scripts/card-moves.jsonl", json.dumps(retired) + "\n")
        fixture.base = fixture.commit("a docstring's row and a retirement replaced by its page")
        return ids, moving

    def test_a_line_into_another_subject_says_across_and_the_plan_reports_it(self) -> None:
        geometry(self.fixture)
        line = {**PLACED[0], "to": "Geometry/convexity"}
        self.refused([line], 'is not in Algebra; place moves a topic within its subject only, unless the line says '
                             '"across": true')
        self.refused([{**line, "across": "yes"}], "'across' must be true or false")
        self.refused([{**PLACED[0], "across": True}], 'it says "across": true, but Algebra/groups is in Algebra')
        self.refused([{**line, "to": "Geometry/plane", "across": True}],
                     "Geometry/plane is not a field or subfield of Geometry")
        self.refused([{**line, "title": "Convexity", "across": True}], "'Convexity' is the title of Geometry/convexity")
        moving = self.ids[f"{HOLDING}/part-02/loose-one/loose-one-a.md"]
        self.refused([{**line, "across": True}], "it moves held pages", held=[moving])
        result = self.place([{**line, "across": True, "held_ok": True}, PLACED[1]], "--plan-only", held=[moving])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        out = result.stdout
        self.assertIn(f"  {HOLDING}/part-02/loose-one/README.md -> Geometry/convexity/loose-one/README.md\n", out)
        self.assertIn("  across: Algebra -> Geometry: the 3 rows keep their files and ids, their subjects rewritten\n",
                      out)
        self.assertEqual(out.count("  across: "), 1)
        self.assertIn(f"  held: {moving}, Algebra -> Geometry\n", out)
        self.assertIn('  taxonomy: + "MathlibExt/Algebra/LooseOne": {"folder": "loose-one", "title": "Loose ones", "to": '
                      '"Geometry/convexity"}\n', out)
        self.assertIn("  Geometry/convexity: 2 entries once placed\n", out)

    def test_an_apply_across_subjects_rewrites_each_row_in_its_own_file(self) -> None:
        fixture = self.fixture
        geometry_ids, moving = self.across(fixture)

        def row_files() -> dict[str, bytes]:
            return {path.relative_to(fixture.root).as_posix(): path.read_bytes()
                    for path in (fixture.root / "graph" / "links").rglob("af_*.json")}

        before = row_files()
        lines = [{**PLACED[0], "to": "Geometry/convexity", "across": True}, PLACED[1]]
        result = self.place(lines)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("fragments.py check: exit 0", result.stdout)
        roadmap = fixture.root / "graph" / "roadmap"
        old, new = f"{HOLDING}/part-02/loose-one", "Geometry/convexity/loose-one"
        for name in ("README.md", "loose-one-a.md", "loose-one-b.md"):
            self.assertTrue((roadmap / new / name).is_file(), name)
        self.assertFalse((roadmap / HOLDING / "part-02").exists())
        # Each row keeps its file and every byte of it but its page, which `autoform move` rewrote in place, from the
        # file's own folder; no other row's file changes, and the emptied part's row goes.
        after = row_files()
        moved = {fragments.link_path(self.ids[f"{old}/{name}"]): name for name in ("README.md", "loose-one-a.md",
                                                                                     "loose-one-b.md")}
        for path, name in moved.items():
            self.assertEqual(after[path], before[path].replace(f'"../../roadmap/{old}/{name}"'.encode(),
                                                               f'"../../roadmap/{new}/{name}"'.encode()))
            self.assertNotEqual(after[path], before[path])
        self.assertIn(b'"from": "docstring"', after[fragments.link_path(moving)])
        dropped = fragments.link_path(self.ids[f"{HOLDING}/part-02/README.md"])
        loose_two = fragments.link_path(self.ids[f"{HOLDING}/part-02/loose-two.md"])
        self.assertEqual(set(after), set(before) - {dropped})
        self.assertEqual({path for path in after if after[path] != before[path]}, set(moved) | {loose_two})
        self.assertEqual({fragments.area_of(row) for row in fixture.rows(None) if row["id"] in geometry_ids.values()
                          or fragments.link_path(row["id"]) in moved}, {"Geometry"})
        self.assertEqual(fixture.read("graph/roadmap/Geometry/convexity/README.md"),
                         "# Convexity\n\nConvex sets.\n\n- [Hull](hull.md)\n- [Loose ones](loose-one/README.md)\n")
        self.assertEqual(fixture.read("graph/roadmap/Algebra/polynomials/README.md"),
                         PAGES["Algebra/polynomials/README.md"] + "- [Loose two](loose-two.md)\n")
        placements = fixture.taxonomy()["placements"]
        self.assertEqual(placements["MathlibExt/Algebra/LooseOne"],
                         {"to": "Geometry/convexity", "title": "Loose ones", "folder": "loose-one"})
        self.assertEqual({row["to"] for row in fixture.fragment()},
                         {f"{new}/loose-one-a", f"{new}/loose-one-b", new, "Algebra/polynomials/loose-two"})
        # The retirement's replacement is found by its id, which the move kept: it leads to the page's new address.
        check = fixture.cards_check()
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        self.assertEqual(json.loads(fixture.read("scripts/card-moves.jsonl"))["replaced_by"], moving)
        # The moves, the pages and the rows are those of a whole-vault apply.
        other = Fixture(self)
        holding(other)
        self.across(other)
        plan = other.root.parent / f"{other.root.name}-plan.jsonl"
        plan.write_text("".join(json.dumps(line) + "\n" for line in lines))
        self.addCleanup(plan.unlink, True)
        whole = other.tool("place", HOLDING, "--plan", str(plan), "--whole-vault")
        self.assertEqual(whole.returncode, 0, whole.stdout + whole.stderr)
        self.assertEqual(self.files(other), self.files(fixture))
        self.assertEqual(other.fragment(), fixture.fragment())

    def from_field(self, folder: str, lines: list, *flags: str) -> subprocess.CompletedProcess:
        """place run on *folder*, a field or subfield, with the plan *lines*."""
        plan = self.fixture.root.parent / f"{self.fixture.root.name}-field-plan.jsonl"
        plan.write_text("".join(json.dumps(line) + "\n" for line in lines))
        self.addCleanup(plan.unlink, True)
        return self.fixture.tool("place", folder, "--plan", str(plan), *flags)

    def test_a_topic_placed_in_a_field_goes_with_its_placements(self) -> None:
        fixture = self.fixture
        line = {"topic": "Algebra/polynomials/topic-a", "to": "Algebra/groups", "title": "Topic A"}
        result = self.from_field("Algebra/polynomials", [line], "--plan-only")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("  Algebra/polynomials/topic-a/README.md -> Algebra/groups/topic-a/README.md\n", result.stdout)
        # PolyA's placement goes with its pages, and PolyAWanted's, of the same title, which the generator lists with it.
        for key in ("MathlibExt/Algebra/PolyA", "WantedExt/Algebra/PolyAWanted"):
            self.assertIn(f'  taxonomy: ~ "{key}": {{"title": "Topic A", "to": "Algebra/groups"}} (was {{"title": '
                          '"Topic A", "to": "Algebra/polynomials"})\n', result.stdout)
        self.assertIn("emptied, and removed with their folder pages and rows: none\n", result.stdout)
        result = self.from_field("Algebra/polynomials", [line])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        roadmap = fixture.root / "graph" / "roadmap"
        self.assertTrue((roadmap / "Algebra/groups/topic-a/poly-a1.md").is_file())
        self.assertFalse((roadmap / "Algebra/polynomials/topic-a").exists())
        self.assertNotIn("topic-a/README.md", fixture.read("graph/roadmap/Algebra/polynomials/README.md"))
        self.assertEqual(fixture.read("graph/roadmap/Algebra/groups/README.md"),
                         PAGES["Algebra/groups/README.md"] + "- [Topic A](topic-a/README.md)\n")
        # The planned page that links into the topic follows it.
        self.assertIn("(../../groups/topic-a/poly-a1.md)",
                      fixture.read("graph/roadmap/Algebra/polynomials/planned-topic/wish.md"))
        placements = fixture.taxonomy()["placements"]
        for key in ("MathlibExt/Algebra/PolyA", "WantedExt/Algebra/PolyAWanted"):
            self.assertEqual(placements[key], {"to": "Algebra/groups", "title": "Topic A"})
        self.assertEqual(placements["MathlibExt/Algebra/PolyB"], TAXONOMY["placements"]["MathlibExt/Algebra/PolyB"])
        check = fixture.cards_check()
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

    def test_a_topic_placed_in_a_field_goes_across_subjects_with_its_rows(self) -> None:
        fixture = self.fixture
        geometry(fixture)
        old = {row["id"]: row for row in fixture.rows(None)}
        line = {"topic": "Algebra/polynomials/topic-b", "to": "Geometry/convexity", "title": "Topic B", "across": True}
        result = self.from_field("Algebra/polynomials", [line])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("rows: the 2 moved pages' rows name their new paths, ids and files kept", result.stdout)
        self.assertTrue((fixture.root / "graph/roadmap/Geometry/convexity/topic-b/poly-b1.md").is_file())
        placements = fixture.taxonomy()["placements"]
        self.assertEqual(placements["MathlibExt/Algebra/PolyB"], {"to": "Geometry/convexity", "title": "Topic B"})
        moved = [article for article, row in old.items()
                 if row["subject"][0]["uri"].startswith("../roadmap/Algebra/polynomials/topic-b/")]
        self.assertEqual(len(moved), 2)
        now = {row["id"]: row for row in fixture.rows(None)}
        for article in moved:
            uri = old[article]["subject"][0]["uri"].replace("roadmap/Algebra/polynomials/topic-b/",
                                                            "roadmap/Geometry/convexity/topic-b/")
            self.assertEqual(now[article], {**old[article], "subject": [{**old[article]["subject"][0], "uri": uri}]})
            self.assertEqual(fragments.area_of(now[article]), "Geometry")
        check = fixture.cards_check()
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

    def test_a_line_that_joins_a_topic_goes_inside_it_with_its_placement(self) -> None:
        fixture = self.fixture
        # "topic a" names Topic A, placed in Algebra/polynomials, whose folder is topic-a.
        line = {**PLACED[0], "to": "Algebra/polynomials", "title": "topic a", "join": True}
        result = self.place([line], "--plan-only")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"  {HOLDING}/part-02/loose-one/README.md -> Algebra/polynomials/topic-a/loose-one/README.md\n",
                      result.stdout)
        self.assertIn("  joins the topic Algebra/polynomials/topic-a: it goes inside that topic's folder", result.stdout)
        self.assertIn('  taxonomy: + "MathlibExt/Algebra/LooseOne": {"title": "Topic A", "to": "Algebra/polynomials"}\n',
                      result.stdout)
        result = self.place([line])
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        roadmap = fixture.root / "graph" / "roadmap"
        self.assertTrue((roadmap / "Algebra/polynomials/topic-a/loose-one/loose-one-a.md").is_file())
        # It keeps its heading, and the topic's page lists it after its own items.
        self.assertTrue(fixture.read("graph/roadmap/Algebra/polynomials/topic-a/loose-one/README.md")
                        .startswith("# Loose one\n"))
        self.assertEqual(fixture.read("graph/roadmap/Algebra/polynomials/topic-a/README.md"),
                         PAGES["Algebra/polynomials/topic-a/README.md"] + "- [Loose one](loose-one/README.md)\n")
        placements = fixture.taxonomy()["placements"]
        self.assertEqual(placements["MathlibExt/Algebra/LooseOne"], {"to": "Algebra/polynomials", "title": "Topic A"})
        check = fixture.cards_check()
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)

    def test_a_join_needs_its_topic_and_names_no_folder(self) -> None:
        cases = (({**PLACED[0], "to": "Algebra/groups", "title": "No such topic", "join": True},
                  "it says \"join\": true, but no topic titled 'No such topic' is placed in Algebra/groups to join"),
                 ({**PLACED[0], "to": "Algebra/polynomials", "title": "Topic A", "join": True, "folder": "elsewhere"},
                  'names no "folder"'),
                 ({**PLACED[0], "to": "Algebra/polynomials", "title": "Topic A"},
                  'or say "join": true to move it inside that topic'),
                 ({**PLACED[0], "join": "yes"}, "'join' must be true or false"))
        for line, message in cases:
            with self.subTest(message=message[:30]):
                result = self.place([line], "--plan-only")
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(message, result.stderr)
        self.assertEqual(self.fixture.status(), "")
        # Two topics of Algebra/polynomials whose titles differ only in case: a join names neither alike.
        fixture = self.fixture
        taxonomy = fixture.taxonomy()
        taxonomy["placements"]["MathlibExt/Algebra/Single"] = {"to": "Algebra/polynomials", "title": "topic b",
                                                               "folder": "lower-topic-b"}
        fixture.write_taxonomy(taxonomy)
        fixture.base = fixture.commit("two titles alike")
        result = self.place([{**PLACED[0], "to": "Algebra/polynomials", "title": "Topic B", "join": True}], "--plan-only")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("Algebra/polynomials places topics titled 'Topic B', 'topic b', which the title matches alike",
                      result.stderr)

    def test_a_placement_that_places_pages_outside_the_folder_goes_only_with_them(self) -> None:
        fixture = self.fixture
        # A directory's placement in Algebra/polynomials: its module One has a topic there, its module Two a page in
        # Algebra/groups, which FOLDER's rows do not show and moving the topic alone would leave where it is.
        fixture.write("library/MathlibExt/Algebra/Dir/One.lean", module(["dir_one"]))
        fixture.write("library/MathlibExt/Algebra/Dir/Two.lean", module(["dir_two"]))
        fixture.add_page("Algebra/polynomials/dir-topic/README.md", "# Dir topic\n\n- [Dir one](dir-one.md)\n")
        fixture.add_page("Algebra/polynomials/dir-topic/dir-one.md", "# Dir one\n\nThe statement dir_one.\n", "Ext.dir_one")
        outside = fixture.add_page("Algebra/groups/dir-two.md", "# Dir two\n\nThe statement dir_two.\n", "Ext.dir_two")
        taxonomy = fixture.taxonomy()
        taxonomy["placements"]["MathlibExt/Algebra/Dir"] = {"to": "Algebra/polynomials", "title": "Dir topic"}
        fixture.write_taxonomy(taxonomy)
        fixture.base = fixture.commit("a directory placed in Algebra/polynomials")
        line = {"topic": "Algebra/polynomials/dir-topic", "to": "Algebra/groups", "title": "Dir topic"}
        result = self.from_field("Algebra/polynomials", [line], "--plan-only")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("--plan line 1: MathlibExt/Algebra/Dir: it places Algebra/groups/dir-two.md too, which the plan "
                      "leaves where they are", result.stderr)
        self.assertEqual(fixture.status(), "")
        # Without that page, the placement goes whole with its topic.
        (fixture.root / "graph/roadmap/Algebra/groups/dir-two.md").unlink()
        (fixture.root / fragments.link_path(outside)).unlink()
        fixture.base = fixture.commit("the outside page gone")
        result = self.from_field("Algebra/polynomials", [line], "--plan-only")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('  taxonomy: ~ "MathlibExt/Algebra/Dir": {"title": "Dir topic", "to": "Algebra/groups"} (was '
                      '{"title": "Dir topic", "to": "Algebra/polynomials"})\n', result.stdout)

    def test_what_a_move_out_of_a_field_cannot_take_is_refused(self) -> None:
        fixture = self.fixture

        def refused(folder: str, lines: list, message: str) -> None:
            result = self.from_field(folder, lines, "--plan-only")
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertIn(message, result.stderr)
            self.assertEqual(fixture.status(), "")

        refused("Algebra/groups/big-topic", [{"topic": "Algebra/groups/big-topic/sub", "to": "Algebra/polynomials",
                                              "title": "Sub"}], "Algebra/groups/big-topic: a topic; place moves topics")
        refused("Algebra/groups", [{"topic": "Algebra/groups/finite-groups", "to": "Algebra/polynomials",
                                    "title": "Finite"}], "a subfield of Algebra/groups in the taxonomy")
        # A page of PolyA outside its topic stays when the topic goes, and a page of Second (placed in Algebra/groups)
        # sits in Algebra/polynomials.
        fixture.write("library/MathlibExt/Algebra/PolyA.lean", module(["poly_a1", "poly_a2", "poly_a3"]))
        fixture.add_page("Algebra/polynomials/poly-a3.md", "# Poly a3\n\nThe statement poly_a3.\n", "Ext.poly_a3")
        fixture.add_page("Algebra/polynomials/second-9.md", "# Second 9\n\nThe statement second_9.\n", "Ext.second_9")
        fixture.base = fixture.commit("two pages out of their topics")
        refused("Algebra/polynomials", [{"topic": "Algebra/polynomials/topic-a", "to": "Algebra/groups",
                                         "title": "Topic A"}],
                "MathlibExt/Algebra/PolyA: its pages Algebra/polynomials/poly-a3.md stay in Algebra/polynomials")
        refused("Algebra/polynomials", [{"topic": "Algebra/polynomials/second-9.md", "to": "Algebra/groups",
                                         "title": "Second nine"}],
                "MathlibExt/Algebra/Second: placed already by MathlibExt/Algebra/Second (Algebra/groups); its pages "
                "in Algebra/polynomials are a taxonomy disagreement")


class CheckoutFirst(unittest.TestCase):
    """The regroup moves the wiki's pages, so it checks the checkout first (graph_folder.consistent)."""

    def test_a_checkout_with_neither_roadmap_is_refused_before_anything_is_written(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q", str(root)], check=True)
            (root / "README.md").write_text("A checkout with no wiki folder.\n")
            for argv in (["add", "-A"], ["commit", "-q", "-m", "No wiki"]):
                subprocess.run(["git", "-C", str(root), "-c", "user.name=t", "-c", "user.email=t@t", *argv], check=True)
            with unittest.mock.patch.object(regroup.wiki, "ROOT", root), \
                    unittest.mock.patch("sys.stderr", new_callable=io.StringIO) as stderr:
                status = regroup.main(["parts", "Some/Folder", "--dry-run", "--base", "HEAD"])
            self.assertEqual(status, 2)
            self.assertIn(f"the checkout {root} has neither graph/roadmap nor blueprint/roadmap (nothing written)",
                          stderr.getvalue())
            self.assertEqual(sorted(path.name for path in root.iterdir()), [".git", "README.md"])


if __name__ == "__main__":
    unittest.main()
