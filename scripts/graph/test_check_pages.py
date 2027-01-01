"""The scoped page check (scripts/graph/check_pages.py) finds on a change's own pages, rows, ledger rows and Lean files what
the site's build would, compared with the change's base, from Git's objects alone."""

from __future__ import annotations

import importlib
import io
import json
import os
import shutil
import subprocess
import re
import tempfile
import time
import sys
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest.mock import patch

from scripts.graph import card_moves, cards, check_pages, fragments
from scripts.graph import generate_wiki as wiki
from scripts.graph import graph_batch
from scripts.graph import sync_wiki as sync


def af(number: int) -> str:
    return f"af_{number:024x}"


def row(page: str, article: str | None, declaration: str | None = None, **own) -> str:
    """A links row about *page* (below roadmap/), as the sync writes one, in the legacy form: its references relative
    to graph/links/, as a combined file holds them."""
    value: dict = {"subject": [{"type": "generic", "uri": f"../roadmap/{page}"}]}
    if article is not None:
        value["id"] = article
    if declaration is not None:
        value["object"] = [{"location": {"declaration": declaration}}]
    if own:
        value["extensions"] = {"org.atlas-wiki": own}
    return json.dumps(value)


def link(article: str) -> str:
    """The file of the row of *article*, its fragment."""
    return fragments.link_path(article)


def fragment(line: str) -> str:
    """The text of the fragment that holds the row *line* (as row() writes it): its references one folder deeper, in
    the canonical form when it is strict JSON, else as written."""
    try:
        return fragments.dumps(fragments.to_fragment(fragments.strict_loads(line))).decode()
    except (ValueError, RecursionError):
        return line.replace('"uri": "../', '"uri": "../../') + "\n"


def fragment_files(lines: list[str]) -> dict[str, str]:
    """The fragments that hold the rows *lines*, each in the file its id names."""
    return {link(json.loads(line)["id"]): fragment(line) for line in lines}


# A small wiki: a subject with a folder page, two statement pages (one credited), and a card.
ROOT_ROW = row("README.md", af(1))
ALGEBRA = [
    row("Algebra/README.md", af(2)),
    row("Algebra/a.md", af(3), "MathlibExt.Foo.a"),
    row("Algebra/b.md", af(4)),
    row("Algebra/groups/README.md", af(5)),
    row("Algebra/groups/g.md", af(6), "MathlibExt.Foo.g"),
]
# Its rows in the legacy layout, which the cutover retired: a combined file a subject.
LEGACY = {"graph/links/roadmap.jsonl": ROOT_ROW + "\n", "graph/links/Algebra.jsonl": "\n".join(ALGEBRA) + "\n"}
BASE = {
    "graph/links/_defaults.json": json.dumps(check_pages.json.loads(
        (Path(sync.LINKS) / "_defaults.json").read_text())) + "\n"
    if (Path(sync.LINKS) / "_defaults.json").is_file() else '{"object": {"type": "lean", "uri": "../.."}}\n',
    "graph/roadmap/README.md": "# Roadmap\n\n- [Algebra](Algebra/README.md)\n",
    "graph/roadmap/Algebra/README.md": "# Algebra\n\n- [A](a.md)\n- [B](b.md)\n- [Groups](groups/README.md)\n",
    "graph/roadmap/Algebra/a.md": "# A\n\nSee [B](b.md) and [its section](b.md#a-section).\n",
    "graph/roadmap/Algebra/b.md": "# B\n\nPlain text.\n\n## A section\n\nMore.\n",
    "graph/roadmap/Algebra/groups/README.md": "# Groups\n\n- [G](g.md)\n",
    "graph/roadmap/Algebra/groups/g.md": "# G\n\nA group, see [B](../b.md).\n",
    **fragment_files([ROOT_ROW, *ALGEBRA]),
    "scripts/card-moves.jsonl": "",
    "library/MathlibExt/Foo.lean": "namespace MathlibExt.Foo\n\n/-- The statement $a$. -/\ntheorem a : True := trivial\n\n"
                           "/-- The group $g$. -/\ntheorem g : 1 = 1 := rfl\n\nend MathlibExt.Foo\n",
}
# The files that put the base's rows in the legacy layout, and those that put them back in the fragments.
TO_LEGACY = {**dict.fromkeys(fragment_files([ROOT_ROW, *ALGEBRA])), **LEGACY}
TO_FRAGMENTS = {**dict.fromkeys(LEGACY), **fragment_files([ROOT_ROW, *ALGEBRA])}


class Repository:
    """A Git repository in a temporary folder, its commits made from file maps."""

    def __init__(self, folder: Path) -> None:
        self.root = folder / "repo"
        self.root.mkdir()
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture")
        self.git("config", "commit.gpgsign", "false")

    def git(self, *arguments: str) -> str:
        return subprocess.run(["git", "-C", str(self.root), *arguments], check=True, capture_output=True,
                              text=True).stdout

    def commit(self, files: dict[str, str | None], message: str = "change") -> str:
        for path, text in files.items():
            target = self.root / path
            if text is None:
                if target.exists():
                    target.unlink()
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text, encoding="utf-8")
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", message)
        return self.git("rev-parse", "HEAD").strip()

    def move(self, old: str, new: str) -> None:
        (self.root / new).parent.mkdir(parents=True, exist_ok=True)
        self.git("mv", old, new)


class Fixture(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="check-pages-test-"))
        self.addCleanup(shutil.rmtree, self.tmp)
        self.repo = Repository(self.tmp)
        self.base = self.repo.commit(BASE, "base")

    def checked(self, head: str, base: str | None = None, files: set[str] | None = None) -> check_pages.Check:
        with patch.object(wiki, "ROOT", self.repo.root):
            found = check_pages.Check(check_pages.Git(self.repo.root), base or self.base, head, files)
            found.run()
        self.assertEqual([finding.line() for finding in found.findings if finding.check == "internal"], [])
        return found

    def check(self, head: str, files: set[str] | None = None, base: str | None = None) -> list[check_pages.Finding]:
        return self.checked(head, base, files).findings

    def links(self, lines: list[str]) -> dict[str, str | None]:
        """The files that make the rows *lines* the checkout's rows, the root page's aside: their fragments, and None
        (removed) for every other."""
        files = {path.relative_to(self.repo.root).as_posix(): None
                 for path in (self.repo.root / "graph/links").glob("*/af_*.json")}
        files.pop(link(af(1)), None)
        return {**files, **fragment_files(lines)}

    def errors(self, findings, check: str | None = None) -> list[str]:
        return [f.line() for f in findings if f.level == "error" and (check is None or f.check == check)]

    def warnings(self, findings, check: str | None = None) -> list[str]:
        return [f.line() for f in findings if f.level == "warning" and (check is None or f.check == check)]

    def assertClean(self, findings) -> None:
        self.assertEqual(self.errors(findings), [])

    def assertFound(self, findings, check: str, text: str, level: str = "error") -> None:
        lines = [f.line() for f in findings if f.level == level and f.check == check]
        self.assertTrue(any(text in line for line in lines), f"{text!r} not among {level}s {lines}")


class GraphFolder(Fixture):
    """The wiki's move from blueprint/ to graph/ (scripts/graph/graph_folder.py): the check names every path in the
    head's folder and reads the base in it, so that the move is the rename of one folder and changes no page."""

    def setUp(self) -> None:
        super().setUp()
        self.addCleanup(check_pages.use_folder, check_pages.VAULT.rstrip("/"))
        # The base before the move has blueprint/, whichever folder the fixture wrote its wiki in (the move's sweep
        # rewrites the fixtures' paths to graph/), and its rows in the legacy layout: the fragments came after it.
        if (self.repo.root / "graph").is_dir():
            self.repo.commit(TO_LEGACY, "the rows before the cutover")
            self.repo.git("mv", "graph", "blueprint")
            self.base = self.repo.commit({}, "the wiki before the move")

    def moved(self, files: dict[str, str | None] | None = None) -> str:
        self.repo.git("mv", "blueprint", "graph")
        return self.repo.commit(files or {}, "move")

    def test_the_move_alone_is_a_rename_and_changes_nothing(self) -> None:
        head = self.moved()
        # Git, comparing the two commits as they are, finds every file of the folder renamed, and nothing else.
        status = self.repo.git("-c", "diff.renameLimit=0", "diff", "--name-status", "-M", self.base, head).splitlines()
        files = self.repo.git("ls-tree", "-r", "--name-only", self.base, "blueprint").split()
        self.assertEqual(len(status), len(files))
        self.assertTrue(all(line.startswith("R100\tblueprint/") for line in status), status)
        # The check reads the base in the head's folder: no page, row or ledger row changes.
        check = self.checked(head)
        self.assertEqual((check_pages.VAULT, check_pages.ROADMAP), ("graph/", "graph/roadmap/"))
        self.assertEqual(check.changes, [])
        self.assertEqual(check.findings, [])
        self.assertEqual(check.counted["pages"], 0)
        self.assertEqual(sorted(check.base.entries), sorted(check.head.entries))
        self.assertIn("graph/roadmap/Algebra/b.md", check.head.entries)
        # As the command says it, from the repository.
        out = io.StringIO()
        with patch.object(wiki, "ROOT", self.repo.root), patch.object(check_pages, "ROOT", self.repo.root), \
                redirect_stdout(out):
            status = check_pages.main(["--base", self.base, "--head", head])
        self.assertEqual(status, 0, out.getvalue())
        self.assertIn("0 pages", out.getvalue())

    def test_a_change_made_with_the_move_is_found_in_the_head_s_folder(self) -> None:
        head = self.moved({"graph/roadmap/Algebra/b.md": "# B\n\nSee [C](c.md).\n\n## A section\n"})
        check = self.checked(head)
        self.assertEqual(check.changes, [("M", "graph/roadmap/Algebra/b.md", "graph/roadmap/Algebra/b.md")])
        self.assertFound(check.findings, "links", "links 'c.md' to graph/roadmap/Algebra/c.md, which the head")
        self.assertFalse([finding for finding in check.findings if "blueprint/" in finding.line()], check.findings)

    def test_a_page_moved_with_the_move_needs_its_ledger_row_as_before(self) -> None:
        self.repo.git("mv", "blueprint", "graph")
        self.repo.move("graph/roadmap/Algebra/groups/g.md", "graph/roadmap/Algebra/groups/sub/g.md")
        head = self.repo.commit({
            "graph/roadmap/Algebra/groups/sub/README.md": "# Sub\n\n- [G](g.md)\n",
            "graph/roadmap/Algebra/groups/README.md": "# Groups\n\n- [Sub](sub/README.md)\n",
            "graph/links/Algebra.jsonl": LEGACY["graph/links/Algebra.jsonl"].replace(
                "Algebra/groups/g.md", "Algebra/groups/sub/g.md") + row("Algebra/groups/sub/README.md", af(7)) + "\n",
            "scripts/card-moves.d/20261201T000000Z-sub.jsonl": json.dumps(
                {"page": "Algebra/groups/g", "to": "Algebra/groups/sub/g", "article_id": af(6)}) + "\n"})
        check = self.checked(head)
        self.assertIn(("R", "graph/roadmap/Algebra/groups/g.md", "graph/roadmap/Algebra/groups/sub/g.md"),
                      check.changes)
        self.assertFound(check.findings, "links", "links '../b.md' to graph/roadmap/Algebra/groups/b.md")
        self.assertFound(check.findings, "links", "the page moved from graph/roadmap/Algebra/groups/g.md")

    def test_both_commits_after_the_move_are_read_in_graph(self) -> None:
        base = self.moved()
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nSee [C](c.md).\n\n## A section\n"})
        check = self.checked(head, base)
        self.assertEqual(check.changes, [("M", "graph/roadmap/Algebra/b.md", "graph/roadmap/Algebra/b.md")])
        self.assertFound(check.findings, "links", "links 'c.md' to graph/roadmap/Algebra/c.md, which the head")

    def test_a_head_with_both_folders_cannot_be_checked(self) -> None:
        head = self.moved({"blueprint/roadmap/Algebra/new.md": "# New\n"})
        with patch.object(wiki, "ROOT", self.repo.root), self.assertRaises(check_pages.graph_folder.FolderError):
            check_pages.Check(check_pages.Git(self.repo.root), self.base, head, None)
        # Only a links file left under blueprint/ by a pull request made before the move: both folders as well.
        head = self.moved({"blueprint/links/B.jsonl": "{}\n"})
        with patch.object(wiki, "ROOT", self.repo.root), \
                self.assertRaisesRegex(check_pages.graph_folder.FolderError, "has both graph/ and blueprint/"):
            check_pages.Check(check_pages.Git(self.repo.root), self.base, head, None)


class NoCleanPassOnAWrongRoot(unittest.TestCase):
    """check_pages, sync_wiki and graph_batch refuse a tree with no roadmap, or a checkout whose layout is not the
    data's (scripts of one layout laid over data of the other), loudly, rather than report "0 pages" or "in step"."""

    MODULES = ("graph/check_pages.py", "graph/card_moves.py", "graph/fragments.py", "graph/generate_wiki.py",
               "graph/graph_batch.py", "graph/sync_wiki.py", "graph/extract_v2_lean_dependencies.py",
               "graph/graph_folder.py", "graph/page_markup.py", "graph/site_markdown.yml", "landing/merged_list.py")

    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp(prefix="wrong-root-test-")).resolve()
        self.addCleanup(shutil.rmtree, self.root)
        scripts = Path(check_pages.__file__).resolve().parents[1]
        for name in self.MODULES:
            (self.root / "scripts" / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(scripts / name, self.root / "scripts" / name)
        (self.root / ".gitignore").write_text("__pycache__/\nscripts/\n")
        self.git("init", "-q", "-b", "main")

    def git(self, *args: str) -> str:
        return subprocess.run(["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@t", *args],
                              check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, files: dict[str, str]) -> str:
        for path, text in files.items():
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text)
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", "commit")
        return self.git("rev-parse", "HEAD")

    def run_tool(self, *argv: str) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, *argv], cwd=self.root, capture_output=True, text=True,
                              env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})

    def refused(self, base: str, message: str) -> None:
        ran = self.run_tool("scripts/graph/check_pages.py", "--base", base, "--head", "HEAD")
        self.assertEqual(ran.returncode, 2, ran.stdout + ran.stderr)
        self.assertIn(message, ran.stderr)
        self.assertNotIn("0 pages", ran.stdout)
        ran = self.run_tool("scripts/graph/sync_wiki.py", "declarations", "--base", base, "--check")
        self.assertEqual(ran.returncode, 2, ran.stdout + ran.stderr)
        self.assertIn(message, ran.stderr)
        self.assertNotIn("In step: yes", ran.stdout)
        ran = self.run_tool("scripts/graph/graph_batch.py", "base")
        self.assertEqual(ran.returncode, 2, ran.stdout + ran.stderr)
        self.assertIn(message, ran.stderr)

    def test_a_head_with_a_file_left_under_blueprint_after_the_move_is_refused(self) -> None:
        # A pull request made before the move adds a links file under blueprint/ and merges after it: the head has both
        # folders, refused by every tool, never read as graph/ with the leftover silently unread (graph_folder).
        files = {"blueprint/roadmap/README.md": "# Roadmap\n", "blueprint/links/roadmap.jsonl": "",
                 "library/MathlibExt/Basic.lean": "theorem t : True := trivial\n"}
        base = self.commit(files)
        self.git("mv", "blueprint", "graph")
        self.commit({"blueprint/links/B.jsonl": "{}\n"})
        self.refused(base, "has both graph/ and blueprint/")

    def test_a_tree_with_no_roadmap_is_refused(self) -> None:
        base = self.commit({"library/MathlibExt/Basic.lean": "theorem t : True := trivial\n", "scripts/../README.md": "x\n"})
        self.commit({"library/MathlibExt/Basic.lean": "theorem t : True := trivial\n\ntheorem u : True := trivial\n"})
        self.refused(base, "has neither graph/roadmap nor blueprint/roadmap")

    def test_a_base_with_no_roadmap_is_refused(self) -> None:
        # The library fails closed (graph_folder.at, through laid_out): a base with neither folder is no empty wiki.
        base = self.commit({"library/MathlibExt/Basic.lean": "theorem t : True := trivial\n"})
        self.commit({"blueprint/roadmap/README.md": "# Roadmap\n", "blueprint/links/roadmap.jsonl": ""})
        message = f"the commit {base} has neither graph/roadmap nor blueprint/roadmap"
        for argv in (("scripts/graph/check_pages.py", "--base", base, "--head", "HEAD"),
                     ("scripts/graph/sync_wiki.py", "declarations", "--base", base, "--check")):
            with self.subTest(argv=argv):
                ran = self.run_tool(*argv)
                self.assertEqual(ran.returncode, 2, ran.stdout + ran.stderr)
                self.assertIn(message, ran.stderr)
                self.assertNotIn("In step: yes", ran.stdout)
                self.assertNotIn("0 pages", ran.stdout)

    def test_a_checkout_in_another_layout_than_its_data_is_refused(self) -> None:
        files = {"blueprint/roadmap/README.md": "# Roadmap\n", "blueprint/links/roadmap.jsonl": "",
                 "library/MathlibExt/Basic.lean": "theorem t : True := trivial\n"}
        base = self.commit(files)
        self.git("mv", "blueprint", "graph")
        self.commit({})
        # The data back in blueprint/ on disk while HEAD has graph/: the layouts differ.
        self.git("mv", "graph", "blueprint")
        self.refused(base, "different layouts")
        # And the page check run from a checkout in blueprint/ on a head in graph/.
        self.git("reset", "-q", "--hard", base)
        ran = self.run_tool("scripts/graph/check_pages.py", "--base", base, "--head", "main@{1}")
        self.assertEqual(ran.returncode, 2, ran.stdout + ran.stderr)
        self.assertIn("different layouts", ran.stderr)


class Imports(unittest.TestCase):
    def test_every_name_the_check_imports_is_still_there(self) -> None:
        modules = {"sync_wiki": sync, "graph_batch": graph_batch, "generate_wiki": wiki, "card_moves": card_moves,
                   "fragments": fragments, "graph_folder": check_pages.graph_folder}
        for module, names in check_pages.IMPORTED.items():
            found = modules.get(module) or importlib.import_module(module)
            for name in names:
                with self.subTest(module=module, name=name):
                    self.assertTrue(hasattr(found, name), f"{module}.{name} is gone: check_pages uses it")

    def test_autoform_s_index_still_follows_aliases(self) -> None:
        from autoform_cli.lean import Declaration, SourceIndex
        for name in ("reached", "occurrences"):
            self.assertTrue(callable(getattr(SourceIndex, name, None)), f"SourceIndex.{name} is gone")
        for name in ("alias", "keyword", "line", "path", "private", "name"):
            self.assertIn(name, Declaration.__slots__ if hasattr(Declaration, "__slots__") else
                          Declaration.__dataclass_fields__, f"Declaration.{name} is gone")

    def test_the_imported_names_are_the_ones_it_uses(self) -> None:
        # Every `sync.`, `batch.`, `wiki.`, `card_moves.` and `fragments.` name the code uses is listed, and every one
        # listed is used.
        source = Path(check_pages.__file__).read_text()
        code = "\n".join(line for line in source.split("\n") if not line.lstrip().startswith("#"))
        aliases = {"sync": "sync_wiki", "batch": "graph_batch", "wiki": "generate_wiki", "card_moves": "card_moves",
                   "fragments": "fragments"}
        used = {(aliases[alias], name) for alias, name in re.findall(
                    r"\b(sync|batch|wiki|card_moves|fragments)\.([A-Za-z_]+)\b",
                    code.split("IMPORTED = {", 1)[0][-1:] + code) if not name.endswith("py")}
        listed = {(module, name) for module, names in check_pages.IMPORTED.items() for name in names
                  if module in aliases.values()}
        # The docstrings name the functions they mirror or follow, which are no uses.
        mentioned = {("generate_wiki", "slugify"), ("generate_wiki", "DISPLAY_MATH"), ("sync_wiki", "KINDS"),
                     ("sync_wiki", "read_rows"), ("graph_batch", "math_issues"), ("fragments", "read_links")}
        self.assertEqual(used - mentioned, listed)

    def test_the_mirrored_slug_is_the_generators(self) -> None:
        for title in ("Groups and rings", "Poincaré duality", "A" * 70, "  -- ", "Lie groups: Ⅱ"):
            self.assertEqual(check_pages.slugify(title), wiki.slugify(title))

    def test_the_mirrored_display_math_is_the_generators(self) -> None:
        self.assertEqual((check_pages.DISPLAY_MATH.pattern, check_pages.DISPLAY_MATH.flags),
                         (wiki.DISPLAY_MATH.pattern, wiki.DISPLAY_MATH.flags))

    def test_the_mirrored_kinds_are_the_syncs(self) -> None:
        self.assertEqual(check_pages.KINDS, sync.KINDS)

    def test_a_plain_row_reads_as_the_reader_reads_it(self) -> None:
        text = row("Algebra/x y.md", af(9))
        found = check_pages.Row("graph/links/Algebra.jsonl", 1, text)
        page, why = sync.subject_of(sync.merged(json.loads(text), sync.template_of(b"{}")))
        self.assertEqual(found.plain[0], "graph/" + os.path.relpath(page, Path(sync.LINKS).parent))
        self.assertIsNone(why)
        # A fragment's, one folder deeper, reads as the same row, and a row of the other layout's form is no plain one.
        deeper = fragment(text).removesuffix("\n")
        self.assertEqual(check_pages.Row(link(af(9)), 1, deeper, fragment=True).plain, found.plain)
        self.assertEqual(check_pages.Row(link(af(9)), 1, deeper, fragment=True).data, json.loads(text))
        self.assertIsNone(check_pages.Row(link(af(9)), 1, text, fragment=True).plain)
        self.assertIsNone(check_pages.Row("graph/links/Algebra.jsonl", 1, deeper).plain)


class Clean(Fixture):
    def test_an_edit_that_breaks_nothing_finds_nothing(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nPlain text, edited.\n\n## A section\n"})
        self.assertEqual(self.check(head), [])

    def test_a_change_outside_the_wiki_finds_nothing(self) -> None:
        head = self.repo.commit({"README.md": "hello\n"})
        self.assertEqual(self.check(head), [])


class Published(Fixture):
    def test_a_page_autoform_publishes_as_typed_is_an_error(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\n<div>raw</div>\n"})
        self.assertFound(self.check(head), "publish", "publishes as typed".replace("publishes", "shows it"))

    def test_a_page_the_base_already_published_as_typed_is_left_out(self) -> None:
        middle = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\n<div>raw</div>\n"})
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\n<div>raw, edited</div>\n"})
        self.assertEqual(self.errors(self.check(head, base=middle), "publish"), [])


class Math(Fixture):
    def test_a_display_formula_inside_a_paragraph_is_an_error(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nThen $$x^2$$ follows.\n"})
        self.assertFound(self.check(head), "math", "does not pair")

    def test_a_spaced_span_is_a_warning(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nFor $G = $ the group.\n"})
        findings = self.check(head)
        self.assertEqual(self.errors(findings, "math"), [])
        self.assertFound(findings, "math", "opens or closes on a space", "warning")

    def test_paired_math_passes(self) -> None:
        text = "# B\n\nFor $G$ the group:\n\n$$x^2$$\n\n## A section\n"
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": text})
        self.assertEqual(self.check(head), [])


class Links(Fixture):
    def test_a_link_to_a_missing_page_is_an_error(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nSee [C](c.md).\n\n## A section\n"})
        self.assertFound(self.check(head), "links", "links 'c.md' to graph/roadmap/Algebra/c.md, which the head")

    def test_a_link_to_a_missing_heading_is_an_error(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/a.md": "# A\n\nSee [B](b.md#no-such-section).\n"})
        self.assertFound(self.check(head), "links", "has no element with the id 'no-such-section'")

    def test_a_link_to_a_heading_the_target_has_passes(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/a.md": "# A\n\nSee [B](b.md#a-section), again.\n"})
        self.assertClean(self.check(head))

    def test_a_fragment_of_a_boxed_statement_is_render_s(self) -> None:
        # g.md credits a declaration: render links it at its box, whatever fragment the link wrote.
        head = self.repo.commit({"graph/roadmap/Algebra/a.md": "# A\n\nSee [G](groups/g.md#anything).\n"})
        self.assertClean(self.check(head))

    def test_a_folder_page_has_its_statements_boxes(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nSee [g](groups/README.md#g).\n\n"
                                                                   "## A section\n"})
        self.assertClean(self.check(head))

    def test_a_link_that_leaves_the_wiki_keeps_only_its_text(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nSee [the code](../../../library/MathlibExt/Foo.lean)"
                                                                   " and [ext](https://example.org/x).\n\n"
                                                                   "## A section\n"})
        self.assertClean(self.check(head))

    def test_a_page_moved_down_a_folder_breaks_its_relative_links(self) -> None:
        self.repo.move("graph/roadmap/Algebra/groups/g.md", "graph/roadmap/Algebra/groups/sub/g.md")
        head = self.repo.commit({
            "graph/roadmap/Algebra/groups/sub/README.md": "# Sub\n\n- [G](g.md)\n",
            "graph/roadmap/Algebra/groups/README.md": "# Groups\n\n- [Sub](sub/README.md)\n",
            **self.links([line.replace("Algebra/groups/g.md", "Algebra/groups/sub/g.md") for line in ALGEBRA]
                         + [row("Algebra/groups/sub/README.md", af(7))]),
            "scripts/card-moves.d/20261201T000000Z-sub.jsonl": json.dumps(
                {"page": "Algebra/groups/g", "to": "Algebra/groups/sub/g", "article_id": af(6)}) + "\n"})
        findings = self.check(head)
        self.assertFound(findings, "links", "links '../b.md' to graph/roadmap/Algebra/groups/b.md")
        self.assertFound(findings, "links", "the page moved from graph/roadmap/Algebra/groups/g.md")

    def test_a_dead_link_the_base_had_is_left_out(self) -> None:
        middle = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nSee [C](c.md).\n\n## A section\n"})
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nSee [C](c.md), still.\n\n## A section\n"})
        self.assertEqual(self.errors(self.check(head, base=middle), "links"), [])

    def test_a_symbolic_link_is_refused(self) -> None:
        os.symlink("b.md", self.repo.root / "graph/roadmap/Algebra/c.md")
        head = self.repo.commit(fragment_files([row("Algebra/c.md", af(8))]))
        self.assertFound(self.check(head), "pages", "symbolic link")


class Limits(Fixture):
    def test_a_page_over_the_limit_is_not_read(self) -> None:
        page = "# Big\n\n" + "See [x](missing.md). " * 15000 + "\n"
        self.assertGreater(len(page.encode()), check_pages.PAGE_LIMIT)
        lines = rows_with() + [row("Algebra/big.md", af(12))]
        head = self.repo.commit({"graph/roadmap/Algebra/big.md": page,
                                 "graph/roadmap/Algebra/README.md": BASE["graph/roadmap/Algebra/README.md"]
                                 + "- [Big](big.md)\n", **self.links(lines)})
        findings = self.check(head)
        self.assertEqual([f.line() for f in findings], [
            "warning: graph/roadmap/Algebra/big.md: is larger than the 250,000 bytes the check reads: its "
            "publication, math and links are not checked here; the site's build checks them [pages]"])

    def test_a_page_over_the_limit_that_may_link_a_removed_page_is_said(self) -> None:
        big = "# Big\n\nSee [B](b.md). " + "Some text. " * 25000 + "\n"
        lines = rows_with() + [row("Algebra/big.md", af(12))]
        base = self.repo.commit({"graph/roadmap/Algebra/big.md": big,
                                 "graph/roadmap/Algebra/README.md": BASE["graph/roadmap/Algebra/README.md"]
                                 + "- [Big](big.md)\n", **self.links(lines)})
        lines = [line for line in lines if "Algebra/b.md" not in line]
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": None,
                                 "graph/roadmap/Algebra/README.md": BASE["graph/roadmap/Algebra/README.md"]
                                 .replace("- [B](b.md)\n", "") + "- [Big](big.md)\n",
                                 **self.links(lines)})
        self.assertIn("warning: graph/roadmap/Algebra/big.md: is larger than the 250,000 bytes the check reads, so "
                      "its links into what the change removes are not checked here; the site's build checks them "
                      "[inbound]", [f.line() for f in self.check(head, base=base)])

    def test_a_paragraph_with_too_many_links_is_not_read(self) -> None:
        page = "# Crowded\n\n" + "See [x](missing.md). " * 4000 + "\n"
        self.assertLess(len(page.encode()), check_pages.PAGE_LIMIT)
        lines = rows_with() + [row("Algebra/crowded.md", af(12))]
        head = self.repo.commit({"graph/roadmap/Algebra/crowded.md": page,
                                 "graph/roadmap/Algebra/README.md": BASE["graph/roadmap/Algebra/README.md"]
                                 + "- [Crowded](crowded.md)\n", **self.links(lines)})
        started = time.monotonic()
        findings = self.check(head)
        self.assertLess(time.monotonic() - started, 30)
        self.assertEqual([f.line() for f in findings], [
            "warning: graph/roadmap/Algebra/crowded.md: has a paragraph longer than 20,000 characters or with more "
            "than 3,000 links, more than the check renders: its publication, math and links are not checked here; "
            "the site's build checks them [pages]"])
        # As many links in paragraphs of their own, or in the items of one list, are read.
        for page in ("See [x](missing.md).\n\n" * 3001, "- See [x](missing.md).\n" * 3001):
            with self.subTest(page=page[:24]):
                head = self.repo.commit({"graph/roadmap/Algebra/crowded.md": "# Crowded\n\n" + page})
                self.assertTrue(self.errors(self.check(head), "links"))

    def test_a_long_paragraph_of_words_math_and_links_is_not_read(self) -> None:
        unit = "Words $x$ and [a link](a.md), "
        page = "# Long\n\n" + unit * (check_pages.RUN_LIMIT // len(unit) + 1) + "\n"
        lines = rows_with() + [row("Algebra/long.md", af(12))]
        head = self.repo.commit({"graph/roadmap/Algebra/long.md": page,
                                 "graph/roadmap/Algebra/README.md": BASE["graph/roadmap/Algebra/README.md"]
                                 + "- [Long](long.md)\n", **self.links(lines)})
        started = time.monotonic()
        findings = self.check(head)
        self.assertLess(time.monotonic() - started, 10)
        self.assertEqual([f.line() for f in findings], [
            "warning: graph/roadmap/Algebra/long.md: has a paragraph longer than 20,000 characters or with more "
            "than 3,000 links, more than the check renders: its publication, math and links are not checked here; "
            "the site's build checks them [pages]"])

    def test_a_long_destination_is_quoted_short(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nSee [x](" + "y" * 15000 + ".md).\n\n"
                                                                   "## A section\n"})
        lines = self.errors(self.check(head), "links")
        self.assertTrue(lines)
        self.assertTrue(all(len(line) < 4 * check_pages.QUOTED for line in lines), [len(line) for line in lines])


class Inbound(Fixture):
    def delete_g(self) -> dict:
        """The files of a change that deletes groups/g.md, retiring it for b.md, and leaves a.md as it was."""
        return {"graph/roadmap/Algebra/groups/g.md": None,
                "graph/roadmap/Algebra/groups/README.md": "# Groups\n",
                **self.links(rows_with()[:4]),
                "scripts/card-moves.d/20261201T000000Z-retire.jsonl": json.dumps(
                    {"statement": af(6), "page": "Algebra/groups/g", "replaced_by": af(4)}) + "\n"}

    def test_a_link_to_a_deleted_page_is_an_error(self) -> None:
        # b.md links g.md at the base, and the change leaves b.md as it was.
        linked = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nSee [G](groups/g.md).\n\n## A section\n"})
        findings = self.check(self.repo.commit(self.delete_g()), base=linked)
        self.assertFound(findings, "inbound", "graph/roadmap/Algebra/b.md: links 'groups/g.md' to "
                                              "graph/roadmap/Algebra/groups/g.md, which the change deletes")

    def test_a_changed_page_that_links_a_deleted_page_is_its_own_error(self) -> None:
        files = self.delete_g()
        files["graph/roadmap/Algebra/a.md"] = "# A\n\nSee [G](groups/g.md).\n"
        self.assertFound(self.check(self.repo.commit(files)), "links", "links 'groups/g.md' to "
                                                                       "graph/roadmap/Algebra/groups/g.md, which")

    def test_a_deleted_page_nothing_links_passes(self) -> None:
        self.assertEqual(self.errors(self.check(self.repo.commit(self.delete_g()))), [])

    def test_a_link_to_a_removed_heading_is_an_error(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nPlain text.\n\n## Another section\n"})
        self.assertFound(self.check(head), "inbound", "the anchor 'a-section' of graph/roadmap/Algebra/b.md")

    def test_a_kept_heading_passes(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nPlain text, now longer.\n\n## A section\n"})
        self.assertEqual(self.errors(self.check(head), "inbound"), [])


def rows_with(**pages) -> list[str]:
    """The base's Algebra rows, with the row of each page given (`a_md` for Algebra/a.md) replaced."""
    lines = list(ALGEBRA)
    for key, text in pages.items():
        page = "Algebra/" + key.replace("__", "/").replace("_md", ".md")
        lines = [text if f'"../roadmap/{page}"' in line else line for line in lines]
    return lines


class Rows(Fixture):
    def edit_rows(self, lines: list[str], **files) -> str:
        return self.repo.commit({**self.links(lines), **files})

    def test_this_checkout_s_defaults_are_read_through_no_symbolic_link(self) -> None:
        # A head that changes graph/links/_defaults.json is warned about when the file differs from this checkout's,
        # whose defaults the credits are read with (checkout_defaults). This checkout's file is read through no
        # symbolic link: a links folder that is one, there already or put there just before the file is opened, leads
        # to a copy holding the head's very bytes, which is never read, so that the head still differs.
        from scripts.graph.test_sync_wiki import swapped_when_opened

        theirs = '{"object": {"type": "lean", "uri": "../.."}, "extensions": {"org.example": {"note": 1}}}\n'
        head = self.repo.commit({"graph/links/_defaults.json": theirs})
        links, kept, copy = self.tmp / "checkout/graph/links", self.tmp / "checkout/graph/kept", self.tmp / "copy"
        links.mkdir(parents=True)
        copy.mkdir()
        (copy / "_defaults.json").write_text(theirs)

        def warned() -> bool:
            return any("differs from this checkout's" in line for line in self.warnings(self.check(head), "rows"))

        def linked() -> None:
            links.rename(kept)
            links.symlink_to(copy)

        with patch.object(sync, "LINKS", links):
            (links / "_defaults.json").write_text(theirs)
            self.assertFalse(warned())
            (links / "_defaults.json").write_text(BASE["graph/links/_defaults.json"])
            self.assertTrue(warned())
            linked()
            self.assertTrue(warned())
            links.unlink()
            kept.rename(links)
            with swapped_when_opened("_defaults.json", linked) as swapped:
                self.assertTrue(warned())
            self.assertEqual(swapped, ["_defaults.json"])

    def test_a_page_without_a_row_is_an_error(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/c.md": "# C\n",
                                 "graph/roadmap/Algebra/README.md": BASE["graph/roadmap/Algebra/README.md"]
                                 + "- [C](c.md)\n"})
        self.assertFound(self.check(head), "rows", "has no row in graph/links/")

    def test_a_page_with_a_row_passes(self) -> None:
        lines = rows_with() + [row("Algebra/c.md", af(8))]
        head = self.edit_rows(lines, **{"graph/roadmap/Algebra/c.md": "# C\n",
                                        "graph/roadmap/Algebra/README.md":
                                            BASE["graph/roadmap/Algebra/README.md"] + "- [C](c.md)\n"})
        self.assertEqual(self.check(head), [])

    def test_a_page_with_two_rows_is_an_error(self) -> None:
        head = self.edit_rows(rows_with() + [row("Algebra/b.md", af(9))])
        self.assertFound(self.check(head), "rows", "has 2 rows")

    def test_a_row_that_is_no_json_is_an_error(self) -> None:
        head = self.repo.commit({link(af(13)): '{"subject": [\n'})
        self.assertFound(self.check(head), "rows", f"{link(af(13))}: holds no JSON object")

    def test_a_row_that_is_no_strict_json_is_an_error(self) -> None:
        # In the words of the one strict reader, fragments.strict_loads.
        start = '{"subject": [{"type": "generic", "uri": "../roadmap/Algebra/b.md"}], '
        for text, said in ((start + '"id": "%s", "id": "%s"}' % (af(4), af(4)), "twice"),
                           ('{"subject": [{"type": "generic", "uri": "../roadmap/Algebra/b.md"}], "id": "%s", '
                            '"x": NaN}' % af(4), "NaN")):
            with self.subTest(said=said):
                with self.assertRaises(ValueError) as refused:
                    fragments.strict_loads(text)
                self.assertIn(said, str(refused.exception))
                head = self.edit_rows(rows_with(b_md=text))
                self.assertFound(self.check(head), "rows", f"is no strict JSON: {refused.exception}")

    def test_a_row_nested_too_deep_is_no_json_object(self) -> None:
        head = self.repo.commit({link(af(13)): '{"a": ' * 200000 + "1" + "}" * 200000 + "\n"})
        self.assertFound(self.check(head), "rows", "holds no JSON object")

    def test_a_row_with_kind_is_an_error(self) -> None:
        lines = rows_with()
        lines[2] = lines[2][:-1] + ', "kind": "theorem"}'
        self.assertIn("Algebra/b.md", lines[2])
        self.assertFound(self.check(self.edit_rows(lines)), "rows", "carries `kind` or `status`")

    def test_a_row_without_an_id_or_with_a_malformed_one_is_an_error(self) -> None:
        head = self.repo.commit({link(af(3)): fragment(row("Algebra/a.md", None, "MathlibExt.Foo.a")),
                                 link(af(4)): fragment(row("Algebra/b.md", "af_nothex"))})
        findings = self.check(head)
        self.assertFound(findings, "rows", "has no id")
        self.assertFound(findings, "rows", "which is no article id")

    def test_an_id_on_two_rows_is_an_error(self) -> None:
        # b.md's file holds a.md's id.
        head = self.repo.commit({link(af(4)): fragment(row("Algebra/b.md", af(3)))})
        self.assertFound(self.check(head), "rows", f"{link(af(4))}: has the id {af(3)}, which {link(af(3))} has too")

    def test_a_row_in_a_file_its_id_does_not_name_is_an_error(self) -> None:
        head = self.repo.commit({link(af(4)): fragment(row("Algebra/b.md", af(10)))})
        self.assertFound(self.check(head), "rows", f"{link(af(4))}: has the id {af(10)}: a row's file is named by its "
                                                   f"id, {link(af(10))}")

    def test_two_rows_crediting_one_declaration_is_an_error(self) -> None:
        lines = rows_with(b_md=row("Algebra/b.md", af(4), "MathlibExt.Foo.a"))
        self.assertFound(self.check(self.edit_rows(lines)), "rows", "2 rows credit MathlibExt.Foo.a")

    def test_a_hold_on_a_credited_declaration_is_an_error(self) -> None:
        held = {"declaration": "MathlibExt.Foo.a", "reason": "false", "issue": 1}
        lines = rows_with(b_md=row("Algebra/b.md", af(4), held=held))
        self.assertFound(self.check(self.edit_rows(lines)), "rows", "holds back MathlibExt.Foo.a")

    def test_the_row_of_a_deleted_page_that_stays_is_an_error(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": None,
                                 "graph/roadmap/Algebra/README.md": "# Algebra\n\n- [A](a.md)\n- [Groups]"
                                                                        "(groups/README.md)\n",
                                 "graph/roadmap/Algebra/a.md": "# A\n",
                                 "graph/roadmap/Algebra/groups/g.md": "# G\n"})
        self.assertFound(self.check(head), "rows", "still names graph/roadmap/Algebra/b.md, which the change "
                                                   "deletes")

    def test_an_article_gone_without_a_ledger_row_is_an_error(self) -> None:
        lines = [line for line in rows_with() if "Algebra/b.md" not in line]
        files = {"graph/roadmap/Algebra/b.md": None,
                 "graph/roadmap/Algebra/README.md": "# Algebra\n\n- [A](a.md)\n- [Groups](groups/README.md)\n",
                 "graph/roadmap/Algebra/a.md": "# A\n",
                 "graph/roadmap/Algebra/groups/g.md": "# G\n"}
        findings = self.check(self.edit_rows(lines, **files))
        self.assertFound(findings, "rows", f"the article {af(4)} (graph/roadmap/Algebra/b.md) is gone")

    def test_an_article_retired_by_a_ledger_row_passes(self) -> None:
        lines = [line for line in rows_with() if "Algebra/b.md" not in line]
        files = {"graph/roadmap/Algebra/b.md": None,
                 "graph/roadmap/Algebra/README.md": "# Algebra\n\n- [A](a.md)\n- [Groups](groups/README.md)\n",
                 "graph/roadmap/Algebra/a.md": "# A\n",
                 "graph/roadmap/Algebra/groups/g.md": "# G\n",
                 "scripts/card-moves.d/20261201T000000Z-retire-b.jsonl": json.dumps(
                     {"statement": af(4), "page": "Algebra/b", "replaced_by": af(3)}) + "\n"}
        self.assertEqual(self.errors(self.check(self.edit_rows(lines, **files))), [])

    def test_a_page_that_changes_its_id_is_an_error(self) -> None:
        lines = rows_with(b_md=row("Algebra/b.md", af(10)))
        self.assertFound(self.check(self.edit_rows(lines)), "rows", f"which was {af(4)}: an article keeps its id")


class Layouts(Fixture):
    """The rows in either layout: a commit before the cutover holds them in combined files, one a subject, and one after
    it in a file a row named by its id (fragments.py). The check reads each commit in its own layout, and a row that
    only moves from the one to the other is no change: the cutover adds and removes no row."""

    def test_the_cutover_and_its_rollback_change_no_row(self) -> None:
        # A combined file's line in another form than the canonical one (keys in another order, no spaces) is the same
        # row as the fragment that holds it.
        loose = json.dumps({"id": af(4), "subject": [{"type": "generic", "uri": "../roadmap/Algebra/b.md"}]},
                           separators=(",", ":"))
        legacy = self.repo.commit({**TO_LEGACY, "graph/links/Algebra.jsonl": "\n".join(rows_with(b_md=loose)) + "\n"})
        split = self.repo.commit(TO_FRAGMENTS)
        for base, head in ((legacy, split), (split, legacy)):
            with self.subTest(head=head):
                check = self.checked(head, base)
                self.assertEqual(len(check.scope.links), 8)
                self.assertEqual((check.findings, check.changed_rows(), check.counted["rows"]), ([], ([], []), 0))

    def test_a_row_the_cutover_changes_is_checked(self) -> None:
        legacy = self.repo.commit(TO_LEGACY)
        head = self.repo.commit({**TO_FRAGMENTS, link(af(4)): None, **fragment_files([row("Algebra/b.md", af(10))])})
        check = self.checked(head, legacy)
        added, removed = check.changed_rows()
        self.assertEqual(([row.where for row in added], [row.where for row in removed]),
                         ([link(af(10))], ["graph/links/Algebra.jsonl:3"]))
        self.assertFound(check.findings, "rows", f"{link(af(10))}: gives graph/roadmap/Algebra/b.md the id {af(10)}, "
                                                 f"which was {af(4)}")

    def test_both_commits_before_the_cutover_are_read_as_before(self) -> None:
        legacy = self.repo.commit(TO_LEGACY)
        files = {"graph/roadmap/Algebra/c.md": "# C\n",
                 "graph/roadmap/Algebra/README.md": BASE["graph/roadmap/Algebra/README.md"] + "- [C](c.md)\n"}
        head = self.repo.commit({**files, "graph/links/Algebra.jsonl": LEGACY["graph/links/Algebra.jsonl"]
                                 + row("Algebra/c.md", af(8)) + "\n"})
        self.assertEqual(self.check(head, base=legacy), [])
        head = self.repo.commit({"graph/links/Algebra.jsonl": LEGACY["graph/links/Algebra.jsonl"]
                                 + row("Algebra/c.md", af(3)) + "\n"})
        self.assertFound(self.check(head, base=legacy), "rows", f"graph/links/Algebra.jsonl:6: has the id {af(3)}, "
                                                                "which graph/links/Algebra.jsonl:2 has too")

    def test_a_file_of_neither_layout_or_of_the_retired_one_is_an_error(self) -> None:
        misnamed = (f"graph/links/01/{af(4)}.json", "graph/links/00/b.json", "graph/links/b.json",
                    f"graph/links/00/{af(4)}.jsonl", "graph/links/README.md")
        head = self.repo.commit({"graph/links/Algebra.jsonl": LEGACY["graph/links/Algebra.jsonl"],
                                 **{path: fragment(ALGEBRA[2]) for path in misnamed}})
        findings = self.check(head)
        self.assertFound(findings, "rows", "graph/links/Algebra.jsonl: is a combined file of the legacy layout, which "
                                           "the cutover retired")
        for path in misnamed:
            self.assertFound(findings, "rows", f"{path}: is no row's file: graph/links/ holds _defaults.json and each "
                                               "row as the file <id[3:5]>/<id>.json")


class Ledger(Fixture):
    def test_a_move_to_an_address_nothing_holds_is_an_error(self) -> None:
        head = self.repo.commit({"scripts/card-moves.d/20261201T000000Z-bad.jsonl": json.dumps(
            {"page": "Algebra/b", "to": "Algebra/elsewhere/b", "article_id": af(4)}) + "\n"})
        findings = self.check(head)
        self.assertTrue(self.errors(findings, "ledger") or self.errors(findings, "cards"), findings)

    def test_a_malformed_fragment_is_an_error(self) -> None:
        head = self.repo.commit({"scripts/card-moves.d/not-a-fragment.jsonl": "{}\n"})
        self.assertTrue(self.errors(self.check(head), "ledger"))

    def test_a_page_moved_with_its_row_passes(self) -> None:
        self.repo.move("graph/roadmap/Algebra/b.md", "graph/roadmap/Algebra/groups/b.md")
        head = self.repo.commit({
            "graph/roadmap/Algebra/README.md": "# Algebra\n\n- [A](a.md)\n- [Groups](groups/README.md)\n",
            "graph/roadmap/Algebra/groups/README.md": "# Groups\n\n- [G](g.md)\n- [B](b.md)\n",
            "graph/roadmap/Algebra/a.md": "# A\n\nSee [B](groups/b.md) and [its section](groups/b.md#a-section).\n",
            "graph/roadmap/Algebra/groups/g.md": "# G\n\nA group, see [B](b.md).\n",
            **self.links(rows_with(b_md=row("Algebra/groups/b.md", af(4)))),
            "scripts/card-moves.d/20261201T000000Z-move-b.jsonl": json.dumps(
                {"page": "Algebra/b", "to": "Algebra/groups/b", "article_id": af(4)}) + "\n"})
        self.assertEqual(self.errors(self.check(head)), [])

    def test_a_page_moved_without_its_ledger_row_is_an_error(self) -> None:
        self.repo.move("graph/roadmap/Algebra/b.md", "graph/roadmap/Algebra/groups/b.md")
        head = self.repo.commit({
            "graph/roadmap/Algebra/README.md": "# Algebra\n\n- [A](a.md)\n- [Groups](groups/README.md)\n",
            "graph/roadmap/Algebra/groups/README.md": "# Groups\n\n- [G](g.md)\n- [B](b.md)\n",
            "graph/roadmap/Algebra/a.md": "# A\n\nSee [B](groups/b.md).\n",
            "graph/roadmap/Algebra/groups/g.md": "# G\n\nA group, see [B](b.md).\n",
            **self.links(rows_with(b_md=row("Algebra/groups/b.md", af(4))))})
        self.assertFound(self.check(head), "cards", "Algebra/b is now Algebra/groups/b, and no row leads there")


class Takeover(Fixture):
    """The card check's "an article keeps its id": a page that credits a declaration another page credited, with
    another id."""

    def head(self, ledger: bool) -> str:
        # a.md no longer credits MathlibExt.Foo.a, and b.md does.
        lines = rows_with(a_md=row("Algebra/a.md", af(3)), b_md=row("Algebra/b.md", af(4), "MathlibExt.Foo.a"))
        files = self.links(lines)
        if ledger:
            files["scripts/card-moves.d/20261201T000000Z-retire-a.jsonl"] = json.dumps(
                {"statement": af(3), "page": "Algebra/a", "replaced_by": af(4)}) + "\n"
        return self.repo.commit(files)

    def test_a_declaration_that_changes_pages_and_ids_is_an_error(self) -> None:
        self.assertFound(self.check(self.head(False)), "cards", "an article keeps its id")

    def test_the_real_card_check_agrees(self) -> None:
        for ledger in (False, True):
            with self.subTest(ledger=ledger):
                head = self.head(ledger)
                mine = sorted(f.message for f in self.check(head) if f.check in ("ledger", "cards")
                              and f.level == "error")
                self.assertEqual(mine, sorted(real_card_check(self.repo, self.base, head)))

    def test_the_real_card_check_agrees_on_an_emptied_folder(self) -> None:
        # A plain folder with no page, whose folder page and row go with no row of the ledger below it: the card
        # check's error, not a warning.
        lines = rows_with() + [row("Algebra/empty/README.md", af(13))]
        base = self.repo.commit({"graph/roadmap/Algebra/empty/README.md": "# Empty\n",
                                 "graph/roadmap/Algebra/README.md": BASE["graph/roadmap/Algebra/README.md"]
                                 + "- [Empty](empty/README.md)\n",
                                 **self.links(lines)})
        head = self.repo.commit({"graph/roadmap/Algebra/empty/README.md": None,
                                 "graph/roadmap/Algebra/README.md": BASE["graph/roadmap/Algebra/README.md"],
                                 **self.links(rows_with())})
        findings = self.check(head, base=base)
        mine = sorted(f.message for f in findings if f.check in ("ledger", "cards") and f.level == "error")
        self.assertTrue(any("is emptied and its folder page is gone, but no row leaves an address below it" in line
                            for line in mine), mine)
        self.assertFalse(self.warnings(findings, "rows"))
        self.assertEqual(mine, sorted(real_card_check(self.repo, base, head)))

    def test_the_real_card_check_agrees_on_moves(self) -> None:
        self.repo.move("graph/roadmap/Algebra/b.md", "graph/roadmap/Algebra/groups/b.md")
        moved = self.repo.commit(self.links(rows_with(b_md=row("Algebra/groups/b.md", af(4)))))
        ledger = self.repo.commit({"scripts/card-moves.d/20261201T000000Z-move-b.jsonl": json.dumps(
            {"page": "Algebra/b", "to": "Algebra/groups/b", "article_id": af(4)}) + "\n"})
        for head in (moved, ledger):
            with self.subTest(head=head):
                mine = sorted(f.message for f in self.check(head) if f.check in ("ledger", "cards")
                              and f.level == "error")
                self.assertEqual(mine, sorted(real_card_check(self.repo, self.base, head)))


def real_card_check(repo: Repository, base: str, head: str) -> list[str]:
    """What cards.check_moves, the card check of `check the cards`, says of *head* against *base*, run on a checkout of
    *head* with the base's ledger, rows and Git's renames, as that job gives them; each side's rows as the graph's
    reader reads them (fragments.read_links), in either layout."""
    def annotations(commit: str) -> dict[Path, dict]:
        links = fragments.read_links(fragments.Revision(commit, repo.root))
        return cards.by_page({"rows": [found.row for found in links if found.row is not None]})

    repo.git("checkout", "-q", head)
    folder = repo.root.parent / f"base-{base[:8]}"
    folder.mkdir(exist_ok=True)
    renames = folder / f"renames-{head[:8]}.tsv"
    renames.write_text(repo.git("diff", "--name-status", "-M", base, head, "--", "graph/roadmap"))
    vault = repo.root / "graph"
    with patch.object(wiki, "ROOT", repo.root), patch.object(card_moves, "ROOT", repo.root), \
            patch.object(wiki, "VAULT", vault), patch.object(wiki, "ROADMAP", vault / "roadmap"), \
            patch.object(cards.sync, "LINKS", vault / "links"):
        rows = annotations(head)
        base_ledger, problems = card_moves.base_at(base, repo.root)
        errors = cards.check_moves(rows, cards.card_folders(rows), base_ledger, base_annotations=annotations(base),
                                   renames=cards.read_renames(renames), notes=[])
    repo.git("checkout", "-q", "main")
    return problems + errors


class Lean(Fixture):
    def test_a_removed_declaration_a_row_credits_is_an_error(self) -> None:
        head = self.repo.commit({"library/MathlibExt/Foo.lean": "namespace MathlibExt.Foo\n\n/-- The group $g$. -/\n"
                                                        "theorem g : 1 = 1 := rfl\n\nend MathlibExt.Foo\n"})
        self.assertFound(self.check(head), "lean", "credits MathlibExt.Foo.a, which the change removes or renames")

    def test_a_declaration_the_head_declares_in_another_file_is_not_removed(self) -> None:
        # The change takes `a` out of its file, but a file of the head's libraries that it leaves alone, under
        # library/, declares it too: the row's credit stands.
        base = self.repo.commit({"library/MathlibExt/Bar.lean": "namespace MathlibExt.Foo\n\n/-- The statement $a$. -/\n"
                                                                "theorem a : True := trivial\n\nend MathlibExt.Foo\n"})
        head = self.repo.commit({"library/MathlibExt/Foo.lean": "namespace MathlibExt.Foo\n\n/-- The group $g$. -/\n"
                                                                "theorem g : 1 = 1 := rfl\n\nend MathlibExt.Foo\n"})
        self.assertEqual(self.errors(self.check(head, base=base), "lean"), [])

    def test_a_declaration_is_found_however_many_other_files_hold_its_word(self) -> None:
        # The change removes a file's private copy of `a`, a word of hundreds of files; the one that declares the `a`
        # the row credits sorts after them all.
        others = {f"library/CSLibExt/File{number:03}.lean": "/-- A remark. -/\ntheorem remark : True := trivial\n"
                  for number in range(250)}
        lean = BASE["library/MathlibExt/Foo.lean"]
        base = self.repo.commit({**others, "library/MathlibExt/Zoo.lean": lean.replace("theorem g", "theorem z"),
                                 "library/MathlibExt/Foo.lean": lean.replace("theorem a", "private theorem a")})
        head = self.repo.commit({"library/MathlibExt/Foo.lean": lean.replace("theorem a : True", "theorem b : True")})
        self.assertEqual(self.errors(self.check(head, base=base), "lean"), [])
        # Once no file declares it, the row's credit is an error.
        head = self.repo.commit({"library/MathlibExt/Zoo.lean": None})
        self.assertFound(self.check(head, base=base), "lean", "credits MathlibExt.Foo.a, which the change removes")

    def test_private_copies_in_several_files_do_not_stand_for_a_removed_declaration(self) -> None:
        # The change takes the public `a` away and leaves private copies in two of its files and one of main's.
        copy = "namespace MathlibExt.Foo\n\nprivate theorem a : True := trivial\n\nend MathlibExt.Foo\n"
        base = self.repo.commit({"library/MathlibExt/Zoo.lean": copy})
        head = self.repo.commit({"library/MathlibExt/Bar.lean": copy, "library/MathlibExt/Foo.lean":
                                 BASE["library/MathlibExt/Foo.lean"].replace("theorem a", "private theorem a")})
        self.assertFound(self.check(head, base=base), "lean", "credits MathlibExt.Foo.a, which the change removes")

    def test_a_removed_declaration_relinked_passes(self) -> None:
        lines = rows_with(a_md=row("Algebra/a.md", af(3), "MathlibExt.Foo.a'"))
        head = self.repo.commit({"library/MathlibExt/Foo.lean": BASE["library/MathlibExt/Foo.lean"].replace("theorem a :",
                                                                                            "theorem a' :"),
                                 **self.links(lines)})
        self.assertEqual(self.errors(self.check(head), "lean"), [])

    def test_a_restated_declaration_whose_page_stays_is_a_warning(self) -> None:
        head = self.repo.commit({"library/MathlibExt/Foo.lean": BASE["library/MathlibExt/Foo.lean"].replace("1 = 1 := rfl",
                                                                                            "2 = 2 := rfl")})
        self.assertFound(self.check(head), "lean", "linked page not updated: it credits MathlibExt.Foo.g, whose "
                                                   "statement", "warning")
        # It says what CONTRIBUTING asks, before and after the rule on page fixes changes.
        self.assertFound(self.check(head), "lean", "; check that the page still states what the declaration states; "
                         "if not, fix it as docs/contributing/working.md's "
                         "\"Say how a pull request touches the graph\" says",
                         "warning")

    def test_a_removed_declaration_a_held_marker_or_a_duplicates_entry_names_is_an_error(self) -> None:
        lean = BASE["library/MathlibExt/Foo.lean"].replace("end MathlibExt.Foo\n", "/-- C. -/\ntheorem c : 3 = 3 := rfl\n\n"
                                                    "/-- D. -/\ntheorem d : 4 = 4 := rfl\n\nend MathlibExt.Foo\n")
        held = {"declaration": "MathlibExt.Foo.d", "reason": "false", "issue": 1}
        for own, said in (({"duplicates": ["MathlibExt.Foo.d"]}, "lists as a duplicate MathlibExt.Foo.d"),
                          ({"held": held}, "holds back MathlibExt.Foo.d")):
            with self.subTest(said=said):
                lines = rows_with(b_md=row("Algebra/b.md", af(4), "MathlibExt.Foo.c", **own))
                base = self.repo.commit({"library/MathlibExt/Foo.lean": lean,
                                         **self.links(lines)})
                head = self.repo.commit({"library/MathlibExt/Foo.lean": lean.replace("/-- D. -/\ntheorem d : 4 = 4 := rfl\n\n",
                                                                             "")})
                self.assertFound(self.check(head, base=base), "lean", f"{said}, which the change removes or renames "
                                 "(library/MathlibExt/Foo.lean): update or remove the")
                # Updated in the same pull request, it passes.
                lines = rows_with(b_md=row("Algebra/b.md", af(4), "MathlibExt.Foo.c"))
                head = self.repo.commit({**self.links(lines)})
                self.assertEqual(self.errors(self.check(head, base=base), "lean"), [])

    def test_a_lean_path_out_of_the_tree_is_an_error_and_never_written(self) -> None:
        # A crafted tree may name `library/MathlibExt/../../../evil.lean`, which Git refuses to check out.
        def git(*arguments: str, data: str | None = None) -> str:
            return subprocess.run(["git", "-C", str(self.repo.root), *arguments], input=data, check=True,
                                  capture_output=True, text=True).stdout.strip()

        blob = git("hash-object", "-w", "--stdin", data="theorem evil : True := trivial\n")
        evil = git("mktree", data=f"100644 blob {blob}\tevil.lean\n")
        up = git("mktree", data=f"040000 tree {evil}\t..\n")
        upper = git("mktree", data=f"040000 tree {up}\t..\n")
        crafted = git("mktree", data=git("ls-tree", f"{self.base}:library/MathlibExt") + f"\n040000 tree {upper}\t..\n")
        library = git("mktree", data="\n".join(line if not line.endswith("\tMathlibExt") else f"040000 tree {crafted}\tMathlibExt"
                                               for line in git("ls-tree", f"{self.base}:library").splitlines()) + "\n")
        top = "\n".join(line if not line.endswith("\tlibrary") else f"040000 tree {library}\tlibrary"
                        for line in git("ls-tree", self.base).splitlines())
        head = git("commit-tree", git("mktree", data=top + "\n"), "-p", self.base, "-m", "crafted")
        folder = self.tmp / "temporary"
        folder.mkdir()
        with patch.object(tempfile, "tempdir", str(folder)):
            findings = self.check(head)
        self.assertFound(findings, "paths", "library/MathlibExt/../../../evil.lean: has a `..`, `.` or empty part")
        self.assertEqual(sorted(path.name for path in folder.rglob("*")), [])
        self.assertEqual([path for path in self.tmp.rglob("evil.lean")], [])

    def test_a_wanted_statement_proved_as_it_was_stated_passes(self) -> None:
        base = self.repo.commit({"library/WantedExt/Foo.lean": "namespace MathlibExt.Foo\n\n/-- The group $g$. -/\n"
                                                       "theorem_wanted g : 1 = 1\n\nend MathlibExt.Foo\n",
                                 "library/MathlibExt/Foo.lean": "namespace MathlibExt.Foo\n\n/-- The statement $a$. -/\n"
                                                        "theorem a : True := trivial\n\nend MathlibExt.Foo\n"})
        head = self.repo.commit({"library/WantedExt/Foo.lean": None, "library/MathlibExt/Foo.lean": BASE["library/MathlibExt/Foo.lean"]
                                 .replace("theorem g :", "public theorem g\n    :")})
        self.assertEqual(self.check(head, base=base), [])
        # Proved as another statement, it is restated.
        head = self.repo.commit({"library/MathlibExt/Foo.lean": BASE["library/MathlibExt/Foo.lean"]
                                 .replace("theorem g : 1 = 1", "public theorem g\n    : 2 = 2")})
        self.assertFound(self.check(head, base=base), "lean", "credits MathlibExt.Foo.g, whose statement", "warning")

    def test_a_docstring_only_edit_of_a_hand_linked_declaration_passes(self) -> None:
        # A hand-linked page does not render the docstring: the shapes of #30530 and #30833, a credited declaration
        # proved under its name with its credit lines reworded.
        head = self.repo.commit({"library/MathlibExt/Foo.lean": BASE["library/MathlibExt/Foo.lean"].replace("$g$", "$g$, again")})
        self.assertEqual(self.warnings(self.check(head), "lean"), [])

    def test_a_docstring_only_edit_of_a_docstring_fed_declaration_is_a_warning(self) -> None:
        lines = rows_with(groups__g_md=row("Algebra/groups/g.md", af(6), "MathlibExt.Foo.g", **{"from": "docstring"}))
        base = self.repo.commit({**self.links(lines)})
        head = self.repo.commit({"library/MathlibExt/Foo.lean": BASE["library/MathlibExt/Foo.lean"].replace("$g$", "$g$, again")})
        self.assertFound(self.check(head, base=base), "lean", "linked page not updated: it credits MathlibExt.Foo.g, "
                                                              "whose docstring the change edits", "warning")

    def test_a_docstring_only_edit_of_a_row_the_change_feeds_from_the_docstring_is_a_warning(self) -> None:
        # Linked by hand at the base and fed from the docstring at the head, the page left as it was is what the
        # docstring renders from now on.
        lines = rows_with(groups__g_md=row("Algebra/groups/g.md", af(6), "MathlibExt.Foo.g", **{"from": "docstring"}))
        head = self.repo.commit({"library/MathlibExt/Foo.lean": BASE["library/MathlibExt/Foo.lean"].replace("$g$", "$g$, again"),
                                 **self.links(lines)})
        self.assertFound(self.check(head), "lean", "linked page not updated: it credits MathlibExt.Foo.g, whose "
                                                   "docstring the change edits", "warning")

    def test_a_statement_and_docstring_edit_of_a_hand_linked_declaration_is_a_warning(self) -> None:
        head = self.repo.commit({"library/MathlibExt/Foo.lean": BASE["library/MathlibExt/Foo.lean"].replace("$g$", "$g$, again")
                                 .replace("1 = 1 := rfl", "2 = 2 := rfl")})
        self.assertFound(self.check(head), "lean", "linked page not updated: it credits MathlibExt.Foo.g, whose "
                                                   "statement and docstring the change edits", "warning")

    def test_a_restated_declaration_whose_page_the_change_fixes_passes(self) -> None:
        head = self.repo.commit({"library/MathlibExt/Foo.lean": BASE["library/MathlibExt/Foo.lean"].replace("$g$", "$g$, again"),
                                 "graph/roadmap/Algebra/groups/g.md": "# G\n\nA group again, see [B](../b.md).\n"})
        self.assertEqual(self.warnings(self.check(head), "lean"), [])

    def defined(self) -> str:
        """A base whose b.md credits a definition of a proposition, and a new page s.md a structure."""
        lean = ("namespace MathlibExt.Foo\n\n/-- The statement $a$. -/\ntheorem a : True := trivial\n\n"
                "/-- The group $g$. -/\ntheorem g : 1 = 1 := rfl\n\n"
                "/-- The conjecture. -/\ndef conjecture : Prop := ∀ n : ℤ, ∃! p : ℕ, (p : ℤ) = n\n\n"
                "/-- A pair. -/\nstructure S where\n  x : ℕ\n  y : ℕ\n\nend MathlibExt.Foo\n")
        lines = rows_with(b_md=row("Algebra/b.md", af(4), "MathlibExt.Foo.conjecture")) + [
            row("Algebra/s.md", af(11), "MathlibExt.Foo.S")]
        return self.repo.commit({"library/MathlibExt/Foo.lean": lean, "graph/roadmap/Algebra/s.md": "# S\n",
                                 "graph/roadmap/Algebra/README.md": BASE["graph/roadmap/Algebra/README.md"]
                                 + "- [S](s.md)\n", **self.links(lines)})

    def test_a_restated_definition_s_value_is_a_warning(self) -> None:
        base = self.defined()
        lean = (self.repo.root / "library/MathlibExt/Foo.lean").read_text()
        head = self.repo.commit({"library/MathlibExt/Foo.lean": lean.replace("∃! p", "∃ p")})
        self.assertFound(self.check(head, base=base), "lean", "Algebra/b.md: linked page not updated: it credits "
                                                              "MathlibExt.Foo.conjecture, whose statement", "warning")

    def test_a_restated_structure_field_is_a_warning(self) -> None:
        base = self.defined()
        lean = (self.repo.root / "library/MathlibExt/Foo.lean").read_text()
        head = self.repo.commit({"library/MathlibExt/Foo.lean": lean.replace("  y : ℕ", "  y : ℤ")})
        self.assertFound(self.check(head, base=base), "lean", "Algebra/s.md: linked page not updated: it credits "
                                                              "MathlibExt.Foo.S, whose statement", "warning")

    def test_a_new_proof_of_a_theorem_passes(self) -> None:
        base = self.defined()
        lean = (self.repo.root / "library/MathlibExt/Foo.lean").read_text()
        head = self.repo.commit({"library/MathlibExt/Foo.lean": lean.replace("theorem a : True := trivial",
                                                                     "theorem a : True := by\n  trivial")})
        self.assertEqual(self.check(head, base=base), [])

    def restated(self, before: str, after: str, name: str, files: dict | None = None,
                 base_files: dict | None = None) -> list:
        """Findings of a change from a base whose b.md credits MathlibExt.Foo.<name>, declared in *before* (after the
        base's a and g), to a head whose Foo.lean declares *after* instead."""
        def foo(text: str) -> str:
            return BASE["library/MathlibExt/Foo.lean"].replace("end MathlibExt.Foo\n", text + "\nend MathlibExt.Foo\n")

        lines = rows_with(b_md=row("Algebra/b.md", af(4), f"MathlibExt.Foo.{name}"))
        base = self.repo.commit({"library/MathlibExt/Foo.lean": foo(before), **self.links(lines),
                                 **(base_files or {})})
        head = self.repo.commit({"library/MathlibExt/Foo.lean": foo(after), **(files or {})})
        return [f for f in self.check(head, base=base) if f.check == "lean"]

    def assertRestated(self, findings: list, name: str) -> None:
        self.assertEqual(len(findings), 1, [f.line() for f in findings])
        self.assertEqual(findings[0].level, "warning")
        self.assertIn(f"linked page not updated: it credits MathlibExt.Foo.{name}, whose statement the change edits",
                      findings[0].message)

    RELABEL = ("/-- A relabeled lattice. -/\n"
               "noncomputable def relabel (Λ : BravaisLattice) (P : Matrix (Fin 3) (Fin 3) ℤ)\n"
               "    (hP : IsUnit P.det) : BravaisLattice where\n"
               "  basisMatrix := Λ.basisMatrix * P.map (Int.cast : ℤ → ℝ)\n"
               "  det_ne_zero := by\n"
               "    rw [Matrix.det_mul, ← Int.cast_det]\n"
               "    refine mul_ne_zero Λ.det_ne_zero ?_\n"
               "    rcases Int.isUnit_iff.mp hP with h | h <;> simp [h]\n\n"
               "/-- The basis matrix of the relabeled lattice is `B * P`. -/\n"
               "lemma relabel_basisMatrix : True := trivial\n")

    def test_a_new_proof_of_a_field_passes(self) -> None:
        # The shape of #21809's relabel: a field's tactic proof golfed.
        after = self.RELABEL.replace("    refine mul_ne_zero Λ.det_ne_zero ?_\n"
                                     "    rcases Int.isUnit_iff.mp hP with h | h <;> simp [h]\n",
                                     "    exact mul_ne_zero Λ.det_ne_zero (Int.cast_ne_zero.mpr hP.ne_zero)\n")
        self.assertEqual(self.restated(self.RELABEL, after, "relabel"), [])
        # A field that is no proof, restated, still is a restatement.
        self.assertRestated(self.restated(self.RELABEL, self.RELABEL.replace("Λ.basisMatrix * P", "P * Λ.basisMatrix"),
                                          "relabel"), "relabel")

    def test_new_proofs_of_where_fields_pass(self) -> None:
        # The shape of #21795's diagUnit: `have` blocks dropped from the proofs of two fields.
        before = ("/-- The diagonal unit. -/\ndef diagUnit (g : GL n R) : GL (n ⊕ n) R where\n"
                  "  val := fromBlocks (↑g : Matrix n n R) 0 0 (↑(g⁻¹) : Matrix n n R)\n"
                  "  inv := fromBlocks (↑(g⁻¹) : Matrix n n R) 0 0 (↑g : Matrix n n R)\n"
                  "  val_inv := by\n"
                  "    have h1 : (↑g : Matrix n n R) * (↑(g⁻¹) : Matrix n n R) = 1 := by\n"
                  "      have := g.val_inv\n"
                  "      exact_mod_cast this\n"
                  "    rw [fromBlocks_multiply]\n"
                  "    simp [h1]\n"
                  "  inv_val := by\n"
                  "    rw [fromBlocks_multiply]\n"
                  "    simp\n\n"
                  "@[simp]\nlemma coe_diagUnit : True := trivial\n")
        after = before.replace("    have h1 : (↑g : Matrix n n R) * (↑(g⁻¹) : Matrix n n R) = 1 := by\n"
                               "      have := g.val_inv\n      exact_mod_cast this\n", "").replace("simp [h1]", "simp")
        self.assertEqual(self.restated(before, after, "diagUnit"), [])

    def test_a_new_proof_in_a_term_passes(self) -> None:
        # The shape of #21795's directLimitGenerator: a tactic proof in parentheses, an argument of the value.
        before = ("/-- A generator. -/\ndef gen : ℕ → ℕ → ℕ := Nat.rec (fun _ => 0)\n"
                  "    (by\n      intro i x\n      exact fun y => x y + i)\n")
        after = before.replace("(by\n      intro i x\n      exact fun y => x y + i)",
                               "(by\n      exact fun i x y => x y + i)")
        self.assertEqual(self.restated(before, after, "gen"), [])
        self.assertRestated(self.restated(before, after.replace("Nat.rec (fun _ => 0)", "Nat.rec (fun _ => 1)"),
                                          "gen"), "gen")

    def test_a_proof_argument_written_as_a_term_passes(self) -> None:
        # The shape of #21809's highTempSwitchMap: a tactic proof given as an argument, now a term.
        before = ("/-- A map. -/\nnoncomputable def switchMap (S : Finset V) : ↥(inputs S) → ↥(outputs S) :=\n"
                  "  fun p => ⟨switch S p.1 (by\n      have h := p.2\n      exact (Finset.mem_filter.mp h).2),\n"
                  "    switch_mem_outputs S p.1 p.2⟩\n")
        after = before.replace("(by\n      have h := p.2\n      exact (Finset.mem_filter.mp h).2)",
                               "(Finset.mem_filter.mp p.2).2")
        self.assertEqual(self.restated(before, after, "switchMap"), [])
        self.assertEqual(self.restated(after, before, "switchMap"), [])
        # Another argument than the proof's is a restatement.
        self.assertRestated(self.restated(before, after.replace("p.1 p.2⟩", "p.2 p.1⟩"), "switchMap"), "switchMap")

    def test_a_name_written_with_a_namespace_in_its_declaration_passes(self) -> None:
        # The shape of #21103: a wanted statement declared as `Sub.b`, proved as `b` in `namespace Sub`.
        lines = rows_with(b_md=row("Algebra/b.md", af(4), "MathlibExt.Foo.Sub.b"))
        wanted = "namespace MathlibExt.Foo\n\n/-- B. -/\npublic theorem_wanted Sub.b : 2 = 2\n\nend MathlibExt.Foo\n"
        base = self.repo.commit({"library/WantedExt/Foo.lean": wanted,
                                 **self.links(lines)})
        head = self.repo.commit({"library/WantedExt/Foo.lean": None, "library/MathlibExt/Sub.lean": "namespace MathlibExt.Foo.Sub\n\n"
                                 "/-- B. -/\npublic theorem b : 2 = 2 := rfl\n\nend MathlibExt.Foo.Sub\n"})
        self.assertEqual([f.line() for f in self.check(head, base=base) if f.check == "lean"], [])

    def test_a_new_termination_proof_passes(self) -> None:
        before = ("/-- A count. -/\ndef count : ℕ → ℕ\n  | 0 => 0\n  | n + 1 => count n\n"
                  "termination_by n => n\ndecreasing_by\n  simp_wf\n  omega\n")
        after = before.replace("termination_by n => n", "termination_by k => k").replace("  simp_wf\n  omega\n",
                                                                                          "  omega\n")
        self.assertEqual(self.restated(before, after, "count"), [])

    def test_a_value_a_tactic_builds_is_restated(self) -> None:
        # The shape of MaxSatRounding.satisfiedWeight: data a tactic block builds.
        before = ("/-- A weight. -/\nnoncomputable def weight (a : Fin n → Bool) : ℝ := by\n  classical\n"
                  "  exact ∑ j, if s a j then w j else 0\n")
        self.assertRestated(self.restated(before, before.replace("then w j", "then 2 * w j"), "weight"), "weight")
        before = "/-- Three. -/\ndef three : ℕ := by exact 3\n"
        self.assertRestated(self.restated(before, before.replace("exact 3", "exact 4"), "three"), "three")
        before = "/-- A successor. -/\nabbrev next : ℕ → ℕ := fun n => by exact n + 1\n"
        self.assertRestated(self.restated(before, before.replace("n + 1", "n + 2"), "next"), "next")

    def test_a_field_after_a_proof_in_braces_is_restated(self) -> None:
        before = "/-- An instance. -/\ndef s : S := { h := by simp\n    a := 1 }\n"
        self.assertRestated(self.restated(before, before.replace("a := 1", "a := 2"), "s"), "s")
        # A new proof of the field stays silent.
        self.assertEqual(self.restated(before, before.replace("by simp", "by\n      simp only []"), "s"), [])

    def test_a_projection_is_no_namespace(self) -> None:
        before = "/-- Positive. -/\ndef pos (x y : P) : Prop := 0 < x\n"
        self.assertRestated(self.restated(before, before.replace("0 < x", "0 < y.x"), "pos"), "pos")

    def test_a_notation_after_a_definition_is_none_of_it(self) -> None:
        for command in ('notation3 "𝔣" => one', 'notation2 "𝔣" => one', "unif_hint (x : ℕ) where", "grind_pattern one",
                        "run_elab pure ()", "run_meta pure ()", "compile_inductive% Foo"):
            with self.subTest(command=command):
                before = f"/-- One. -/\ndef one : ℕ := 1\n{command}\n"
                self.assertEqual(self.restated(before, before.replace(command, command + " -- edited\n  extra"),
                                               "one"), [])

    def test_a_blank_line_in_a_body_passes(self) -> None:
        before = "/-- A pair. -/\nstructure Pair where\n  x : ℕ\n  y : ℕ\n"
        self.assertEqual(self.restated(before, before.replace("  x : ℕ\n", "  x : ℕ\n\n"), "Pair"), [])

    def test_a_field_restated_after_a_blank_line_is_a_warning(self) -> None:
        before = "/-- A pair. -/\nstructure Pair where\n  x : ℕ\n\n  y : ℕ\n"
        self.assertRestated(self.restated(before, before.replace("  y : ℕ", "  y : ℤ"), "Pair"), "Pair")

    def test_a_restated_arm_at_column_0_is_a_warning(self) -> None:
        before = "/-- A step. -/\ndef step : ℕ → ℕ\n| 0 => 1\n| n + 1 => step n + 2\n"
        self.assertRestated(self.restated(before, before.replace("step n + 2", "step n + 3"), "step"), "step")

    def test_a_restated_where_helper_at_column_0_is_a_warning(self) -> None:
        before = ("/-- A total. -/\ndef total (n : ℕ) : ℕ := go n\nwhere\n  go : ℕ → ℕ\n  | 0 => 0\n"
                  "  | k + 1 => go k + 1\n")
        self.assertRestated(self.restated(before, before.replace("go k + 1", "go k + 2"), "total"), "total")

    def test_a_name_spelled_with_its_namespace_passes(self) -> None:
        # The shape of #21218's IsHTrivial: a name it used, now written with its namespace.
        before = "/-- Trivial. -/\ndef IsTrivial (S : Type) : Prop := ∀ s t : S, rel S s t ↔ s = t\n"
        self.assertEqual(self.restated(before, before.replace(" rel S", " MathlibExt.Foo.rel S"), "IsTrivial"), [])
        self.assertEqual(self.restated(before, before.replace(" rel S", " _root_.rel S"), "IsTrivial"), [])
        # Another name is a restatement.
        self.assertRestated(self.restated(before, before.replace(" rel S", " rel' S"), "IsTrivial"), "IsTrivial")

    def test_a_declaration_moved_behind_an_alias_states_what_it_names(self) -> None:
        # The shape of #21218's greensH: moved to another namespace, its old name kept as an alias.
        before = "/-- The relation. -/\ndef rel (S : Type) (s t : S) : Prop := s = t\n"
        alias = '@[deprecated (since := "2026-12-06")] alias rel := MathlibExt.Bar.rel\n'
        moved = ("namespace MathlibExt.Bar\n\n/-- The relation. -/\ndef rel (S : Type) (s t : S) : Prop := s = t\n\n"
                 "end MathlibExt.Bar\n")
        self.assertEqual(self.restated(before, alias, "rel", {"library/MathlibExt/Bar.lean": moved}), [])
        restated = self.restated(before, alias, "rel", {"library/MathlibExt/Bar.lean": moved.replace("s = t", "s ≠ t")})
        self.assertRestated(restated, "rel")
        # Its target in a file the change leaves as it was, wherever that file sorts among those that hold its name.
        others = {f"library/CSLibExt/File{number:03}.lean": "/-- `rel`. -/\ntheorem remark : True := trivial\n"
                  for number in range(250)}
        restated = moved.replace("s = t", "s ≠ t")
        self.assertEqual(self.restated(before, alias, "rel", base_files={"library/MathlibExt/Bar.lean": moved}), [])
        # A private copy in another file, which the alias does not see, changes nothing.
        others["library/MathlibExt/Zoo.lean"] = moved.replace("def rel", "private def rel")
        self.assertRestated(self.restated(before, alias, "rel",
                                          base_files={**others, "library/MathlibExt/Bar.lean": restated}), "rel")
        # Nor does a declaration below the alias that has a nearer name, with or without such a copy.
        near = "def Bar.rel (S : Type) (s t : S) : Prop := s ≠ t\n"
        copy = f"namespace MathlibExt.Foo\n\nprivate {near}\nend MathlibExt.Foo\n"
        for more in ({}, {"library/MathlibExt/Zoo.lean": copy}):
            with self.subTest(copies=len(more)):
                self.assertEqual(self.restated(before, alias.replace("MathlibExt.Bar.rel", "Bar.rel") + "\n" + near, "rel",
                                               base_files={"library/MathlibExt/Bar.lean": moved, **more}), [])

    def test_a_docstring_with_a_display_formula_on_its_own_lines_passes(self) -> None:
        # The generator sets the formula apart as a block of its own, so its page pairs every delimiter.
        head = self.repo.commit({"library/MathlibExt/Bar.lean": "/-- For every `δ > 0`,\n$$\\sum_p p^{-x} \\le \\delta$$\n"
                                                        "for all real `x > 1`. -/\ntheorem bound : True := trivial\n"})
        self.assertEqual(self.check(head), [])

    def test_a_docstring_with_a_spaced_span_is_a_warning(self) -> None:
        head = self.repo.commit({"library/MathlibExt/Bar.lean": "/-- For $M = $ `fitMax`, a bound. -/\n"
                                                        "theorem bound : True := trivial\n"})
        self.assertFound(self.check(head), "lean", "opens or closes on a space", "warning")


class Folders(Fixture):
    def test_an_unlisted_page_is_a_warning(self) -> None:
        lines = rows_with() + [row("Algebra/c.md", af(8))]
        head = self.repo.commit({"graph/roadmap/Algebra/c.md": "# C\n",
                                 **self.links(lines)})
        self.assertFound(self.check(head), "listing", "does not list it", "warning")

    def test_a_part_its_folder_page_links_by_a_heading_is_listed(self) -> None:
        # A folder split into parts lists each part by the heading the sync writes for it (sync_wiki.PART_HEADING), not
        # by an item; such a heading in a code block lists nothing.
        def listing(readme: str) -> list[str]:
            lines = rows_with() + [row("Algebra/part-01/README.md", af(8))]
            return self.warnings(self.check(self.repo.commit({
                "graph/roadmap/Algebra/part-01/README.md": "# Algebra, part 1 of 1\n",
                "graph/roadmap/Algebra/README.md": readme,
                **self.links(lines)})), "listing")

        base = BASE["graph/roadmap/Algebra/README.md"]
        self.assertEqual(listing(base + "\n## [Part 1 of 1](part-01/README.md)\n"), [])
        unlisted = listing(base + "\n```\n## [Part 1 of 1](part-01/README.md)\n```\n")
        self.assertEqual(len(unlisted), 1)
        self.assertIn("graph/roadmap/Algebra/README.md does not list it", unlisted[0])

    def add_folder(self, name: str, title: str) -> list:
        lines = rows_with() + [row(f"Algebra/{name}/README.md", af(8))]
        head = self.repo.commit({
            f"graph/roadmap/Algebra/{name}/README.md": f"# {title}\n",
            "graph/roadmap/Algebra/README.md": BASE["graph/roadmap/Algebra/README.md"]
            + f"- [T]({name}/README.md)\n",
            **self.links(lines)})
        return self.check(head)

    def test_a_new_folder_named_as_its_slug_but_for_the_cut_or_the_accents_is_a_warning(self) -> None:
        title = "Sums of squares and the representation numbers of quadratic forms"
        self.assertFound(self.add_folder(wiki.slugify(title, 1000), title), "folders",
                         "is its title's slug but for the cut at 48 characters", "warning")
        self.assertFound(self.add_folder("poincare-duality", "Poincaré duality"), "folders",
                         "is its title's slug but for the letters that are not ASCII", "warning")

    def test_a_new_folder_with_a_long_or_non_ascii_name_is_a_warning(self) -> None:
        findings = self.add_folder("théorie-" + "x" * 50, "Théorie")
        self.assertFound(findings, "folders", "not ASCII", "warning")
        self.assertFound(findings, "folders", "more than the 48", "warning")

    def test_a_folder_an_editor_named_apart_from_its_title_passes(self) -> None:
        self.assertEqual(self.warnings(self.add_folder("short-name", "A much longer title of the topic"), "folders"),
                         [])

    def test_a_folder_a_placement_names_passes_in_either_layout_of_the_taxonomy(self) -> None:
        title = "Sums of squares and the representation numbers of quadratic forms"
        name = wiki.slugify(title, 1000)
        placement = {"folder": name, "title": title, "to": "Algebra"}
        core = {"schema": fragments.TAXONOMY_SCHEMA}
        split = {"graph/taxonomy.json": json.dumps(core) + "\n",
                 "graph/taxonomy/MathlibExt/Foo.json": fragments.placement_bytes("MathlibExt/Foo", placement).decode()}
        combined = {"scripts/taxonomy.json": json.dumps({**core, "placements": {"MathlibExt/Foo": placement}}) + "\n"}
        for layout, files in (("fragments", split), ("legacy", {**dict.fromkeys(split), **combined})):
            with self.subTest(layout=layout):
                self.repo.commit(files)
                self.assertEqual(self.warnings(self.add_folder(name, title), "folders"), [])

    def test_a_card_whose_statements_miss_a_page_is_a_warning(self) -> None:
        card = {"kind": "concept", "main_article_id": af(6), "importance": "key", "level": "graduate"}
        lines = rows_with(groups__README_md=row("Algebra/groups/README.md", af(5), card=card))
        head = self.repo.commit({
            "graph/roadmap/Algebra/groups/README.md": "# Groups\n\nA group.\n\n## Idea\n\nWhy.\n\n"
                                                          "## Statements\n\n",
            **self.links(lines)})
        self.assertEqual(self.warnings(self.check(head), "cards"), [
            "warning: graph/roadmap/Algebra/groups/README.md: the card's `## Statements` does not list g.md "
            "[cards]"])

    def test_a_card_statement_whose_label_holds_an_escaped_bracket_is_listed(self) -> None:
        # As the sync reads a folder item (OWN_ITEM): an escaped "\\]" ends no link's text.
        card = {"kind": "concept", "main_article_id": af(6), "importance": "key", "level": "graduate"}
        lines = rows_with(groups__README_md=row("Algebra/groups/README.md", af(5), card=card))
        head = self.repo.commit({
            "graph/roadmap/Algebra/groups/README.md": "# Groups\n\nA group.\n\n## Idea\n\nWhy.\n\n"
                                                          "## Statements\n\n- [On \\[a, b\\]](g.md)\n",
            **self.links(lines)})
        self.assertEqual(self.warnings(self.check(head), "cards"), [])

    def test_a_card_statement_whose_label_holds_matched_brackets_is_listed(self) -> None:
        # As the sync reads a folder item (ITEM_LABEL): brackets written in matched pairs are the link's text.
        card = {"kind": "concept", "main_article_id": af(6), "importance": "key", "level": "graduate"}
        lines = rows_with(groups__README_md=row("Algebra/groups/README.md", af(5), card=card))
        head = self.repo.commit({
            "graph/roadmap/Algebra/groups/README.md": "# Groups\n\nA group.\n\n## Idea\n\nWhy.\n\n"
                                                          "## Statements\n\n- [The modulus on [-1, 1]](g.md)\n",
            **self.links(lines)})
        self.assertEqual(self.warnings(self.check(head), "cards"), [])

    def test_a_card_statement_whose_label_holds_a_bracket_in_a_formula_is_listed(self) -> None:
        # The check reads each item as the sync does (sync_wiki.masked_item): "]" in "$(0,1]$" ends no link's text.
        card = {"kind": "concept", "main_article_id": af(6), "importance": "key", "level": "graduate"}
        lines = rows_with(groups__README_md=row("Algebra/groups/README.md", af(5), card=card))
        head = self.repo.commit({
            "graph/roadmap/Algebra/groups/README.md": "# Groups\n\nA group.\n\n## Idea\n\nWhy.\n\n"
                                                          "## Statements\n\n- [On $(0,1]$ and `[1]`](g.md)\n",
            **self.links(lines)})
        self.assertEqual(self.warnings(self.check(head), "cards"), [])


class CardsAgainstTheBase(Fixture):
    def test_a_card_warning_the_base_had_is_left_out(self) -> None:
        card = {"kind": "concept", "main_article_id": af(6), "importance": "key", "level": "graduate"}
        lines = rows_with(groups__README_md=row("Algebra/groups/README.md", af(5), card=card))
        readme = "# Groups\n\nA group.\n\n## Idea\n\nWhy.\n\n## Statements\n\n"
        base = self.repo.commit({"graph/roadmap/Algebra/groups/README.md": readme,
                                 **self.links(lines)})
        # The change edits the card's page: the card is touched, and its warning is the base's.
        head = self.repo.commit({"graph/roadmap/Algebra/groups/g.md": "# G\n\nA group, see [B](../b.md). More.\n"})
        self.assertEqual(self.warnings(self.check(head, base=base), "cards"), [])
        # A warning the change brings is said.
        head = self.repo.commit({"graph/roadmap/Algebra/groups/README.md": readme + "## Depends on\n\nB.\n"})
        self.assertEqual(self.warnings(self.check(head, base=base), "cards"), [
            "warning: graph/roadmap/Algebra/groups/README.md: the card has a `## Depends on` section, which a "
            "card never carries [cards]"])


class CardItems(Fixture):
    card = {"kind": "concept", "main_article_id": af(6), "importance": "key", "level": "graduate"}

    def card_base(self, readme: str, **files) -> str:
        lines = rows_with(groups__README_md=row("Algebra/groups/README.md", af(5), card=self.card))
        lines += [row(page.removeprefix("graph/roadmap/"), af(20 + number))
                  for number, page in enumerate(sorted(files))]
        return self.repo.commit({"graph/roadmap/Algebra/groups/README.md": readme,
                                 **self.links(lines), **files})

    def add(self, *pages: str) -> str:
        lines = [row(page.removeprefix("graph/roadmap/"), af(40 + number)) for number, page in enumerate(pages)]
        return self.repo.commit({**{page: "# New\n" for page in pages}, **fragment_files(lines)})

    def test_a_page_the_statements_miss_beside_one_the_base_missed_is_said(self) -> None:
        # The base's card already leaves g.md out of its statements; the change adds h.md, left out too.
        base = self.card_base("# Groups\n\nA group.\n\n## Statements\n\n")
        head = self.add("graph/roadmap/Algebra/groups/h.md")
        self.assertEqual(self.warnings(self.check(head, base=base), "cards"), [
            "warning: graph/roadmap/Algebra/groups/README.md: the card's `## Statements` does not list h.md "
            "[cards]"])

    def test_a_folder_in_a_card_beside_one_the_base_had_is_said(self) -> None:
        readme = "# Groups\n\nA group.\n\n## Statements\n\n- [G](g.md)\n"
        base = self.card_base(readme, **{"graph/roadmap/Algebra/groups/a/x.md": "# X\n"})
        head = self.add("graph/roadmap/Algebra/groups/b/y.md")
        self.assertEqual(self.warnings(self.check(head, base=base), "cards"), [
            "warning: graph/roadmap/Algebra/groups/README.md: the card holds the folder "
            "graph/roadmap/Algebra/groups/b; a card holds only statement pages [cards]"])

    def test_a_page_listed_twice_or_listed_but_not_there_is_said(self) -> None:
        readme = "# Groups\n\nA group.\n\n## Statements\n\n- [G](g.md)\n"
        base = self.card_base(readme)
        head = self.repo.commit({"graph/roadmap/Algebra/groups/README.md": readme
                                 + "- [G](g.md)\n- [Z](z.md)\n"})
        self.assertEqual(self.warnings(self.check(head, base=base), "cards"), [
            "warning: graph/roadmap/Algebra/groups/README.md: the card's `## Statements` lists g.md 2 times "
            "[cards]",
            "warning: graph/roadmap/Algebra/groups/README.md: the card's `## Statements` lists 'z.md', which is "
            "no statement page of the card [cards]"])


class Command(Fixture):
    def run_main(self, *arguments: str) -> tuple[int, str]:
        out = io.StringIO()
        with patch.object(wiki, "ROOT", self.repo.root), patch.object(check_pages, "ROOT", self.repo.root), \
                redirect_stdout(out):
            status = check_pages.main(list(arguments))
        return status, out.getvalue()

    def test_a_row_that_starts_as_the_sync_writes_one_but_is_broken_is_a_finding(self) -> None:
        broken = row("Algebra/b.md", af(4))[:-1] + ', "x": }'
        head = self.repo.commit({link(af(4)): fragment(broken),
                                 "graph/roadmap/Algebra/b.md": "# B\n\nEdited.\n\n## A section\n"})
        status, out = self.run_main("--base", self.base, "--head", head)
        self.assertEqual(status, 1, out)
        self.assertIn(f"{link(af(4))}: holds no JSON object", out)
        self.assertNotIn("could not run", out)

    def test_a_declaration_with_an_escape_json_lacks_is_a_finding(self) -> None:
        bad = row("Algebra/b.md", af(4), "MathlibExt.Foo.a").replace('"MathlibExt.Foo.a"', '"MathlibExt.Foo.\\q"')
        head = self.repo.commit({link(af(4)): fragment(bad),
                                 "library/MathlibExt/Foo.lean": "namespace MathlibExt.Foo\n\n/-- The group $g$. -/\n"
                                                        "theorem g : 1 = 1 := rfl\n\nend MathlibExt.Foo\n"})
        status, out = self.run_main("--base", self.base, "--head", head)
        self.assertEqual(status, 1, out)
        self.assertIn(f"{link(af(4))}: holds no JSON object", out)
        self.assertIn("credits MathlibExt.Foo.a, which the change removes or renames", out)
        self.assertNotIn("could not run", out)

    def partial(self) -> tuple[str, Path, str]:
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nEdited.\n\n## A section\n"})
        self.repo.git("config", "uploadpack.allowFilter", "true")
        clone = self.tmp / "partial"
        subprocess.run(["git", "clone", "-q", "--no-checkout", "--filter=blob:none", f"file://{self.repo.root}",
                        str(clone)], check=True, capture_output=True)
        return head, clone, f"{head}:graph/roadmap/Algebra/b.md"

    def lacks(self, clone: Path, blob: str) -> bool:
        return subprocess.run(["git", "-C", str(clone), "cat-file", "-e", blob], capture_output=True,
                              env=dict(os.environ, GIT_NO_LAZY_FETCH="1")).returncode != 0

    def test_a_partial_clone_is_refused_before_any_read_whatever_git_s_version(self) -> None:
        # A git older than 2.44 ignores GIT_NO_LAZY_FETCH and has no --no-lazy-fetch: with neither, a read would
        # fetch the blob it lacks.
        head, clone, blob = self.partial()
        self.assertTrue(self.lacks(clone, blob))
        out, err = io.StringIO(), io.StringIO()
        with patch.object(check_pages, "NO_LAZY_FETCH", {}), patch.object(check_pages, "lazy_guard", lambda: ()), \
                patch.dict(os.environ, {}), patch.object(wiki, "ROOT", clone), \
                patch.object(check_pages, "ROOT", clone), redirect_stdout(out), patch("sys.stderr", err):
            os.environ.pop("GIT_NO_LAZY_FETCH", None)
            status = check_pages.main(["--base", self.base, "--head", head])
        self.assertEqual(status, 2, out.getvalue() + err.getvalue())
        self.assertIn("needs a clone that has the blobs of both commits (not a partial clone): this clone is a "
                      "partial one (remote.origin.promisor is set)", err.getvalue())
        self.assertTrue(self.lacks(clone, blob))

    def test_a_blob_git_grep_cannot_read_stops_the_check(self) -> None:
        # `git grep` says it cannot read a blob and still exits 0, on a partial result.
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nPlain text, edited.\n"})
        oid = self.repo.git("rev-parse", f"{head}:graph/roadmap/Algebra/b.md").strip()
        (self.repo.root / ".git" / "objects" / oid[:2] / oid[2:]).unlink()
        with self.assertRaises(check_pages.GitError) as raised:
            check_pages.Git(self.repo.root).grep(head, ["Plain"], "graph")
        self.assertIn("needs a clone that has the blobs of both commits", str(raised.exception))
        self.assertIn("unable to read", str(raised.exception))

    def test_a_partial_clone_is_refused_and_nothing_is_fetched(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nEdited.\n\n## A section\n"})
        self.repo.git("config", "uploadpack.allowFilter", "true")
        clone = self.tmp / "partial"
        subprocess.run(["git", "clone", "-q", "--no-checkout", "--filter=blob:none", f"file://{self.repo.root}",
                        str(clone)], check=True, capture_output=True)
        page = f"{head}:graph/roadmap/Algebra/b.md"
        quiet = dict(os.environ, GIT_NO_LAZY_FETCH="1")
        self.assertNotEqual(subprocess.run(["git", "-C", str(clone), "cat-file", "-e", page], env=quiet,
                                           capture_output=True).returncode, 0)
        out, err = io.StringIO(), io.StringIO()
        started = time.monotonic()
        with patch.object(wiki, "ROOT", clone), patch.object(check_pages, "ROOT", clone), redirect_stdout(out), \
                patch("sys.stderr", err):
            status = check_pages.main(["--base", self.base, "--head", head])
        self.assertEqual(status, 2, out.getvalue() + err.getvalue())
        self.assertLess(time.monotonic() - started, 30)
        self.assertIn("needs a clone that has the blobs of both commits", out.getvalue() + err.getvalue())
        # Nothing was fetched: the page's blob is still missing, and the environment is as it was.
        self.assertNotEqual(subprocess.run(["git", "-C", str(clone), "cat-file", "-e", page], env=quiet,
                                           capture_output=True).returncode, 0)
        self.assertEqual(os.environ.get("GIT_NO_LAZY_FETCH"), None)

    def test_errors_exit_1_and_the_report_holds_them(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nSee [C](c.md).\n"})
        report = self.tmp / "report.json"
        status, out = self.run_main("--base", self.base, "--head", head, "--report", str(report))
        self.assertEqual(status, 1)
        data = json.loads(report.read_text())
        self.assertEqual(data["schema"], "atlas-check-pages/v1")
        self.assertEqual((data["base"], data["head"]), (self.base, head))
        self.assertTrue(data["errors"] and data["error_count"] == len(data["errors"]))
        self.assertIn("pages", out.splitlines()[-1])

    def test_a_clean_change_exits_0(self) -> None:
        head = self.repo.commit({"README.md": "x\n"})
        self.assertEqual(self.run_main("--base", self.base, "--head", head)[0], 0)

    def test_a_revision_git_cannot_read_exits_2(self) -> None:
        with redirect_stdout(io.StringIO()), patch("sys.stderr", new_callable=io.StringIO):
            self.assertEqual(self.run_main("--base", "no-such-revision")[0], 2)

    def test_files_keeps_only_the_paths_listed(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nSee [C](c.md).\n",
                                 "graph/roadmap/Algebra/a.md": "# A\n\nSee [D](d.md).\n"})
        findings = self.check(head, files={"graph/roadmap/Algebra/a.md"})
        self.assertTrue(self.errors(findings, "links"))
        self.assertTrue(all("Algebra/a.md" in line for line in self.errors(findings)), findings)

    def test_files_keeps_the_rows_and_moves_of_the_pages_listed(self) -> None:
        # A page and a row of each of two pages deleted without a ledger row: --files keeps the findings of the one
        # listed, from the links file and the move check it does not list.
        lines = [line for line in rows_with() if "Algebra/b.md" not in line and "groups/g.md" not in line]
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": None, "graph/roadmap/Algebra/groups/g.md": None,
                                 "graph/roadmap/Algebra/README.md": "# Algebra\n\n- [A](a.md)\n- [Groups]"
                                                                        "(groups/README.md)\n",
                                 "graph/roadmap/Algebra/groups/README.md": "# Groups\n",
                                 "graph/roadmap/Algebra/a.md": "# A\n",
                                 **self.links(lines)})
        everything = self.errors(self.check(head))
        self.assertTrue(any("Algebra/b" in line for line in everything) and any("groups/g" in line
                                                                                for line in everything))
        listed = self.errors(self.check(head, files={"graph/roadmap/Algebra/b.md"}))
        self.assertTrue(any("[rows]" in line for line in listed) and any("[cards]" in line for line in listed), listed)
        self.assertFalse(any("groups/g" in line for line in listed), listed)

    def test_files_outside_the_repository_are_refused(self) -> None:
        for value in ("/etc/passwd", "../x", "a/../../x"):
            with self.subTest(value=value), self.assertRaises(ValueError):
                check_pages.repository_paths([value])
        with patch("sys.stderr", new_callable=io.StringIO), self.assertRaises(SystemExit) as stopped:
            self.run_main("--base", self.base, "--files", "../x")
        self.assertEqual(stopped.exception.code, 2)

    def run_strict(self, *arguments: str) -> tuple[int, str]:
        """main with an output that refuses what UTF-8 cannot write, as a terminal or a log may."""
        raw = io.BytesIO()
        out = io.TextIOWrapper(raw, encoding="utf-8", errors="strict", newline="\n")
        with patch.object(wiki, "ROOT", self.repo.root), patch.object(check_pages, "ROOT", self.repo.root), \
                patch("sys.stdout", out):
            status = check_pages.main(list(arguments))
            out.flush()
        return status, raw.getvalue().decode("utf-8")

    def test_a_name_or_a_row_that_is_no_utf8_is_printed_escaped(self) -> None:
        bad = os.fsdecode(b"bad\xff.md")
        head = self.repo.commit({f"graph/roadmap/Algebra/{bad}": "# Bad\n\nSee [C](c.md).\n"})
        garbage = self.repo.root / link(af(13))
        garbage.parent.mkdir(parents=True, exist_ok=True)
        garbage.write_bytes(b"\xff\xfe\x00garbage\n")
        head = self.repo.commit({})
        report = self.tmp / "report.json"
        status, out = self.run_strict("--base", self.base, "--head", head, "--report", str(report))
        self.assertEqual(status, 1)
        self.assertIn("bad\\udcff.md", out)
        self.assertIn("\\x00garbage", out)
        data = json.loads(report.read_text(encoding="utf-8"))
        self.assertTrue(any("\\udcff" in finding["path"] for finding in data["errors"]))

    def test_a_name_with_a_line_feed_cannot_start_a_line(self) -> None:
        evil = "evil\n::error title=x::pwned\n.md"
        head = self.repo.commit({f"graph/roadmap/Algebra/{evil}": "# Evil\n\nSee [C](c.md).\n"})
        status, out = self.run_strict("--base", self.base, "--head", head)
        self.assertEqual(status, 1)
        self.assertIn("evil\\n::error", out)
        self.assertFalse([line for line in out.splitlines() if line.startswith("::")], out)

    def test_a_step_that_fails_exits_2(self) -> None:
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": "# B\n\nEdited.\n\n## A section\n"})
        def fail(check) -> None:
            raise RuntimeError("boom")

        fail.__name__ = "check_links"
        with patch.object(check_pages.Check, "check_links", fail):
            status, out = self.run_strict("--base", self.base, "--head", head)
        self.assertEqual(status, 2)
        self.assertIn("check_links could not run: RuntimeError", out)
        with patch.object(check_pages.Check, "__init__", side_effect=KeyError("boom")), \
                patch("sys.stderr", new_callable=io.StringIO) as err:
            status, _ = self.run_strict("--base", self.base, "--head", head)
        self.assertEqual(status, 2)
        self.assertIn("the check cannot run: KeyError", err.getvalue())

    def test_the_output_is_bounded(self) -> None:
        page = "# B\n\n" + "".join(f"See [p{n}](p{n}.md).\n\n" for n in range(150))
        head = self.repo.commit({"graph/roadmap/Algebra/b.md": page})
        status, out = self.run_main("--base", self.base, "--head", head)
        self.assertEqual(status, 1)
        lines = out.splitlines()
        self.assertEqual(sum(line.startswith(("error:", "warning:")) for line in lines), check_pages.SHOWN)
        self.assertTrue(any(line.startswith("... and ") for line in lines))


class ManyRows(Fixture):
    """The cutover changes some 290,000 files at once, one a row: no git command the check runs takes the paths a change
    changes on its command line, which Linux bounds (2 MiB of arguments and environment)."""

    def test_no_git_command_takes_the_paths_the_change_changes(self) -> None:
        lines = [row(f"Algebra/p{number}.md", af(100 + number)) for number in range(2_000)]
        legacy = self.repo.commit({**TO_LEGACY, "graph/links/Algebra.jsonl": "\n".join(ALGEBRA + lines) + "\n"})
        split = self.repo.commit({**TO_FRAGMENTS, **fragment_files(lines)})
        commands, run = [], subprocess.run

        def spy(argv, *arguments, **options):
            commands.append(sum(len(os.fsencode(str(part))) + 1 for part in argv))
            return run(argv, *arguments, **options)

        with patch.object(subprocess, "run", spy):
            check = self.checked(split, legacy)
        self.assertEqual(len(check.scope.links), 2_008)
        self.assertEqual((check.findings, check.changed_rows()), ([], ([], [])))
        # The paths of the change take some 90,000 bytes.
        self.assertLess(max(commands), 2_000)


class ManyPaths(unittest.TestCase):
    """A change of tens of thousands of files, as a move of the libraries is, does not fit one git command line (Linux
    takes 2 MiB of arguments and environment): the paths go to several commands, with the result one command gives."""

    # Names whose order shows git's: a file before a folder of a longer name, a folder before a name with a byte above
    # "/", a folder before a file whose name extends it, and a name that is not ASCII.
    NAMES = ("a-b.lean", "a.b/y.lean", "a/x.lean", "a0.lean", "ab/z.lean", "abc", "é/x.lean", "MathlibExt/A.lean")
    # Exclusions in each form, and the names they leave.
    EXCLUSIONS = (":(exclude)a/x.lean", ":!abc", ":^é/x.lean", ":(top,exclude)a0.lean")
    KEPT = {"a-b.lean", "a.b/y.lean", "ab/z.lean", "MathlibExt/A.lean"}

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="check-pages-test-"))
        self.addCleanup(shutil.rmtree, self.tmp)
        self.repo = Repository(self.tmp)
        self.head = self.repo.commit({name: f"text {index}\n" for index, name in enumerate(self.NAMES)})
        self.git = check_pages.Git(self.repo.root)
        # More than 60,000 paths, about 4 MB: none of them is in the commit but the fixture's, spread among them.
        self.paths = [f"MathlibExt/Generated/Deeply/Nested/Folder/Module{index:06d}.lean" for index in range(65_000)]
        for at, name in enumerate(reversed(self.NAMES)):
            self.paths.insert(at * 7_000, name)

    def listed(self) -> dict[str, tuple[str, str, str]]:
        """The whole tree, as one command lists it."""
        found = {}
        for record in self.repo.git("ls-tree", "-r", "-z", "--full-tree", self.head).split("\0"):
            if record:
                meta, _, path = record.partition("\t")
                found[path] = tuple(meta.split(" "))
        return found

    def bounded(self, read):
        """What *read* returns, checking that each git command it runs takes at most PATH_BYTES bytes of paths (or one
        path); and how many commands it ran."""
        commands = []
        run = check_pages.Git.run

        def spy(git, *arguments, **options):
            paths = arguments[arguments.index("--") + 1:] if "--" in arguments else ()
            commands.append(paths)
            return run(git, *arguments, **options)

        with patch.object(check_pages.Git, "run", spy):
            result = read()
        for paths in commands:
            self.assertTrue(len(paths) <= 1 or sum(len(os.fsencode(path)) + 1 for path in paths)
                            <= check_pages.PATH_BYTES, f"{len(paths)} paths in one command")
        return result, len(commands)

    def test_more_paths_than_one_command_line_takes(self) -> None:
        found, commands = self.bounded(lambda: self.git.tree(self.head, *self.paths))
        self.assertEqual(list(found.items()), list(self.listed().items()))
        self.assertGreater(commands, 30)
        self.assertEqual(self.bounded(lambda: self.git.grep(self.head, ["text"], *self.paths))[0], set(self.NAMES))
        self.assertEqual(self.git.grep(self.head, ["text 7"], *self.paths), {"MathlibExt/A.lean"})
        runs = check_pages.batched(tuple(self.paths))
        self.assertEqual([path for run in runs for path in run], self.paths)

    def test_the_result_is_one_command_s_however_the_paths_are_cut(self) -> None:
        whole = list(self.git.tree(self.head, *self.NAMES).items())
        self.assertEqual(whole, list(self.listed().items()))
        self.assertEqual([path for path, _ in whole], ["MathlibExt/A.lean", "a-b.lean", "a.b/y.lean", "a/x.lean",
                                                       "a0.lean", "ab/z.lean", "abc", "é/x.lean"])
        folders = ("ab", "ab/z.lean", "a", "a/x.lean")
        some = list(self.git.tree(self.head, *folders).items())
        self.assertEqual([path for path, _ in some], ["a/x.lean", "ab/z.lean"])
        for limit in (1, 20, 40):
            with self.subTest(limit=limit), patch.object(check_pages, "PATH_BYTES", limit):
                self.assertGreater(len(check_pages.batched(self.NAMES)), 2)
                self.assertEqual(list(self.bounded(lambda: self.git.tree(self.head, *reversed(self.NAMES)))[0].items()),
                                 whole)
                self.assertEqual(list(self.bounded(lambda: self.git.tree(self.head, *folders))[0].items()), some)
                self.assertEqual(self.bounded(lambda: self.git.grep(self.head, ["text"], *self.NAMES))[0],
                                 set(self.NAMES))
        self.assertEqual(check_pages.batched(()), [()])
        self.assertEqual(list(self.git.tree(self.head).items()), whole)
        self.assertEqual(self.git.grep(self.head, ["text"]), set(self.NAMES))

    def test_pathspec_magic_goes_to_one_command_or_is_refused(self) -> None:
        # Git applies an exclusion to all of a command's pathspecs: paths with magic that fit one command go to git as
        # they are; paths with magic that take several commands stop the check rather than give a wrong result.
        mixed = (*self.NAMES[:2], self.EXCLUSIONS[0], *self.NAMES[2:5], *self.EXCLUSIONS[1:], *self.NAMES[5:])
        self.assertEqual(self.bounded(lambda: self.git.grep(self.head, ["text"], *mixed)), (self.KEPT, 1))
        self.assertEqual(self.bounded(lambda: self.git.grep(self.head, ["text"], *self.EXCLUSIONS)), (self.KEPT, 1))
        many = [f":(exclude)MathlibExt/Generated/Deeply/Nested/Folder/Module{index:06d}.lean"
                for index in range(52_001)]
        reads = [lambda: self.git.grep(self.head, ["text"], *many),
                 lambda: self.git.grep(self.head, ["text"], *self.paths[:30_000], *many, *self.paths[30_000:]),
                 lambda: self.git.tree(self.head, ":(top)a/x.lean", *self.paths)]
        for at, read in enumerate(reads):
            with self.subTest(read=at), self.assertRaises(check_pages.GitError) as raised:
                self.bounded(read)
            self.assertIn("pathspec magic", str(raised.exception))
        with patch.object(check_pages, "PATH_BYTES", 20), self.assertRaises(check_pages.GitError):
            self.git.grep(self.head, ["text"], *mixed)

    def test_magic_that_excludes_nothing_is_refused_too_when_it_takes_several_commands(self) -> None:
        # An attribute whose value holds an escaped comma, and a name that git reads literally under
        # GIT_LITERAL_PATHSPECS: neither excludes; each goes to git whole in one command, or stops the check in several.
        head = self.repo.commit({".gitattributes": "other kind=tag,exclude\n", "other": "text\n",
                                 ":!literal": "text\n"})
        for pathspec, env, found in ((r":(attr:kind=tag\,exclude)other", {}, "other"),
                                     (":!literal", {"GIT_LITERAL_PATHSPECS": "1"}, ":!literal")):
            with self.subTest(pathspec=pathspec), patch.dict(os.environ, env):
                self.assertEqual(self.git.grep(head, ["text"], pathspec, "a-b.lean"), {found, "a-b.lean"})
                with patch.object(check_pages, "PATH_BYTES", 10), self.assertRaises(check_pages.GitError):
                    self.git.grep(head, ["text"], pathspec, "a-b.lean")


if __name__ == "__main__":
    unittest.main()
