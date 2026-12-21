#!/usr/bin/env python3
"""scripts/graph/check_mathgraph_map.py: every line of the mathgraph import map is as the importer wrote it, and on a
pull request the map only grows, each line appended since the base recording a page the change adds. These are the
tests of the retired importer's --check-map, on pages and lines written as an import wrote them."""

from __future__ import annotations

import hashlib
import io
import json
import shutil
import subprocess
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

from scripts.graph import check_mathgraph_map as checker
from scripts.graph import fragments
from scripts.graph import generate_wiki as wiki
from scripts.graph import sync_wiki as sync

REVISION = "0123456789abcdef0123456789abcdef01234567"
MATHLIB_REV = "56a005855ea17e0b0958f73ec801ae140b0a1679"
SOURCE = "A. Author, *A Book on Groups*, Example Press, 2000."
NO_EDGES = hashlib.sha256(b"[]").hexdigest()  # edges_sha256 of a result with no outgoing edge
GROUPS = ("# Groups\n\nGroups and their actions.\n\n- [Cosets](cosets.md)\n- [Lagrange's theorem](lagrange.md)\n")
COSETS = "The left cosets of a subgroup partition the group."
LAGRANGE = "The order of a subgroup of a finite group divides the order of the group."
# Each page of the wiki, below graph/roadmap, with what its annotation holds besides its subject and its id,
# `af_` and its position in 24 hex digits.
PAGES = {
    "README.md": ("# ATLAS roadmap\n\n## Algebra & Number Theory\n\n- [Algebra](Algebra/README.md)\n", {}),
    "Algebra/README.md": ("# Algebra\n\nAlgebra studies operations.\n\n- [Groups](groups/README.md)\n", {}),
    "Algebra/groups/README.md": (GROUPS, {}),
    "Algebra/groups/cosets.md": (f"# Cosets\n\n{COSETS}\n",
                                 {"object": [{"location": {"declaration": "QuotientGroup.leftRel"}}]}),
    "Algebra/groups/lagrange.md": (f"# Lagrange's theorem\n\n{LAGRANGE}\n\n## Depends on\n\n- [Cosets](cosets.md)\n",
                                   {}),
}


def digest(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def seed(key: str) -> dict:
    return {"source": "mathgraph", "node": checker.mathgraph_id(key), "revision": REVISION}


def missing(key: str, kind: str = "statement", reason: str = "under-review") -> dict:
    return {"key": key, "kind": kind, "reason": reason}


def map_row(key: str, page: str | None = None, **fields) -> dict:
    """A line of the map for the result *key*, as the importer wrote one: its page *page*, by default the page of
    that name in the groups field."""
    row = {"key": key, "node": checker.mathgraph_id(key), "revision": REVISION,
           "page": page or f"graph/roadmap/Algebra/groups/{key}.md",
           **{name: digest(f"{name} of {key}") for name in checker.MAP_FIELDS if name.endswith("_sha256")},
           "pending": [missing("p-group")]}
    row.update(fields)
    return row


class Fixture(unittest.TestCase):
    """A small wiki the module's paths point into: a subject with a field folder, which holds a page crediting a
    declaration of this project and another page; the map's helpers: writing it, checking it, recording a page as an
    import wrote it, and committing the fixture as a base."""

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, self.tmp)
        vault = self.tmp / "graph"
        for one in (patch.object(wiki, "ROOT", self.tmp), patch.object(wiki, "VAULT", vault),
                    patch.object(wiki, "ROADMAP", vault / "roadmap"),
                    patch.object(wiki, "TAXONOMY", vault / "taxonomy.json"),
                    patch.object(wiki, "PLACEMENTS", vault / "taxonomy"),
                    patch.object(sync, "LINKS", vault / "links"),
                    patch.object(checker, "MAP", self.tmp / "scripts" / "mathgraph-map.jsonl")):
            one.start()
            self.addCleanup(one.stop)
        self.write("graph/links/_defaults.json", json.dumps(sync.DEFAULTS) + "\n")
        for number, (path, (text, fields)) in enumerate(PAGES.items()):
            self.write(f"graph/roadmap/{path}", text)
            self.annotate(path, id=f"af_{number:024x}", **fields)

    def write(self, relative: str, text: str) -> Path:
        path = self.tmp / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def annotate(self, path: str, **fields) -> None:
        """The row of the page *path*, with *fields*, written as its own file."""
        self.rewrite({"subject": [{"type": "generic", "uri": f"../roadmap/{path}"}], **fields})

    def rewrite(self, *rows: dict) -> None:
        """Each of *rows* written as its own file, in place of the row of its article id
        (sync_wiki.write_annotations)."""
        sync.write_annotations({sync.row_file(row["id"]): [row] for row in rows})

    def write_rows(self, rows: list[dict]) -> None:
        """The wiki's rows replaced by *rows*."""
        for folder in sync.LINKS.iterdir():
            if folder.is_dir():
                shutil.rmtree(folder)
        self.rewrite(*rows)

    def imported(self, key: str, sketch: str | None = None, pending: list | None = None,
                 mathlib: dict | None = None, folder: str = "graph") -> dict:
        """A result recorded as an import wrote it: its page in the groups field, with its statement, its sketch,
        under `## Expansion` what its pending prerequisites leave missing, and its source; its annotation, with the id
        its seed gives, its pending list and `not_ready` when it has one, and, with *mathlib*, its Lean link to that
        Mathlib declaration and Autoform's `mathlib` flag; and its line, appended to the map. The line. The page is
        in the wiki's folder *folder*."""
        pending = pending or []
        statement = f"The statement of {key}."
        sections = [*([("Proof sketch", sketch)] if sketch is not None else []),
                    *([("Expansion", "It uses p-groups.")] if pending else []), ("Sources", f"- {SOURCE}")]
        page = f"Algebra/groups/{key}.md"
        self.write(f"{folder}/roadmap/{page}", "\n\n".join([f"# Title of {key}", statement, *(
            f"## {title}\n\n{text}" for title, text in sections)]) + "\n")
        own: dict = {"seed": seed(key)}
        extensions: dict = {sync.OWN: own}
        fields: dict = {"id": checker.article_id(seed(key))}
        if pending:
            own["pending"] = pending
            extensions[sync.NAMESPACE] = {"not_ready": True}
        if mathlib:
            fields["object"] = [{"type": "lean", "uri": sync.MATHLIB, "location": mathlib}]
            extensions[sync.NAMESPACE] = {"mathlib": True}
        self.annotate(page, **fields, extensions=extensions)
        line = {"key": key, "node": checker.mathgraph_id(key), "revision": REVISION,
                "page": f"{folder}/roadmap/{page}", "statement_sha256": digest(statement),
                "sketch_sha256": digest(sketch or ""), "mg_statement_sha256": digest(statement),
                "mg_sketch_sha256": digest(sketch or ""), "reference_sha256": digest(f"Book, chapter on {key}"),
                "edges_sha256": NO_EDGES, "pending": pending}
        if mathlib:
            line["mathlib"] = {**mathlib, "rev": MATHLIB_REV}
        before = checker.MAP.read_text() if checker.MAP.exists() else ""
        self.write("scripts/mathgraph-map.jsonl", before + checker.map_line(line) + "\n")
        return line

    def snapshot(self) -> dict[str, bytes | None]:
        return {path.relative_to(self.tmp).as_posix(): path.read_bytes() if path.is_file() else None
                for path in sorted(self.tmp.rglob("*")) if ".git" not in path.relative_to(self.tmp).parts}

    def write_map(self, *lines: str, end: str = "\n") -> None:
        self.write("scripts/mathgraph-map.jsonl", "\n".join(lines) + end)

    def check_map(self, *argv: str) -> tuple[int, str, str]:
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            code = checker.main(list(argv))
        return code, out.getvalue(), err.getvalue()

    def map_refused(self, message: str, *argv: str) -> str:
        before = self.snapshot()
        code, out, err = self.check_map(*argv)
        self.assertEqual((code, out), (1, ""), err)
        self.assertIn(message, err)
        self.assertIn("nothing written", err)
        self.assertEqual(self.snapshot(), before)
        return err

    def git(self, *args: str) -> str:
        return subprocess.run(["git", "-C", str(self.tmp), "-c", "user.name=Test", "-c", "user.email=test@example.com",
                               "-c", "commit.gpgsign=false", *args], capture_output=True, text=True,
                              check=True).stdout.strip()

    def commit(self) -> str:
        """The fixture as a commit of a new repository, its map as it stands; that commit."""
        if not (self.tmp / ".git").exists():
            self.git("init", "-q")
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", "base")
        return self.git("rev-parse", "HEAD")

    def rows(self) -> list[dict]:
        """Every row of the wiki, as the sync reads them."""
        return [row for rows in sync.read_annotations().values() for row in rows]

    def row_of(self, page: str) -> dict:
        return next(row for row in self.rows() if row["subject"][0]["uri"] == f"../roadmap/{page}")

    def mapped(self) -> list[dict]:
        return [json.loads(line) for line in checker.MAP.read_text().splitlines()]


def refusal(text: str) -> str:
    """Why fragments.strict_loads refuses *text*."""
    try:
        fragments.strict_loads(text)
    except ValueError as error:
        return str(error)
    raise AssertionError(f"{text} is strict JSON")


class Map(Fixture):
    """Every line of the map is as the importer wrote it, and on a pull request the map only grows: the check refuses
    a map with any other line, naming it, and with --base a map whose base lines changed."""

    def test_a_map_as_the_importer_wrote_it_passes(self) -> None:
        self.imported("sylow-existence", pending=[missing("p-group", "proof", "not-imported")])
        self.imported("sylow-conjugacy")
        code, out, err = self.check_map()
        self.assertEqual((code, err), (0, ""))
        self.assertIn("scripts/mathgraph-map.jsonl: 2 valid lines", out)
        self.assertEqual(checker.MAP.read_text().splitlines(), [checker.map_line(row) for row in self.mapped()])

    def test_each_kind_of_wrong_line_is_refused_by_name(self) -> None:
        alpha, beta = map_row("alpha"), map_row("beta")
        without = {name: value for name, value in alpha.items() if name != "edges_sha256"}
        swapped = {"node": alpha["node"], **{name: value for name, value in alpha.items() if name != "node"}}
        line = "scripts/mathgraph-map.jsonl line"
        cases = {
            "missing field": ([json.dumps(without, ensure_ascii=False)], f"{line} 1: 'edges_sha256' is a required property"),
            "extra field": ([json.dumps({**alpha, "note": "x"}, ensure_ascii=False)],
                            f"{line} 1: Additional properties are not allowed ('note' was unexpected)"),
            "bad digest": ([checker.map_line({**alpha, "statement_sha256": "abc"})],
                           f"{line} 1: statement_sha256: 'abc' does not match"),
            "node mismatch": ([checker.map_line({**alpha, "node": checker.mathgraph_id("other")})],
                              f"{line} 1: node {checker.mathgraph_id('other')} is not mathgraph's id of the result alpha"),
            "duplicate key": ([checker.map_line(alpha), checker.map_line({**alpha, "page": beta["page"]})],
                              f"{line} 2: its key alpha is line 1's too"),
            "duplicate page": ([checker.map_line(alpha), checker.map_line({**beta, "page": alpha["page"]})],
                               f"{line} 2: its page {alpha['page']} is line 1's too"),
            "compact separators": ([json.dumps(alpha, ensure_ascii=False, separators=(",", ":"))],
                                   f"{line} 1: it is not written as the importer wrote its row"),
            "fields out of order": ([json.dumps(swapped, ensure_ascii=False)],
                                    f"{line} 1: it is not written as the importer wrote its row"),
            "a value ending in a line break": ([checker.map_line({**alpha, "revision": REVISION + "\n"})],
                                               f"{line} 1: revision: '{REVISION}\\n' does not match"),
            "a line that is not JSON": (["{not json"], f"{line} 1: not a JSON object"),
            # No strict JSON, in the words of the one strict reader, fragments.strict_loads.
            **{name: ([text], f"{line} 1: not a JSON object: {refusal(text)}") for name, text in (
                ("a key given twice", checker.map_line(alpha)[:-1] + ', "key": "alpha"}'),
                ("NaN", checker.map_line(alpha)[:-1] + ', "x": NaN}'))},
            "no final line break": ([checker.map_line(alpha)], f"{line} 1: the map does not end in a line break"),
            "its own key pending": ([checker.map_line({**alpha, "pending": [missing("p-group"), missing("alpha")]})],
                                    f"{line} 1: pending/1: alpha is the row itself"),
            "a key pending twice": ([checker.map_line({**alpha, "pending": [missing("p-group"),
                                                                            missing("p-group", "proof")]})],
                                    f"{line} 1: pending/1: p-group is pending twice"),
            **{f"a page named {name}": ([checker.map_line({**alpha, "page": f"graph/roadmap/Algebra/groups/{name}"})],
                                        f"{line} 1: page: its file name {name} is a name reserved for folder pages and "
                                        "parts") for name in ("part-02.md", "index.md", "readme.md")},
            "a page in a subject folder": ([checker.map_line({**alpha, "page": "graph/roadmap/Algebra/alpha.md"})],
                                           f"{line} 1: page: its folder graph/roadmap/Algebra is no folder a "
                                           "manifest's page_dir can name"),
        }
        for name, (lines, message) in cases.items():
            with self.subTest(name):
                self.write_map(*lines, end="" if name == "no final line break" else "\n")
                self.map_refused(message)

    def test_a_pending_key_is_checked_against_earlier_lines_only(self) -> None:
        # A line that pends the key of an earlier line is one the importer could not have written: it refused a pending
        # key the map held. The message names both lines.
        imported = checker.map_line(map_row("p-group", pending=[]))
        waiting = checker.map_line(map_row("sylow-existence", pending=[missing("p-group")]))
        self.write_map(imported, waiting)
        self.map_refused("scripts/mathgraph-map.jsonl line 2 (sylow-existence): pending/0: p-group is the key of line "
                         "1, an earlier line, and a row may not list as pending a key the map holds")
        # The other order is the map's history: an earlier line keeps its pending list when that prerequisite is
        # imported later, and a later line is never evidence against it.
        self.write_map(waiting, imported)
        code, out, err = self.check_map()
        self.assertEqual((code, err), (0, ""), err)

    def test_a_head_that_drops_the_final_line_break_is_named(self) -> None:
        alpha, beta = (checker.map_line(map_row(key, pending=[])) for key in ("alpha", "beta"))
        self.write_map(alpha, beta)
        base = self.commit()
        self.write_map(alpha, beta, end="")
        self.map_refused(f"scripts/mathgraph-map.jsonl line 2: line 2 no longer ends in a line break, as it does in the "
                         f"map at {base}", "--base", base)

    def test_an_older_line_keeps_its_pending_prerequisite_once_that_is_imported(self) -> None:
        # A line written before its pending prerequisite was imported stays as written, the map only growing.
        self.imported("sylow-existence", pending=[missing("p-group")])
        base = self.commit()
        self.imported("p-group")
        self.assertEqual([row["pending"] for row in self.mapped()], [[missing("p-group")], []])
        for argv in ((), ("--base", base)):
            with self.subTest(argv=argv):
                code, out, err = self.check_map(*argv)
                self.assertEqual((code, err), (0, ""))
        self.assertIn("the 1 lines of the map at", self.check_map("--base", base)[1])

    def test_the_map_only_grows_from_the_base(self) -> None:
        rule = "the map only grows: lines are appended to it, never edited, removed or moved"
        empty = self.commit()
        # The base has no map, and the change imports two results, as the first content PR did: the map is valid and
        # its lines are appended, each recording a page the change adds.
        self.imported("alpha")
        self.imported("beta", sketch="It follows.", pending=[missing("p-group")])
        code, out, err = self.check_map("--base", empty)
        self.assertEqual((code, err), (0, ""))
        self.assertIn(f"the 0 lines of the map at {empty} are its first, unchanged, and 2 are appended, each recording "
                      "a page this change adds", out)
        base = self.commit()
        # Lines appended by a later import.
        self.imported("gamma")
        code, out, err = self.check_map("--base", base)
        self.assertEqual((code, err), (0, ""))
        self.assertIn(f"the 2 lines of the map at {base} are its first, unchanged, and 1 are appended", out)
        alpha, beta, gamma = checker.MAP.read_text().splitlines()
        edited = checker.map_line({**json.loads(beta), "statement_sha256": digest("another statement")})
        for name, lines, message in (
                ("edited", (alpha, edited, gamma), f"line 2: not line 2 of the map at {base}: that line is edited or "
                                                   f"removed; {rule}"),
                ("removed", (alpha,), f"line 2: line 2 of the map at {base} is gone; {rule}"),
                ("reordered", (beta, alpha), f"line 1: not line 1 of the map at {base}: that line is now line 2; {rule}"),
                ("invalid line appended", (alpha, beta, gamma.replace('"gamma"', '"Gamma"', 1)),
                 "scripts/mathgraph-map.jsonl line 3: key: 'Gamma' does not match"),
                ("base key repeated", (alpha, beta, checker.map_line(map_row("alpha", page="graph/roadmap/Algebra/"
                                                                             "groups/other.md"))),
                 "scripts/mathgraph-map.jsonl line 3: its key alpha is line 1's too")):
            with self.subTest(name):
                self.write_map(*lines)
                self.map_refused(message, "--base", base)
        self.write_map(alpha, beta)
        self.map_refused("--base 'no-such-commit' names no commit of the repository", "--base", "no-such-commit")
        self.map_refused("--base '--all' names no commit of the repository", "--base=--all")


class AcrossTheMove(Fixture):
    """The map across the wiki's move from blueprint/ to graph/ (scripts/graph/graph_folder.py): a line names its page
    in either folder, the move may rename the pages of the map's lines, and an appended line's page is read in the
    worktree's folder and, at the base, in the base's."""

    def setUp(self) -> None:
        super().setUp()
        # The base before the move has blueprint/, whichever folder the fixture wrote its wiki in: the move's sweep
        # rewrites the fixtures' paths to graph/.
        old = self.tmp / "blueprint"
        if (self.tmp / "graph").is_dir():
            (self.tmp / "graph").rename(old)
            for one in (patch.object(wiki, "VAULT", old), patch.object(wiki, "ROADMAP", old / "roadmap"),
                        patch.object(sync, "LINKS", old / "links")):
                one.start()
                self.addCleanup(one.stop)
        self.imported("alpha", folder="blueprint")
        self.base = self.commit()
        self.git("mv", "blueprint", "graph")
        vault = self.tmp / "graph"
        for one in (patch.object(wiki, "VAULT", vault), patch.object(wiki, "ROADMAP", vault / "roadmap"),
                    patch.object(sync, "LINKS", vault / "links")):
            one.start()
            self.addCleanup(one.stop)
        self.alpha = checker.MAP.read_text().splitlines()[0]

    def test_the_move_keeps_the_map_or_renames_its_pages(self) -> None:
        code, out, err = self.check_map("--base", self.base)
        self.assertEqual((code, err), (0, ""))
        self.assertIn(f"the 1 lines of the map at {self.base} are its first, unchanged, and 0 are appended", out)
        moved = self.alpha.replace('"page": "blueprint/roadmap/', '"page": "graph/roadmap/')
        self.assertNotEqual(moved, self.alpha)
        self.write_map(moved)
        code, out, err = self.check_map("--base", self.base)
        self.assertEqual((code, err), (0, ""))
        # Any other edit of the line is still one.
        self.write_map(moved.replace(json.loads(moved)["statement_sha256"], digest("another statement")))
        self.map_refused(f"line 1: not line 1 of the map at {self.base}: that line is edited or removed",
                         "--base", self.base)

    def test_a_line_appended_after_the_move_records_a_page_in_graph(self) -> None:
        self.imported("beta", folder="graph")
        self.assertFalse((self.tmp / "blueprint").exists())
        code, out, err = self.check_map("--base", self.base)
        self.assertEqual((code, err), (0, ""))
        self.assertIn("and 1 are appended, each recording a page this change adds", out)
        # A page the base has, in its own folder, is not the change's, whichever folder the line names it in.
        for page in ("graph/roadmap/Algebra/groups/lagrange.md", "blueprint/roadmap/Algebra/groups/lagrange.md"):
            with self.subTest(page=page):
                self.write_map(self.alpha, checker.map_line(map_row("lagrange", page=page, pending=[])))
                self.map_refused(f"its page {page} is in the tree of {self.base} already, so this change did not "
                                 "add it", "--base", self.base)
        # One page, named in both folders, is one page.
        self.write_map(self.alpha, checker.map_line(map_row(
            "gamma", page=json.loads(self.alpha)["page"].replace("blueprint/", "graph/"), pending=[])))
        self.map_refused("line 2: its page graph/roadmap/Algebra/groups/alpha.md is line 1's too")


class AppendedLines(Fixture):
    """With --base, each line appended to the map since that commit records a page the same change adds: the page,
    absent at the commit, has one annotation, with the line's seed, the id that seed gives and the line's pending list,
    and the line's statement and sketch digests are the page's. The lines of the map at the commit are never checked
    against the pages."""

    def where(self, base: str, number: int = 1, key: str = "alpha") -> str:
        return f"scripts/mathgraph-map.jsonl line {number} ({key}), appended since {base}"

    def appended(self) -> tuple[str, dict, list[dict]]:
        """The fixture committed, then a result imported with a sketch and a pending prerequisite: the base commit, the
        map's line and the wiki's rows."""
        base = self.commit()
        line = self.imported("alpha", sketch="It follows.", pending=[missing("p-group")])
        code, out, err = self.check_map("--base", base)
        self.assertEqual((code, err), (0, ""))
        return base, line, self.rows()

    def test_a_line_for_no_page_or_for_a_page_the_base_has(self) -> None:
        base = self.commit()
        self.write_map(checker.map_line(map_row("alpha", pending=[])))
        # Without --base, the lines alone are checked.
        code, out, err = self.check_map()
        self.assertEqual((code, err), (0, ""))
        self.map_refused(f"{self.where(base)}: its page graph/roadmap/Algebra/groups/alpha.md is no file in the "
                         "worktree, so this change did not add it", "--base", base)
        self.write_map(checker.map_line(map_row("lagrange", page="graph/roadmap/Algebra/groups/lagrange.md",
                                                pending=[])))
        self.map_refused(f"{self.where(base, key='lagrange')}: its page graph/roadmap/Algebra/groups/lagrange.md is "
                         f"in the tree of {base} already, so this change did not add it", "--base", base)

    def test_a_line_whose_digests_seed_or_pending_list_differ_from_its_page(self) -> None:
        base, line, _ = self.appended()
        where, other = self.where(base), digest("another statement")
        cases = {
            "statement": ({**line, "statement_sha256": other},
                          f"{where}: statement_sha256 is {other}, but its page's statement, as Autoform reads it, has "
                          f"the SHA-256 {line['statement_sha256']}"),
            "sketch": ({**line, "sketch_sha256": digest("")},
                       f"{where}: sketch_sha256 is {digest('')}, but its page's sketch, as Autoform reads it (the empty "
                       f"string when it has none), has the SHA-256 {line['sketch_sha256']}"),
            "pending": ({**line, "pending": []}, f"{where}: its pending list is not that of its page's annotation, "
                                                 f"{json.dumps([missing('p-group')])}"),
            "revision": ({**line, "revision": "f" * 40}, f"{where}: the seed of its page's annotation is"),
        }
        for name, (row, message) in cases.items():
            with self.subTest(name):
                self.write_map(checker.map_line(row))
                self.map_refused(message, "--base", base)
        # The page's own text, read as Autoform reads it.
        self.write_map(checker.map_line(line))
        page = wiki.ROADMAP / "Algebra/groups/alpha.md"
        text = page.read_text()
        page.write_text(text.replace("The statement of alpha.", "Another statement."))
        self.map_refused(f"{where}: statement_sha256 is {line['statement_sha256']}, but its page's statement",
                         "--base", base)
        page.write_text(text.replace("## Proof sketch\n\nIt follows.\n", "## Proof sketch\n\nIt follows.\n\n## Proof "
                                     "sketch\n\nAgain.\n"))
        self.map_refused(f"{where}: its page has more than one `## Proof sketch` section", "--base", base)
        page.unlink()
        page.symlink_to(self.write("elsewhere.md", text))
        self.map_refused(f"{where}: graph/roadmap/Algebra/groups/alpha.md is a symbolic link", "--base", base)

    def test_a_line_whose_page_has_no_matching_annotation(self) -> None:
        base, line, rows = self.appended()
        where = self.where(base)
        mine = next(row for row in rows if row["subject"][0]["uri"].endswith("/alpha.md"))
        other_seed = {**mine["extensions"][sync.OWN]["seed"], "revision": "e" * 40}
        cases = {
            "another seed": ([row if row is not mine else
                              {**mine, "extensions": {**mine["extensions"],
                                                      sync.OWN: {**mine["extensions"][sync.OWN], "seed": other_seed}}}
                              for row in rows],
                             f"{where}: the seed of its page's annotation is {json.dumps(other_seed)}, not the line's "
                             f"{json.dumps(mine['extensions'][sync.OWN]['seed'])}"),
            "another id": ([row if row is not mine else {**mine, "id": "af_" + "d" * 24} for row in rows],
                           f"{where}: its page's annotation id is \"af_{'d' * 24}\", not {mine['id']}, which the "
                           "line's seed gives"),
            "no annotation": ([row for row in rows if row is not mine],
                              f"{where}: its page graph/roadmap/Algebra/groups/alpha.md has no annotation"),
            "two annotations": ([*rows, {**mine, "id": "af_" + "e" * 24}],
                                f"{where}: its page graph/roadmap/Algebra/groups/alpha.md has more than one "
                                "annotation row"),
        }
        for name, (written, message) in cases.items():
            with self.subTest(name):
                self.write_rows(written)
                self.map_refused(message, "--base", base)
        self.write_rows(rows)
        self.assertEqual(self.check_map("--base", base)[0], 0)

    def test_lines_of_the_base_map_are_never_checked_against_the_pages(self) -> None:
        # A line's page may move or go after it was written: the line keeps its snapshot, and only the lines appended
        # since the base are checked.
        self.imported("alpha")
        base = self.commit()
        self.imported("beta")
        (wiki.ROADMAP / "Algebra/groups/alpha.md").unlink()
        self.write_rows([row for row in self.rows() if not row["subject"][0]["uri"].endswith("/alpha.md")])
        code, out, err = self.check_map("--base", base)
        self.assertEqual((code, err), (0, ""))
        self.assertIn(f"the 1 lines of the map at {base} are its first, unchanged, and 1 are appended", out)

    def test_the_rows_are_read_in_either_layout(self) -> None:
        # Before the cutover the rows were in a links file a subject (scripts/graph/fragments.py), which the check
        # reads alike.
        base, line, rows = self.appended()
        for folder in [path for path in sync.LINKS.iterdir() if path.is_dir()]:
            shutil.rmtree(folder)
        for name, text in fragments.legacy_links(rows).items():
            self.write(f"graph/links/{name}", text)
        self.assertEqual(sorted(self.rows(), key=lambda row: row["id"]), sorted(rows, key=lambda row: row["id"]))
        code, out, err = self.check_map("--base", base)
        self.assertEqual((code, err), (0, ""))
        self.write_map(checker.map_line({**line, "pending": []}))
        self.map_refused(f"{self.where(base)}: its pending list is not that of its page's annotation", "--base", base)

    def test_a_symbolic_link_among_the_rows_or_the_placements_stops_the_check(self) -> None:
        # The files the importer read are read through no link (input_problems): a row's own file, or a placement's,
        # that is one stops the check before it reads a row.
        base, line, rows = self.appended()
        row = sync.row_file(rows[0]["id"])
        text = row.read_text()
        row.unlink()
        row.symlink_to(self.write("elsewhere.json", text))
        self.map_refused(f"{row.relative_to(self.tmp).as_posix()} is a symbolic link; the check reads no path through "
                         "one", "--base", base)
        row.unlink()
        row.write_text(text)
        self.assertEqual(self.check_map("--base", base)[0], 0)
        placement = wiki.PLACEMENTS / "MathlibExt" / "Algebra" / "Groups.json"
        placement.parent.mkdir(parents=True)
        placement.symlink_to(self.write("placement.json", '{"title": "Groups", "to": "Algebra/groups"}\n'))
        self.map_refused("graph/taxonomy/MathlibExt/Algebra/Groups.json is a symbolic link", "--base", base)


SQRT_TWO = {"declaration": "irrational_sqrt_two", "module": "Mathlib.NumberTheory.Real.Irrational"}


class MathlibLines(Fixture):
    """A line with a Mathlib credit records a page credited to one Mathlib declaration, in the format sync_wiki reads
    (docs/graph/maintaining.md, "Mathlib-credited pages"), here beside a page the wiki already credits to Mathlib, and
    with Mathlib pinned in lake-manifest.json."""

    def setUp(self) -> None:
        super().setUp()
        self.write("lake-manifest.json", json.dumps({"version": 7, "packages": [{"name": "mathlib", "rev": MATHLIB_REV}]}))
        self.write("graph/roadmap/Algebra/groups/card-dvd.md",
                   "# The order of a subgroup\n\nThe order of a subgroup divides the order of the group.\n")
        self.annotate("Algebra/groups/card-dvd.md", id="af_" + "c" * 24, object=[
            {"type": "lean", "uri": sync.MATHLIB, "location": {"declaration": "Subgroup.card_subgroup_dvd_card",
                                                               "module": "Mathlib.GroupTheory.Coset.Card"}}],
            extensions={"org.autoform": {"mathlib": True}})

    def test_an_appended_line_with_a_mathlib_credit_passes(self) -> None:
        base = self.commit()
        self.imported("sqrt-two-irrational", mathlib=SQRT_TWO)
        line = json.loads(checker.MAP.read_text())
        self.assertEqual(list(line)[-2:], ["pending", "mathlib"])
        self.assertEqual(sync.page_owner(self.row_of("Algebra/groups/sqrt-two-irrational.md")),
                         ("mathlib", "irrational_sqrt_two", "Mathlib.NumberTheory.Real.Irrational"))
        code, out, err = self.check_map("--base", base)
        self.assertEqual((code, err), (0, ""))

    def test_a_declaration_has_one_page_whoever_credits_it(self) -> None:
        # A page that credits the name as a declaration of this project is a claimant as much as a Mathlib-credited
        # one.
        cosets = self.row_of("Algebra/groups/cosets.md")
        base = self.commit()
        self.imported("sqrt-two-irrational", mathlib=SQRT_TWO)
        self.rewrite({**cosets, "object": [{"location": {"declaration": "irrational_sqrt_two"}}]})
        self.assertEqual(sync.page_owner(self.row_of("Algebra/groups/cosets.md")), ("atlas", "irrational_sqrt_two", None))
        self.map_refused(f"scripts/mathgraph-map.jsonl line 1 (sqrt-two-irrational), appended since {base}: "
                         "graph/roadmap/Algebra/groups/cosets.md credits irrational_sqrt_two as a declaration of "
                         "this project too; a declaration has one page", "--base", base)

    def test_a_mathlib_link_without_the_flag_is_a_reference_not_a_claim(self) -> None:
        # A Mathlib link on a row without the `mathlib` flag, and with no role `states`, is a reference
        # (docs/graph/maintaining.md, "Mathlib-credited pages"): it credits nothing, so the declaration may still have
        # its page.
        self.write("graph/roadmap/Algebra/groups/notes.md", "# Notes\n\nThe square root of 2 is irrational.\n")
        self.annotate("Algebra/groups/notes.md", id="af_" + "f" * 24, object=[
            {"type": "lean", "uri": sync.MATHLIB, "location": SQRT_TWO}])
        self.assertEqual(sync.page_owner(self.row_of("Algebra/groups/notes.md")), ("none", None, None))
        base = self.commit()
        self.imported("sqrt-two-irrational", mathlib=SQRT_TWO)
        code, out, err = self.check_map("--base", base)
        self.assertEqual((code, err), (0, ""))

    def test_a_line_with_a_mathlib_credit(self) -> None:
        line = map_row("alpha", pending=[], sketch_sha256=digest(""),
                       mathlib={"declaration": "Foo.bar", "module": "Mathlib.Foo", "rev": MATHLIB_REV})
        self.write_map(checker.map_line(line))
        code, out, err = self.check_map()
        self.assertEqual((code, err), (0, ""))
        moved = json.dumps({**{name: line[name] for name in checker.MAP_FIELDS if name != "pending"},
                            "mathlib": line["mathlib"], "pending": []}, ensure_ascii=False)
        for name, written, message in (
                ("a pending entry", checker.map_line({**line, "pending": [missing("p-group")]}), "line 1: pending: "),
                ("a sketch", checker.map_line({**line, "sketch_sha256": digest("A sketch.")}), "line 1: sketch_sha256: "),
                ("another revision", checker.map_line({**line, "mathlib": {**line["mathlib"], "rev": "main"}}),
                 "line 1: mathlib/rev: 'main' does not match"),
                ("its fields out of order", moved, "line 1: it is not written as the importer wrote its row")):
            with self.subTest(name):
                self.write_map(written)
                self.map_refused(f"scripts/mathgraph-map.jsonl {message}")

    def test_an_appended_line_and_its_pages_credit_agree(self) -> None:
        base = self.commit()
        self.imported("sqrt-two-irrational", mathlib=SQRT_TWO)
        self.imported("alpha")
        self.assertEqual(self.check_map("--base", base)[0], 0)
        rows = self.rows()
        mine = self.row_of("Algebra/groups/sqrt-two-irrational.md")
        planned_row = self.row_of("Algebra/groups/alpha.md")

        def where(number: int, key: str) -> str:
            return f"scripts/mathgraph-map.jsonl line {number} ({key}), appended since {base}"

        unflagged = {**mine, "extensions": {"org.atlas-wiki": mine["extensions"]["org.atlas-wiki"]}}
        moved = {**mine, "object": [{**mine["object"][0], "location": {"declaration": "irrational_sqrt_two",
                                                                       "module": "Mathlib.Other"}}]}
        claimed = {**planned_row, "object": mine["object"], "extensions": {**planned_row["extensions"],
                                                                          "org.autoform": {"mathlib": True}}}
        for name, old, new, message in (
                ("a credited page that lost its flag", mine, unflagged,
                 f"{where(1, 'sqrt-two-irrational')}: its page's annotation credits no declaration, as sync_wiki reads "
                 "it, not the Mathlib declaration irrational_sqrt_two in Mathlib.NumberTheory.Real.Irrational"),
                ("a credited page with another module", mine, moved,
                 f"{where(1, 'sqrt-two-irrational')}: its page's annotation credits the Mathlib declaration "
                 "irrational_sqrt_two in Mathlib.Other, as sync_wiki reads it, not the Mathlib declaration "
                 "irrational_sqrt_two in Mathlib.NumberTheory.Real.Irrational"),
                ("a planned page that credits a declaration", planned_row, claimed,
                 f"{where(2, 'alpha')}: its page's annotation credits the Mathlib declaration irrational_sqrt_two in "
                 "Mathlib.NumberTheory.Real.Irrational, as sync_wiki reads it, not no declaration")):
            with self.subTest(name):
                self.write_rows([new if row == old else row for row in rows])
                self.map_refused(message, "--base", base)
        # Another page that credits the same declaration, which sync_wiki refuses: a declaration has one page.
        cosets = self.row_of("Algebra/groups/cosets.md")
        self.write_rows([{**cosets, "object": mine["object"], "extensions": {"org.autoform": {"mathlib": True}}}
                         if row == cosets else row for row in rows])
        self.map_refused(f"{where(1, 'sqrt-two-irrational')}: graph/roadmap/Algebra/groups/cosets.md credits "
                         "irrational_sqrt_two to Mathlib too; a declaration has one page", "--base", base)
        self.write_rows(rows)
        self.write("lake-manifest.json", json.dumps({"version": 7, "packages": [{"name": "mathlib", "rev": "f" * 40}]}))
        self.map_refused(f"{where(1, 'sqrt-two-irrational')}: mathlib/rev is {MATHLIB_REV}, not the Mathlib revision "
                         f"lake-manifest.json pins: {'f' * 40}", "--base", base)
        self.write("lake-manifest.json", "{not json")
        self.map_refused(f"{where(1, 'sqrt-two-irrational')}: mathlib/rev is {MATHLIB_REV}, not the Mathlib revision "
                         "lake-manifest.json pins: lake-manifest.json cannot be read as sync_wiki reads it", "--base", base)



class SchemaCheck(unittest.TestCase):
    """schema_errors applies MAP_SCHEMA itself, keyword by keyword, as Draft 2020-12 does and with jsonschema's
    messages: every keyword the schema uses is one it applies, and each says what it refuses."""

    def keywords(self, schema: dict) -> set[str]:
        found = set(schema)
        for keyword, value in schema.items():
            if keyword in ("properties", "$defs"):
                for part in value.values():
                    found |= self.keywords(part)
            elif keyword in ("items", "if", "then"):
                found |= self.keywords(value)
            elif keyword in ("enum", "const"):
                self.assertTrue(all(isinstance(each, str) for each in (value if keyword == "enum" else [value])))
            elif keyword == "additionalProperties":
                self.assertIs(value, False)
        return found

    def test_the_schema_uses_only_the_keywords_the_check_applies(self) -> None:
        self.assertLessEqual(self.keywords(checker.MAP_SCHEMA), checker.SCHEMA_KEYWORDS | checker.SCHEMA_ANNOTATIONS)
        with self.assertRaises(ValueError):
            list(checker.schema_errors("x", {"minLength": 2}))

    def test_each_keyword_says_what_it_refuses(self) -> None:
        row = map_row("alpha", pending=[missing("p-group")])
        mathlib = map_row("alpha", pending=[], sketch_sha256=digest(""),
                          mathlib={"declaration": "Foo.bar", "module": "Mathlib.Foo", "rev": MATHLIB_REV})

        def errors(instance: dict) -> list[tuple[str, str]]:
            return [("/".join(str(part) for part in path), message)
                    for path, message in checker.schema_errors(instance, checker.MAP_SCHEMA)]

        self.assertEqual((errors(row), errors(mathlib)), ([], []))
        for instance, expected in (
                ({**row, "revision": 7}, [("revision", "7 is not of type 'string'")]),
                ({**row, "pending": [{**missing("p-group"), "kind": "lemma"}]},
                 [("pending/0/kind", "'lemma' is not one of ['statement', 'proof']")]),
                ({**row, "key": "a" * 97}, [("key", f"'{'a' * 97}' is too long")]),
                ({**row, "pending": ["p-group"]}, [("pending/0", "'p-group' is not of type 'object'")]),
                ({**mathlib, "pending": [missing("p-group")]},
                 [("pending", f"{[missing('p-group')]!r} is expected to be empty")]),
                ({**mathlib, "sketch_sha256": digest("A sketch.")},
                 [("sketch_sha256", f"{digest('')!r} was expected")]),
                ({**row, "zz": 1, "aa": 2},
                 [("", "Additional properties are not allowed ('aa', 'zz' were unexpected)")]),
                ({**row, "node": "mg_" + "0" * 24 + "\n"},
                 [("node", f"{'mg_' + '0' * 24 + chr(10)!r} does not match '^mg_[0-9a-f]{{24}}$' as a whole string")])):
            with self.subTest(expected=expected):
                self.assertEqual(errors(instance), expected)


if __name__ == "__main__":
    unittest.main()
