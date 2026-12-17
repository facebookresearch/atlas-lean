#!/usr/bin/env python3
"""Tests for scripts/graph/graph_batch.py: the parts on their own, then make, verify and base on a repository of a few files
whose main merges pull requests, with copies of the real scripts. Run with a Python that has Autoform installed."""

from __future__ import annotations

import contextlib
import importlib.util
import html
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from types import SimpleNamespace
from collections import Counter
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import graph_batch as batch
    from . import sync_wiki as sync
else:
    import graph_batch as batch
    import sync_wiki as sync

SCRIPTS = Path(__file__).resolve().parent  # scripts/graph/
ROOT = SCRIPTS.parents[1]


def rendered(text: str) -> str:
    """A description of plain lines as GitHub renders it: paragraphs at blank lines, their lines joined by <br>."""
    paragraphs = [part for part in text.replace("\r\n", "\n").split("\n\n") if part.strip()]
    return "\n".join('<p dir="auto">' + "<br>\n".join(html.escape(line.strip(), quote=False)
                                                       for line in part.strip("\n").split("\n")) + "</p>"
                     for part in paragraphs)


class RunSync(unittest.TestCase):
    def test_a_checkout_from_before_the_regroup_runs_its_copy_at_the_root_of_scripts(self) -> None:
        # An earlier batch's checkout has sync_wiki.py at scripts/, where it was before scripts/ was regrouped by
        # mechanism; a later checkout's copy is at scripts/graph/, and that one runs.
        script = "import pathlib, sys\npathlib.Path(sys.argv[sys.argv.index('--report') + 1]).write_text(__file__)\n"
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            report = root / "report.json"
            for copy in (root / "scripts" / "sync_wiki.py", root / "scripts" / "graph" / "sync_wiki.py"):
                copy.parent.mkdir(parents=True, exist_ok=True)
                copy.write_text(script)
                status, output = batch.run_sync(root, "a" * 40, report, check=True)
                self.assertEqual((status, Path(report.read_text()).resolve()), (0, copy), output)


class Trailers(unittest.TestCase):
    def test_both_trailers_once_each(self) -> None:
        base, through = "a" * 40, "b" * 40
        message = f"Sync the graph\n\nText.\n\nGraph-sync-base: {base}\nGraph-sync-through: {through}\n"
        self.assertEqual(batch.trailers(message), {"Graph-sync-base": base, "Graph-sync-through": through})
        self.assertEqual(batch.trailers(f"Graph-sync-base: {base}\n"), {})
        self.assertEqual(batch.trailers(message + f"Graph-sync-through: {'c' * 40}\n"), {})
        # A short or upper-case commit name is no trailer.
        self.assertEqual(batch.trailers(f"Graph-sync-base: {base[:12]}\nGraph-sync-through: {through}\n"), {})
        self.assertEqual(batch.trailers(f"Graph-sync-base: {base.upper()}\nGraph-sync-through: {through}\n"), {})


class Releases(unittest.TestCase):
    def test_a_release_as_make_takes_it_and_the_commit_records_it(self) -> None:
        article = "af_" + "a" * 24
        self.assertEqual(batch.parse_release(f" {article}@12345:Ext.s=Ext.x,Ext.y_z "),
                         batch.Release(article, 12345, "Ext.s", ("Ext.x", "Ext.y_z")))
        for value in ("af_x@1:Ext.s=Ext.a", f"{article}@0:Ext.s=Ext.a", f"{article}@12:Ext.s=", f"{article}=Ext.a",
                      f"{article}@12:Ext.s=Ext.a Ext.b", f"{article}@12:Ext.s=Ext.a,,Ext.b",
                      f"{article.upper()}@12:Ext.s=Ext.a", f"{article}@12=Ext.a", f"{article}@12:=Ext.a",
                      f"{article}@12:Ext.s,Ext.t=Ext.a"):
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "is not a release"):
                batch.parse_release(value)
        with self.assertRaisesRegex(ValueError, "names a declaration twice"):
            batch.parse_release(f"{article}@12:Ext.s=Ext.a,Ext.a")
        # The declaration that states the page stays withheld, for the split pull request to link the page to.
        with self.assertRaisesRegex(ValueError, "releases `Ext.a`, the declaration it names as the one that states "
                                                "the page: that one stays withheld"):
            batch.parse_release(f"{article}@12:Ext.a=Ext.a,Ext.b")
        message = (f"Sync the graph\n\nText.\n\nGraph-sync-base: {'b' * 40}\nGraph-sync-through: {'c' * 40}\n"
                   f"Graph-sync-release: {article}@7:Ext.s=Ext.a,Ext.b\n"
                   f"Graph-sync-release: {article[:-1]}9@8:Ext.t=Ext.c\n")
        self.assertEqual(batch.release_trailers(message), [batch.Release(article, 7, "Ext.s", ("Ext.a", "Ext.b")),
                                                           batch.Release(article[:-1] + "9", 8, "Ext.t", ("Ext.c",))])
        # The batch's own trailers still read as they did.
        self.assertEqual(batch.trailers(message), {"Graph-sync-base": "b" * 40, "Graph-sync-through": "c" * 40})
        with self.assertRaisesRegex(batch.BatchError, "Graph-sync-release trailer cannot be read"):
            batch.release_trailers("Sync the graph\n\nGraph-sync-release: everything\n")

    def test_a_refusal_names_where_the_release_comes_from(self) -> None:
        article, page = "af_" + "a" * 24, "Algebra/groups/sylow-theorems/gone.md"
        # A page left for an editor whose one candidate is gone, with nothing withheld for it.
        plan = batch.LinkPlan(left=[(article, page, "#1 names it", [])])
        release = batch.Release(article, 2, "Ext.kept", ("Ext.gone",))
        with self.assertRaises(batch.BatchError) as raised:
            batch.release_plan(plan, [release], "b" * 40, "c" * 40)
        self.assertEqual(str(raised.exception), f"--release releases `Ext.gone` for {article} (`{page}`), which the "
                                                "batch does not withhold for it: it withholds nothing for it")
        with self.assertRaisesRegex(batch.BatchError, "^its Graph-sync-release trailer releases `Ext.gone`"):
            batch.release_plan(plan, [release], "b" * 40, "c" * 40, "its Graph-sync-release trailer")


class ReleaseBase(unittest.TestCase):
    def test_a_page_whose_id_a_file_holds_at_the_base_but_no_readable_row_is_refused(self) -> None:
        article, page = "af_" + "a" * 24, "Algebra/groups/sylow-theorems/late.md"

        def plan() -> batch.LinkPlan:
            return batch.LinkPlan(left=[(article, page, "#1 adds 2 documented declarations in its topic that could "
                                                         "state it", ["Ext.a", "Ext.b"])])

        release = batch.Release(article, 9, "Ext.b", ("Ext.a",))
        with patch.object(batch, "article_rows", return_value={}), \
                patch.object(batch, "files_holding", return_value={"graph/links/Broken.jsonl"}), \
                patch.object(batch, "merged_numbers", return_value=frozenset()):
            with self.assertRaises(batch.BatchError) as raised:
                batch.release_plan(plan(), [release], "b" * 40, "c" * 40)
        self.assertEqual(str(raised.exception), f"--release releases {article} (`{page}`), which no row the batch can "
                                                f"read has at its base {'b' * 40}, though graph/links/Broken.jsonl "
                                                "holds its article id there: fix that file, or release the page in a "
                                                "later batch")
        holding = {"graph/links/A.jsonl", "graph/links/B.jsonl"}
        with patch.object(batch, "article_rows", return_value={}), \
                patch.object(batch, "files_holding", return_value=holding), \
                patch.object(batch, "merged_numbers", return_value=frozenset()):
            with self.assertRaises(batch.BatchError) as raised:
                batch.release_plan(plan(), [release], "b" * 40, "c" * 40)
        self.assertIn("though graph/links/A.jsonl, graph/links/B.jsonl hold its article id there: fix those "
                      "files, or release the page in a later batch", str(raised.exception))
        # With no file holding its id at the base, the page was created after it.
        with patch.object(batch, "article_rows", return_value={}), \
                patch.object(batch, "files_holding", return_value=set()), \
                patch.object(batch, "merged_numbers", return_value=frozenset()):
            released = batch.release_plan(plan(), [release], "b" * 40, "c" * 40).released
        self.assertEqual(released, [batch.Released(article, page, 9, "Ext.b", ("Ext.a",), ("Ext.b",), True)])


class EarlierLeft(unittest.TestCase):
    """earlier_left with the history stubbed: two batches merged before this one, #5 and then #7, each with its range,
    link plan and claims given by its base."""
    BASE, HEAD = "b" * 40, "h" * 40
    BATCHES = ((5, "c5" * 20, "e5" * 20, "t5" * 20), (7, "c7" * 20, "e7" * 20, "t7" * 20))

    def setUp(self) -> None:
        self.a, self.r, self.c, self.d, self.e, self.f = ("af_" + letter * 24 for letter in "abcdef")

        def why(number: int) -> str:
            return f"#{number} adds 2 documented declarations in its topic that could state it"

        self.left = [(self.a, "X/a.md", why(1), ["Ext.a1", "Ext.a2"]), (self.r, "X/r.md", why(1), ["Ext.r2"]),
                     (self.c, "X/c.md", "#1, #10 name it, and the batch does not choose between them", ["Ext.c1"]),
                     (self.d, "X/d.md", why(1), ["Ext.d1", "Ext.d2"]), (self.e, "X/e.md", why(1), ["Ext.e1"]),
                     (self.f, "X/f.md", why(1), ["Ext.f1", "Ext.f2"])]
        self.plans = {"e5" * 20: [(self.a, "X/a.md", why(1), ["Ext.a1", "Ext.a2"]),
                                  (self.r, "X/r.md", why(1), ["Ext.r2"]), (self.c, "X/c.md", why(1), ["Ext.c1"]),
                                  (self.d, "X/d.md", why(1), ["Ext.d1", "Ext.d2"]),
                                  (self.e, "X/e.md", why(1), ["Ext.e1", "Ext.e2"]),
                                  (self.f, "X/f.md", why(1), ["Ext.f1", "Ext.f2"])],
                      "e7" * 20: [(self.a, "X/a.md", why(1), ["Ext.a1", "Ext.a2"]),
                                  (self.d, "X/d.md", why(1), ["Ext.d1", "Ext.d2"])]}
        # The page d's pull requests here include #11, which only #7's range named it in; the pages c and e have the
        # same pull requests in both ranges, so only c's reason and e's withheld declarations differ.
        self.claims = {self.BASE: {self.a: [1], self.r: [1], self.c: [1, 10], self.d: [1, 11], self.e: [1],
                                   self.f: [1]},
                       "e5" * 20: {self.a: [1], self.r: [1], self.c: [1, 10], self.d: [1], self.e: [1], self.f: [1]},
                       "e7" * 20: {self.a: [1], self.d: [1, 11]}}
        self.ranges = {self.BASE: [10, 11], "e5" * 20: [1, 2], "e7" * 20: [3, 4]}
        self.bodies = {number: f"#{number}" for number in (1, 2, 3, 4, 10, 11)}
        self.released = [batch.Released(self.r, "X/r.md", 99, "Ext.r2", ("Ext.r1",), ("Ext.r2",), False)]

    def counted(self, path=None, failing=()) -> tuple[dict, list]:
        def link_plan(base, through, covered, taxonomy, indexes, held=frozenset()):
            if base in failing:
                raise batch.BatchError("its taxonomy is not readable")
            return batch.LinkPlan(left=[(a, p, w, list(n)) for a, p, w, n in self.plans[base]])

        stubs = {"merged_batches": lambda head, after=None: self.BATCHES, "is_ancestor": lambda older, newer: True,
                 "merged_pull_requests": lambda base, head: [(number, "m" * 40) for number in self.ranges[base]],
                 "graph_claims": lambda base, head, bodies: (self.claims[base], []),
                 "blob": lambda commit, path: b"{}", "lean_index": lambda commit: None,
                 "git": lambda *args: b"message", "release_trailers": lambda message: [],
                 "release_plan": lambda plan, releases, base, head, source="": plan, "link_plan": link_plan,
                 "fetch_bodies": lambda merged: {}}
        with contextlib.ExitStack() as stack:
            for name, stub in stubs.items():
                stack.enter_context(patch.object(batch, name, stub))
            return batch.earlier_left(self.BASE, self.HEAD, batch.LinkPlan(left=self.left, released=self.released),
                                      self.bodies, path)

    def test_a_page_counts_under_the_earliest_batch_that_left_it_the_same_way(self) -> None:
        # a and f: under #5, the earliest; r: released here, so never; c: its reason changed; e: it withheld other
        # declarations; d: named by #11 too, which only #7's range named it in, so under #7.
        self.assertEqual(self.counted(), ({self.a: (5, "c5" * 20), self.d: (7, "c7" * 20), self.f: (5, "c5" * 20)},
                                          []))

    def test_an_earlier_range_whose_descriptions_are_not_all_known(self) -> None:
        del self.bodies[2]
        # From a file that lacks one, or fetched and still not known: that batch counts no page, which a note says.
        for path in (Path("bodies.json"), None):
            with self.subTest(path=path):
                self.assertEqual(self.counted(path=path), ({self.a: (7, "c7" * 20), self.d: (7, "c7" * 20)},
                                                           ["the batch merged in #5 counts no page: the descriptions "
                                                            "of #2 are not known"]))

    def test_no_page_counts_that_a_description_left_out_now_names(self) -> None:
        # Edited after its merge, or with no rendering, a description that names a page on a `Graph:` line, in any
        # case, may have counted when the batch was made: that page keeps its line under #5, and a note says so; the
        # batch still counts the others.
        note = (f"the batch merged in #5 counts none of {self.a}, which it left the same way: a description of its "
                "range that is left out now names them on a `Graph:` line")
        under = {self.a: (7, "c7" * 20), self.d: (7, "c7" * 20), self.f: (5, "c5" * 20)}
        for value in (batch.body(f"Graph: {self.a}", edited=True), batch.body(f"Graph: {self.a}", rendered=None),
                      batch.body(f"graph: {self.a}", edited=True)):
            with self.subTest(value=value):
                self.bodies[2] = value
                self.assertEqual(self.counted(), (under, [note]))
        # Not left out, or naming the page on no `Graph:` line: nothing changes.
        for value in (batch.body(f"Graph: {self.a}", rendered=f"<p>Graph: {self.a}</p>"),
                      batch.body(f"Graph: batch\n\nSee {self.a}.", edited=True)):
            with self.subTest(value=value):
                self.bodies[2] = value
                self.assertEqual(self.counted(), ({self.a: (5, "c5" * 20), self.d: (7, "c7" * 20),
                                                   self.f: (5, "c5" * 20)}, []))

    def test_a_batch_that_cannot_be_recomputed_counts_no_page(self) -> None:
        self.assertEqual(self.counted(failing={"e5" * 20}),
                         ({self.a: (7, "c7" * 20), self.d: (7, "c7" * 20)},
                          ["the batch merged in #5 counts no page: it cannot be recomputed: its taxonomy is not "
                           "readable"]))


class PlaceLines(unittest.TestCase):
    def test_lines_of_a_description(self) -> None:
        body = ("Graph: new\r\nPlace: MathlibExt/A/B -> Algebra/groups\r\n"
                "Not a Place: line\n  Place:   MathlibExt/A/C   ->   Algebra/groups | Group basics  \n")
        self.assertEqual(batch.place_lines(body), ["MathlibExt/A/B -> Algebra/groups",
                                                   "MathlibExt/A/C   ->   Algebra/groups | Group basics"])

    def test_lines_the_description_does_not_show_are_left_out(self) -> None:
        body = ("Place: MathlibExt/A/B -> Algebra/groups\n```\nPlace: MathlibExt/A/C -> Algebra/groups\n```\n"
                "~~~text\nPlace: MathlibExt/A/D -> Algebra/groups\n~~~\n<!-- one line: Place: MathlibExt/A/E -> "
                "Algebra/groups -->\n<!--\nPlace: MathlibExt/A/F -> Algebra/groups\n-->\nPlace: MathlibExt/A/G -> "
                "Algebra/rings\n")
        self.assertEqual(batch.place_lines(body), ["MathlibExt/A/B -> Algebra/groups",
                                                   "MathlibExt/A/G -> Algebra/rings"])
        # A longer fence holds a shorter run; an indented code block; a comment opened in the middle of a line.
        for hidden in ("````md\n```\nPlace: MathlibExt/A/B -> Algebra/groups\n```\n````\n",
                       "Example:\n\n    Place: MathlibExt/A/C -> Algebra/groups\n",
                       "Example:\n\n\tPlace: MathlibExt/A/C -> Algebra/groups\n",
                       "text <!--\nPlace: MathlibExt/A/D -> Algebra/groups\n-->\n",
                       "~~~~\n~~~ not a close\nPlace: MathlibExt/A/E -> Algebra/groups\n~~~~\n",
                       # A tab is four columns, a no-break space is no indentation and may not follow a closing fence,
                       # and Markdown ends a line only at a line feed or a carriage return.
                       "```\n\t```\nPlace: MathlibExt/A/B -> Algebra/groups\n```\n",
                       "```\n\u00a0```\nPlace: MathlibExt/A/B -> Algebra/groups\n```\n",
                       "```\n```\u00a0\nPlace: MathlibExt/A/B -> Algebra/groups\n```\n",
                       "Text\u2028Place: MathlibExt/A/B -> Algebra/groups\n",
                       "Text\x0cPlace: MathlibExt/A/B -> Algebra/groups\n"):
            with self.subTest(hidden=hidden):
                self.assertEqual(batch.place_lines(hidden + "Place: MathlibExt/A/G -> Algebra/rings\n"),
                                 ["MathlibExt/A/G -> Algebra/rings"])

    def test_lines_in_lists_quotations_headings_and_tables_are_read_for_the_notes(self) -> None:
        # GitHub shows none of them as a line of plain text, so visible_lines leaves them out: they get a note.
        for line in ("- Place: MathlibExt/A/B -> Algebra/groups", "* Place: MathlibExt/A/B -> Algebra/groups",
                     "1. Place: MathlibExt/A/B -> Algebra/groups", "> Place: MathlibExt/A/B -> Algebra/groups",
                     "> - Place: MathlibExt/A/B -> Algebra/groups", "## Place: MathlibExt/A/B -> Algebra/groups",
                     "| Place: MathlibExt/A/B -> Algebra/groups |"):
            with self.subTest(line=line):
                self.assertEqual(batch.place_lines(line + "\n"), ["MathlibExt/A/B -> Algebra/groups"])
        self.assertEqual(batch.place_lines("- Graph: af_x new\n", batch.GRAPH), ["af_x new"])
        # Emphasis or code around the label.
        for line in ("**Place:** MathlibExt/A/B -> Algebra/groups", "*Place:* MathlibExt/A/B -> Algebra/groups",
                     "`Place: MathlibExt/A/B -> Algebra/groups`", "- **Place:** MathlibExt/A/B -> Algebra/groups"):
            with self.subTest(line=line):
                self.assertEqual(batch.place_lines(line + "\n"), ["MathlibExt/A/B -> Algebra/groups"])

    def test_descriptions_read_with_gh(self) -> None:
        tools = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, tools, True)
        answer = {"data": {"repository": {
            "p1": {"number": 1, "body": "Place: A/B -> C/d\n", "bodyHTML": "<p>Place: A/B -&gt; C/d</p>",
                   "mergedAt": "2026-11-26T10:00:00Z", "lastEditedAt": None, "mergeCommit": {"oid": "a" * 40}},
            "p2": {"number": 2, "body": "Edited\n", "bodyHTML": "<p>Edited</p>", "mergedAt": "2026-11-26T10:00:00Z",
                   "lastEditedAt": "2026-11-26T11:00:00Z", "mergeCommit": {"oid": "b" * 40}},
            "p3": {"number": 3, "body": "Elsewhere\n", "bodyHTML": "<p>Elsewhere</p>",
                   "mergedAt": "2026-11-26T10:00:00Z", "lastEditedAt": None, "mergeCommit": {"oid": "f" * 40}}}}}
        (tools / "gh").write_text(f"#!/bin/sh\ncat <<'EOF'\n{json.dumps(answer)}\nEOF\n")
        (tools / "gh").chmod(0o755)
        path = os.environ["PATH"]
        os.environ["PATH"] = f"{tools}:{path}"
        self.addCleanup(os.environ.__setitem__, "PATH", path)
        found = batch.fetch_bodies([(1, "a" * 40), (2, "b" * 40), (3, "c" * 40)])
        # A pull request whose merge commit is not main's is left out; one edited after its merge is marked.
        self.assertEqual(sorted(found), [1, 2])
        self.assertEqual((found[1], found[1].html, found[1].edited), ("Place: A/B -> C/d\n", "<p>Place: A/B -&gt; C/d</p>",
                                                                      False))
        self.assertTrue(found[2].edited)

    def test_the_lines_github_shows_as_plain_text(self) -> None:
        # As GitHub renders descriptions: lines joined into a paragraph with <br>, entities escaped.
        shown = ('<p dir="auto">Graph: new<br>\nPlace: MathlibExt/A/B -&gt; Algebra/groups | Rings &amp; fields</p>\n'
                 '<p dir="auto">Place: MathlibExt/A/C -&gt; Algebra/groups</p>')
        self.assertEqual(batch.visible_lines(shown), ["MathlibExt/A/B -> Algebra/groups | Rings & fields",
                                                      "MathlibExt/A/C -> Algebra/groups"])
        for hidden in ('<div class="highlight"><pre>Place: MathlibExt/A/B -&gt; Algebra/groups</pre></div>',
                       '<pre><code>Place: MathlibExt/A/B -&gt; Algebra/groups\n</code></pre>',
                       '<ul dir="auto">\n<li>Place: MathlibExt/A/B -&gt; Algebra/groups</li>\n</ul>',
                       '<blockquote>\n<p dir="auto">Place: MathlibExt/A/B -&gt; Algebra/groups</p>\n</blockquote>',
                       '<details><summary>More</summary>\n<p dir="auto">Place: MathlibExt/A/B -&gt; Algebra/groups</p>'
                       '\n</details>',
                       '<p dir="auto">Place: <code>MathlibExt/A/B</code> -&gt; Algebra/groups</p>',
                       '<p dir="auto">Place: MathlibExt/A/B -&gt; Algebra/groups <em>now</em></p>',
                       '<p dir="auto"><em>Note<br>\nPlace: MathlibExt/A/B -&gt; Algebra/groups</em></p>',
                       '<p dir="auto">Text Place: MathlibExt/A/B -&gt; Algebra/groups</p>'):
            with self.subTest(hidden=hidden):
                self.assertEqual(batch.visible_lines(hidden + '\n<p dir="auto">Place: MathlibExt/A/G -&gt; '
                                                     'Algebra/rings</p>'), ["MathlibExt/A/G -> Algebra/rings"])

    def test_a_module_a_field_and_maybe_a_topic(self) -> None:
        self.assertEqual(batch.parse_place("MathlibExt/Algebra/Rings -> Algebra/groups"),
                         ("MathlibExt/Algebra/Rings", "Algebra/groups", None))
        self.assertEqual(batch.parse_place("MathlibExt/Algebra/Rings -> Algebra/groups/finite | Rings: a, b (c) – d's"),
                         ("MathlibExt/Algebra/Rings", "Algebra/groups/finite", "Rings: a, b (c) – d's"))

    def test_anything_else_is_refused_without_repeating_it(self) -> None:
        for value in ("MathlibExt/Algebra/Rings Algebra/groups",
                      "MathlibExt/Algebra/Rings ->",
                      "MathlibExt/Algebra/Rings -> Algebra/groups |",
                      "MathlibExt/Algebra/Rings -> Algebra/groups extra words",
                      "Mathlib/Algebra/Group -> Algebra/groups",
                      "MathlibExt/Algebra/Rings.lean -> Algebra/groups",
                      # A module is named without the library/ folder its file is in.
                      "library/MathlibExt/Algebra/Rings.lean -> Algebra/groups",
                      "library/MathlibExt/Algebra/Rings -> Algebra/groups",
                      "MathlibExt -> Algebra/groups",
                      "MathlibExt\\Algebra\\Rings -> Algebra/groups",
                      "@octocat -> Algebra/groups",
                      "MathlibExt/Algebra/R@x -> Algebra/groups",
                      "MathlibExt/Algebra/Rings -> Algebra/groups | " + "T" * 161,
                      "MathlibExt/Algebra/Rings -> Algebra/groups | T\x07",
                      "MathlibExt/Algebra/Rings -> Algebra/groups | Fixes #1",
                      "MathlibExt/Algebra/Rings -> Algebra/groups | cc @octocat",
                      "MathlibExt/Algebra/Rings -> Algebra/groups | Units <b>x</b>",
                      "MathlibExt/Algebra/Rings -> Algebra/groups | Rings: a | b",
                      "MathlibExt/Algebra/Rings -> Algebra/groups | [Rings](x)",
                      "MathlibExt/Algebra/Rings -> Algebra/groups | `Rings`",
                      "MathlibExt/Algebra/Rings -> Algebra/groups | Fixes https://example.invalid/issues/1",
                      "MathlibExt/Algebra/Rings -> Algebra/groups | The $x_ bound",
                      "MathlibExt/Algebra/Rings -> Algebra/groups | Where $G = $ stands"):
            with self.subTest(value=value), self.assertRaises(ValueError) as caught:
                batch.parse_place(value)
            for part in value.split():
                if len(part) >= 5:
                    self.assertNotIn(part, str(caught.exception))


TAXONOMY_TEXT = ('{\n "schema": "atlas-wiki-taxonomy/v1",\n "subjects": {"Algebra": {"fields": []}},\n'
                 ' "placements": {\n'
                 '  "MathlibExt/B": {"to": "Algebra/groups", "title": "B"},\n'
                 '  "MathlibExt/D": {"to": "Algebra/groups", "title": "D"},\n'
                 '  "MathlibExt/C": {"to": "Algebra/groups", "title": "C"}\n'
                 ' },\n "mathlib_exclusions": {}\n}\n')


class EditPlacements(unittest.TestCase):
    def test_an_entry_goes_after_the_last_one_before_it(self) -> None:
        spot = {"to": "Algebra/groups", "title": "Ç"}
        edited = batch.edit_placements(TAXONOMY_TEXT, {"MathlibExt/Ca": spot}, [])
        # After MathlibExt/C, the last entry before it in the file's own order, which is not sorted: one line added,
        # and a comma where a line stopped being the last.
        self.assertEqual(edited, TAXONOMY_TEXT.replace(
            '"title": "C"}\n', '"title": "C"},\n  "MathlibExt/Ca": {"to": "Algebra/groups", "title": "Ç"}\n'))
        # After the greatest module before its own, MathlibExt/D, wherever the file has it, not after the last line
        # whose module sorts before it.
        self.assertEqual(batch.edit_placements(TAXONOMY_TEXT, {"MathlibExt/E": spot}, []), TAXONOMY_TEXT.replace(
            '"title": "D"},\n', '"title": "D"},\n  "MathlibExt/E": {"to": "Algebra/groups", "title": "Ç"},\n'))
        first = batch.edit_placements(TAXONOMY_TEXT, {"MathlibExt/A": spot}, [])
        self.assertEqual(first, TAXONOMY_TEXT.replace(
            ' "placements": {\n', ' "placements": {\n  "MathlibExt/A": {"to": "Algebra/groups", "title": "Ç"},\n'))
        self.assertEqual(json.loads(first)["placements"]["MathlibExt/A"], spot)

    def test_a_dropped_entry_takes_only_its_line(self) -> None:
        self.assertEqual(batch.edit_placements(TAXONOMY_TEXT, {}, ["MathlibExt/D"]),
                         TAXONOMY_TEXT.replace('  "MathlibExt/D": {"to": "Algebra/groups", "title": "D"},\n', ""))
        # The last entry: the one before it loses its comma.
        self.assertEqual(batch.edit_placements(TAXONOMY_TEXT, {}, ["MathlibExt/C"]),
                         TAXONOMY_TEXT.replace('"title": "D"},\n  "MathlibExt/C": {"to": "Algebra/groups", "title": "C"}\n',
                                               '"title": "D"}\n'))
        self.assertEqual(batch.edit_placements(TAXONOMY_TEXT, {}, []), TAXONOMY_TEXT)

    def test_it_refuses_what_it_cannot_do_exactly(self) -> None:
        spot = {"to": "Algebra/groups", "title": "B"}
        with self.assertRaises(ValueError):
            batch.edit_placements(TAXONOMY_TEXT, {"MathlibExt/B": spot}, [])
        with self.assertRaises(ValueError):
            batch.edit_placements(TAXONOMY_TEXT, {}, ["MathlibExt/Z"])
        with self.assertRaises(ValueError):
            batch.edit_placements(TAXONOMY_TEXT.replace('  "MathlibExt/D"', '  "MathlibExt/D" '), {}, [])

    def test_an_entry_over_several_lines_keeps_them(self) -> None:
        text = TAXONOMY_TEXT.replace('  "MathlibExt/D": {"to": "Algebra/groups", "title": "D"},\n',
                                     '  "MathlibExt/D": {\n    "to": "Algebra/groups",\n    "title": "D"\n  },\n')
        spot = {"to": "Algebra/groups", "title": "E"}
        self.assertEqual(batch.edit_placements(text, {}, []), text)
        # After it, the new line; its own lines, comma included, stay as they are.
        self.assertEqual(batch.edit_placements(text, {"MathlibExt/E": spot}, []), text.replace(
            '"title": "D"\n  },\n', '"title": "D"\n  },\n  "MathlibExt/E": {"to": "Algebra/groups", "title": "E"},\n'))
        # Dropped, it loses all its lines; as the last entry, it gains or loses only its comma.
        self.assertEqual(batch.edit_placements(text, {}, ["MathlibExt/D"]), TAXONOMY_TEXT.replace(
            '  "MathlibExt/D": {"to": "Algebra/groups", "title": "D"},\n', ""))
        last = text.replace('  },\n  "MathlibExt/C": {"to": "Algebra/groups", "title": "C"}\n', '  }\n')
        self.assertEqual(batch.edit_placements(text, {}, ["MathlibExt/C"]), last)
        self.assertEqual(batch.edit_placements(last, {"MathlibExt/Z": spot}, []), last.replace(
            '"title": "D"\n  }\n', '"title": "D"\n  },\n  "MathlibExt/Z": {"to": "Algebra/groups", "title": "E"}\n'))
        with self.assertRaises(ValueError):
            batch.edit_placements(text.replace('    "title": "D"\n  },\n', '    "title": "D"\n'), {}, [])

    def test_the_committed_taxonomy_round_trips(self) -> None:
        text = (ROOT / "scripts" / "taxonomy.json").read_text(encoding="utf-8")
        self.assertEqual(batch.edit_placements(text, {}, []), text)


class ReportSections(unittest.TestCase):
    def test_the_items_of_each_section_the_sync_prints(self) -> None:
        titles = dict(sync.REPORT)
        output = (f"{titles['added']}: 2\n  a.md\n  b.md\n{titles['replaced']}: 1\n  Algebra/x: - [Old](old.md)\n"
                  f"{titles['appended']}: 0\nerror: something\n  not an item\n")
        self.assertEqual(batch.report_sections(output), {"added": ["a.md", "b.md"],
                                                         "replaced": ["Algebra/x: - [Old](old.md)"], "appended": []})


class InTopic(unittest.TestCase):
    def test_a_page_in_the_topic_or_alone_in_the_field(self) -> None:
        for page, expected in (("Algebra/groups/sylow-theorems/sylow.md", True),
                               ("Algebra/groups/part-02/sylow-theorems/part-01/sylow.md", True),
                               ("Algebra/groups/sylow.md", True), ("Algebra/groups/part-03/sylow.md", True),
                               ("Algebra/groups/group-basics/sylow.md", False),
                               ("Algebra/groups-extra/sylow-theorems/sylow.md", False),
                               ("Algebra/not-yet-classified/sylow/sylow.md", False)):
            with self.subTest(page=page):
                self.assertEqual(batch.in_topic(page, "Algebra/groups", "Sylow theorems"), expected)

    def test_parts_within_parts_are_passed_over_as_one_part_is(self) -> None:
        for page, expected in (("Algebra/groups/part-02/part-04/sylow-theorems/sylow.md", True),
                               ("Algebra/groups/part-02/part-04/part-01/sylow-theorems/x/sylow.md", True),
                               ("Algebra/groups/part-02/part-04/sylow.md", True),
                               ("Algebra/groups/part-02/part-04/group-basics/sylow.md", False)):
            with self.subTest(page=page):
                self.assertEqual(batch.in_topic(page, "Algebra/groups", "Sylow theorems"), expected)
                self.assertEqual(batch.in_topic_folder(page, "Algebra/groups", "Sylow theorems"),
                                 expected and not page.endswith("part-04/sylow.md"))

    def test_a_folder_whose_page_carries_the_topic_s_title_is_its_folder(self) -> None:
        field, title = "Biology/mathematical-neuroscience", "Neural coding, decision making and brain networks"
        headings = {f"{field}/part-02": "Information, causation and spike-train statistics",
                    f"{field}/part-02/part-04": title, f"{field}/part-02/part-04/brain-and-cognitive-science":
                    "Brain and cognitive science", f"{field}/coding": title, f"{field}/other": "Other"}
        heading = headings.get
        for page, by_title in ((f"{field}/part-02/part-04/brain-and-cognitive-science/memory/recognition.md", True),
                               (f"{field}/part-02/part-04/x.md", True),
                               (f"{field}/coding/x.md", True), (f"{field}/part-02/coding/x.md", False),
                               (f"{field}/other/x.md", False),
                               (f"{field}/part-02/actual-causation/x.md", False)):
            with self.subTest(page=page):
                # Without the folder pages' titles, only the title's slug names the topic's folder, as before: a page
                # right in the field's parts is where a topic of one page goes, in no topic's folder.
                self.assertFalse(batch.in_topic_folder(page, field, title))
                self.assertEqual(batch.in_topic(page, field, title), page.endswith("/part-02/part-04/x.md"))
                self.assertEqual(batch.in_topic(page, field, title, heading=heading), by_title)
                self.assertEqual(batch.in_topic_folder(page, field, title, heading=heading), by_title)
        # A folder a placement names stays the one folder, whatever the titles say.
        self.assertFalse(batch.in_topic(f"{field}/coding/x.md", field, title, "named", heading))
        self.assertTrue(batch.in_topic(f"{field}/named/x.md", field, title, "named", heading))
        # The slug still names the topic's folder, and a page right in the field or its parts is still in a topic of
        # one page.
        slug = batch.wiki.slugify(title)
        self.assertTrue(batch.in_topic(f"{field}/part-02/{slug}/x.md", field, title, heading=heading))
        self.assertTrue(batch.in_topic(f"{field}/part-02/x.md", field, title, heading=heading))
        self.assertFalse(batch.in_topic_folder(f"{field}/part-02/x.md", field, title, heading=heading))

    def test_a_page_is_in_the_innermost_topic_folder_on_its_path_only(self) -> None:
        # A part whose page carries one topic's title holds a folder of another topic: a page in that folder is in
        # the inner topic, not in both; a page elsewhere in the part is in the outer one.
        field = "Biology/mathematical-neuroscience"
        outer, inner = "Neural coding, decision making and brain networks", "Brain and cognitive science"
        heading = {f"{field}/part-02": "Information, causation and spike-train statistics",
                   f"{field}/part-02/part-04": outer,
                   f"{field}/part-02/part-04/brain-and-cognitive-science": inner}.get
        topics = {(outer, None), (inner, None)}
        for page, home in ((f"{field}/part-02/part-04/brain-and-cognitive-science/perception/x.md", inner),
                           (f"{field}/part-02/part-04/brain-and-cognitive-science/x.md", inner),
                           (f"{field}/part-02/part-04/copula-models-of-spike-counts/x.md", outer),
                           (f"{field}/part-02/part-04/x.md", outer)):
            for title in (outer, inner):
                with self.subTest(page=page, title=title):
                    self.assertEqual(batch.in_topic(page, field, title, None, heading, topics), title == home)
                    self.assertEqual(batch.in_topic_folder(page, field, title, None, heading, topics), title == home)
            self.assertEqual(batch.topic_of_page(page, field, heading, topics), (frozenset({home}), None))
        # Outside the part, and in a part that carries no topic's title, a page is in a topic's folder or right in
        # the field, as before.
        self.assertIsNone(batch.topic_of_page(f"{field}/part-02/x.md", field, heading, topics))
        self.assertTrue(batch.in_topic(f"{field}/part-02/x.md", field, inner, None, heading, topics))
        self.assertFalse(batch.in_topic(f"{field}/part-02/actual-causation/x.md", field, inner, None, heading, topics))

    def test_the_title_a_named_folder_s_page_carries_is_that_topic_s_too(self) -> None:
        # littles-law/ is the slug of one topic's title and carries another's: the two are one topic, so that a page
        # the sync gives the second (titled_home) is in its topic.
        field = "Probability/queueing-theory"
        slugged, carried = "Littles Law", "Little's law"
        heading = {f"{field}/littles-law": carried}.get
        topics = {(slugged, None), (carried, None)}
        page = f"{field}/littles-law/x.md"
        for title in (slugged, carried):
            with self.subTest(title=title):
                self.assertTrue(batch.in_topic(page, field, title, None, heading, topics))
                self.assertTrue(batch.in_topic_folder(page, field, title, None, heading, topics))
        self.assertEqual(batch.topic_of_page(page, field, heading, topics), (frozenset({slugged, carried}), None))
        # Without the page's title, the slug alone names the folder, as before.
        self.assertFalse(batch.in_topic(page, field, carried, None, None, topics))
        # A folder a key names: the title its page carries is that topic's too.
        keyed, other = ("Cohomology of profinite groups", "profinite-group-cohomology"), "Profinite group cohomology"
        heading = {f"{field}/profinite-group-cohomology": other}.get
        topics = {keyed, (other, None)}
        page = f"{field}/profinite-group-cohomology/x.md"
        self.assertTrue(batch.in_topic(page, field, keyed[0], keyed[1], heading, topics))
        self.assertTrue(batch.in_topic(page, field, other, None, heading, topics))
        self.assertEqual(batch.topic_of_page(page, field, heading, topics),
                         (frozenset({keyed[0], other}), "profinite-group-cohomology"))

    def test_titles_whose_slugs_name_one_folder_are_one_topic(self) -> None:
        field = "Biology/population-genetics/selection-migration-and-transmission"
        one, other = "Selection drives and polygenic adaptation", "Selection, drives, and polygenic adaptation"
        self.assertEqual(batch.wiki.slugify(one), batch.wiki.slugify(other))
        page = f"{field}/{batch.wiki.slugify(one)}/x.md"
        topics = {(one, None), (other, None)}
        for title in (one, other):
            self.assertTrue(batch.in_topic_folder(page, field, title, None, None, topics))
        self.assertEqual(batch.topic_of_page(page, field, None, topics), (frozenset({one, other}), None))


class TopicFolder(unittest.TestCase):
    def test_a_topic_s_named_folder_is_its_topic_folder(self) -> None:
        field, title = "TheoryOfComputation/pseudorandomness-and-one-way-functions", \
            "Inaccessible entropy and universal one-way hashing"
        whole, cut = "inaccessible-entropy-and-universal-one-way-hashing", batch.wiki.slugify(title)
        page = f"{field}/{whole}/enhanced-target-collision-resistance.md"
        for check in (batch.in_topic, batch.in_topic_folder):
            with self.subTest(check=check.__name__):
                # Without the folder, the title's slug, as before; with it, that folder and no other.
                self.assertFalse(check(page, field, title))
                self.assertTrue(check(page, field, title, whole))
                # The named folder is one folder, right in the field: a folder of its name in a part is another.
                self.assertFalse(check(f"{field}/part-02/{whole}/x.md", field, title, whole))
                self.assertFalse(check(f"{field}/{cut}/x.md", field, title, whole))
                self.assertTrue(check(f"{field}/{cut}/x.md", field, title))
        # A topic of one page sits right in the field, unless its placements name a folder: then it is in it too.
        self.assertTrue(batch.in_topic(f"{field}/x.md", field, title))
        self.assertFalse(batch.in_topic(f"{field}/x.md", field, title, whole))


class FolderSurvives(unittest.TestCase):
    def test_a_new_placement_names_its_topic_s_folder(self) -> None:
        plan = batch.PlacementPlan(added=[batch.Placement("MathlibExt/New", "Field/f", "Topic", "#1", "named-folder"),
                                          batch.Placement("MathlibExt/Other", "Field/f", "Short", "#2")])
        self.assertEqual(plan.entries(),
                         {"MathlibExt/New": {"to": "Field/f", "title": "Topic", "folder": "named-folder"},
                          "MathlibExt/Other": {"to": "Field/f", "title": "Short"}})
        text = ('{\n "schema": "atlas-wiki-taxonomy/v1",\n "subjects": {},\n "placements": {\n'
                '  "MathlibExt/Old": {"to": "Field/f", "title": "Topic", "folder": "named-folder"}\n'
                ' },\n "mathlib_exclusions": {}\n}\n')
        edited = json.loads(batch.edit_placements(text, plan.entries(), ["MathlibExt/Old"]))
        self.assertEqual(batch.wiki.topic_folders(edited["placements"]), {("Field/f", "Topic"): "named-folder"})


class CarriedFolders(unittest.TestCase):
    def test_a_live_placement_takes_over_the_folder_of_a_dropped_one(self) -> None:
        topic = {"to": "Field/f", "title": "Topic"}
        placements = {"MathlibExt/Gone": {**topic, "folder": "home"}, "MathlibExt/Stays": topic,
                      "MathlibExt/Other": {"to": "Field/f", "title": "Other", "folder": "away"}}
        carried = batch.carried_folders(placements, ["MathlibExt/Gone", "MathlibExt/Other"], {})
        # The topic that keeps a placement keeps its folder on it; one with none left has no pages to move.
        self.assertEqual([(key, entry) for key, entry, _ in carried],
                         [("MathlibExt/Stays", {**topic, "folder": "home"})])
        self.assertIn("now names the folder `home` of topic 'Topic'", carried[0][2])
        # A surviving or added placement that names the folder is enough.
        self.assertEqual(batch.carried_folders(placements, ["MathlibExt/Gone"],
                                               {"MathlibExt/New": {**topic, "folder": "home"}}), [])
        self.assertEqual(batch.carried_folders({**placements, "MathlibExt/Stays": {**topic, "folder": "home"}},
                                               ["MathlibExt/Gone"], {}), [])
        # The edit drops the gone placement for good and rewrites the live one: the gone module places nothing more.
        plan = batch.PlacementPlan(dropped=["MathlibExt/Gone"],
                                   carried={"MathlibExt/Stays": {**topic, "folder": "home"}})
        text = ('{\n "schema": "atlas-wiki-taxonomy/v1",\n "subjects": {},\n "placements": {\n'
                '  "MathlibExt/Gone": {"to": "Field/f", "title": "Topic", "folder": "home"},\n'
                '  "MathlibExt/Stays": {"to": "Field/f", "title": "Topic"}\n'
                ' },\n "mathlib_exclusions": {}\n}\n')
        edited = json.loads(batch.edit_placements(text, *plan.edits()))["placements"]
        self.assertEqual(edited, {"MathlibExt/Stays": {**topic, "folder": "home"}})


class FolderChecks(unittest.TestCase):
    def test_edited_placements_are_checked_with_the_subjects_before_any_write(self) -> None:
        text = ('{\n "schema": "atlas-wiki-taxonomy/v1",\n "subjects": {"Algebra": {"fields": [{"slug": "groups", '
                '"title": "Groups", "subfields": [{"slug": "sub", "title": "Sub"}]}]}},\n "placements": {\n'
                '  "MathlibExt/B": {"to": "Algebra/groups", "title": "B"}\n },\n "mathlib_exclusions": {}\n}\n')
        for spot in ({"to": "Algebra/groups", "title": "Topic", "folder": "sub"},
                     {"to": "Algebra/groups", "title": "Groups", "folder": "elsewhere"}):
            with self.subTest(spot=spot), self.assertRaises(SystemExit):
                batch.edit_placements(text, {"MathlibExt/New": spot}, [])
        fine = {"to": "Algebra/groups", "title": "Topic", "folder": "elsewhere"}
        edited = json.loads(batch.edit_placements(text, {"MathlibExt/New": fine}, []))
        self.assertEqual(edited["placements"]["MathlibExt/New"], fine)


class Fields(unittest.TestCase):
    def test_fields_and_subfields(self) -> None:
        taxonomy = {"subjects": {"Algebra": {"fields": [{"slug": "groups", "subfields": [{"slug": "finite"}]},
                                                        {"slug": "rings", "subfields": []}]}}}
        self.assertEqual(batch.fields_of(taxonomy), {"Algebra/groups", "Algebra/groups/finite", "Algebra/rings"})

    def test_subfields_at_any_depth(self) -> None:
        taxonomy = {"subjects": {"Algebra": {"fields": [{"slug": "groups", "subfields": [
            {"slug": "finite", "subfields": [{"slug": "sylow", "subfields": [{"slug": "p-groups"}]}]}]}]}}}
        self.assertEqual(batch.fields_of(taxonomy), {
            "Algebra/groups", "Algebra/groups/finite", "Algebra/groups/finite/sylow",
            "Algebra/groups/finite/sylow/p-groups"})


class Describe(unittest.TestCase):
    def describe(self, plan=None, links=None, report=None, full=False, folders=(), levels=()) -> str:
        with patch.object(batch, "changed_between", return_value=[]):
            return batch.describe("c" * 40, "b" * 40, "h" * 40, plan or batch.PlacementPlan(), report or {}, {},
                                  links or batch.LinkPlan(), full=full, folders=folders, levels=levels)

    def test_the_pages_linked_already_fit_in_a_description(self) -> None:
        pointer = f"`python3 scripts/graph/graph_batch.py verify {'c' * 40}`, run from a checkout of `main`, prints them all."
        # Their ids, by pull request, while the description stays short enough for GitHub.
        short = self.describe(links=batch.LinkPlan(linked={"af_" + "1" * 24: [7, 9], "af_" + "2" * 24: [7]}))
        self.assertIn(f"Pages linked already, 2, by the pull request that names them:\n\n```text\n#7: af_{'1' * 24} "
                      f"af_{'2' * 24}\n#9: af_{'1' * 24}\n```\n", short)
        self.assertNotIn(pointer, short)
        # Else how many, with what the other ids are, the pull requests aside, and where to read them in full.
        # The reasons say which pages a page's own dependency sections link, and which declaration a page holds back:
        # the short form counts the pages by the kind of reason.
        gaps = [(f"af_{number:024x}", [8 + number % 2], f"its own dependency sections link {1 + number % 3} page(s), "
                 f"such as `../p{number}.md`, and the batch cannot tell whether the declaration's Lean records them: "
                 f"linking it is an editor's call; #{8 + number % 2} adds no candidate the batch would give a page")
                for number in range(3000, 3100)]
        held = [(f"af_{number:024x}", [10], f"it holds `Ext.held_{number}` back: relinking it is an editor's call; #10 "
                 "adds no candidate the batch would give a page") for number in range(3100, 3105)]
        links = batch.LinkPlan(linked={f"af_{number:024x}": [7] for number in range(3000)},
                               unchanged=gaps + held + [("af_" + "f" * 24, [9], "no row has this article id")])
        long = self.describe(links=links)
        self.assertIn("### Pages named on `Graph:` lines, left as they are\n\n3000 ids name pages linked already; 5 ids: "
                      "it holds … back: relinking it is an editor's call; #N adds no candidate the batch would give a "
                      "page; 100 ids: its own dependency sections link other pages, and the batch cannot tell whether "
                      "the declaration's Lean records them: linking it is an editor's call; #N adds no candidate the "
                      f"batch would give a page; 1 ids: no row has this article id, too many to list here: {pointer}\n",
                      long)
        self.assertLess(len(long), batch.BODY_LIMIT)
        whole = self.describe(links=links, full=True)
        self.assertIn(f"af_{'f' * 24} (#9): no row has this article id", whole)
        self.assertIn("such as ../p3000.md, and the batch", whole)
        self.assertGreater(len(whole), batch.BODY_LIMIT)

    def test_the_pages_an_earlier_batch_left_are_counted_under_it_past_the_bound(self) -> None:
        # Past the bound with every list at its shortest, the pages that earlier merged batches left the same way are
        # counted under them, a line for each such batch: the description keeps within the bound, every other page
        # keeps its line, and the full description lists them all.
        folder = "ComputerScience/heuristic-search-and-planning/markov-decision-processes/history-dependent-policies"
        left = [(f"af_{number:024x}", f"{folder}/page-{number}.md", f"#{10000 + number % 7} adds 3 documented "
                 "declarations in its topic that could state it", [f"Ext.d{number}_{k}" for k in range(3)])
                for number in range(500)]
        earlier = {article: (11301 if number < 300 else 11821, "e" * 40) for number, (article, *_) in enumerate(left)
                   if number < 480}
        plain = self.describe(links=batch.LinkPlan(left=left))
        self.assertTrue(batch.too_long(plain))
        counted = self.describe(links=batch.LinkPlan(left=left, earlier=earlier))
        self.assertFalse(batch.too_long(counted))
        self.assertIsNone(batch.body_problem(counted))
        pointer = f"`python3 scripts/graph/graph_batch.py verify {'c' * 40}` prints them"
        self.assertIn(f"- 300 pages that batch #11301 also left; {pointer}\n", counted)
        self.assertIn(f"- 180 pages that batch #11821 also left; {pointer}\n", counted)
        for number in range(480, 500):
            self.assertIn(f"- `{folder}/page-{number}.md`, #{10000 + number % 7}: several candidates in its topic; 3 "
                          "given no page\n", counted)
        self.assertNotIn(f"`{folder}/page-0.md`", counted)
        self.assertIn("are counted under that batch instead of each having a line; pages newly left, pages this batch "
                      "releases declarations for and pages whose reason changed keep theirs, and `verify` prints the "
                      "full lists ([Graph-sync batches](docs/graph/maintaining.md#graph-sync-batches)).", counted)
        whole = self.describe(links=batch.LinkPlan(left=left, earlier=earlier), full=True)
        self.assertEqual(whole.count(f"(`{folder}/page-"), 500)
        self.assertNotIn("also left;", whole)
        # Within the bound, nothing is counted: each page keeps its line.
        few = left[:40]
        within = self.describe(links=batch.LinkPlan(left=few, earlier={article: earlier[article]
                                                                        for article, *_ in few}))
        self.assertNotIn("also left;", within)
        self.assertIn(f"`{folder}/page-0.md`", within)

    def test_the_compact_form_only_past_the_bound_with_every_page_by_its_id(self) -> None:
        folder = "ComputerScience/heuristic-search-and-planning/markov-decision-processes/history-dependent-policies"

        def page(number: int, prs: str) -> tuple:
            return (f"af_{number:024x}", f"{folder}/page-{number}.md", f"{prs} adds 3 documented declarations in its "
                    "topic that could state it", [f"Ext.d{number}_{k}" for k in range(3)])

        left = [page(number, f"#{10000 + number % 7}") for number in range(480)]
        left += [(f"af_{number:024x}", f"{folder}/page-{number}.md", f"#{10000 + number % 7}, #20000 name it, and the "
                  "batch does not choose between them", ["Ext.x"]) for number in range(480, 500)]
        # While the line a page, or the earlier batches' count, fits, the compact form is never used.
        earlier = {article: (11301, "e" * 40) for article, *_ in left[:470]}
        counted = self.describe(links=batch.LinkPlan(left=left, earlier=earlier))
        self.assertIn("- 470 pages that batch #11301 also left;", counted)
        self.assertEqual(counted.left_form, "counted")
        self.assertEqual(self.describe(links=batch.LinkPlan(left=left, earlier=earlier, compact=True)), counted)
        # Past the bound even with them: every page by its article id and the pull requests that name it, on a line for
        # each kind of reason, within the bound.
        self.assertTrue(batch.too_long(self.describe(links=batch.LinkPlan(left=left))))
        compact = self.describe(links=batch.LinkPlan(left=left, compact=True))
        self.assertFalse(batch.too_long(compact))
        self.assertEqual(compact.left_form, "compact")
        self.assertIn(batch.COMPACT_FORM, compact)
        self.assertIn("gives no page to the declarations withheld for it, which may state it", compact)
        lines = [line for line in compact.splitlines() if line.startswith("- several ")]
        self.assertEqual([line.split(": ", 1)[0] for line in lines],
                         ["- several candidates in its topic (480)", "- several pull requests name it (20)"])
        self.assertNotIn(f"`{folder}/page-0.md`", compact)
        # Every page's id and pull requests come back out of it.
        found = {match[0]: [int(n) for n in match[1].replace("#", "").split(", ")]
                 for line in lines for match in re.findall(r"`(af_[0-9a-f]{24})` \(([^)]*)\)", line)}
        self.assertEqual(found, {article: batch.left_reason(why)[0] for article, _, why, _ in left})
        whole = self.describe(links=batch.LinkPlan(left=left, compact=True), full=True)
        self.assertEqual(whole.count(f"(`{folder}/page-"), 500)
        self.assertNotIn(batch.COMPACT_FORM, whole)
        # The compact form comes after every other list's shortest form: here the released declarations' list gives way,
        # and the earlier batch's count then fits, so it is never taken.
        names = tuple(f"Ext.released_declaration_with_a_long_name_{k:03d}" for k in range(150))
        released = [batch.Released("af_" + "f" * 24, f"{folder}/split.md", 99, "Ext.kept", names, ("Ext.kept",), False)]
        mixed = left[:370]
        earlier = {article: (11301, "e" * 40) for article, *_ in mixed[:60]}
        counted = self.describe(links=batch.LinkPlan(left=mixed, earlier=earlier, released=released))
        self.assertFalse(batch.too_long(counted))
        self.assertIn(batch.COUNTED_FORM, counted)
        self.assertNotIn(f"`{names[-1]}`", counted)
        self.assertEqual(self.describe(links=batch.LinkPlan(left=mixed, earlier=earlier, released=released,
                                                            compact=True)), counted)
        self.assertEqual(counted.left_form, "counted")
        # The form describe took, not the text: a topic title that reads as the compact form's sentence names none.
        titled = self.describe(plan=batch.PlacementPlan(added=[batch.Placement("Ext/M", "A/b", batch.COMPACT_FORM,
                                                                                 "#1")]),
                               links=batch.LinkPlan(compact=True))
        self.assertIn(batch.COMPACT_FORM, titled)
        self.assertEqual(titled.left_form, "")
        self.assertEqual(self.describe(links=batch.LinkPlan(left=left[:3])).left_form, "")

    def test_the_bound_counts_utf8_bytes(self) -> None:
        # Text past the bound in UTF-8 bytes, though not in characters: the lists give way, in their order, until the
        # bytes fit; counted in characters, nothing would.
        self.assertEqual(batch.BODY_LIMIT, 58000)
        self.assertEqual(batch.size("a–≤→“é”"), 18)

        def pages(count: int) -> list:
            return [(f"af_{k:024x}", f"Analysis/real-analysis/fonctions-réelles/page-{k}.md",
                     f"#{1000 + k} adds 2 documented declarations in its topic that could state it; its sources say "
                     "“f(x) ≤ g(x) → h(x)” – Bézout–Écalle–Gödel, “≥ ≠ ≈”", [f"Ext.é{k}_a", f"Ext.é{k}_b"])
                    for k in range(count)]

        plan = batch.PlacementPlan(dropped=[f"MathlibExt/Gone/M{k}" for k in range(60)])
        whole = self.describe(plan, batch.LinkPlan(left=pages(183)), full=True)
        self.assertLess(len(whole.removesuffix("\n")), batch.BODY_LIMIT)
        self.assertTrue(batch.too_long(whole))
        text = self.describe(plan, batch.LinkPlan(left=pages(183)))
        self.assertFalse(batch.too_long(text))
        # The dropped placements give way first; the planned pages left for an editor, last, keep every line.
        self.assertIn("60 placements dropped, too many to list here:", text)
        self.assertIn(f"- `af_{0:024x}` (`Analysis/real-analysis/fonctions-réelles/page-0.md`)", text)
        with patch.object(batch, "size", len):
            self.assertEqual(self.describe(plan, batch.LinkPlan(left=pages(183))), whole)
        # A few more, and the left list gives way too, to a line a page.
        text = self.describe(plan, batch.LinkPlan(left=pages(190)))
        self.assertFalse(batch.too_long(text))
        self.assertNotIn("(`Analysis/real-analysis/fonctions-réelles/page-0.md`)", text)
        self.assertIn("- `Analysis/real-analysis/fonctions-réelles/page-0.md`, #1000:", text)

    def test_the_kind_of_a_reason(self) -> None:
        self.assertEqual(batch.reason_kind("its own dependency sections link 3 page(s), such as `../a b.md`, and the "
                                           "batch cannot tell whether the declaration's Lean records them: linking it is "
                                           "an editor's call; #9102 adds no candidate the batch would give a page"),
                         "its own dependency sections link other pages, and the batch cannot tell whether the "
                         "declaration's Lean records them: linking it is an editor's call; #N adds no candidate the "
                         "batch would give a page")
        # A fixed word in code stays, without its backticks, as in the full form.
        self.assertEqual(batch.reason_kind("#7 adds one documented declaration in its topic that could state it, "
                                           "`Ext.a`, which `main` had before this batch's base"),
                         "#N adds one documented declaration in its topic that could state it, …, which main had before "
                         "this batch's base")
        # A declaration with no namespace is a page's own too.
        self.assertEqual(batch.reason_kind("it holds `held_decl` back: relinking it is an editor's call"),
                         "it holds … back: relinking it is an editor's call")
        self.assertEqual(batch.reason_kind("#9937, #10600 name it, and the batch does not choose between them"),
                         "#N name it, and the batch does not choose between them")
        self.assertEqual(batch.reason_kind("no row has this article id"), "no row has this article id")

    def test_the_line_of_a_page_left_for_an_editor(self) -> None:
        # The page, the pull requests that name it, outside code, the short names of its reason, how many it withholds.
        self.assertEqual(batch.left_line("A/b.md", "#9937, #10600 name it, and the batch does not choose between them; "
                                         "it is a node still to expand: expanding or linking it is an editor's call",
                                         ["Ext.a", "Ext.b"]),
                         "- `A/b.md`, #9937, #10600: several pull requests name it; a node still to expand; 2 given no "
                         "page")
        self.assertEqual(batch.left_line("A/b.md", "#10533 names it; its own dependency sections link 3 page(s), such as "
                                         "`#12.md`, and the batch cannot tell whether the declaration's Lean records "
                                         "them: linking it is an editor's call", ["Ext.a"]),
                         "- `A/b.md`, #10533: its own dependency sections link pages; 1 given no page")
        self.assertEqual(batch.left_line("A/b.md", "`Ext.a`, the one declaration in its topic that #26 adds and that could "
                                         "state it, is gone or deprecated on `main` now: compare what replaced it, if "
                                         "anything, with the page", []),
                         "- `A/b.md`, #26: a candidate is gone or deprecated")
        # A clause ends at a "; " outside code only.
        self.assertEqual(batch.left_line("A/c.md", "#6 names it; it holds `Ext.«a; b»` back: relinking it is an "
                                         "editor's call", []), "- `A/c.md`, #6: it holds a declaration back")
        # A clause no phrase names is given by its kind, beside those it names.
        self.assertEqual(batch.left_line("A/b.md", "#1, #2 name it, and the batch does not choose between them; it is "
                                         "some new reason: `A/c.md` an editor's call", ["x"]),
                         "- `A/b.md`, #1, #2: several pull requests name it; it is some new reason: … an editor's call; "
                         "1 given no page")
        # A reason none of the phrases names is given by its kind.
        self.assertEqual(batch.left_line("A/b.md", "#7 names it; a reason no phrase names, `A/c.md`", ["Ext.a"]),
                         "- `A/b.md`, #7: a reason no phrase names, …; 1 given no page")

    def test_the_description_keeps_within_any_bound_its_short_forms_keep_within(self) -> None:
        # Lists that give way before the pages left for an editor, which withhold many names each: for every bound that
        # the description keeps within with every list given way (the pages left for an editor a line each), make's
        # description keeps within it too; the names go only when they cannot fit with every other list at its
        # shortest.
        plan = batch.PlacementPlan(added=[batch.Placement(f"MathlibExt/A/M{number}", "Algebra/groups", f"Topic {number}",
                                                          f"#{number}") for number in range(300)],
                                   dropped=[f"MathlibExt/Gone/M{number}" for number in range(300)])
        links = batch.LinkPlan(left=[(f"af_{page:024x}", f"Algebra/groups/topic-{page}/p{page}.md",
                                      f"#{page} adds 40 documented declarations in its topic that could state it",
                                      [f"Ext.topic{page}.name_{name}" for name in range(40)]) for page in range(60)])
        report = {"missing": [f"Ext.n{number}" for number in range(400)],
                  "new": {f"Ext.n{number}": f"MathlibExt/A/M{number}" for number in range(400)}}
        whole = self.describe(plan, links, report, full=True)
        with patch.object(batch, "BODY_LIMIT", 0):
            floor = self.describe(plan, links, report)
        self.assertIn("- `Algebra/groups/topic-0/p0.md`, #0: several candidates in its topic; 40 given no page\n", floor)
        self.assertLess(len(floor), len(whole) // 4)
        def left(text: str) -> str:
            return text.split("### Planned pages left for an editor\n", 1)[1].split("\n### ", 1)[0]

        # As the bound measures it, without the final line feed: the shortest description with the names in full.
        named = len(floor) - 1 - len(left(floor)) + len(left(whole))
        restored = 0
        for limit in [*range(len(floor), len(whole) + 2, 97), len(whole) - 1, len(whole)]:
            with self.subTest(limit=limit), patch.object(batch, "BODY_LIMIT", limit):
                text = self.describe(plan, links, report)
                self.assertLessEqual(len(text), limit)
                if "Ext.topic0.name_0" not in text:
                    # The names go only when they cannot fit with every other list at its shortest; another list then
                    # takes back what fits.
                    self.assertGreaterEqual(named, limit)
                    restored += "- `MathlibExt/Gone/M0`\n" in text
        self.assertGreater(restored, 0)

    def test_the_longest_list_gives_way_first(self) -> None:
        pointer = f"`python3 scripts/graph/graph_batch.py verify {'c' * 40}`, run from a checkout of `main`, prints them all."
        plan = batch.PlacementPlan(added=[batch.Placement(f"MathlibExt/A/M{number}", "Algebra/groups", f"Topic {number}",
                                                          f"#{number}") for number in range(1500)])
        links = batch.LinkPlan(left=[("af_" + "3" * 24, "Algebra/a.md", "#7 adds 2 documented declarations in its topic "
                                      "that could state it", ["Ext.a", "Ext.b"]),
                                     ("af_" + "4" * 24, "Algebra/b.md", "#8 names it; its candidate is gone", [])])

        def report(modules: int) -> dict:
            return {"missing": [f"Ext.n{number}" for number in range(modules)],
                    "new": {f"Ext.n{number}": f"MathlibExt/A/M{number}" for number in range(modules)}}

        # The placements, the longest list, give way; then the description fits, and the rest stays.
        text = self.describe(plan, links, report(1000))
        self.assertTrue(f"### Placements\n\n1500 modules placed, too many to list here: {pointer}\n" in text)
        self.assertTrue("### New pages by module\n\n- `MathlibExt/A/M0`: 1\n" in text)
        self.assertTrue(f"- `af_{'3' * 24}` (`Algebra/a.md`): #7 adds 2 documented declarations in its topic that could "
                        "state it; given no page: `Ext.a`, `Ext.b`\n" in text)
        self.assertTrue(f"- `af_{'4' * 24}` (`Algebra/b.md`): #8 names it; its candidate is gone\n" in text)
        self.assertLess(len(text), batch.BODY_LIMIT)
        # With more new pages, their list gives way too.
        text = self.describe(plan, links, report(4000))
        self.assertTrue(f"### New pages by module\n\n4000 new pages, for declarations of 4000 modules, too many to list "
                        f"here: {pointer}\n" in text)
        self.assertTrue(f"### Placements\n\n1500 modules placed, too many to list here: {pointer}\n" in text)
        self.assertLess(len(text), batch.BODY_LIMIT)
        # verify prints every list in full.
        whole = self.describe(plan, links, report(4000), full=True)
        self.assertTrue("| `MathlibExt/A/M1499` | `Algebra/groups` | `Topic 1499` | #1499 |" in whole)
        self.assertTrue("- `MathlibExt/A/M3999`: 1" in whole)
        # The pages left for an editor give way last, and only to a line each, with how many declarations each gives no
        # page: their list is the only record of what the batch withholds, whose names verify prints.
        many = batch.LinkPlan(left=[("af_" + "3" * 24, "Algebra/a.md", "#7 adds 4000 documented declarations in its "
                                     "topic that could state it", [f"Ext.name_{number}" for number in range(4000)]),
                                    ("af_" + "4" * 24, "Algebra/b.md", "#8 names it; its candidate is gone", [])])
        text = self.describe(plan, many, report(1000))
        self.assertTrue(f"### Placements\n\n1500 modules placed, too many to list here: {pointer}\n" in text)
        self.assertTrue("and those counted here then get their pages only from such a batch ([Graph-sync batches]"
                        "(docs/graph/maintaining.md#graph-sync-batches)). A line a page gives the pull requests that name it, the "
                        "short names of its reason and how many declarations the batch withholds for it, too many to "
                        "name here: "
                        f"{pointer}\n\n- `Algebra/a.md`, #7: several candidates in its topic; 4000 given no page\n"
                        "- `Algebra/b.md`, #8: its candidate is gone\n\n" in text)
        self.assertNotIn("Ext.name_0", text)
        self.assertLess(len(text), batch.BODY_LIMIT)
        self.assertTrue("`Ext.name_0`, `Ext.name_1`, " in self.describe(plan, many, report(1000), full=True))
        # While another list can give way, they keep every name.
        some = batch.LinkPlan(left=[(f"af_{page:024x}", f"Algebra/p{page}.md", f"#{page} adds 30 documented declarations "
                                     "in its topic that could state it", [f"Ext.n{page}_{name}" for name in range(30)])
                                    for page in range(50)])
        dropped = batch.PlacementPlan(dropped=[f"MathlibExt/Gone/LongModuleName{number}" for number in range(1500)])
        self.assertGreater(len(self.describe(dropped, some, full=True)), batch.BODY_LIMIT)
        text = self.describe(dropped, some)
        self.assertTrue(f"### Placements dropped\n\n1500 placements dropped, too many to list here: {pointer}\n" in text)
        self.assertTrue("; given no page: `Ext.n0_0`, `Ext.n0_1`, " in text and "`Ext.n49_29`\n" in text)
        self.assertLess(len(text), batch.BODY_LIMIT)

    def test_the_folders_past_autoforms_limit(self) -> None:
        pointer = f"`python3 scripts/graph/graph_batch.py verify {'c' * 40}`, run from a checkout of `main`, prints them all."
        self.assertNotIn("size limit", self.describe())
        text = self.describe(folders=[batch.Folder("Algebra/groups/README.md", 25, 24, 24),
                                      batch.Folder("Algebra/not-yet-classified/README.md", 99, 24, 97)])
        self.assertIn("- 2 folders left past `autoform audit`'s size limit, for an editor to regroup.\n", text)
        self.assertIn("### Folders past Autoform's size limit\n\nThe batch takes these folders past the number of "
                      "articles `autoform audit` allows directly in one (`overfull-container`), or adds to them while "
                      "they are past it already, counted as Autoform counts them. A batch is exactly what `make` writes, "
                      "so an editor regroups each in a graph pull request "
                      "([Graph-sync batches](docs/graph/maintaining.md#graph-sync-batches)):\n\n"
                      "- `Algebra/groups/README.md`: 25 articles, past its limit of 24 (24 before)\n"
                      "- `Algebra/not-yet-classified/README.md`: 99 articles, past its limit of 24 (97 before)\n", text)
        # Too many to describe in full, they give way to a short line each, and then to how many there are.
        text = self.describe(folders=[batch.Folder(f"Algebra/folder-{number}/README.md", 30, 24, 0)
                                      for number in range(900)])
        self.assertIn("### Folders past Autoform's size limit\n\nThe batch takes these 900 folders past the number of "
                      "articles `autoform audit` allows directly in one, or adds to them while they are past it already: "
                      "an editor regroups each in a graph pull request "
                      "([Graph-sync batches](docs/graph/maintaining.md#graph-sync-batches)). A line a folder gives how many "
                      "articles it holds directly, its limit and how many it held before, too many to say in full here: "
                      f"{pointer}\n\n- `Algebra/folder-0/README.md`: 30, limit 24, 0 before\n", text)
        self.assertIn("- `Algebra/folder-899/README.md`: 30, limit 24, 0 before\n\n", text)
        self.assertLess(len(text), batch.BODY_LIMIT)
        text = self.describe(folders=[batch.Folder(f"Algebra/folder-{number}/README.md", 30, 24, 0)
                                      for number in range(2000)])
        self.assertIn("### Folders past Autoform's size limit\n\n2000 folders past Autoform's size limit, too many to "
                      f"list here: {pointer}\n", text)
        self.assertLess(len(text), batch.BODY_LIMIT)

    def test_the_map_levels_wider_than_the_map_shows(self) -> None:
        self.assertNotIn("wider than", self.describe())
        text = self.describe(levels=[batch.Level("Algebra/not-yet-classified/README.md", 41, 30, 28)])
        self.assertIn("- 1 levels of the project map left wider than it shows at one level, for an editor to nest.\n",
                      text)
        self.assertIn("### Map levels wider than the map shows\n\nThe batch leaves these levels of the project map with "
                      "more parts directly below them than the map shows at one level, or adds parts to them while they "
                      "are past it already, counted as `autoform audit` counts them (`map-overwide`). The map shows "
                      "their parts in generated groups titled as pages of the level, so an editor nests some of them in "
                      "new folders in a graph pull request "
                      "([Graph-sync batches](docs/graph/maintaining.md#graph-sync-batches)):\n\n"
                      "- `Algebra/not-yet-classified/README.md`: 41 parts, past the map's 30 (28 before)\n", text)
        # Too many to describe in full, they give way as the folders do.
        text = self.describe(levels=[batch.Level(f"Algebra/level-{number}/README.md", 31, 30, 0)
                                     for number in range(2500)])
        self.assertIn("### Map levels wider than the map shows\n\n2500 map levels wider than the map shows, too many to "
                      "list here: ", text)
        self.assertLess(len(text), batch.BODY_LIMIT)

    def test_the_lists_that_gave_way_take_back_what_fits(self) -> None:
        # Too many names to keep: the placements dropped, then the planned pages linked, then the pages left for an
        # editor give way; once the description fits, the planned pages linked take back their lines, while the
        # placements dropped, too long, stay counted.
        links = batch.LinkPlan(links=[batch.Link(f"af_{number:024x}", f"Algebra/page-{number}.md",
                                                 f"Ext.declaration_{number}", number, "graph/links/Algebra.jsonl", {},
                                                 "theorem", "theorem") for number in range(5)],
                               left=[(f"af_{page + 100:024x}", f"Algebra/groups/topic-{page}/p{page}.md",
                                      f"#{page} adds 40 documented declarations in its topic that could state it",
                                      [f"Ext.topic{page}.name_{name}" for name in range(40)]) for page in range(80)])
        dropped = batch.PlacementPlan(dropped=[f"MathlibExt/Gone/LongModuleName{number}" for number in range(1500)])
        text = self.describe(dropped, links)
        self.assertLess(len(text), batch.BODY_LIMIT)
        self.assertIn(f"- linked `af_{0:024x}` (kind `theorem`) to `Ext.declaration_0` (a Lean `theorem`)", text)
        self.assertIn("1500 placements dropped, too many to list here:", text)
        self.assertIn("- `Algebra/groups/topic-0/p0.md`, #0: several candidates in its topic; 40 given no page\n", text)

    def test_a_form_that_keeps_every_entry_goes_first(self) -> None:
        # The folders give way to a short line each before any list loses an entry, even one that would save more.
        links = batch.LinkPlan(links=[batch.Link(f"af_{number:024x}", f"Algebra/page-{number}.md",
                                                 f"Ext.declaration_{number}", number, "graph/links/Algebra.jsonl", {},
                                                 "theorem", "theorem") for number in range(40)])
        folders = [batch.Folder(f"Algebra/folder-{number}/README.md", 30, 24, 0) for number in range(10)]
        whole = self.describe(links=links, folders=folders, full=True)
        with patch.object(batch, "BODY_LIMIT", len(whole) - 20):
            text = self.describe(links=links, folders=folders)
        self.assertIn("- `Algebra/folder-0/README.md`: 30, limit 24, 0 before\n", text)
        self.assertIn(f"- linked `af_{0:024x}` (kind `theorem`) to `Ext.declaration_0` (a Lean `theorem`)", text)

    def test_a_description_still_too_long_stops_make(self) -> None:
        # As describe measures it, without the final line feed; make stops with this, naming the fix.
        with patch.object(batch, "BODY_LIMIT", 100):
            self.assertEqual(batch.body_problem("x" * 100 + "\n"),
                             "the batch's description would still have 101 bytes, more than a batch's description "
                             "may hold (100), once every list has given way as far as it can, the planned pages "
                             "released for a split and those left for an editor to a line each, and those an earlier "
                             "batch left the same way counted under it, and then given by their ids, a line a kind of "
                             "reason: split the range, choosing an earlier end commit: make the batch on a checkout of "
                             "an earlier commit of main, and the rest in a batch after it")
            self.assertIsNone(batch.body_problem("x" * 99 + "\n"))

    def test_the_validation_line_names_the_links_and_the_withheld(self) -> None:
        link = batch.Link("af_" + "1" * 24, "Algebra/a.md", "Ext.a", 7, "graph/links/Algebra.jsonl", {}, "theorem",
                          "theorem")
        text = self.describe(links=batch.LinkPlan(links=[link], left=[("af_" + "2" * 24, "Algebra/b.md", "why",
                                                                      ["Ext.b", "Ext.c"])]))
        self.assertIn("exactly what the sync writes once the 1 planned pages of the link plan are linked, withholding "
                      "2 declarations.\n", text)
        self.assertIn("exactly what the sync writes.\n", self.describe())


class ResolvedList(unittest.TestCase):
    def test_the_committed_list_has_the_shape_the_tool_reads(self) -> None:
        # A malformed line would stop base, make and verify for everyone until another reviewed pull request fixed it:
        # the repository's own list must pass the checks resolved_merges makes before main's history.
        path = ROOT / batch.RESOLVED_PATH
        for kind in ("merge", "synced"):
            listed = batch.resolved_lines(path.read_bytes(), "in this checkout", kind)
            self.assertTrue(all(len(merge) == 40 and reason.strip() for merge, (_, reason) in listed.items()))
        withheld = batch.resolved_lines(path.read_bytes(), "in this checkout", "withhold-pr")
        self.assertTrue(all(number.isdigit() and reason.strip() for number, (_, reason) in withheld.items()))

    def test_a_malformed_line_or_a_merge_listed_twice_is_named(self) -> None:
        merge = "0123456789abcdef0123456789abcdef01234567"
        self.assertEqual(batch.resolved_lines(f"# Resolved.\n\n{merge} A reason.\n".encode(), "here"),
                         {merge: (3, "A reason.")})
        # A `synced` line records a state of main, and a `withhold-pr` line a pull request, apart from the merges; the
        # same commit may be both.
        both = f"{merge} A reason.\nsynced {merge} Synced through.\nwithhold-pr 12 Reverted.\n".encode()
        self.assertEqual(batch.resolved_lines(both, "here"), {merge: (1, "A reason.")})
        self.assertEqual(batch.resolved_lines(both, "here", "synced"), {merge: (2, "Synced through.")})
        self.assertEqual(batch.resolved_lines(both, "here", "withhold-pr"), {"12": (3, "Reverted.")})
        for text, problem in ((f"{merge}\n", "line 1, here, is not a merge's full commit name"),
                              (f"synced {merge[:12]} Short.\n", "line 1, here, is not a merge's full commit name"),
                              (f"synced {merge} Once.\nsynced {merge} Twice.\n", f"line 2, here, lists {merge} again"),
                              ("withhold-pr #12 Reverted.\n", "line 1, here, is not a merge's full commit name"),
                              ("withhold-pr 012 Reverted.\n", "line 1, here, is not a merge's full commit name"),
                              ("withhold-pr 12\n", "line 1, here, is not a merge's full commit name"),
                              ("withhold-pr 12 Once.\nwithhold-pr 12 Twice.\n", "line 2, here, lists 12 again"),
                              (f"{merge} Once.\n{merge} Twice.\n", f"line 2, here, lists {merge} again"),
                              (b"\xff\n", "here is not UTF-8")):
            with self.subTest(text=text):
                with self.assertRaises(batch.BatchError) as raised:
                    batch.resolved_lines(text if isinstance(text, bytes) else text.encode(), "here")
                self.assertIn(problem, str(raised.exception))


class HeldLists(unittest.TestCase):
    def test_a_hold_list_as_make_reads_it_and_the_commit_records_it(self) -> None:
        one, two = "af_" + "a" * 24, "af_" + "b" * 24
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "held.txt"
            path.write_text(f"# Held for an expansion in flight.\n\n{one}\n  {two}  # until #12 merges\n{one}\n")
            self.assertEqual(batch.read_held(path), {one, two})
            for line in ("af_x", one.upper(), f"{one} {two}", f"{one}# no blank before the comment", f"Graph: {one}"):
                with self.subTest(line=line):
                    path.write_text(f"{one}\n{line}\n")
                    with self.assertRaises(batch.BatchError) as raised:
                        batch.read_held(path)
                    self.assertEqual(str(raised.exception), f"the hold list {path}, line 2 (`{line}`), is no article id: "
                                     "write one `af_<24 hexadecimal digits>` a line, with blank lines and `#` comments")
            with self.assertRaisesRegex(batch.BatchError, "^the hold list .* cannot be read"):
                batch.read_held(Path(folder) / "missing.txt")
        message = (f"Sync the graph\n\nText.\n\nGraph-sync-base: {'b' * 40}\nGraph-sync-through: {'c' * 40}\n"
                   f"Graph-sync-held: {one}\nGraph-sync-held: {two}\n")
        self.assertEqual(batch.held_trailers(message), [one, two])
        # The batch's own trailers still read as they did.
        self.assertEqual(batch.trailers(message), {"Graph-sync-base": "b" * 40, "Graph-sync-through": "c" * 40})
        self.assertEqual(batch.held_trailers(message.replace("Graph-sync-held", "Graph-sync-release")), [])
        with self.assertRaisesRegex(batch.BatchError, "^the batch's Graph-sync-held trailer cannot be read: "
                                                      "`everything` is no article id$"):
            batch.held_trailers("Sync the graph\n\nGraph-sync-held: everything\n")

    def test_trailers_are_read_from_the_trailer_block_alone(self) -> None:
        one, two, base, through = "af_" + "a" * 24, "af_" + "b" * 24, "b" * 40, "c" * 40
        release = f"{one}@7:Ext.s=Ext.r"
        block = (f"Graph-sync-base: {base}\nGraph-sync-through: {through}\nGraph-sync-release: {release}\n"
                 f"Graph-sync-held: {two}\n")
        canonical = f"Sync the graph\n\nText.\n\n{block}"
        # One trailer moved into the paragraph before the block, out of the footer: prose, to git and to the batch.
        moved = f"Sync the graph\n\nText.\nGraph-sync-held: {one}\n\n{block}"
        # Every batch trailer in a middle paragraph, with a footer git reads as the trailer block.
        middle = f"Sync the graph\n\n{block}\nReviewed-by: Someone <someone@example.org>\n"
        # A last paragraph that mixes prose with trailers holds none, and a message of one paragraph neither.
        mixed = f"Sync the graph\n\n{block}Not a trailer.\n"
        alone = block
        self.assertEqual(batch.trailer_lines(canonical), block.splitlines())
        self.assertEqual(batch.trailer_lines(canonical.replace("\n", "\r\n") + "\n\n"), block.splitlines())
        self.assertEqual(batch.trailers(canonical), {"Graph-sync-base": base, "Graph-sync-through": through})
        self.assertEqual(batch.release_trailers(canonical), [batch.Release(one, 7, "Ext.s", ("Ext.r",))])
        self.assertEqual(batch.held_trailers(canonical), [two])
        self.assertEqual(batch.held_trailers(moved), [two])
        for text in (middle, mixed, alone):
            with self.subTest(text=text):
                self.assertEqual(batch.trailer_lines(text), [] if text is not middle else
                                 ["Reviewed-by: Someone <someone@example.org>"])
                self.assertEqual((batch.trailers(text), batch.release_trailers(text), batch.held_trailers(text)),
                                 ({}, [], []))
        # A line is blank to git only when it holds nothing but git's white space: a separator line of U+00A0, U+3000,
        # a vertical tab or a form feed is text, which joins the last paragraph to the one before, so no line of the
        # message is a trailer; one of blanks and tabs is blank.
        separated = {separator: canonical.replace("Text.\n\n", f"Text.\n{separator}\n")
                     for separator in ("\u00a0", "\u3000", "\v", "\f", " \t ")}
        for separator, text in separated.items():
            with self.subTest(separator=separator):
                read = block.splitlines() if separator == " \t " else []
                self.assertEqual(batch.trailer_lines(text), read)
                self.assertEqual(bool(batch.trailers(text)), bool(read))
                self.assertEqual(batch.held_trailers(text), [two] if read else [])
        # A value keeps every character git keeps: an id followed by U+00A0 is no article id, never one trimmed.
        spaced = canonical.replace(f"Graph-sync-held: {two}", f"Graph-sync-held: {two}\u00a0")
        with self.assertRaisesRegex(batch.BatchError, "Graph-sync-held trailer cannot be read"):
            batch.held_trailers(spaced)
        with self.assertRaisesRegex(batch.BatchError, "Graph-sync-release trailer cannot be read"):
            batch.release_trailers(canonical.replace(release, release + "\u3000"))
        environment = {**os.environ, "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull}
        # Git reads a key in any case: a block with a batch key spelt otherwise, or with a `Graph-sync-` key make never
        # writes, holds no trailer here, though git reads one there.
        for line in (f"Graph-Sync-Held: {one}", f"graph-sync-held: {one}", f"GRAPH-SYNC-RELEASE: {release}",
                     f"Graph-sync-Through: {through}", f"Graph-sync-hold: {one}"):
            with self.subTest(line=line):
                text = canonical + line + "\n"
                self.assertEqual(batch.trailer_lines(text), [])
                self.assertEqual((batch.trailers(text), batch.release_trailers(text), batch.held_trailers(text)),
                                 ({}, [], []))
                parsed = subprocess.run(["git", "interpret-trailers", "--parse"], input=text.encode(),
                                        capture_output=True, check=True, env=environment).stdout.decode()
                self.assertEqual(parsed.split("\n")[:-1], block.splitlines() + [line])
        # Git reads the same block from each of these.
        for text in (canonical, moved, middle, mixed, alone, spaced, *separated.values()):
            with self.subTest(git=text):
                parsed = subprocess.run(["git", "interpret-trailers", "--parse"], input=text.encode(),
                                        capture_output=True, check=True, env=environment).stdout.decode()
                self.assertEqual(parsed.split("\n")[:-1], batch.trailer_lines(text))

    def test_a_held_page_cannot_be_released(self) -> None:
        article, page = "af_" + "a" * 24, "Algebra/groups/sylow-theorems/held.md"
        plan = batch.LinkPlan(left=[(article, page, "#1 names it; it is on a hold list (`Graph-sync-held:`), so the "
                                     "batch does not link it", ["Ext.a", "Ext.b"])], held=[article])
        with self.assertRaises(batch.BatchError) as raised:
            batch.release_plan(plan, [batch.Release(article, 2, "Ext.a", ("Ext.b",))], "b" * 40, "c" * 40)
        self.assertEqual(str(raised.exception), f"--release releases {article} (`{page}`), which is on the hold list "
                                                "(`Graph-sync-held:`): the batch leaves a held page whole, so release "
                                                "nothing for it")
        # Its short line names the reason.
        self.assertEqual(batch.left_line(page, plan.left[0][2], plan.left[0][3]),
                         f"- `{page}`, #1: it is on a hold list; 2 given no page")


class DigestMerges(unittest.TestCase):
    """scripts/wiki-sync.json merged key by key, from the file where the batch was made, the batch's and main's."""

    @staticmethod
    def text(digests: dict[str, str]) -> bytes:
        """A scripts/wiki-sync.json holding *digests*, laid out as the sync writes it (test_the_bytes_are_the_syncs)."""
        return (json.dumps({"docstrings": dict(sorted(digests.items()))}, indent=0, ensure_ascii=False)
                + "\n").encode("utf-8")

    def merged(self, base: dict, ours: dict, theirs: dict) -> batch.DigestMerge:
        return batch.merge_digests(self.text(base), self.text(ours), self.text(theirs))

    def digests(self, found: batch.DigestMerge) -> dict[str, str]:
        return json.loads(found.data)["docstrings"]

    def test_disjoint_additions(self) -> None:
        found = self.merged({"A.a": "1"}, {"A.a": "1", "A.b": "2"}, {"A.a": "1", "A.c": "3"})
        self.assertEqual(self.digests(found), {"A.a": "1", "A.b": "2", "A.c": "3"})
        self.assertEqual((found.main, found.batch, found.both), ({"A.c": (None, "3")}, ["A.b"], []))

    def test_a_change_on_one_side_only(self) -> None:
        # Main alone changes A.a: its digest is main's.
        found = self.merged({"A.a": "1", "A.b": "2"}, {"A.a": "1", "A.b": "2", "A.c": "3"}, {"A.a": "9", "A.b": "2"})
        self.assertEqual(self.digests(found), {"A.a": "9", "A.b": "2", "A.c": "3"})
        self.assertEqual((found.main, found.batch), ({"A.a": ("1", "9")}, ["A.c"]))
        # The batch alone changes it: the batch's.
        found = self.merged({"A.a": "1"}, {"A.a": "2"}, {"A.a": "1", "A.d": "4"})
        self.assertEqual(self.digests(found), {"A.a": "2", "A.d": "4"})
        self.assertEqual((found.main, found.batch), ({"A.d": (None, "4")}, ["A.a"]))

    def test_both_set_alike(self) -> None:
        found = self.merged({"A.a": "1"}, {"A.a": "2", "A.e": "5"}, {"A.a": "2", "A.e": "5"})
        self.assertEqual(self.digests(found), {"A.a": "2", "A.e": "5"})
        self.assertEqual((found.main, found.batch, found.both), ({}, [], ["A.a", "A.e"]))

    def test_removals(self) -> None:
        # The batch drops A.a, main drops A.b, and both drop A.c: none stays.
        found = self.merged({"A.a": "1", "A.b": "2", "A.c": "3", "A.d": "4"}, {"A.b": "2", "A.d": "4"},
                            {"A.a": "1", "A.d": "4"})
        self.assertEqual(self.digests(found), {"A.d": "4"})
        self.assertEqual((found.main, found.batch, found.both), ({"A.b": ("2", None)}, ["A.a"], ["A.c"]))

    def test_changes_that_differ_are_refused(self) -> None:
        for base, ours, theirs in (({"A.a": "1"}, {"A.a": "2"}, {"A.a": "3"}),  # both change it
                                   ({}, {"A.a": "2"}, {"A.a": "3"}),  # both add it
                                   ({"A.a": "1"}, {}, {"A.a": "3"}),  # the batch removes it, main changes it
                                   ({"A.a": "1"}, {"A.a": "2"}, {})):  # the batch changes it, main removes it
            with self.subTest(ours=ours, theirs=theirs), self.assertRaises(batch.BatchError) as raised:
                self.merged({**base, "A.z": "0"}, {**ours, "A.z": "0"}, {**theirs, "A.z": "0"})
            self.assertEqual(str(raised.exception), "the batch and main change the docstring digest of 1 declaration "
                                                    "differently in scripts/wiki-sync.json: A.a; make a new batch from "
                                                    "a fresh main")

    def test_a_file_that_is_not_the_syncs_is_refused(self) -> None:
        good = self.text({"A.a": "1"})
        for bad, why in ((b'{"docstrings": {"A.a": "1", "A.a": "2"}}', "an object repeats A.a"),
                         (b'{"docstrings": {"A.a": NaN}}', "NaN"),
                         (b'{"docstrings": {"A.a": 1}}', "is not the sync's"),
                         (b'{"docstrings": {}, "more": {}}', "is not the sync's"),
                         (b'{"docstrings": {"A.a": "1"', "cannot be read")):
            with self.subTest(bad=bad), self.assertRaisesRegex(batch.BatchError, re.escape(why)):
                batch.merge_digests(good, good, bad)

    def test_a_baseline_missing_on_a_side_is_refused(self) -> None:
        with patch.object(batch, "blob", side_effect=[b"{}", None, b"{}"]), \
                self.assertRaisesRegex(batch.BatchError, "scripts/wiki-sync.json is missing where the batch was made, on "
                                                         "it or on main: make a new batch"):
            batch.digest_merge("a" * 40, "b" * 40, "c" * 40)

    def test_the_bytes_are_the_syncs(self) -> None:
        # The baseline main has, which the sync wrote, non-ASCII names and all, merged with itself, comes back as it is.
        written = (ROOT / "scripts/wiki-sync.json").read_bytes()
        self.assertEqual(batch.merge_digests(written, written, written).data, written)
        # Main adds a digest of a declaration with a non-ASCII name, and the batch drops the first: each is a line of
        # the sync's file put in or taken out at its place, every other byte kept.
        lines = written.decode("utf-8").split("\n")
        keys = list(json.loads(written)["docstrings"])
        name = keys[len(keys) // 2] + "ζ"
        at = sorted([*keys, name]).index(name)
        self.assertLess(at, len(keys))
        added = lines[:2 + at] + [f'"{name}": "0123456789abcdef",'] + lines[2 + at:]
        dropped = lines[:2] + lines[3:]
        both = added[:2] + added[3:]
        found = batch.merge_digests(written, "\n".join(dropped).encode(), "\n".join(added).encode())
        self.assertEqual(found.data, "\n".join(both).encode("utf-8"))
        self.assertEqual((found.main, found.batch), ({name: (None, "0123456789abcdef")}, [keys[0]]))


class PlacementMerges(unittest.TestCase):
    """scripts/taxonomy.json merged placement by placement, from the file where the batch was made, the batch's and
    main's: the batch's own placement edits written onto main's file as make writes them (edit_placements)."""
    SPOT = {"to": "Algebra/groups", "title": "S"}

    @staticmethod
    def edit(text: str, entries: dict) -> str:
        """*text* with the placements *entries* set, None to drop one, as make writes them."""
        placed = json.loads(text)["placements"]
        return batch.edit_placements(text, {key: value for key, value in entries.items() if value is not None},
                                     [key for key in entries if key in placed])

    def merged(self, ours: dict, theirs: dict, base: str = TAXONOMY_TEXT) -> batch.PlacementMerge:
        return batch.merge_placements(base.encode(), self.edit(base, ours).encode(), self.edit(base, theirs).encode())

    def test_placements_beside_each_other_are_both_kept(self) -> None:
        # The batch places MathlibExt/Ca and main MathlibExt/Cb, each on the line after MathlibExt/C, which git cannot
        # merge: the merge has both, and its bytes are main's file with the batch's entry written as make writes it.
        other = {"to": "Algebra/groups", "title": "T"}
        found = self.merged({"MathlibExt/Ca": self.SPOT}, {"MathlibExt/Cb": other})
        main = self.edit(TAXONOMY_TEXT, {"MathlibExt/Cb": other})
        self.assertEqual(found.data.decode(), self.edit(main, {"MathlibExt/Ca": self.SPOT}))
        self.assertEqual({key: json.loads(found.data)["placements"][key] for key in ("MathlibExt/Ca", "MathlibExt/Cb")},
                         {"MathlibExt/Ca": self.SPOT, "MathlibExt/Cb": other})
        self.assertEqual((found.main, found.batch, found.both),
                         ({"MathlibExt/Cb": (None, other)}, ["MathlibExt/Ca"], []))

    def test_changes_removals_and_main_elsewhere(self) -> None:
        # The batch moves MathlibExt/B to another topic and drops MathlibExt/D; main drops MathlibExt/C, places
        # MathlibExt/E alike with the batch, and edits the file outside its placements, which stays main's.
        moved = {"to": "Algebra/groups", "title": "Moved"}
        base = TAXONOMY_TEXT.replace('"fields": []', '"fields": [], "title": "Algebra"')
        main = self.edit(base, {"MathlibExt/C": None, "MathlibExt/E": self.SPOT}).replace('"Algebra"}', '"Algebra!"}')
        found = batch.merge_placements(base.encode(), self.edit(base, {"MathlibExt/B": moved, "MathlibExt/D": None,
                                                                       "MathlibExt/E": self.SPOT}).encode(),
                                       main.encode())
        self.assertEqual(found.data.decode(), self.edit(main, {"MathlibExt/B": moved, "MathlibExt/D": None}))
        self.assertEqual(json.loads(found.data)["subjects"]["Algebra"]["title"], "Algebra!")
        self.assertEqual((found.main, found.batch, found.both),
                         ({"MathlibExt/C": ({"to": "Algebra/groups", "title": "C"}, None)},
                          ["MathlibExt/B", "MathlibExt/D"], ["MathlibExt/E"]))

    def test_a_module_placed_differently_is_refused(self) -> None:
        other = {"to": "Algebra/groups", "title": "T"}
        for ours, theirs in (({"MathlibExt/Ca": self.SPOT}, {"MathlibExt/Ca": other}),  # both place it
                             ({"MathlibExt/D": self.SPOT}, {"MathlibExt/D": other}),  # both move it
                             ({"MathlibExt/D": None}, {"MathlibExt/D": other}),  # the batch drops it, main moves it
                             ({"MathlibExt/D": self.SPOT}, {"MathlibExt/D": None})):  # the batch moves, main drops
            with self.subTest(ours=ours, theirs=theirs), self.assertRaises(batch.BatchError) as raised:
                self.merged(ours, theirs)
            module = next(iter(ours))
            self.assertEqual(str(raised.exception), "the batch and main place 1 module differently in "
                                                    f"scripts/taxonomy.json: {module}; make a new batch from a fresh "
                                                    "main")

    def test_a_batch_file_that_is_not_makes_is_refused(self) -> None:
        # A batch changes nothing but its placements, each written as make writes it: an entry over several lines, or
        # a change elsewhere in the file, is no batch's.
        made = self.edit(TAXONOMY_TEXT, {"MathlibExt/Ca": self.SPOT})
        for bad in (made.replace('"MathlibExt/Ca": {"to"', '"MathlibExt/Ca": {\n    "to"'),
                    made.replace('"fields": []', '"fields": [], "title": "Algebra"')):
            with self.subTest(bad=bad), self.assertRaisesRegex(batch.BatchError, re.escape(
                    "the batch's scripts/taxonomy.json is not the file where it was made with its placement edits "
                    "written as make writes them; make a new batch")):
                batch.merge_placements(TAXONOMY_TEXT.encode(), bad.encode(), TAXONOMY_TEXT.encode())

    def test_a_placement_not_as_make_writes_one_is_refused_on_any_side(self) -> None:
        # r33's case first: an entry with no title, which topic_folders would read as a KeyError. Each malformed entry,
        # where the batch was made, on the batch or on main, is the data's problem, named, never a traceback.
        line = '"MathlibExt/D": {"to": "Algebra/groups", "title": "D"}'
        made = self.edit(TAXONOMY_TEXT, {"MathlibExt/Ca": self.SPOT})
        for entry in ({"to": "Algebra/groups"}, {"to": "Algebra/groups", "title": " "},
                      {"to": "Algebra/groups", "title": 1}, {"to": "Algebra/groups", "title": "D", "kind": "x"},
                      "Algebra/groups"):
            bad = f'"MathlibExt/D": {json.dumps(entry)}'
            for at, where in enumerate(("where the batch was made", "on the batch", "on main")):
                texts = [TAXONOMY_TEXT, made, TAXONOMY_TEXT]
                texts[at] = texts[at].replace(line, bad)
                with self.subTest(entry=entry, where=where), self.assertRaises(batch.BatchError) as raised:
                    batch.merge_placements(*(text.encode() for text in texts))
                self.assertEqual(str(raised.exception), f"scripts/taxonomy.json {where} places MathlibExt/D as "
                                 f"{json.dumps(entry)}, not as make writes a placement: `to` and `title`, with an "
                                 "optional `folder`, each a string that is not blank; make a new batch from a fresh "
                                 "main")
        # A taxonomy whose subjects topic_folders cannot read: the writer's failure is the data's too.
        odd = '"fields": [{"title": "Groups"}]'
        with self.assertRaises(batch.BatchError) as raised:
            batch.merge_placements(*(text.replace('"fields": []', odd).encode() for text in (TAXONOMY_TEXT, made,
                                                                                               TAXONOMY_TEXT)))
        self.assertEqual(str(raised.exception), "the batch's placements cannot be written onto scripts/taxonomy.json "
                                                "where the batch was made (KeyError: 'slug'): make a new batch from a "
                                                "fresh main")


class TrailMerges(unittest.TestCase):
    """merge_problem: a trailing merge's resolution of a file git cannot merge, against the exact three-way merge of its
    two parents' files from their merge base."""

    @staticmethod
    def rows(*rows: dict) -> bytes:
        return "".join(json.dumps(row) + "\n" for row in rows).encode()

    def test_links_rows_merge_by_article_id_line_for_line(self) -> None:
        path = "graph/links/Algebra.jsonl"
        a, b, c = ({"subject": [{"type": "generic", "uri": f"../roadmap/{name}.md"}], "id": f"af_{name * 24}"}
                   for name in "abc")
        linked, other = ({**b, "object": [{"location": {"declaration": name}}]} for name in ("Ext.b", "Ext.other"))
        # One side links b and adds c, the other removes a: the merge has c and the linked b, in any order.
        was, ours, theirs = self.rows(a, b), self.rows(a, linked, c), self.rows(b)
        self.assertIsNone(batch.merge_problem(path, was, ours, theirs, self.rows(c, linked)))
        self.assertIsNone(batch.merge_problem(path, was, ours, theirs, self.rows(linked, c)))
        lines = "its lines are not the three-way merge of its parents' from their merge base, each as many times: it "
        respaced = json.dumps(c, separators=(",", ":")) + "\n"
        escaped = json.dumps({**c, "subject": [{"type": "generic", "uri": "../roadmap/é.md"}]}, ensure_ascii=True)
        cases = [
            # Keeping the row one side removed, dropping one a side added, keeping b's old row.
            (self.rows(a, linked, c), 0, 1), (self.rows(linked), 1, 0), (self.rows(b, c), 1, 1),
            # A row twice, a row written with other JSON spacing, no line feed after the last row, a blank line.
            (self.rows(linked, c, c), 0, 1), (self.rows(linked) + respaced.encode(), 1, 1),
            (self.rows(linked, c)[:-1], 1, 0), (self.rows(linked) + b"\n" + self.rows(c), 0, 1),
        ]
        for merged, lacks, more in cases:
            with self.subTest(merged=merged):
                self.assertEqual(batch.merge_problem(path, was, ours, theirs, merged),
                                 f"{lines}lacks {lacks} and has {more} more")
        # A row a side writes with \u escapes is that side's raw line: the merge keeps it as written.
        mine = self.rows(a, linked) + (escaped + "\n").encode()
        self.assertIsNone(batch.merge_problem(path, was, mine, theirs, self.rows(linked) + (escaped + "\n").encode()))
        self.assertIsNotNone(batch.merge_problem(path, was, mine, theirs, self.rows(linked) + json.dumps(
            json.loads(escaped), ensure_ascii=False).encode() + b"\n"))
        # An id the two change differently, or that one removes while the other changes it, is a conflict.
        conflict = (f"its parents change the rows of {b['id']!r} differently from their merge base, or one removes a "
                    "row the other changes")
        self.assertEqual(batch.merge_problem(path, was, ours, self.rows(a, other), self.rows(a, linked, c)), conflict)
        self.assertEqual(batch.merge_problem(path, was, ours, self.rows(a), self.rows(a, linked, c)), conflict)
        # The same change on both sides is that change.
        self.assertIsNone(batch.merge_problem(path, was, self.rows(a, linked), self.rows(a, linked),
                                              self.rows(linked, a)))

    def test_folder_page_entries_merge_counted_and_in_order(self) -> None:
        path = "graph/roadmap/Algebra/README.md"
        was, ours, theirs = (b"---\nkind: folder\n---\n# A\n\n- [X](x.md)\n- [Y](y.md)\n",
                             b"---\nkind: folder\n---\n# A\n\n- [X](x.md)\n- [Y](y.md)\n- [Z](z.md)\n",
                             b"---\nkind: folder\n---\n# A\n\n- [Y](y.md)\n- [W](w.md)\n")
        good = b"---\nkind: folder\n---\n# A\n\n- [Y](y.md)\n- [Z](z.md)\n\n- [W](w.md)\n"
        self.assertIsNone(batch.merge_problem(path, was, ours, theirs, good))
        entries = ("its entries are not the three-way merge of its parents' from their merge base, each as many times: "
                   "it ")
        cases = [
            # The union keeps the entry one side removed; an entry twice; a fence lost.
            (b"---\nkind: folder\n---\n# A\n- [X](x.md)\n- [Y](y.md)\n- [Z](z.md)\n- [W](w.md)\n",
             f"{entries}lacks 0 and has 1 more"),
            (good + b"- [W](w.md)\n", f"{entries}lacks 0 and has 1 more"),
            (good.replace(b"---\nkind", b"kind", 1), f"{entries}lacks 1 and has 0 more"),
            # The entries reversed, the title last; the second parent's entries out of its order.
            (b"\n".join(reversed(good.split(b"\n"))), "it does not keep the order its first parent gives its entries"),
            (b"---\nkind: folder\n---\n# A\n- [W](w.md)\n- [Y](y.md)\n- [Z](z.md)\n",
             "it does not keep the order its second parent gives its entries"),
            (b"---\nkind: folder\n---\n# A\n- [Y](y.md)\n- [W](w.md)\n- [Z](z.md)\n", None),
        ]
        for merged, problem in cases:
            with self.subTest(merged=merged):
                self.assertEqual(batch.merge_problem(path, was, ours, theirs, merged), problem)
        # An entry the two change differently: one removes Y, the other adds it a second time.
        self.assertEqual(batch.merge_problem(path, was, was.replace(b"- [Y](y.md)\n", b""), was + b"- [Y](y.md)\n",
                                             was),
                         "its parents change the entries '- [Y](y.md)' differently from their merge base")

    def test_the_json_files_are_what_refresh_writes_byte_for_byte(self) -> None:
        spot = {"to": "Algebra/groups", "title": "S"}
        edit = PlacementMerges.edit
        ours, theirs = edit(TAXONOMY_TEXT, {"MathlibExt/Ca": spot}), edit(TAXONOMY_TEXT, {"MathlibExt/Cb": spot})
        path, was = "scripts/taxonomy.json", TAXONOMY_TEXT.encode()
        good = batch.merge_placements(was, ours.encode(), theirs.encode()).data
        self.assertIsNone(batch.merge_problem(path, was, ours.encode(), theirs.encode(), good))
        reserialised = (json.dumps(json.loads(good), indent=4, sort_keys=True) + "\n").encode()
        self.assertEqual(batch.merge_problem(path, was, ours.encode(), theirs.encode(), reserialised),
                         "it is not, byte for byte, the file refresh writes for that merge, the placements merged "
                         "placement by placement")
        moved = edit(TAXONOMY_TEXT, {"MathlibExt/B": {**spot, "title": "B moved"}})
        removed = edit(TAXONOMY_TEXT, {"MathlibExt/B": None})
        self.assertEqual(batch.merge_problem(path, was, removed.encode(), moved.encode(), moved.encode()),
                         "the batch and main place 1 module differently in scripts/taxonomy.json: MathlibExt/B")

        def digests(values: dict) -> bytes:
            return (json.dumps({"docstrings": dict(sorted(values.items()))}, indent=0, ensure_ascii=False)
                    + "\n").encode()

        path, was = "scripts/wiki-sync.json", digests({"Ext.a": "0"})
        ours, theirs = digests({"Ext.a": "0", "Ext.b": "1"}), digests({"Ext.a": "0", "Ext.c": "2"})
        good = digests({"Ext.a": "0", "Ext.b": "1", "Ext.c": "2"})
        self.assertIsNone(batch.merge_problem(path, was, ours, theirs, good))
        self.assertEqual(batch.merge_problem(path, was, ours, theirs, (json.dumps(json.loads(good), indent=4,
                                                                                  sort_keys=True) + "\n").encode()),
                         "it is not, byte for byte, the file refresh writes for that merge, the digests merged key by "
                         "key")
        self.assertEqual(batch.merge_problem(path, was, digests({"Ext.a": "1"}), digests({"Ext.a": "2"}),
                                             digests({"Ext.a": "1"})),
                         "the batch and main change the docstring digest of 1 declaration differently in "
                         "scripts/wiki-sync.json: Ext.a")

    def test_merged_list_shares_graph_batchs_patterns(self) -> None:
        # graph_batch.py takes its patterns, and the walk read_merged checks a list against, from merged_list.py.
        self.assertEqual(Path(batch.listing.__file__).resolve(), SCRIPTS.parent / "landing" / "merged_list.py")
        self.assertIs(batch.MERGE, batch.listing.MERGE)
        self.assertIs(batch.SQUASH, batch.listing.SQUASH)
        self.assertIs(batch.REVIEW_FIX, batch.listing.REVIEW_FIX)


class RefreshComments(unittest.TestCase):
    """The comments that name the declarations whose digests a refresh takes from main, and the description that
    points to them past its bound."""
    COMMIT, REFRESHED, ONTO, THROUGH = "b" * 40, "r" * 40, "m" * 40, "t" * 40

    def digests(self, count: int) -> batch.DigestMerge:
        return batch.DigestMerge(b"", {f"Ext.taken_{at:04d}": (None if at % 3 else "1" * 16, "2" * 16)
                                       for at in range(count)}, ["Ext.own"], [])

    def test_every_name_in_comments_under_the_limit(self) -> None:
        digests = self.digests(300)
        with patch.object(batch, "COMMENT_LIMIT", 2000):
            comments = batch.refresh_comments(self.COMMIT, self.REFRESHED, self.ONTO, digests)
        self.assertGreater(len(comments), 2)
        self.assertTrue(all(len(comment) < 2000 for comment in comments))
        names = [line for comment in comments for line in comment.split("```")[1].strip("\n").split("\n")]
        self.assertEqual(names, sorted(digests.main))
        for at, comment in enumerate(comments, 1):
            self.assertTrue(comment.startswith(f"Docstring digests taken from `main` at `{self.ONTO}` by the refresh "
                                               f"`{self.REFRESHED}` of the graph-sync batch `{self.COMMIT}`: 300 "
                                               f"declarations, part {at} of {len(comments)}.\n\n```\n"), comment)
            # Names only: no digest, no mention.
            self.assertNotIn("2" * 16, comment)
            self.assertNotIn("@", comment)
        # One comment when they fit, with no part named.
        comment, = batch.refresh_comments(self.COMMIT, self.REFRESHED, self.ONTO, digests)
        self.assertIn(": 300 declarations.\n\n```\nExt.taken_0000\n", comment)
        with patch.object(batch, "COMMENT_LIMIT", 100), self.assertRaisesRegex(batch.BatchError, "too long"):
            batch.refresh_comments(self.COMMIT, self.REFRESHED, self.ONTO, digests)

    def test_a_name_too_long_for_any_part_is_refused_wherever_it_sorts(self) -> None:
        # The review's case: a name too long for a comment of its own, first or last, never makes one past the limit.
        for name in ("Ext.a_" + "x" * 2000, "Ext.z_" + "x" * 2000):
            digests = self.digests(300)
            digests.main[name] = (None, "2" * 16)
            with self.subTest(first=name < "Ext.taken"), patch.object(batch, "COMMENT_LIMIT", 2000), \
                    self.assertRaisesRegex(batch.BatchError, "is too long for a comment of 2000 characters"):
                batch.refresh_comments(self.COMMIT, self.REFRESHED, self.ONTO, digests)
            # Shorter, it takes a part of its own, under the limit, wherever it sorts.
            digests.main.pop(name)
            digests.main[name[:1700]] = (None, "2" * 16)
            with patch.object(batch, "COMMENT_LIMIT", 2000):
                comments = batch.refresh_comments(self.COMMIT, self.REFRESHED, self.ONTO, digests)
            self.assertTrue(all(len(comment) < 2000 for comment in comments), [len(c) for c in comments])
            self.assertEqual(sum(name[:1700] in comment for comment in comments), 1)

    def test_the_description_lists_every_digest_or_points_to_the_comments(self) -> None:
        digests = self.digests(30)
        spot = {"to": "Algebra/groups", "title": "Group basics"}
        placements = batch.PlacementMerge(b"", {"MathlibExt/Quotients": (None, spot)}, ["MathlibExt/Units"], [])
        text = batch.refresh_description(self.COMMIT, self.THROUGH, self.REFRESHED, self.ONTO, digests, placements,
                                         comments=1)
        self.assertIn("- 30 digests taken from `main`: 20 added, 10 changed, 0 removed;", text)
        self.assertIn(f"Ext.taken_0000: 1111111111111111 -> 2222222222222222\nExt.taken_0001: added {'2' * 16}", text)
        placed = ("- 1 placements taken from `main`: 1 added, 0 changed, 0 removed; 1 the batch's own, and 0 set alike "
                  "by both.", "### Placements taken from `main`\n\n```text\nMathlibExt/Quotients: added "
                  '{"to": "Algebra/groups", "title": "Group basics"}\n```\n')
        for line in placed:
            self.assertIn(line, text)
        with patch.object(batch, "BODY_LIMIT", 2500):
            short = batch.refresh_description(self.COMMIT, self.THROUGH, self.REFRESHED, self.ONTO, digests,
                                              placements, comments=3)
            whole = batch.refresh_description(self.COMMIT, self.THROUGH, self.REFRESHED, self.ONTO, digests,
                                              placements, full=True)
        self.assertNotIn("Ext.taken_", short)
        # The placements main alone changed, a few, are listed in either form.
        for line in placed:
            self.assertIn(line, short)
        self.assertIn("30 digests, too many to list here: the 3 comments posted with this refresh name their "
                      f"declarations, and `python3 scripts/graph/graph_batch.py verify {self.REFRESHED}`", short)
        self.assertLess(len(short.encode()), 2500)
        self.assertGreater(len(whole.encode()), 2500)
        self.assertEqual(whole, text)
        # Too many placements to list as well: they are counted, and verify prints them.
        many = batch.PlacementMerge(b"", {f"MathlibExt/Quotients{at:04d}": (None, spot) for at in range(1216)}, [], [])
        with patch.object(batch, "BODY_LIMIT", 2500):
            short = batch.refresh_description(self.COMMIT, self.THROUGH, self.REFRESHED, self.ONTO, digests, many,
                                              comments=3)
        self.assertNotIn("MathlibExt/Quotients0000", short)
        self.assertIn("1216 placements, too many to list here: `python3 scripts/graph/graph_batch.py verify "
                      f"{self.REFRESHED}`, run from a checkout of `main`, prints them all with their entries.", short)
        self.assertLess(len(short.encode()), 2500)
        whole = batch.refresh_description(self.COMMIT, self.THROUGH, self.REFRESHED, self.ONTO, digests, many,
                                          full=True)
        self.assertEqual(sum(f"MathlibExt/Quotients{at:04d}: added" in whole for at in range(1216)), 1216)


class MathFindings(unittest.TestCase):
    def test_the_sites_check_on_a_page_as_the_site_renders_it(self) -> None:
        # A closing `$` after a space closes nothing on the site, which shows both signs: the site's check refuses it
        # beside TeX, and lets `$G = $` pass, which make warns of, as it does of a span that opens on a space.
        self.assertEqual(batch.math_findings("# Psi\n\nHere $\\Psi = $ `LSeries ψ`, $G = $ `LSeries g`, $G_p = $ "
                                             "`eulerFactor p`.\n"), (["Here $\\Psi = $", ", $G_p = $"], [", $G = $"]))
        self.assertEqual(batch.math_findings("Here $ G$ is a group.\n"), ([], ["Here $ G$ is a group."]))
        # A span that closes on a space, whose closing `$` opens the next span: the site shows `Let $b` as typed.
        self.assertEqual(batch.math_findings("Let $b $c$ hold.\n"), ([], ["Let $b"]))
        self.assertEqual(batch.math_findings("It costs $5 and $x$ more.\n"), ([], []))
        # A page Autoform publishes as typed still has its title typeset: its first heading of level 1, but in its
        # code and comments.
        self.assertEqual(batch.math_findings("# Bound on $\\Psi = $ typed\n\nA <br> break and $x_i alone.\n"),
                         (["Bound on $\\Psi = $ typed"], []))
        for text in ("# Plain title\n\n```\n# cost $x_ here\n```\n\nA <br> break.\n",
                     "# Plain second\n\nA <br> break.\n\n# Bound on $\\Psi = $ later\n",
                     "<!-- # Hidden $\\Psi = $ title -->\n\n# Plain third\n\nA <br> break.\n"):
            with self.subTest(text=text):
                self.assertEqual(batch.math_findings(text), ([], []))
        # A pair, code, a display, prices, the front matter and a page Autoform publishes as typed are fine.
        for text in ("Here $\\Psi$ = `LSeries ψ`, and $x = y$.\n", "In code, `x_i$` is fine.\n", "$$\nx^2\n$$\n",
                     "It costs $5, or $6.\n", "---\ntitle: a $x_i\n---\n\n# A\n", "A <br> break and $x_i alone.\n"):
            with self.subTest(text=text):
                self.assertEqual(batch.math_findings(text), ([], []))


class FolderHeadings(unittest.TestCase):
    TAXONOMY = json.dumps({"subjects": {"Analysis": {"title": "Analysis", "fields": [
        {"slug": "complex-analysis", "title": "Complex analysis", "subfields": [
            {"slug": "analytic-function-spaces", "title": "Spaces of analytic functions"}]}]}}, "placements": {}})
    PAGES = {"roadmap/Analysis/complex-analysis/README.md": "# Complex analysis\n",
             "roadmap/Analysis/complex-analysis/analytic-function-spaces/README.md": "# Spaces of analytic functions\n",
             "roadmap/Analysis/complex-analysis/part-01/README.md": "# Bergman spaces\n",
             "roadmap/Analysis/complex-analysis/riemann-mapping/README.md": "---\nx: y\n---\n\n# Riemann **mapping**\n"}

    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, self.root, True)
        subprocess.run(["git", "-C", str(self.root), "init", "-q", "-b", "main"], check=True)

    def commit(self, folders: tuple[str, ...]) -> str:
        """A commit whose wiki is in each of *folders*, and only there; the checkout is left at it."""
        for folder in ("blueprint", "graph"):
            shutil.rmtree(self.root / folder, ignore_errors=True)
        files = {"scripts/taxonomy.json": self.TAXONOMY,
                 **{f"{folder}/{path}": text for folder in folders for path, text in self.PAGES.items()}}
        for path, text in files.items():
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text)
        for args in (["add", "-A"], ["commit", "-q", "--allow-empty", "-m", "files"]):
            subprocess.run(["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@t", *args],
                           check=True)
        return subprocess.run(["git", "-C", str(self.root), "rev-parse", "HEAD"], check=True, capture_output=True,
                              text=True).stdout.strip()

    def assert_headings(self, commit: str) -> None:
        heading = batch.folder_headings(commit)
        self.assertIsNone(heading("Analysis/complex-analysis/analytic-function-spaces"))
        self.assertIsNone(heading("Analysis/complex-analysis"))
        self.assertEqual(heading("Analysis/complex-analysis/part-01"), "Bergman spaces")
        self.assertEqual(heading("Analysis/complex-analysis/riemann-mapping"), "Riemann mapping")
        self.assertIsNone(heading("Analysis/complex-analysis/none"))

    def test_a_field_s_or_a_subfield_s_folder_carries_no_topic_s_title(self) -> None:
        # The wiki's folder is blueprint/, or graph/ once the wiki has moved there.
        for folder in ("blueprint", "graph"):
            with self.subTest(folder=folder):
                commit = self.commit((folder,))
                with sync.relocated(root=self.root):
                    self.assertEqual(batch.vault(), folder)
                    self.assert_headings(commit)

    def test_a_commit_from_before_the_move_is_read_in_the_checkout_s_folder(self) -> None:
        old = self.commit(("blueprint",))
        self.commit(("graph",))
        with sync.relocated(root=self.root):
            self.assertEqual(batch.vault(), "graph")
            self.assert_headings(old)

    def test_a_commit_with_both_folders_is_refused(self) -> None:
        both = self.commit(("blueprint", "graph"))
        self.commit(("graph",))
        with sync.relocated(root=self.root):
            with self.assertRaises(sync.GitError):
                batch.folder_headings(both)("Analysis/complex-analysis/part-01")


class FolderSizes(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, self.root, True)
        subprocess.run(["git", "-C", str(self.root), "init", "-q", "-b", "main"], check=True)

    def commit(self, files: dict[str, str]) -> str:
        for path, text in files.items():
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text)
        for args in (["add", "-A"], ["commit", "-q", "-m", "files"]):
            subprocess.run(["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@t", *args],
                           check=True)
        return subprocess.run(["git", "-C", str(self.root), "rev-parse", "HEAD"], check=True, capture_output=True,
                              text=True).stdout.strip()

    def autoform_sizes(self) -> dict[str, tuple[int, int]]:
        """What Autoform's graph loader and audit say of the working tree: how many articles each article that
        contains any directly contains, with its `overfull-container` limit (autoform_cli.audit.audit_graph)."""
        from autoform_cli import audit
        from autoform_cli.graph import load_graph

        graph = load_graph(self.root / "graph")
        contained: dict[str, list[str]] = {}
        for node in graph.nodes.values():
            if node.parent is not None:
                contained.setdefault(node.parent, []).append(node.id)
        roadmap = (self.root / "graph" / "roadmap").resolve()
        sizes = {}
        for node_id, kids in contained.items():
            node = graph.nodes[node_id]
            if node.id == "roadmap" and node.parent is None and all(graph.nodes[kid].path.name == "README.md"
                                                                    for kid in kids):
                limit = audit._MAX_ROOT_CHILDREN
            else:
                limit = audit._MAX_MODULE_CHILDREN if node.navigation == "module" else audit._MAX_DIRECT_CHILDREN
            sizes[node.path.relative_to(roadmap).as_posix()] = (len(kids), limit)
        return sizes

    def test_navigation_as_autoform_reads_it(self) -> None:
        roadmap = "graph/roadmap"

        def row(page: str, number: int, extensions: dict | None = None, **more) -> str:
            return json.dumps({"subject": [{"type": "generic", "uri": f"../roadmap/{page}"}],
                               "id": f"af_{number:024x}", **({"extensions": extensions} if extensions else {}),
                               **more}) + "\n"

        files = {f"{roadmap}/README.md": "# Roadmap\n", f"{roadmap}/Algebra/README.md": "# Algebra\n"}
        names = ("cased", "second", "declared", "front", "annotated", "flipped")
        for name in names:
            files[f"{roadmap}/Algebra/{name}/README.md"] = f"# {name.capitalize()}\n"
            files[f"{roadmap}/Algebra/{name}/x.md"] = "# X\n"
        # Front matter holds no facts, with or without an annotation: one page says `module` in its front matter and
        # has no annotation, one says it in its front matter beside an annotation, the other in its annotation only.
        files[f"{roadmap}/Algebra/front/README.md"] = "---\nnavigation: Module\n---\n\n# Front\n"
        files[f"{roadmap}/Algebra/annotated/README.md"] = "---\nnavigation: module\n---\n\n# Annotated\n"
        files[f"{roadmap}/Algebra/flipped/README.md"] = "---\nnavigation: topic\n---\n\n# Flipped\n"
        # In another case; on a second row of the page; beside a declaration's kind, which voids it.
        files["graph/links/Algebra.jsonl"] = (
            row("Algebra/cased/README.md", 1, {"org.autoform": {"navigation": "Module"}})
            + row("Algebra/second/README.md", 2) + row("Algebra/second/README.md", 3,
                                                       {"org.autoform": {"navigation": "module"}})
            + row("Algebra/declared/README.md", 4, {"org.autoform": {"navigation": "module"}}, kind="theorem")
            + row("Algebra/annotated/README.md", 5, {"org.autoform": {"navigation": "topic"}})
            + row("Algebra/flipped/README.md", 6, {"org.autoform": {"navigation": "module"}}))
        commit = self.commit(files)
        with sync.relocated(root=self.root):
            sizes = batch.folder_sizes(commit)
        self.assertEqual(sizes, self.autoform_sizes())
        self.assertEqual([sizes[f"Algebra/{name}/README.md"][1] for name in names], [120, 120, 24, 24, 24, 120])

    def test_counted_as_autoform_counts(self) -> None:
        roadmap, module = "graph/roadmap", {"org.autoform": {"navigation": "module"}}
        first = self.commit({
            f"{roadmap}/README.md": "# Roadmap\n", f"{roadmap}/Algebra/README.md": "# Algebra\n",
            f"{roadmap}/Biology/README.md": "# Biology\n",
            # Two pages, a subfolder with a folder page, which counts once, and the pages of a subfolder with none,
            # which count here; a hidden page and a file that is no page do not count.
            f"{roadmap}/Algebra/groups/README.md": "# Groups\n", f"{roadmap}/Algebra/groups/a.md": "# A\n",
            f"{roadmap}/Algebra/groups/b.md": "# B\n", f"{roadmap}/Algebra/groups/sub/README.md": "# Sub\n",
            f"{roadmap}/Algebra/groups/sub/c.md": "# C\n", f"{roadmap}/Algebra/groups/loose/d.md": "# D\n",
            f"{roadmap}/Algebra/groups/loose/e.md": "# E\n", f"{roadmap}/Algebra/groups/.hidden.md": "# Hidden\n",
            f"{roadmap}/Algebra/groups/notes.txt": "Notes.\n",
            # A module's folder page, by its annotation; front matter, which holds no facts, makes none.
            f"{roadmap}/Algebra/mod/README.md": "# Mod\n", f"{roadmap}/Algebra/mod/x.md": "# X\n",
            f"{roadmap}/Biology/front/README.md": "---\nnavigation: module\n---\n\n# Front\n",
            f"{roadmap}/Biology/front/y.md": "# Y\n",
            "graph/links/Algebra.jsonl": json.dumps({"subject": [{"type": "generic", "uri": (
                "../roadmap/Algebra/mod/README.md")}], "id": "af_" + "1" * 24, "extensions": module}) + "\n"})
        with sync.relocated(root=self.root):
            self.assertEqual(batch.folder_sizes(first), {
                "README.md": (2, 64), "Algebra/README.md": (2, 24), "Algebra/groups/README.md": (5, 24),
                "Algebra/groups/sub/README.md": (1, 24), "Algebra/mod/README.md": (1, 120),
                "Biology/README.md": (1, 24), "Biology/front/README.md": (1, 24)})
            self.assertEqual(batch.folder_sizes(first), self.autoform_sizes())
        # Twenty more pages take the topic's folder past its limit; a page right in the roadmap makes its folder page
        # no subject index, with the limit any other page has; the module's folder stays within its own.
        second = self.commit({f"{roadmap}/stray.md": "# Stray\n",
                              **{f"{roadmap}/Algebra/groups/p{number}.md": "# P\n" for number in range(20)},
                              **{f"{roadmap}/Algebra/mod/m{number}.md": "# M\n" for number in range(30)}})
        self.assertEqual(self.autoform_sizes()["README.md"], (3, 24))
        with sync.relocated(root=self.root):
            self.assertEqual(batch.folder_sizes(second), self.autoform_sizes())
            self.assertEqual(batch.overfull_folders(first, second),
                             [batch.Folder("Algebra/groups/README.md", 25, 24, 5)])
            # A folder past its limit already is listed only when the batch adds to it.
            third = self.commit({f"{roadmap}/Algebra/groups/q.md": "# Q\n"})
            self.assertEqual(batch.overfull_folders(second, third),
                             [batch.Folder("Algebra/groups/README.md", 26, 24, 25)])
            fourth = self.commit({f"{roadmap}/Algebra/mod/n.md": "# N\n"})
            self.assertEqual(batch.overfull_folders(third, fourth), [])


class LinkedRows(unittest.TestCase):
    def test_a_linked_row_keeps_its_subject_id_and_seed(self) -> None:
        seed = {"source": "mathgraph", "node": "mg_1", "revision": "r"}
        row = {"subject": [{"type": "generic", "uri": "../roadmap/Algebra/groups/a.md"}], "id": "af_" + "a" * 24,
               "extensions": {"org.atlas-wiki": {"kind": "theorem", "seed": seed,
                                                 "counterpart": [{"mathlib": "Nat.Prime", "relation": "variant"}]}}}
        linked = batch.linked_row(row, "Ext.a")
        # The Lean link right after the id, as the sync writes a row; the kind and the counterparts go.
        self.assertEqual(json.dumps(linked), json.dumps({
            "subject": row["subject"], "id": row["id"], "object": [{"location": {"declaration": "Ext.a"}}],
            "extensions": {"org.atlas-wiki": {"seed": seed}}}))
        self.assertEqual(row["extensions"]["org.atlas-wiki"]["kind"], "theorem")
        bare = batch.linked_row({"subject": row["subject"], "id": row["id"],
                                 "extensions": {"org.atlas-wiki": {"kind": "def"}}}, "Ext.a")
        self.assertEqual(list(bare), ["subject", "id", "object"])

    def test_the_links_of_a_pages_own_dependency_sections(self) -> None:
        text = ("# A\n\nSee [B](b.md).\n\n## Depends on\n\n- [C](c.md)\n- [D](../d.md)\n\n## Proof depends on\n\n"
                "- [E](e.md)\n\n## Informally uses\n\n- [F](f.md)\n\n## Sources\n\n- [A book](https://example.org/a)\n")
        self.assertEqual(batch.own_prerequisites(text), (["c.md", "../d.md"], ["e.md"]))
        self.assertEqual(batch.own_prerequisites("# A\n\nNo sections.\n"), ([], []))
        # As Autoform reads them: a heading in another case, a reference link and a titled one; not a code block.
        text = ("# A\n\n## DEPENDS ON\n\n- [C][c]\n- [D](d.md \"D\")\n\n```\n[E](e.md)\n```\n\n[c]: c.md\n")
        self.assertEqual(batch.own_prerequisites(text), (["c.md", "d.md"], []))
        self.assertIsNone(batch.own_prerequisites("No title.\n\n## Depends on\n\n- [C](c.md)\n"))

    def test_a_kind_that_is_no_kind(self) -> None:
        for kind in (["theorem"], {"a": 1}, 3, None, "Theorem", "theorem_wanted"):
            with self.subTest(kind=kind):
                self.assertIsNone(batch.recorded_kind({"extensions": {"org.atlas-wiki": {"kind": kind}}}))
        self.assertIsNone(batch.recorded_kind({"extensions": ["x"]}))
        self.assertIsNone(batch.recorded_kind({"extensions": {"org.atlas-wiki": "x"}}))
        self.assertEqual(batch.recorded_kind({"extensions": {"org.atlas-wiki": {"kind": "lemma"}}}), "lemma")

    def test_no_row_when_the_defaults_credit_otherwise(self) -> None:
        row = {"subject": [{"type": "generic", "uri": "../roadmap/Algebra/groups/a.md"}], "id": "af_" + "a" * 24}
        with patch.object(batch.sync, "crediting", return_value=None):
            self.assertIsNone(batch.linked_row(row, "Ext.a"))


# The planned pages an editor splits whose split needs pages for some of their own withheld candidates first: each
# page, the kind it records, the declaration that states it, which stays withheld for the split pull request to link,
# and those the batch gives pages all the same, named as the Lean names them.
DEADLOCK = (("awgn-capacity", "theorem", "awgnCapacity_eq_ofReal_log",
             ("measureMutualInformation_channelJoint_gaussianInput", "map_prod_add_eq_compProd_awgnKernel")),
            ("kappa-spread-families", "def", "IsRelSpread", ("IsRelSpreadMeasure",)),
            ("ranged-hash-functions", "def", "RangedHashFunction", ("IsMonotone", "ofRanks")),
            ("working-set-of-a-process", "def", "workingSet", ("workingSetSize",)),
            ("preemptive-schedules", "def", "JobSchedule",
             ("service", "completion", "CompletedBy", "Active", "Feasible", "JobsFeasible")),
            ("behavior-trees", "def", "RealTree", ("sequence", "FiniteTimeSuccessful")),
            ("mdp-history-policies", "def", "law", ("discountedValue", "expectedReward")),
            ("housing-markets", "def", "HousingMarket", ("Blocks", "strictCore", "weakCore", "threeAgentMarket")))
TAXONOMY = {"schema": "atlas-wiki-taxonomy/v1", "regions": {"Algebra & Number Theory": ["Algebra"]},
            "subjects": {"Algebra": {"title": "Algebra", "description": "Operations.", "fields": [
                {"slug": "groups", "title": "Groups", "description": "Groups.", "subfields": []},
                {"slug": "rings", "title": "Rings", "description": "Rings.", "subfields": []}]}},
            "placements": {"MathlibExt/Algebra/Groups": {"to": "Algebra/groups", "title": "Group basics"},
                           "WantedExt/Algebra/SylowWanted": {"to": "Algebra/groups", "title": "Sylow theorems"}},
            "mathlib_exclusions": {}}
PAGES = {"README.md": "# ATLAS roadmap\n\n## Algebra & Number Theory\n\n- [Algebra](Algebra/README.md)\n",
         "Algebra/README.md": "# Algebra\n\nOperations.\n\n- [Groups](groups/README.md)\n- [Rings](rings/README.md)\n",
         "Algebra/groups/README.md": "# Groups\n\nGroups.\n\n- [Group basics](group-basics/README.md)\n"
                                     "- [Sylow theorems](sylow-theorems/README.md)\n",
         "Algebra/groups/group-basics/README.md": "# Group basics\n\n- [Lagrange](lagrange.md)\n",
         "Algebra/groups/group-basics/lagrange.md": "# Lagrange\n\nThe order of a subgroup divides the order of the group.\n",
         "Algebra/groups/sylow-theorems/README.md": "# Sylow theorems\n\n- [Sylow](sylow.md)\n",
         "Algebra/groups/sylow-theorems/sylow.md": "# Sylow\n\nSylow subgroups exist.\n",
         "Algebra/rings/README.md": "# Rings\n\nRings.\n"}
DECLARATIONS = {"Algebra/groups/group-basics/lagrange.md": "Ext.lagrange", "Algebra/groups/sylow-theorems/sylow.md": "Ext.sylow"}
LEAN = {"library/MathlibExt/Algebra/Groups.lean": "namespace Ext\n\n/-- The order of a subgroup divides the order of the group. -/\n"
                                         "theorem lagrange : True := trivial\n\nend Ext\n",
        "library/WantedExt/Algebra/SylowWanted.lean": "namespace Ext\n\n/-- Sylow subgroups exist. -/\ntheorem sylow : True := "
                                              "trivial\n\n/-- Sylow subgroups are conjugate. -/\ntheorem sylow_conj : True := "
                                              "trivial\n\nend Ext\n"}


@unittest.skipUnless(shutil.which("git"), "git is not installed")
class LibraryMoveReads(unittest.TestCase):
    """changed_between counts no change for a file the move of the libraries' folders under library/ only relocates,
    and a change of both paths for any other rename, a move back or into another folder included; without
    relocations, for every rename."""

    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, self.root, True)
        self.git("init", "-q", "-b", "main")
        for path in ("MathlibExt/A/Pure.lean", "MathlibExt/A/Edited.lean", "MathlibExt/README.md",
                     "MathlibExtTest/T.lean", "docs/old.md", "graph/roadmap/README.md"):
            self.write(path, f"{path}\n")
        self.write("scripts/taxonomy.json", "{}\n")
        self.base = self.commit("base")
        relocated = sync.relocated(root=self.root)
        relocated.__enter__()
        self.addCleanup(relocated.__exit__, None, None, None)

    def write(self, path: str, text: str) -> None:
        (self.root / path).parent.mkdir(parents=True, exist_ok=True)
        (self.root / path).write_text(text)

    def git(self, *args: str) -> str:
        return subprocess.run(["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@t", *args],
                              check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, message: str) -> str:
        self.git("add", "-A")
        self.git("commit", "-q", "-m", message)
        return self.git("rev-parse", "HEAD")

    def move(self) -> str:
        (self.root / "library/tests").mkdir(parents=True)
        self.git("mv", "MathlibExt", "library/MathlibExt")
        self.git("mv", "MathlibExtTest", "library/tests/MathlibExtTest")
        return self.commit("move")

    def test_only_the_move_into_a_library_s_own_folder_is_a_relocation(self) -> None:
        self.assertTrue(batch.relocated("MathlibExt/A/X.lean", "library/MathlibExt/A/X.lean"))
        for old, new in (("library/MathlibExt/A/X.lean", "MathlibExt/A/X.lean"),
                         ("MathlibExt/A/X.lean", "library/tests/MathlibExt/A/X.lean"),
                         ("MathlibExt/A/X.lean", "library/MathlibExt/B/X.lean"),
                         ("graph/x.md", "library/graph/x.md"),
                         ("MathlibExt", "library/MathlibExt")):
            with self.subTest(old=old, new=new):
                self.assertFalse(batch.relocated(old, new))

    def test_a_file_the_move_only_relocates_is_no_change(self) -> None:
        (self.root / "library/tests").mkdir(parents=True)
        self.git("mv", "MathlibExt", "library/MathlibExt")
        self.git("mv", "MathlibExtTest", "library/tests/MathlibExtTest")
        self.write("library/MathlibExt/A/Edited.lean", "edited\n")
        self.git("mv", "docs/old.md", "docs/new.md")
        head = self.commit("move")
        # A test library's file, which no caller reads as a module, is a change of both paths, as before.
        self.assertEqual(batch.changed_between(self.base, head), [
            "MathlibExt/A/Edited.lean", "MathlibExtTest/T.lean", "docs/new.md", "docs/old.md",
            "library/MathlibExt/A/Edited.lean", "library/tests/MathlibExtTest/T.lean"])
        everything = batch.changed_between(self.base, head, relocations=False)
        for path in ("MathlibExt/A/Pure.lean", "library/MathlibExt/A/Pure.lean", "MathlibExt/README.md",
                     "library/MathlibExt/README.md", "docs/old.md", "docs/new.md"):
            self.assertIn(path, everything)

    def test_a_move_back_or_into_another_folder_is_a_change_of_both_paths(self) -> None:
        moved = self.move()
        (self.root / "MathlibExt/A").mkdir(parents=True)
        self.git("mv", "library/MathlibExt/A/Pure.lean", "MathlibExt/A/Pure.lean")
        (self.root / "library/tests/MathlibExt").mkdir(parents=True)
        self.git("mv", "library/MathlibExt/README.md", "library/tests/MathlibExt/README.md")
        back = self.commit("back")
        self.assertEqual(batch.changed_between(moved, back), [
            "MathlibExt/A/Pure.lean", "library/MathlibExt/A/Pure.lean", "library/MathlibExt/README.md",
            "library/tests/MathlibExt/README.md"])


@unittest.skipUnless(shutil.which("git"), "git is not installed")
class GraphFolderReads(unittest.TestCase):
    """Every read of a commit's files is made in the checkout's folder, graph/ or blueprint/ (graph_batch.seen): a
    batch base from before the wiki's move to graph/ and a head after it name each page by the same path."""

    FILES = {"roadmap/README.md": "# Roadmap\n\n- [A](A/README.md)\n",
             "roadmap/A/README.md": "# A\n\n- [p](p.md)\n- [q](q.md)\n",
             "roadmap/A/p.md": "# p\n\nThe text $x$.\n",
             "roadmap/A/q.md": "# q\n",
             "links/_defaults.json": '{"object": {"type": "lean", "uri": "../.."}}\n',
             "links/A.jsonl": '{"subject": [{"type": "generic", "uri": "../roadmap/A/p.md"}], "id": "af_%s"}\n' % ("1" * 24)}

    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, self.root, True)
        self.git("init", "-q", "-b", "main")
        for path, text in self.FILES.items():
            self.write(f"blueprint/{path}", text)
        self.write("scripts/taxonomy.json", "{}\n")
        self.base = self.commit("base")
        self.git("mv", "blueprint", "graph")
        self.write("graph/roadmap/A/q.md", "# q, edited\n")
        self.head = self.commit("move")
        relocated = sync.relocated(root=self.root)
        relocated.__enter__()
        self.addCleanup(relocated.__exit__, None, None, None)

    def write(self, path: str, text: str) -> None:
        (self.root / path).parent.mkdir(parents=True, exist_ok=True)
        (self.root / path).write_text(text)

    def git(self, *args: str) -> str:
        return subprocess.run(["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@t", *args],
                              check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, message: str) -> str:
        self.git("add", "-A")
        self.git("commit", "-q", "-m", message)
        return self.git("rev-parse", "HEAD")

    def test_a_base_before_the_move_is_read_in_graph(self) -> None:
        self.assertEqual((batch.vault(), batch.roadmap_path("A/p.md"), batch.links_folder()),
                         ("graph", "graph/roadmap/A/p.md", "graph/links"))
        self.assertNotEqual(batch.seen(self.base), self.base)
        self.assertEqual(batch.seen(self.head), self.head)
        self.assertEqual(batch.blob(self.base, "graph/roadmap/A/q.md"), b"# q\n")
        self.assertEqual(batch.blob(self.head, "graph/roadmap/A/q.md"), b"# q, edited\n")
        self.assertIsNone(batch.blob(self.base, "blueprint/roadmap/A/q.md"))
        self.assertEqual(batch.tree_files(self.base, batch.links_folder()), {"graph/links/_defaults.json",
                                                                             "graph/links/A.jsonl"})
        self.assertEqual(batch.files_holding(self.base, "$x$", batch.roadmap_path()), {"graph/roadmap/A/p.md"})
        spec = f"{self.base}:graph/roadmap/A/p.md"
        self.assertEqual(batch.blobs([spec]), {spec: b"# p\n\nThe text $x$.\n"})
        # The move changes no file: what changed between the two is the edit alone.
        self.assertEqual(batch.changed_between(self.base, self.head), ["graph/roadmap/A/q.md"])
        self.assertEqual(batch.card_folders(self.base), batch.card_folders(self.head))
        self.assertEqual(batch.folder_sizes(self.base), batch.folder_sizes(self.head))

    def test_a_checkout_before_the_move_reads_a_later_commit_in_blueprint(self) -> None:
        self.git("checkout", "-q", self.base)
        self.assertEqual(batch.vault(), "blueprint")
        self.assertEqual(batch.blob(self.head, "blueprint/roadmap/A/q.md"), b"# q, edited\n")
        self.assertEqual(batch.changed_between(self.base, self.head), ["blueprint/roadmap/A/q.md"])
        self.assertEqual(batch.tree_files(self.head, batch.links_folder()), {"blueprint/links/_defaults.json",
                                                                             "blueprint/links/A.jsonl"})

    def test_the_trail_paths_are_matched_in_either_folder(self) -> None:
        for folder in ("graph", "blueprint"):
            self.assertTrue(batch.TRAIL_PATHS.fullmatch(f"{folder}/roadmap/A/README.md"))
            self.assertTrue(batch.TRAIL_PATHS.fullmatch(f"{folder}/links/A.jsonl"))
        self.assertIsNone(batch.TRAIL_PATHS.fullmatch("other/links/A.jsonl"))

    def row(self, name: str) -> str:
        return json.dumps({"subject": [{"type": "generic", "uri": f"../roadmap/A/{name}.md"}],
                           "id": f"af_{name * 24}"}) + "\n"

    def before_the_move(self, branch: str, edit: str, message: str) -> str:
        """A commit on *branch*, made from the base, from before the move: blueprint/links/A.jsonl with *edit* appended."""
        self.git("checkout", "-q", "-B", branch, self.base)
        self.write("blueprint/links/A.jsonl", self.FILES["links/A.jsonl"] + edit)
        return self.commit(message)

    def trailing_merge(self, rows: str) -> tuple[str, str, str]:
        """A batch from before the move, a commit of main beside it, and a trailing merge of that commit into the batch
        that resolves blueprint/links/A.jsonl, which git cannot merge, as *rows*; then the checkout back after the
        move, in graph/. The batch, the commit of main, the trailing merge."""
        trailers = "\n\nGraph-sync-through: " + self.base + "\n"
        commit = self.before_the_move("batch", self.row("b"), "Sync the graph" + trailers)
        onto = self.before_the_move("mainline", self.row("c"), "A change to main")
        self.git("checkout", "-q", "batch")
        merged = subprocess.run(["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@t", "merge",
                                 "-q", "--no-ff", "--no-commit", onto], capture_output=True, text=True)
        self.assertEqual(merged.returncode, 1, merged.stdout + merged.stderr)  # git cannot merge the links file
        self.write("blueprint/links/A.jsonl", rows)
        link = self.commit(f"Merge main at {onto[:12]} into the batch {commit[:12]}" + trailers)
        self.git("checkout", "-q", "main")
        return commit, onto, link

    def test_a_trailing_merge_from_before_the_move_is_checked_from_after_it(self) -> None:
        # git names the file it cannot merge as the commits have it, blueprint/links/A.jsonl: check_trail reads it
        # there, never in the checkout's graph/ (blob, raw).
        commit, onto, link = self.trailing_merge(self.FILES["links/A.jsonl"] + self.row("b") + self.row("c"))
        self.assertEqual(batch.vault(), "graph")
        self.assertEqual(batch.merge_tree(commit, onto)[2], ["blueprint/links/A.jsonl"])
        self.assertIsNone(batch.check_trail(commit, [(link, onto)]))
        # A resolution that drops main's row is still found, named as git names it.
        commit, onto, link = self.trailing_merge(self.FILES["links/A.jsonl"] + self.row("b"))
        with self.assertRaisesRegex(batch.BatchError, f"{link} does not resolve blueprint/links/A.jsonl as the "
                                                      "three-way merge"):
            batch.check_trail(commit, [(link, onto)])

    def test_a_trailing_merge_across_the_move_is_refused_as_one(self) -> None:
        # A batch from before the move, and main's merge of the move into it, made with git: refused as a trailing merge
        # across the move, which a refresh replaces, whatever git's merge left.
        commit = self.before_the_move("batch", self.row("b"), "Sync the graph\n\nGraph-sync-through: " + self.base)
        merged = subprocess.run(["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@t", "merge",
                                 "-q", "--no-ff", "-m", "Merge main into the batch\n\nGraph-sync-through: " + self.base,
                                 self.head], capture_output=True, text=True)
        self.assertEqual(merged.returncode, 0, merged.stdout + merged.stderr)  # clean: git renames into graph/
        link = self.git("rev-parse", "HEAD")
        self.git("checkout", "-q", "main")
        refused = (f"{link} is a trailing merge across the move: it merges {self.head}, whose wiki is in graph/, "
                   f"into {commit}, whose wiki is in blueprint/; replace that trailing merge with a refresh of the "
                   "batch onto main")
        with self.assertRaisesRegex(batch.BatchError, refused):
            batch.check_trail(commit, [(link, self.head)])
        self.assertRegex(batch.trail_problem(commit, ((link, self.head),)), refused)  # the advice, as base reports it

    def test_a_merge_across_the_move_with_several_merge_bases_is_refused(self) -> None:
        # Two branches that each merged the other's first commit (a criss-cross) have two merge bases; one of them then
        # moves the wiki. Their merge, laid out across the move, has no one base to be read from.
        left = self.before_the_move("left", self.row("l"), "left")
        right = self.before_the_move("right", self.row("r"), "right")
        self.git("checkout", "-q", "left")
        self.git("merge", "-q", "--no-ff", "-s", "ours", "-m", "left takes right", right)
        crossed = self.git("rev-parse", "HEAD")
        self.git("checkout", "-q", "right")
        self.git("merge", "-q", "--no-ff", "-s", "ours", "-m", "right takes left", left)
        self.git("mv", "blueprint", "graph")
        moved = self.commit("the move, on right")
        self.git("checkout", "-q", "main")
        self.assertEqual(len(self.git("merge-base", "--all", moved, crossed).split()), 2)
        with self.assertRaisesRegex(batch.BatchError, f"{moved}, whose wiki is in graph/, and {crossed}, whose wiki is "
                                                      "in blueprint/, have 2 merge bases, not one"):
            batch.merge_tree(moved, crossed)

    def test_a_path_git_gives_for_a_commit_is_read_there_and_others_need_no_folder(self) -> None:
        self.assertEqual(batch.blob(self.base, "blueprint/links/A.jsonl", raw=True), self.FILES["links/A.jsonl"].encode())
        self.assertIsNone(batch.blob(self.base, "graph/links/A.jsonl", raw=True))
        spec = f"{self.base}:blueprint/roadmap/A/q.md"
        self.assertEqual(batch.blobs([spec], raw=True), {spec: b"# q\n"})
        # A file outside the wiki is read from the commit itself: a tree with both folders, such as git's merge of a
        # pull request from before the move into main after it, still gives its taxonomy.
        self.git("checkout", "-q", "-b", "mixed", self.head)
        self.write("blueprint/roadmap/A/new.md", "# new\n")
        both = self.commit("a page under blueprint/ after the move")
        self.git("checkout", "-q", "main")
        self.assertEqual(batch.blob(both, "scripts/taxonomy.json"), b"{}\n")
        with self.assertRaises(sync.GitError):
            batch.blob(both, "graph/roadmap/A/q.md")

    def test_a_row_split_from_before_the_move_is_tried_in_its_own_folder(self) -> None:
        # split_conflicts edits the released page's row in *head*'s own links file, blueprint/ for a batch made before
        # the move and verified after it: the trial conflicts with the batch's row written beside it.
        commit = self.before_the_move("batch", self.row("b"), "Sync the graph")
        self.git("checkout", "-q", "main")
        released = [SimpleNamespace(article=f"af_{'1' * 24}")]
        self.assertEqual(batch.split_conflicts(self.base, commit, released), [f"af_{'1' * 24}"])


@unittest.skipUnless(shutil.which("git"), "git is not installed")
class Batches(unittest.TestCase):
    """make, verify and base on a repository whose main merges pull requests as the merge queue does."""

    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, self.root, True)
        for name in ("graph/graph_batch.py", "graph/sync_wiki.py", "graph/card_moves.py", "graph/generate_wiki.py",
                     "graph/extract_v2_lean_dependencies.py", "graph/graph_folder.py", "graph/page_markup.py",
                     "graph/site_markdown.yml", "landing/merged_list.py"):
            self.write(f"scripts/{name}", (SCRIPTS.parent / name).read_text())
        self.write(".gitignore", "__pycache__/\n")
        self.write("scripts/taxonomy.json", self.taxonomy_text(TAXONOMY))
        for path, text in LEAN.items():
            self.write(path, text)
        rows = []
        for number, (page, text) in enumerate(PAGES.items(), 1):
            self.write(f"graph/roadmap/{page}", text)
            row = {"subject": [{"type": "generic", "uri": f"../roadmap/{page}"}], "id": f"af_{number:024x}"}
            if page in DECLARATIONS:
                row["object"] = [{"location": {"declaration": DECLARATIONS[page]}}]
            rows.append(row)
        self.write("graph/links/roadmap.jsonl", json.dumps(rows[0]) + "\n")
        self.write("graph/links/Algebra.jsonl", "".join(json.dumps(row) + "\n" for row in rows[1:]))
        self.write("graph/links/_defaults.json", json.dumps(sync.DEFAULTS) + "\n")
        self.write("scripts/wiki-sync.json", json.dumps({"docstrings": {
            "Ext.lagrange": sync.digest("The order of a subgroup divides the order of the group."),
            "Ext.sylow": sync.digest("Sylow subgroups exist.")}}, indent=0) + "\n")
        self.git("init", "-q", "-b", "main")
        # The batch commit takes the identity of whoever runs make, as any commit does.
        self.git("config", "user.name", "Batch maker")
        self.git("config", "user.email", "batch@example.invalid")
        self.base = self.commit("base")
        self.bodies: dict[str, str] = {}

    @staticmethod
    def taxonomy_text(taxonomy: dict) -> str:
        """The taxonomy as the repository writes it: one placement per line."""
        placements = ",\n".join(f"  {json.dumps(key)}: {json.dumps(value)}" for key, value in taxonomy["placements"].items())
        rest = {key: value for key, value in taxonomy.items() if key != "placements"}
        head = json.dumps({key: rest[key] for key in ("schema", "regions", "subjects")}, indent=1)[:-2]
        return f"{head},\n \"placements\": {{\n{placements}\n }},\n \"mathlib_exclusions\": {{}}\n}}\n"

    def write(self, path: str, text: str) -> None:
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)

    def git(self, *args: str) -> str:
        return subprocess.run(["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@t", *args],
                              check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, message: str) -> str:
        self.git("add", "-A")
        self.git("commit", "-q", "-m", message)
        return self.git("rev-parse", "HEAD")

    def merge(self, number: int, change, body: str = "Graph: new\n") -> str:
        """Merge a pull request whose branch makes *change*, as the merge queue does: a merge commit on main."""
        self.git("switch", "-q", "-c", f"topic-{number}")
        change()
        self.commit(f"Pull request {number}")
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", f"Merge pull request #{number} from someone/topic-{number}",
                 f"topic-{number}")
        self.bodies[str(number)] = body
        return self.git("rev-parse", "HEAD")

    def tool(self, *args: str, env: dict | None = None, from_batch: bool = False,
             setup: str = "") -> subprocess.CompletedProcess:
        """Run the tool, after *setup*, Python run on its module `batch`, if any. verify runs from main, as a batch's
        reviewer runs it: with the batch at HEAD, from the commit it was made on, and back after (unless
        *from_batch*)."""
        bodies = self.root.parent / f"{self.root.name}-bodies.json"
        # A description given as plain lines comes with its rendering, as gh gives it.
        bodies.write_text(json.dumps({number: {"body": value, "html": rendered(value)} if isinstance(value, str)
                                      else value for number, value in self.bodies.items()}))
        self.addCleanup(bodies.unlink, True)
        extra = (["--bodies", str(bodies)] if args[0] in ("make", "verify")
                 and not any(arg.startswith("--refresh-of") for arg in args) else [])
        script = [sys.executable, str(self.root / "scripts" / "graph" / "graph_batch.py")]
        if setup:
            script = [sys.executable, "-c", "import sys; sys.path.insert(0, 'scripts/graph'); import graph_batch as batch; "
                      f"{setup}; sys.exit(batch.main(sys.argv[1:]))"]
        command = [*script, *args, *extra]
        if args[0] == "verify" and not from_batch:
            named = [arg for arg in args[1:] if not arg.startswith("-") and not arg.startswith(str(self.root.parent))]
            target = self.git("rev-parse", named[0] if named else "HEAD")
            if target == self.git("rev-parse", "HEAD"):
                branch = self.git("rev-parse", "--abbrev-ref", "HEAD")
                self.git("switch", "-q", "--detach", "HEAD^")
                try:
                    command = [*script, "verify", target, *[arg for arg in args[1:] if arg not in named], *extra]
                    return subprocess.run(command, cwd=self.root, capture_output=True, text=True, env=env)
                finally:
                    self.git("switch", "-q", branch) if branch != "HEAD" else self.git("switch", "-q", "--detach",
                                                                                         target)
        return subprocess.run(command, cwd=self.root, capture_output=True, text=True, env=env)

    def land(self, number: int, branch: str) -> None:
        """Land the batch at HEAD as pull request *number*, as the merge queue does, and go back to main."""
        self.git("switch", "-q", "-c", branch)
        self.git("switch", "-q", "main")
        self.git("reset", "-q", "--hard", "HEAD^")
        self.git("merge", "-q", "--no-ff", "-m", f"Merge pull request #{number} from someone/{branch}", branch)
        self.bodies[str(number)] = "Graph: batch\n"

    def module(self, path: str, names: list[str], heading: str = "") -> None:
        """A module of documented theorems *names*, with a `# heading` in its module docstring when given."""
        self.write(path, (f"/-!\n# {heading}\n-/\n\n" if heading else "") + "namespace Ext\n\n" + "".join(
            f"/-- {name} holds. -/\ntheorem {name} : True := trivial\n\n" for name in names) + "end Ext\n")

    def cosets(self) -> None:
        self.write("library/MathlibExt/Algebra/Groups.lean", LEAN["library/MathlibExt/Algebra/Groups.lean"].replace(
            "end Ext", "/-- Cosets partition the group. -/\ntheorem cosets : True := trivial\n\nend Ext"))

    def add(self, path: str, name: str) -> None:
        """One more documented theorem, *name*, at the end of the module at *path*."""
        target = self.root / path
        target.write_text(target.read_text().replace(
            "end Ext", f"/-- {name} holds. -/\ntheorem {name} : True := trivial\n\nend Ext"))

    def add_text(self, path: str, text: str) -> None:
        """*text* at the end of the module at *path*."""
        target = self.root / path
        target.write_text(target.read_text().replace("end Ext", f"{text}\n\nend Ext"))

    def declare(self, path: str, keyword: str, name: str) -> None:
        """One more documented declaration, a theorem or a definition, *name*, at the end of the module at *path*."""
        self.add(path, name) if keyword == "theorem" else self.add_text(
            path, f"/-- {name} is defined. -/\ndef {name} : Nat := 0")

    def credited(self) -> set[str]:
        """The declarations that rows of the links files credit."""
        return {row["object"][0]["location"]["declaration"] for path in (self.root / "graph/links").glob("*.jsonl")
                for row in map(json.loads, path.read_text().splitlines()) if row.get("object")}

    def remove(self, path: str, name: str) -> None:
        """Take the documented theorem *name* that add wrote out of the module at *path*."""
        target = self.root / path
        target.write_text(target.read_text().replace(f"/-- {name} holds. -/\ntheorem {name} : True := trivial\n\n", ""))

    def planned(self, page: str, article: str, extensions: dict | None = None, depends: bool | str = False,
                listed: bool = True, proof: str | None = None) -> None:
        """A planned page at *page*, listed on its folder page unless not *listed*, whose row has the article id
        *article* and *extensions* (a theorem's kind by default), with a `## Depends on` section when *depends*: a link
        to the linked page of Sylow's theorem, or to *depends* when it names a page."""
        folder, name = page.rsplit("/", 1)
        title = name.removesuffix(".md").replace("-", " ").capitalize()
        target = depends if isinstance(depends, str) else "../sylow-theorems/sylow.md"
        self.write(f"graph/roadmap/{page}", f"# {title}\n\n{title} holds.\n"
                   + (f"\n## Depends on\n\n- [Prerequisite]({target})\n" if depends else "")
                   + (f"\n## Proof depends on\n\n- [Proof prerequisite]({proof})\n" if proof else "")
                   + "\n## Sources\n\n- A book.\n")
        readme = self.root / "graph/roadmap" / folder / "README.md"
        if listed:
            readme.write_text(readme.read_text() + f"- [{title}]({name})\n")
        row = {"subject": [{"type": "generic", "uri": f"../roadmap/{page}"}], "id": article,
               "extensions": extensions if extensions is not None else {"org.atlas-wiki": {"kind": "theorem"}}}
        links = self.root / "graph/links/Algebra.jsonl"
        links.write_text(links.read_text() + json.dumps(row) + "\n")

    def rows(self) -> dict[str, dict]:
        """The rows of the Algebra links file, by article id."""
        return {row["id"]: row for row in map(json.loads, (self.root / "graph/links/Algebra.jsonl").read_text()
                                                .splitlines())}

    def description(self, *args: str) -> str:
        """The description make writes, which must succeed, given *args*."""
        body = self.root.parent / f"{self.root.name}-body.md"
        self.addCleanup(body.unlink, True)
        result = self.tool("make", *args, "--body", str(body))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return body.read_text()

    def placements(self) -> dict:
        return json.loads((self.root / "scripts/taxonomy.json").read_text())["placements"]

    def lean_only_merges(self) -> None:
        # A new documented module that nothing places; a proof that moves a wanted statement, with its name, into a new
        # module, whose Place: line names the wanted module's field but no topic; a second one that takes the wanted
        # module's last declaration and deletes it, with no Place: line; and a new module that its Place: line places,
        # beside a line about a module the pull request does not change.
        self.merge(1, lambda: self.write("library/MathlibExt/Algebra/Fields.lean", "namespace Ext\n\n/-- Fields are rings. -/\n"
                                         "theorem fields : True := trivial\n\n/-- Fields have no zero divisors. -/\n"
                                         "theorem fields_domain : True := trivial\n\nend Ext\n"))
        self.merge(2, lambda: (self.write("library/MathlibExt/Algebra/Sylow.lean", "namespace Ext\n\n/-- Sylow subgroups exist. -/\n"
                                          "theorem sylow : True := trivial\n\n/-- Sylow counting. -/\ntheorem sylow_count : True "
                                          ":= trivial\n\nend Ext\n"),
                               self.write("library/WantedExt/Algebra/SylowWanted.lean", "namespace Ext\n\n/-- Sylow subgroups are "
                                          "conjugate. -/\ntheorem sylow_conj : True := trivial\n\nend Ext\n")),
                   "Graph: new\nPlace: MathlibExt/Algebra/Sylow -> Algebra/groups\n")
        self.merge(3, lambda: (self.write("library/MathlibExt/Algebra/SylowConj.lean", "namespace Ext\n\n/-- Sylow subgroups are "
                                          "conjugate. -/\ntheorem sylow_conj : True := trivial\n\n/-- Conjugates of a Sylow "
                                          "subgroup are Sylow. -/\ntheorem sylow_conj_sylow : True := trivial\n\nend Ext\n"),
                               (self.root / "library/WantedExt/Algebra/SylowWanted.lean").unlink()))
        self.merge(4, lambda: self.write("library/MathlibExt/Algebra/Units.lean", "/-!\n# Units of a ring\n-/\n\nnamespace Ext\n\n"
                                         "/-- Units form a group. -/\ntheorem units : True := trivial\n\n/-- Units are not "
                                         "zero. -/\ntheorem units_ne_zero : True := trivial\n\nend Ext\n"),
                   "Graph: new\nPlace: MathlibExt/Algebra/Units -> Algebra/rings\n"
                   "Place: MathlibExt/Algebra/Fields -> Algebra/rings | Not mine\n")

    def test_a_batch_places_syncs_and_checks_what_main_merged(self) -> None:
        self.lean_only_merges()
        head = self.git("rev-parse", "HEAD")
        body = self.root.parent / f"{self.root.name}-body.md"
        self.addCleanup(body.unlink, True)
        result = self.tool("make", "--base", self.base, "--body", str(body))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        commit = self.git("rev-parse", "HEAD")
        self.assertEqual(self.git("rev-parse", "HEAD^"), head)
        message = self.git("log", "-1", "--format=%B")
        self.assertIn(f"Graph-sync-base: {self.base}\nGraph-sync-through: {head}", message)
        changed = self.git("diff", "--name-only", head, commit).splitlines()
        self.assertTrue(all(batch.batch_path(path) for path in changed), changed)
        placements = json.loads((self.root / "scripts/taxonomy.json").read_text())["placements"]
        # The proofs' modules take their wanted statements' place and topic, the deleted module loses its own, the
        # Place: line places its own module, with its heading as topic, and not another pull request's, and the module
        # nothing places stays unplaced.
        self.assertEqual(placements["MathlibExt/Algebra/Sylow"], {"to": "Algebra/groups", "title": "Sylow theorems"})
        self.assertEqual(placements["MathlibExt/Algebra/SylowConj"], {"to": "Algebra/groups", "title": "Sylow theorems"})
        self.assertNotIn("WantedExt/Algebra/SylowWanted", placements)
        self.assertEqual(placements["MathlibExt/Algebra/Units"], {"to": "Algebra/rings", "title": "Units of a ring"})
        self.assertNotIn("MathlibExt/Algebra/Fields", placements)
        roadmap = self.root / "graph/roadmap"
        self.assertEqual(sorted(path.name for path in (roadmap / "Algebra/groups/sylow-theorems").iterdir()),
                         ["README.md", "sylow-conj-sylow.md", "sylow-count.md", "sylow.md"])
        self.assertIn("sylow-count.md", (roadmap / "Algebra/groups/sylow-theorems/README.md").read_text())
        self.assertEqual(sorted(path.name for path in (roadmap / "Algebra/rings/units-of-a-ring").iterdir()),
                         ["README.md", "units-ne-zero.md", "units.md"])
        self.assertEqual(sorted(path.name for path in (roadmap / "Algebra/not-yet-classified/fields").iterdir()),
                         ["README.md", "fields-domain.md", "fields.md"])
        text = body.read_text()
        self.assertTrue(text.startswith("Graph: batch\n"), text)
        self.assertIn("| `MathlibExt/Algebra/Sylow` | `Algebra/groups` | `Sylow theorems` | #2 |", text)
        self.assertIn("| `MathlibExt/Algebra/SylowConj` | `Algebra/groups` | `Sylow theorems` | "
                      "WantedExt/Algebra/SylowWanted |", text)
        self.assertIn("| `MathlibExt/Algebra/Units` | `Algebra/rings` | `Units of a ring` | #4 |", text)
        self.assertIn("#4: `MathlibExt/Algebra/Fields` is left unplaced: the pull request's merge does not change it",
                      text)
        self.assertIn("- `WantedExt/Algebra/SylowWanted`", text)
        self.assertIn("### New modules left unplaced", text)
        self.assertIn("- `MathlibExt/Algebra/Fields`: in `Algebra/not-yet-classified/`", text)
        # make shows the sync's own report.
        self.assertIn(dict(sync.REPORT)["added"], result.stdout)
        # verify agrees, run from main; run from the batch itself, it refuses.
        result = self.tool("verify", commit)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        result = self.tool("verify", commit, from_batch=True)
        self.assertEqual(result.returncode, 1)
        self.assertIn("run verify from an up-to-date checkout of main, not from the batch itself", result.stderr)
        # base names the batch once it has merged.
        self.assertEqual(self.tool("base").returncode, 1)
        self.land(5, "batch-1")
        result = self.tool("base")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn(f"Last batch: {commit}, from {self.base} up to {head}.", result.stdout)
        self.assertIn(f"The next batch starts from {head}.", result.stdout)

    def test_the_next_batch_starts_where_the_last_one_ended(self) -> None:
        self.lean_only_merges()
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        first = self.git("rev-parse", "HEAD")
        # The batch lands as a pull request, then main merges more Lean.
        self.git("switch", "-q", "-c", "batch-1")
        self.git("switch", "-q", "main")
        self.git("reset", "-q", "--hard", "HEAD^")
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #5 from someone/batch-1", "batch-1")
        self.bodies["5"] = "Graph: batch\n"
        self.merge(6, self.cosets)
        result = self.tool("make")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        message = self.git("log", "-1", "--format=%B")
        self.assertIn(f"Graph-sync-base: {self.git('rev-parse', first + '^')}", message)
        changed = self.git("diff", "--name-only", "HEAD^", "HEAD").splitlines()
        self.assertEqual(sorted(changed), ["graph/links/Algebra.jsonl",
                                           "graph/roadmap/Algebra/groups/group-basics/README.md",
                                           "graph/roadmap/Algebra/groups/group-basics/cosets.md",
                                           "scripts/wiki-sync.json"])
        # Nothing more to do on a main the batch has caught up with.
        self.git("switch", "-q", "-c", "batch-2")
        self.git("switch", "-q", "main")
        self.git("reset", "-q", "--hard", "HEAD^")
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #7 from someone/batch-2", "batch-2")
        self.merge(8, lambda: self.write("README.md", "Docs.\n"))
        result = self.tool("make")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Nothing to sync", result.stdout)
        self.assertEqual(self.git("log", "-1", "--format=%s"), "Merge pull request #8 from someone/topic-8")

    def test_verify_refuses_a_batch_that_is_not_exactly_the_tools(self) -> None:
        self.lean_only_merges()
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        message = self.git("log", "-1", "--format=%B")
        # A page edited by hand after the run.
        page = self.root / "graph/roadmap/Algebra/not-yet-classified/fields/fields.md"
        page.write_text(page.read_text() + "\nMore prose.\n")
        self.git("commit", "-q", "-a", "--amend", "-m", message)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 1)
        self.assertIn("does not find the batch's wiki exactly the sync's", result.stderr)
        # A placement the plan does not make.
        self.git("reset", "-q", "--hard", "HEAD^")
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        taxonomy = self.root / "scripts/taxonomy.json"
        taxonomy.write_text(taxonomy.read_text().replace('"title": "Units of a ring"', '"title": "Unit groups"'))
        self.git("commit", "-q", "-a", "--amend", "-m", message)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 1)
        self.assertIn("not main's with the placement plan applied: the entries of MathlibExt/Algebra/Units differ",
                      result.stderr)
        # A commit that changes a file a batch never changes is no batch.
        self.write("README.md", "Docs.\n")
        self.git("add", "README.md")
        self.git("commit", "-q", "--amend", "-m", message)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 1)
        self.assertIn("is not a batch", result.stderr)

    def test_verify_from_a_newer_main_checks_the_merge(self) -> None:
        self.lean_only_merges()
        through = self.git("rev-parse", "HEAD")
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        commit = self.git("rev-parse", "HEAD")
        self.git("branch", "batch", commit)

        def main_merges(number: int, change) -> None:
            self.git("reset", "-q", "--hard", through)
            self.merge(number, change)

        # A Lean pull request merged after the batch was made: it still merges, and nothing breaks.
        main_merges(9, lambda: self.write("library/MathlibExt/Algebra/Other.lean", "namespace Ext\n\n/-- Other. -/\n"
                                          "theorem other : True := trivial\n\nend Ext\n"))
        result = self.tool("verify", commit)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("merges cleanly into", result.stdout)

        # A graph pull request that gave one of the batch's declarations a page of its own: two pages for one
        # declaration once both merge, which the check finds though the files merge cleanly.
        def hand_page() -> None:
            self.write("graph/roadmap/Algebra/groups/group-basics/fields-by-hand.md", "# Fields\n\nFields are rings.\n")
            readme = self.root / "graph/roadmap/Algebra/groups/group-basics/README.md"
            readme.write_text(readme.read_text() + "- [Fields](fields-by-hand.md)\n")
            # Its row among the others in path order, as the sync puts one, away from the rows the batch adds.
            links = self.root / "graph/links/Algebra.jsonl"
            lines = links.read_text().splitlines(keepends=True)
            lines.insert(3, json.dumps({
                "subject": [{"type": "generic", "uri": "../roadmap/Algebra/groups/group-basics/fields-by-hand.md"}],
                "id": "af_" + "e" * 24, "object": [{"location": {"declaration": "Ext.fields"}}]}) + "\n")
            links.write_text("".join(lines))

        main_merges(10, hand_page)
        result = self.tool("verify", commit)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("the batch breaks what the scoped check reads", result.stderr)
        self.assertIn("Ext.fields", result.stderr)

        # A change to a folder page the batch also extends: no clean merge.
        main_merges(11, lambda: self.write("graph/roadmap/Algebra/README.md",
                                           PAGES["Algebra/README.md"] + "- [Fields](fields/README.md)\n"))
        result = self.tool("verify", commit)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("no longer merges cleanly", result.stderr)

        # A graph pull request that placed a module the batch places too, on another line: the files merge cleanly,
        # but the taxonomy would place the module twice.
        def place_units() -> None:
            taxonomy = self.root / "scripts/taxonomy.json"
            taxonomy.write_text(taxonomy.read_text().replace(
                ' "placements": {\n',
                ' "placements": {\n  "MathlibExt/Algebra/Units": {"to": "Algebra/rings", "title": "Units"},\n'))

        main_merges(12, place_units)
        result = self.tool("verify", commit)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("leaves scripts/taxonomy.json unreadable", result.stderr)

        # A newer main whose check stops before it writes a report, as on a git error: the batch's own check passed and
        # wrote one, but that report is never read as the merge's.
        def stop_the_check() -> None:
            path = self.root / "scripts/graph/sync_wiki.py"
            path.write_text(path.read_text().replace(
                'if __name__ == "__main__":', 'if __name__ == "__main__" and "--check" in sys.argv:\n    sys.exit(2)\n\n'
                'if __name__ == "__main__":', 1))

        main_merges(13, stop_the_check)
        result = self.tool("verify", commit)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("the batch could not be checked: the scoped check stopped (exit 2)", result.stderr)

    def test_verify_of_a_batch_from_before_the_move_runs_from_main_after_it(self) -> None:
        # A batch made and merged while the wiki was in one folder, re-verified from a main that has since moved it to
        # the other (blueprint/ to graph/; the reverse once the fixtures are in graph/): its scoped check is rebuilt
        # in the batch's own layout (synthetic_base, tree_with), and base still finds it the last batch.
        old = batch.graph_folder.checkout(self.root)
        new = {"blueprint": "graph", "graph": "blueprint"}[old]
        self.lean_only_merges()
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        commit = self.git("rev-parse", "HEAD")
        self.land(8, "batch")
        self.merge(9, lambda: self.git("mv", old, new), body="The wiki's move\n")
        self.assertTrue((self.root / new / "roadmap").is_dir())
        self.assertFalse((self.root / old).exists())
        result = self.tool("verify", commit)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        result = self.tool("base")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"Last batch: {commit}", result.stdout)
        # The synthetic base of that batch, built from the checkout after the move, is in the batch's folder.
        through = self.git("rev-parse", f"{commit}^")
        with sync.relocated(root=self.root):
            synthetic = batch.synthetic_base(self.base, through, {
                f"{new}/links/Algebra.jsonl": self.git("rev-parse", f"{commit}:{old}/links/Algebra.jsonl")})
            self.assertEqual(batch.graph_folder.at(synthetic, run=batch.git), old)
            self.assertEqual(self.git("rev-parse", f"{synthetic}:{old}/links/Algebra.jsonl"),
                             self.git("rev-parse", f"{commit}:{old}/links/Algebra.jsonl"))

    def test_make_after_the_move_starts_from_a_batch_from_before_it(self) -> None:
        # The last batch, and its base, are from before the wiki's move from one folder to the other (graph/ to
        # graph/; the reverse once the fixtures are in graph/), and main merged Lean both before the move and after it:
        # make on main after the move starts where that batch ended and writes every page in the new folder, none in
        # the old, and verify passes on the batch it makes.
        old = batch.graph_folder.checkout(self.root)
        new = {"blueprint": "graph", "graph": "blueprint"}[old]
        self.lean_only_merges()
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        through = self.git("rev-parse", "HEAD^")
        self.land(5, "batch-1")
        self.merge(6, self.cosets)
        self.merge(7, lambda: self.git("mv", old, new), body="The wiki's move\n")
        self.merge(8, lambda: self.add("library/MathlibExt/Algebra/Units.lean", "units_inv"))
        head = self.git("rev-parse", "HEAD")
        result = self.tool("make")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"Batch from {through} up to {head}.", result.stdout)
        made = self.git("rev-parse", "HEAD")
        self.assertEqual(self.git("rev-parse", "HEAD^"), head)
        self.assertIn(f"Graph-sync-base: {through}\nGraph-sync-through: {head}", self.git("log", "-1", "--format=%B"))
        # The pages of the Lean merged on both sides of the move, and their rows and digests, all in the new folder.
        self.assertEqual(sorted(self.git("diff", "--name-only", head, made).splitlines()),
                         [f"{new}/links/Algebra.jsonl", f"{new}/roadmap/Algebra/groups/group-basics/README.md",
                          f"{new}/roadmap/Algebra/groups/group-basics/cosets.md",
                          f"{new}/roadmap/Algebra/rings/units-of-a-ring/README.md",
                          f"{new}/roadmap/Algebra/rings/units-of-a-ring/units-inv.md", "scripts/wiki-sync.json"])
        self.assertEqual(batch.graph_folder.at(made, repo=self.root), new)
        self.assertFalse((self.root / old).exists())
        result = self.tool("verify", made)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"{made} is the batch from {through} up to {head}", result.stdout)

    def test_verify_prints_what_the_reviewer_reads(self) -> None:
        # A Lean pull request edits the docstring of a declaration that has a page, and adds one more declaration:
        # the batch writes the new digest, so the page must be named for the reviewer to check.
        self.merge(1, lambda: self.write("library/MathlibExt/Algebra/Groups.lean", LEAN["library/MathlibExt/Algebra/Groups.lean"]
                                         .replace("divides the order of the group.", "divides the order of the finite "
                                                  "group.").replace("end Ext", "/-- Cosets partition the group. -/\n"
                                                                    "theorem cosets : True := trivial\n\nend Ext")))
        made = self.description("--base", self.base)
        commit = self.git("rev-parse", "HEAD")
        written = self.root.parent / f"{self.root.name}-verify-body.md"
        self.addCleanup(written.unlink, True)
        result = self.tool("verify", commit, "--body", str(written))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("read this, not the pull request's description", result.stdout)
        self.assertIn("### Pages to check", result.stdout)
        self.assertIn("Ext.lagrange (Algebra/groups/group-basics/lagrange.md)", result.stdout)
        self.assertIn("- 1 new pages, for declarations of 1 modules; 1 folder pages written or extended", result.stdout)
        # What it writes is exactly what make wrote.
        self.assertEqual(written.read_text(), made)

    def test_make_needs_a_clean_checkout_and_an_older_base(self) -> None:
        self.lean_only_merges()
        self.write("library/MathlibExt/Algebra/Fields.lean", "-- edited\n")
        result = self.tool("make", "--base", self.base)
        self.assertEqual(result.returncode, 1)
        self.assertIn("needs a clean checkout", result.stderr)
        self.git("checkout", "--", ".")
        result = self.tool("make")
        self.assertEqual(result.returncode, 1)
        self.assertIn("give the first batch's base with --base", result.stderr)
        result = self.tool("make", "--base", "HEAD")
        self.assertEqual(result.returncode, 1)
        self.assertIn("is not an older commit", result.stderr)

    def test_make_without_gh_says_so(self) -> None:
        self.lean_only_merges()
        tools = self.root.parent / f"{self.root.name}-bin"
        tools.mkdir()
        self.addCleanup(shutil.rmtree, tools, True)
        (tools / "git").symlink_to(shutil.which("git"))
        result = subprocess.run([sys.executable, str(self.root / "scripts" / "graph" / "graph_batch.py"), "make", "--base",
                                 self.base], cwd=self.root, capture_output=True, text=True,
                                env={**os.environ, "PATH": str(tools)})
        self.assertEqual(result.returncode, 1)
        self.assertIn("needs `gh`", result.stderr)
        self.assertEqual(self.git("status", "--porcelain"), "")

    def test_verify_needs_no_configured_identity(self) -> None:
        self.lean_only_merges()
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        self.git("config", "--unset", "user.name")
        self.git("config", "--unset", "user.email")
        home = self.root.parent / f"{self.root.name}-home"
        home.mkdir()
        self.addCleanup(shutil.rmtree, home, True)
        environment = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
        environment.update(HOME=str(home), XDG_CONFIG_HOME=str(home), GIT_CONFIG_NOSYSTEM="1")
        result = self.tool("verify", env=environment)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_verify_runs_only_what_main_had(self) -> None:
        # A pull request whose first commit changes the sync and whose second puts it back: main merges it, but never
        # had the first commit's tree, which no one checked.
        marker = self.root.parent / f"{self.root.name}-ran"
        self.addCleanup(marker.unlink, True)
        sync_path = self.root / "scripts/graph/sync_wiki.py"
        original = sync_path.read_text()
        self.git("switch", "-q", "-c", "topic-1")
        sync_path.write_text(original.replace('if __name__ == "__main__":',
                                              f"open({str(marker)!r}, 'w').write('ran')\n\nif __name__ == \"__main__\":"))
        self.git("commit", "-q", "-am", "Work in progress")
        unmerged = self.git("rev-parse", "HEAD")
        sync_path.write_text(original)
        self.write("README.md", "Docs.\n")
        self.commit("Finish")
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #1 from someone/topic-1", "topic-1")
        self.bodies["1"] = "Graph: none\n"
        # A commit shaped as a batch on that branch commit is none, and its sync never runs.
        self.git("switch", "-q", "--detach", unmerged)
        self.write("scripts/wiki-sync.json", (self.root / "scripts/wiki-sync.json").read_text() + "\n")
        self.git("commit", "-q", "-am", f"{batch.SUBJECT}{unmerged[:12]}\n\nGraph-sync-base: {self.base}\n"
                                        f"Graph-sync-through: {unmerged}\n")
        crafted = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "main")
        result = self.tool("verify", crafted)
        self.assertEqual(result.returncode, 1)
        self.assertIn("is not a batch", result.stderr)
        self.assertFalse(marker.exists())
        # Nor is a commit that changes nothing.
        main = self.git("rev-parse", "HEAD")
        self.git("commit", "-q", "--allow-empty", "-m", f"{batch.SUBJECT}{main[:12]}\n\nGraph-sync-base: {self.base}\n"
                                                        f"Graph-sync-through: {main}\n")
        result = self.tool("verify")
        self.assertEqual(result.returncode, 1)
        self.assertIn("is not a batch", result.stderr)

    def test_batches_skip_no_lean(self) -> None:
        self.lean_only_merges()
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        through = self.git("rev-parse", "HEAD^")
        self.land(5, "batch-1")
        self.merge(6, self.cosets)
        after = self.git("rev-parse", "HEAD")
        self.merge(7, lambda: self.write("README.md", "Docs.\n"))
        # make refuses to start after where the last batch ended.
        result = self.tool("make", "--base", after)
        self.assertEqual(result.returncode, 1)
        self.assertIn("would skip the Lean merged in between", result.stderr)
        # A graph pull request whose commit copies the trailers is no batch, but its message carries a batch's trailers:
        # base stops on it, naming its merge, rather than pass it over unseen, until a reviewed pull request lists that
        # merge as resolved; the next batch then still starts where the last one ended.
        self.git("switch", "-q", "-c", "topic-8")
        page = self.root / "graph/roadmap/Algebra/groups/group-basics/lagrange.md"
        page.write_text(page.read_text() + "\nA remark.\n")
        self.git("commit", "-q", "-am", f"Edit a page\n\nGraph-sync-base: {self.base}\n"
                                        f"Graph-sync-through: {self.git('rev-parse', 'main')}\n")
        copied = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #8 from someone/topic-8", "topic-8")
        merge = self.git("rev-parse", "HEAD")
        self.bodies["8"] = "Graph: none\n"
        result = self.tool("base")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"{merge} merged {copied}, whose message is a batch's, but its re-check fails: it carries "
                      "Graph-sync trailers, but it is neither a batch of main", result.stderr)
        self.resolve(9, f"{merge} A graph pull request whose commit copied a batch's trailers.")
        self.assertIn(f"The next batch starts from {through}.", self.tool("base").stdout)
        # verify refuses a batch whose base is after it.
        self.assertEqual(self.tool("make").returncode, 0)
        message = self.git("log", "-1", "--format=%B")
        self.git("commit", "-q", "--amend", "-m", message.replace(f"Graph-sync-base: {through}",
                                                                  f"Graph-sync-base: {after}"))
        result = self.tool("verify")
        self.assertEqual(result.returncode, 1)
        self.assertIn("skips the Lean merged in between", result.stderr)
        # An earlier base does no harm: what the last batch wrote is not written again.
        self.git("reset", "-q", "--hard", "HEAD^")
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        self.assertEqual(sorted(self.git("diff", "--name-only", "HEAD^", "HEAD").splitlines()),
                         ["graph/links/Algebra.jsonl", "graph/roadmap/Algebra/groups/group-basics/README.md",
                          "graph/roadmap/Algebra/groups/group-basics/cosets.md", "scripts/wiki-sync.json"])
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_recorded_sync_point_is_where_the_next_batch_starts(self) -> None:
        # A cut's sync run brings the graph up to a main with no batch, so with no Graph-sync-through: trailer: once a
        # reviewed pull request records that main as synced, base, make and verify start the next batch there, not
        # where the last batch ended, and refuse a later base.
        self.lean_only_merges()
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        through = self.git("rev-parse", "HEAD^")
        self.land(5, "batch-1")
        self.merge(6, self.cosets)
        synced = self.git("rev-parse", "HEAD")
        self.merge(7, lambda: self.write("README.md", "Docs.\n"))
        later = self.git("rev-parse", "HEAD")
        self.assertIn(f"The next batch starts from {through}.", self.tool("base").stdout)
        self.resolve(8, f"synced {synced} A cut's sync run synced the tree.")
        self.merge(10, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "after_the_sync"))
        main = self.git("rev-parse", "HEAD")
        said = self.tool("base")
        self.assertEqual(said.returncode, 0, said.stderr)
        self.assertIn(f"{batch.RESOLVED_PATH} records {synced} as synced, newer than any batch's end.", said.stdout)
        self.assertIn(f"The next batch starts from {synced}.", said.stdout)
        result = self.tool("make", "--base", later)
        self.assertEqual(result.returncode, 1)
        self.assertIn(f"{later} is after {synced}, which {batch.RESOLVED_PATH} records as synced: a batch from it would "
                      "skip the Lean merged in between", result.stderr)
        result = self.tool("make")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"Batch from {synced} up to {main}.", result.stdout)
        self.assertIn(f"Graph-sync-base: {synced}", self.git("log", "-1", "--format=%B"))
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        # verify refuses a batch that starts after the recorded state, as after a batch's end.
        message = self.git("log", "-1", "--format=%B")
        self.git("commit", "-q", "--amend", "-m", message.replace(f"Graph-sync-base: {synced}",
                                                                  f"Graph-sync-base: {later}"))
        result = self.tool("verify")
        self.assertEqual(result.returncode, 1)
        self.assertIn(f"after {synced}, which {batch.RESOLVED_PATH} records as synced: it skips the Lean merged in "
                      "between", result.stderr)
        # A record of a commit that is no state of main stops base and make.
        self.git("switch", "-q", "main")
        self.git("reset", "-q", "--hard", main)
        branch = self.git("rev-parse", f"{synced}^2")
        self.resolve(9, f"synced {branch} Not a state of main.")
        for args in (("base",), ("make",)):
            with self.subTest(args=args):
                result = self.tool(*args)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(f"records {branch} as synced, which is no commit of main's first-parent history",
                              result.stderr)

    def test_a_withheld_pull_requests_lines_are_not_applied(self) -> None:
        # A pull request whose change is reverted: once a reviewed pull request lists it as `withhold-pr`, make and
        # verify apply none of its description's lines, as for a description the file withholds, and say why.
        self.lean_only_merges()
        result = self.tool("make", "--base", self.base)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(self.placements()["MathlibExt/Algebra/Units"]["to"], "Algebra/rings")
        self.git("reset", "-q", "--hard", "HEAD^")
        self.resolve(9, "withhold-pr 4 Its change is reverted.")
        self.assertIn(f"#4: its `Place:` and `Graph:` lines are left out: {batch.RESOLVED_PATH} withholds it: Its "
                      "change is reverted.", self.description("--base", self.base))
        placed = self.placements()
        self.assertNotEqual(placed.get("MathlibExt/Algebra/Units", {}).get("to"), "Algebra/rings")
        self.assertEqual(placed["MathlibExt/Algebra/Sylow"]["to"], "Algebra/groups")  # #2's line still applies
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_verify_reads_the_withheld_pull_requests_from_its_own_main(self) -> None:
        # verify reads the list from the main it runs from, not from the commit the batch was made on: a batch that
        # applies #4's Place: line passes from a newer main, until main withholds #4.
        self.lean_only_merges()
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        made = self.git("rev-parse", "HEAD")
        self.assertEqual(self.placements()["MathlibExt/Algebra/Units"]["to"], "Algebra/rings")
        self.git("reset", "-q", "--hard", "HEAD^")
        self.merge(8, lambda: self.write("README.md", "Docs.\n"))
        result = self.tool("verify", made)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.resolve(9, "withhold-pr 4 Its change is reverted.")
        result = self.tool("verify", made)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("MathlibExt/Algebra/Units", result.stdout + result.stderr)

    def test_make_stops_on_a_folder_that_does_not_exist(self) -> None:
        taxonomy = json.loads((self.root / "scripts/taxonomy.json").read_text())
        taxonomy["placements"]["MathlibExt/Algebra/Groups"]["folder"] = "group-basics-home"
        self.merge(1, lambda: (self.write("scripts/taxonomy.json", self.taxonomy_text(taxonomy)),
                               self.write(".gitignore",
                                          "__pycache__/\ngraph/roadmap/Algebra/groups/group-basics-home/\n")),
                   "Graph: none\n")
        # A folder page Git ignores is no folder page: make stops before it writes anything.
        self.write("graph/roadmap/Algebra/groups/group-basics-home/README.md", "# Group basics\n")
        result = self.tool("make", "--base", self.base)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("names the folder 'group-basics-home', which is no folder right in Algebra/groups",
                      result.stdout + result.stderr)
        self.assertEqual(self.git("status", "--porcelain"), "")
        # The sync reads it so too, in the checkout: the page is on the disk, but Git does not track it.
        taxonomy = json.loads((self.root / "scripts/taxonomy.json").read_text())
        with patch.object(sync.wiki, "ROOT", self.root), \
                patch.object(sync.wiki, "ROADMAP", self.root / "graph/roadmap"):
            self.assertEqual(len(sync.missing_named_folders(taxonomy)), 1)
        # The folder the topic's pages are in already: make goes on, with nothing to sync.
        taxonomy["placements"]["MathlibExt/Algebra/Groups"]["folder"] = "group-basics"
        self.merge(2, lambda: self.write("scripts/taxonomy.json", self.taxonomy_text(taxonomy)), "Graph: none\n")
        result = self.tool("make", "--base", self.base)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Nothing to sync", result.stdout)
        # A folder page a sparse checkout leaves out is none here either: make stops before it writes.
        readme = "graph/roadmap/Algebra/groups/group-basics/README.md"
        self.git("update-index", "--skip-worktree", readme)
        (self.root / readme).unlink()
        self.merge(3, self.cosets, "Graph: none\n")
        result = self.tool("make", "--base", self.base)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("names the folder 'group-basics', which is no folder right in", result.stdout + result.stderr)
        self.assertNotIn("Scoped to the changes", result.stdout)
        self.assertEqual(self.git("status", "--porcelain"), "")
        self.git("update-index", "--no-skip-worktree", readme)
        self.git("checkout", "--", readme)
        # With it, the batch writes the new page in the named folder, and verify agrees.
        result = self.tool("make", "--base", self.base)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue((self.root / "graph/roadmap/Algebra/groups/group-basics/cosets.md").is_file())
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_card_is_no_folder_a_placement_names(self) -> None:
        # The batch reads from Git at its head whether a named folder is a card, as the sync reads it on the disk.
        self.write("graph/roadmap/Algebra/groups/editor-home/README.md", "# Editor home\n")
        rows = (self.root / "graph/links/Algebra.jsonl").read_text()
        card = {"subject": [{"type": "generic", "uri": "../roadmap/Algebra/groups/editor-home/README.md"}],
                "id": "af_" + "e" * 24, "extensions": {sync.OWN: {"card": {"main": "af_" + "1" * 24}}}}
        self.write("graph/links/Algebra.jsonl", rows + json.dumps(card) + "\n")
        head = self.commit("a card")
        named = {("Algebra/groups", "Group basics"): "editor-home"}
        with patch.object(batch.wiki, "ROOT", self.root):
            self.assertIn("which is a card", batch.missing_folders(head, named)[0])
            self.assertEqual(batch.missing_folders(head, {("Algebra/groups", "Group basics"): "group-basics"}), [])
        # The rows are read as the sync reads them: over the links folder's defaults, which are no row, and with the
        # subject as Autoform finds it, however its path is spelt.
        defaults = {"subject": [{"type": "generic", "uri": "../roadmap/Algebra/groups/group-basics/README.md"}]}
        self.write("graph/links/_defaults.json", json.dumps(defaults, indent=2) + "\n")
        for uri in ("../roadmap/Algebra/groups/./editor-home/README.md",
                    "../roadmap/Algebra/groups/editor%2Dhome/README.md"):
            card["subject"][0]["uri"] = uri
            self.write("graph/links/Algebra.jsonl", rows + json.dumps(card) + "\n")
            head = self.commit(f"a card at {uri}")
            with patch.object(batch.wiki, "ROOT", self.root):
                self.assertIn("which is a card", batch.missing_folders(head, named)[0], uri)
                self.assertEqual(batch.missing_folders(head, {("Algebra/groups", "Group basics"): "group-basics"}), [])
        # A row that holds a line separator in a string, or spells its keys with escapes, is one row all the same.
        card["subject"][0]["uri"] = "../roadmap/Algebra/groups/editor-home/README.md"
        card["title"] = "Editor\u2028home"
        written = json.dumps(card, ensure_ascii=False).replace('"card"', '"c\\u0061rd"')
        self.write("graph/links/Algebra.jsonl", rows + written + "\n")
        head = self.commit("a card spelt otherwise")
        with patch.object(batch.wiki, "ROOT", self.root):
            self.assertIn("which is a card", batch.missing_folders(head, named)[0])
        # A card's own row says so: defaults that give every row a card make none of them one.
        del card["extensions"]
        card["label"] = "card"
        defaults["extensions"] = {sync.OWN: {"card": {"main": "af_" + "1" * 24}}}
        self.write("graph/links/_defaults.json", json.dumps(defaults) + "\n")
        self.write("graph/links/Algebra.jsonl", rows + json.dumps(card) + "\n")
        head = self.commit("no card")
        with patch.object(batch.wiki, "ROOT", self.root):
            self.assertEqual(batch.missing_folders(head, named), [])

    def test_new_pages_of_a_topic_go_in_the_folder_its_placements_name(self) -> None:
        taxonomy = json.loads((self.root / "scripts/taxonomy.json").read_text())
        taxonomy["placements"]["MathlibExt/Algebra/Groups"]["folder"] = "editor-home"
        groups = self.root / "graph/roadmap/Algebra/groups/README.md"

        def name_the_folder() -> None:
            self.write("graph/roadmap/Algebra/groups/editor-home/README.md", "# Editor home\n")
            groups.write_text(groups.read_text() + "- [Editor home](editor-home/README.md)\n")
            self.write("scripts/taxonomy.json", self.taxonomy_text(taxonomy))
            self.write(".gitignore", "__pycache__/\n.scratch/\n")
        named = self.merge(1, name_the_folder, "Graph: none\n")
        lagrange = self.root / "graph/roadmap/Algebra/groups/group-basics/lagrange.md"
        self.merge(2, lambda: (self.cosets(), lagrange.write_text(lagrange.read_text() + "\nA remark.\n")),
                   "Graph: none\n")
        # A pull request's check reads the named folder in its base's own tree, wherever the scratch folder is.
        scratch = self.root / ".scratch"
        scratch.mkdir()
        command = [sys.executable, "scripts/graph/sync_wiki.py", "declarations", "--check", "--base", named]
        checks = [subprocess.run(command, cwd=self.root, capture_output=True, text=True,
                                 env={**os.environ, "TMPDIR": str(where)}) for where in (scratch, self.root.parent)]
        self.assertNotIn("names the folder 'editor-home'", checks[0].stdout + checks[0].stderr)
        self.assertEqual(checks[0].returncode, checks[1].returncode, checks[0].stdout + checks[0].stderr)
        # The module's first page stays where it is; its new one goes in the named folder.
        result = self.tool("make", "--base", self.base, env={**os.environ, "TMPDIR": str(scratch)})
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertTrue((self.root / "graph/roadmap/Algebra/groups/editor-home/cosets.md").is_file())
        self.assertTrue((self.root / "graph/roadmap/Algebra/groups/group-basics/lagrange.md").is_file())
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_named_folder_keeps_the_module_folders_laid_out_in_it(self) -> None:
        # A directory placed as a topic whose placements name an existing folder: each module's pages go in a folder
        # of its own within it, as the full generation lays them out, not all right in it.
        taxonomy = json.loads((self.root / "scripts/taxonomy.json").read_text())
        taxonomy["placements"]["MathlibExt/Algebra/Rings"] = {"to": "Algebra/groups", "title": "Ring facts",
                                                              "folder": "editor-home"}
        groups = self.root / "graph/roadmap/Algebra/groups/README.md"

        def name_the_folder() -> None:
            self.write("graph/roadmap/Algebra/groups/editor-home/README.md", "# Ring facts\n")
            groups.write_text(groups.read_text() + "- [Ring facts](editor-home/README.md)\n")
            self.write("scripts/taxonomy.json", self.taxonomy_text(taxonomy))
        self.merge(1, name_the_folder, "Graph: none\n")
        self.merge(2, lambda: (self.module("library/MathlibExt/Algebra/Rings/Units.lean", ["unit_one", "unit_mul"]),
                               self.module("library/MathlibExt/Algebra/Rings/Ideals.lean", ["ideal_zero", "ideal_add"])),
                   "Graph: new\n")
        result = self.tool("make", "--base", self.base)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        home = self.root / "graph/roadmap/Algebra/groups/editor-home"
        written = sorted(path.relative_to(home).as_posix() for path in home.rglob("*.md") if path.name != "README.md")
        self.assertEqual(len(written), 4, written)
        self.assertTrue(all("/" in path for path in written), written)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_batch_across_the_move_to_library_keeps_the_placements_and_pages(self) -> None:
        # A base from before the libraries moved under library/ (lakefile.toml's srcDir), where each library is at the
        # top: a module keeps its name through the move, so the batch that spans it keeps every placement, a folder's
        # among them, gives a page only to the declaration a later pull request adds, and counts no module as changed
        # that the move only relocates.
        for library in ("MathlibExt", "WantedExt"):
            (self.root / "library" / library).rename(self.root / library)
        (self.root / "library").rmdir()
        taxonomy = json.loads((self.root / "scripts/taxonomy.json").read_text())
        taxonomy["placements"]["MathlibExt/Algebra/Rings"] = {"to": "Algebra/rings", "title": "Ring facts"}
        self.write("scripts/taxonomy.json", self.taxonomy_text(taxonomy))
        self.module("MathlibExt/Algebra/Rings/Units.lean", ["unit_one"])
        # A module in a folder that is no subject: the move changes nothing in it, so the batch does not list it.
        self.module("MathlibExt/Unsorted/Thing.lean", ["thing"])
        before = self.commit("main before the move")
        pages = {path for path in (self.root / "graph/roadmap").rglob("*.md")}

        def move() -> None:
            (self.root / "library").mkdir()
            for library in ("MathlibExt", "WantedExt"):
                (self.root / library).rename(self.root / "library" / library)
        self.merge(1, move, "Graph: none\n")
        self.merge(2, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "cosets"))
        text = self.description("--base", before)
        self.assertEqual(self.placements(), taxonomy["placements"])
        self.assertEqual(sorted(path.relative_to(self.root).as_posix()
                                for path in set((self.root / "graph/roadmap").rglob("*.md")) - pages),
                         ["graph/roadmap/Algebra/groups/group-basics/cosets.md"])
        self.assertNotIn("MathlibExt/Unsorted/Thing", text)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_batch_that_also_moves_a_file_into_a_library_s_folder_is_refused(self) -> None:
        # verify holds a batch to the files make writes, every path its commit changes: a file the commit moves into a
        # library's folder under library/, which the graph tools otherwise read as no change (changed_between), too.
        self.write("MathlibExt/notes.md", "Notes.\n")
        self.merge(1, self.cosets)
        result = self.tool("make", "--base", self.base)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.git("mv", "MathlibExt/notes.md", "library/MathlibExt/notes.md")
        self.git("commit", "-q", "--amend", "--no-edit")
        result = self.tool("verify")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("is not a batch of this checkout's main", result.stderr)

    def test_a_placement_keeps_a_modules_pages_together(self) -> None:
        self.lean_only_merges()
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        self.land(5, "batch-1")
        # A later pull request adds to Fields, whose pages the first batch wrote in not-yet-classified/, and places it.
        fields = self.root / "library/MathlibExt/Algebra/Fields.lean"
        self.merge(6, lambda: fields.write_text(fields.read_text().replace(
            "end Ext", "/-- Fields are commutative. -/\ntheorem fields_comm : True := trivial\n\nend Ext")),
                   "Graph: new\nPlace: MathlibExt/Algebra/Fields -> Algebra/rings\n")
        text = self.description()
        self.assertNotIn("MathlibExt/Algebra/Fields", self.placements())
        self.assertTrue((self.root / "graph/roadmap/Algebra/not-yet-classified/fields/fields-comm.md").is_file())
        self.assertIn("`MathlibExt/Algebra/Fields` is left unplaced: it already has pages outside the topic `Fields` of "
                      "`Algebra/rings`", text)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_the_notices_name_the_form_describe_took_not_text_like_it(self) -> None:
        # A description that holds the compact form's sentence elsewhere, as a topic title could: make and verify name
        # no form, as describe took none.
        self.lean_only_merges()
        setup = ("_describe = batch.describe\n"
                 "def forged(*args, **kwargs):\n"
                 "    text = _describe(*args, **kwargs)\n"
                 "    copy = batch.Description(text + batch.COMPACT_FORM + '\\n')\n"
                 "    copy.left_form = text.left_form\n"
                 "    return copy\n"
                 "batch.describe = forged")
        result = self.tool("make", "--base", self.base, setup=setup)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertNotIn("by their article ids", result.stdout)
        # Every list in short form, so that verify prints its summary, which names no form either.
        verified = self.tool("verify", setup=f"{setup}\nbatch.BODY_LIMIT = 1; batch.body_problem = lambda text: None")
        self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
        self.assertIn("The description gives some of these lists in short form", verified.stdout)
        self.assertNotIn("by their article ids", verified.stdout)

    def test_verify_writes_no_body_no_form_fits(self) -> None:
        # verify prints its report all the same, fails, and leaves the file as it was.
        self.lean_only_merges()
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        body = self.root.parent / f"{self.root.name}-unfit.md"
        self.addCleanup(body.unlink, True)
        body.write_text("as it was\n")
        verified = self.tool("verify", "--body", str(body), setup="batch.BODY_LIMIT = 300")
        self.assertEqual(verified.returncode, 1, verified.stdout + verified.stderr)
        self.assertIn("What the batch does, as verify recomputes it from main", verified.stdout)
        self.assertIn("more than a batch's description may hold (300)", verified.stderr)
        self.assertIn("--body writes nothing", verified.stderr)
        self.assertEqual(body.read_text(), "as it was\n")
        # Without --body, which asks for that description, the commit checks: verify says why no form fits, and passes.
        verified = self.tool("verify", setup="batch.BODY_LIMIT = 300")
        self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
        self.assertIn("What the batch does, as verify recomputes it from main", verified.stdout)
        self.assertIn("more than a batch's description may hold (300)", verified.stdout)
        self.assertIn("the commit checks all the same, as above", verified.stdout)

    def test_a_placement_keeps_a_modules_pages_in_their_topic(self) -> None:
        # A proof moves the wanted `sylow`, whose page is in the topic Sylow theorems, into a new module and asks for
        # another topic of the same field: the module stays where its page is, unplaced, with a note.
        self.merge(1, lambda: (self.module("library/MathlibExt/Algebra/SylowNew.lean", ["sylow", "sylow_count"]),
                               self.write("library/WantedExt/Algebra/SylowWanted.lean", "namespace Ext\n\n/-- Sylow subgroups "
                                          "are conjugate. -/\ntheorem sylow_conj : True := trivial\n\nend Ext\n")),
                   "Graph: new\nPlace: MathlibExt/Algebra/SylowNew -> Algebra/groups | Sylow counting\n")
        text = self.description("--base", self.base)
        self.assertNotIn("MathlibExt/Algebra/SylowNew", self.placements())
        self.assertIn("`MathlibExt/Algebra/SylowNew` is left unplaced: it already has pages outside the topic `Sylow "
                      "counting` of `Algebra/groups`", text)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_only_a_merged_pull_requests_head_counts_as_a_batch(self) -> None:
        self.lean_only_merges()
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        through = self.git("rev-parse", "HEAD^")
        self.land(5, "batch-1")
        self.merge(6, self.cosets)
        # A graph pull request of two commits, the first carrying make's whole message.
        parent = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "-c", "topic-7")
        page = self.root / "graph/roadmap/Algebra/groups/group-basics/lagrange.md"
        page.write_text(page.read_text() + "\nA remark.\n")
        self.git("commit", "-q", "-am", f"{batch.SUBJECT}{parent[:12]}\n\nGraph-sync-base: {through}\n"
                                        f"Graph-sync-through: {parent}\n")
        page.write_text(page.read_text() + "\nAnother remark.\n")
        self.git("commit", "-q", "-am", "Another remark")
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #7 from someone/topic-7", "topic-7")
        self.bodies["7"] = "Graph: af_x\n"
        self.assertIn(f"The next batch starts from {through}.", self.tool("base").stdout)
        self.assertEqual(self.tool("make").returncode, 0)
        self.assertTrue((self.root / "graph/roadmap/Algebra/groups/group-basics/cosets.md").is_file())

    def test_the_placement_rules(self) -> None:
        # To start from: a placed folder, a placed module, an unplaced one, and an entry for Mathlib.
        taxonomy = json.loads((self.root / "scripts/taxonomy.json").read_text())
        taxonomy["placements"]["MathlibExt/Algebra/Folder"] = {"to": "Algebra/rings", "title": "Folder topic"}
        taxonomy["placements"]["MathlibExt/Algebra/Old"] = {"to": "Algebra/rings", "title": "Old topic"}
        taxonomy["placements"]["Mathlib/Algebra/Gone"] = {"to": "Algebra/rings", "title": "Mathlib gone"}
        (self.root / "scripts/taxonomy.json").write_text(self.taxonomy_text(taxonomy))
        self.module("library/MathlibExt/Algebra/Folder/Inner.lean", ["inner_one", "inner_two"])
        self.module("library/MathlibExt/Algebra/Old.lean", ["old_one"])
        self.module("library/MathlibExt/Algebra/Loose.lean", ["loose_one"])
        self.module("library/MathlibExt/Nowhere/Older.lean", ["older_one"])
        self.base = self.commit("more to start from")
        # Two pull requests change one module and ask for different topics.
        self.merge(1, lambda: self.module("library/MathlibExt/Algebra/Rule1.lean", ["r1"]),
                   "Place: MathlibExt/Algebra/Rule1 -> Algebra/rings\n")
        self.merge(2, lambda: self.module("library/MathlibExt/Algebra/Rule1.lean", ["r1", "r1b"]),
                   "Place: MathlibExt/Algebra/Rule1 -> Algebra/rings | Rule one, again\n")
        # A field the taxonomy lacks, and a topic the line may not carry.
        self.merge(3, lambda: (self.module("library/MathlibExt/Algebra/Rule3.lean", ["r3"]),
                               self.module("library/MathlibExt/Algebra/Rule3b.lean", ["r3b"])),
                   "Place: MathlibExt/Algebra/Rule3 -> Algebra/fields\n"
                   "Place: MathlibExt/Algebra/Rule3b -> Algebra/rings | Fixes #1, cc @octocat\n")
        # Declarations from a placed module and from an unplaced one.
        self.merge(4, lambda: (self.module("library/MathlibExt/Algebra/Rule4.lean", ["lagrange", "loose_one"]),
                               self.write("library/MathlibExt/Algebra/Groups.lean", "-- emptied\n"),
                               (self.root / "library/MathlibExt/Algebra/Loose.lean").unlink()))
        # The same line twice, for a module whose name says nothing of its topic.
        self.merge(5, lambda: self.module("library/MathlibExt/Algebra/Rule5/Basic.lean", ["r5"]),
                   "Place: MathlibExt/Algebra/Rule5/Basic -> Algebra/rings\n" * 2)
        # A module moved out of a placed folder, which is left with no file.
        self.merge(6, lambda: (self.module("library/MathlibExt/Algebra/Moved.lean", ["inner_one", "inner_two"]),
                               (self.root / "library/MathlibExt/Algebra/Folder/Inner.lean").unlink()))

        # A module moved, its old placement removed by the same pull request: the base's placement counts.
        def move_old() -> None:
            self.module("library/MathlibExt/Algebra/New.lean", ["old_one"])
            (self.root / "library/MathlibExt/Algebra/Old.lean").unlink()
            path = self.root / "scripts/taxonomy.json"
            path.write_text(path.read_text().replace(
                '  "MathlibExt/Algebra/Old": {"to": "Algebra/rings", "title": "Old topic"},\n', ""))

        self.merge(7, move_old)
        # A module in a folder with no subject, and an older one there that gains a declaration and asks for a place,
        # which would leave its older declaration with no page.
        self.merge(8, lambda: (self.module("library/MathlibExt/Nowhere/Thing.lean", ["thing"]),
                               self.module("library/MathlibExt/Nowhere/Older.lean", ["older_one", "older_two"])),
                   "Place: MathlibExt/Nowhere/Older -> Algebra/rings\n")
        # A description edited after the merge: its lines are left out.
        self.merge(9, lambda: self.module("library/MathlibExt/Algebra/Edited.lean", ["edited_one"]))
        self.bodies["9"] = {"body": "Place: MathlibExt/Algebra/Edited -> Algebra/rings\n", "edited": True}
        self.merge(12, lambda: self.module("library/MathlibExt/Algebra/Escaped.lean", ["escaped_one"]))
        self.bodies["12"] = {"body": "Place: MathlibExt/Algebra/Escaped -\\> Algebra/rings\n",
                             "html": '<p dir="auto">Place: MathlibExt/Algebra/Escaped -&gt; Algebra/rings</p>'}
        # A description given with no rendering places nothing.
        self.merge(11, lambda: self.module("library/MathlibExt/Algebra/NoHtml.lean", ["no_html_one"]))
        self.bodies["11"] = {"body": "Place: MathlibExt/Algebra/NoHtml -> Algebra/rings\n"}
        # A line the Markdown reader would take but GitHub shows inside a code block, beside one it shows as text.
        self.merge(10, lambda: (self.module("library/MathlibExt/Algebra/Coded.lean", ["coded_one"]),
                                self.module("library/MathlibExt/Algebra/Shown.lean", ["shown_one"])))
        self.bodies["10"] = {"body": "- item\n  ```\n  x\n```\nPlace: MathlibExt/Algebra/Coded -> Algebra/rings\n```\n\n"
                                     "Place: MathlibExt/Algebra/Shown -> Algebra/rings\n",
                             "html": '<ul dir="auto">\n<li>item\n<pre><code>x\n</code></pre>\n</li>\n</ul>\n<pre><code>'
                                     'Place: MathlibExt/Algebra/Coded -&gt; Algebra/rings\n</code></pre>\n<p dir="auto">'
                                     'Place: MathlibExt/Algebra/Shown -&gt; Algebra/rings</p>'}
        text = self.description("--base", self.base)
        placements = self.placements()
        self.assertEqual({key: value for key, value in placements.items() if key not in TAXONOMY["placements"]}, {
            "MathlibExt/Algebra/Shown": {"to": "Algebra/rings", "title": "Shown"},
            "MathlibExt/Algebra/Escaped": {"to": "Algebra/rings", "title": "Escaped"},
            "MathlibExt/Algebra/Rule5/Basic": {"to": "Algebra/rings", "title": "Rule5"},
            "MathlibExt/Algebra/Moved": {"to": "Algebra/rings", "title": "Folder topic"},
            "MathlibExt/Algebra/New": {"to": "Algebra/rings", "title": "Old topic"},
            "Mathlib/Algebra/Gone": {"to": "Algebra/rings", "title": "Mathlib gone"}})
        self.assertIn("`MathlibExt/Algebra/Rule1` is left unplaced: #1, #2 ask for different places", text)
        self.assertIn("#3: `MathlibExt/Algebra/Rule3` is left unplaced: its line names no field or subfield", text)
        self.assertIn("#3: a `Place:` line is left out: its topic is not one line", text)
        self.assertNotIn("octocat", text)
        self.assertNotIn("Fixes", text)
        self.assertIn("MathlibExt/Algebra/Rule4 is left unplaced: its declarations came from modules placed differently "
                      "or not at all (MathlibExt/Algebra/Groups, MathlibExt/Algebra/Loose)", text)
        self.assertIn("| `MathlibExt/Algebra/Rule5/Basic` | `Algebra/rings` | `Rule5` | #5 |", text)
        self.assertIn("| `MathlibExt/Algebra/Moved` | `Algebra/rings` | `Folder topic` | "
                      "MathlibExt/Algebra/Folder/Inner |", text)
        self.assertIn("- `MathlibExt/Algebra/Folder`", text)
        self.assertIn("- `MathlibExt/Nowhere/Thing`: **no pages**, as its folder has no subject", text)
        self.assertIn("### Changed modules with no pages", text)
        self.assertIn("- `MathlibExt/Nowhere/Older`", text)
        self.assertIn("`MathlibExt/Nowhere/Older` is left unplaced: it is older than the batch, in a folder with no "
                      "subject", text)
        self.assertIn("#9: its `Place:` lines are left out: its description was edited after the merge", text)
        self.assertIn("- `MathlibExt/Algebra/Edited`: in `Algebra/not-yet-classified/`", text)
        self.assertIn("#10: 1 `Place:` line(s) left out: GitHub does not show them as lines of plain text", text)
        self.assertIn("#11: its `Place:` lines are left out: its rendering is not known", text)
        self.assertIn("- `MathlibExt/Algebra/NoHtml`: in `Algebra/not-yet-classified/`", text)
        # A line written with an escape is read as GitHub shows it, with no note.
        self.assertEqual(placements["MathlibExt/Algebra/Escaped"], {"to": "Algebra/rings", "title": "Escaped"})
        self.assertNotIn("#12:", text)
        self.assertIn("- `MathlibExt/Algebra/Coded`: in `Algebra/not-yet-classified/`", text)
        self.assertIn("- `MathlibExt/Algebra/Rule1`: in `Algebra/not-yet-classified/`", text)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_the_planned_pages_graph_lines_name(self) -> None:
        a = {name: "af_" + digits * (24 // len(digits)) for name, digits in (
            ("one", "a"), ("several", "b"), ("two", "c"), ("node", "d"), ("edited", "e"), ("hidden", "1"), ("def", "2"),
            ("far", "3"), ("s1", "4"), ("s2", "5"), ("held", "6"), ("kindless", "7"), ("field", "8"), ("part", "9"),
            ("unlisted", "f0"), ("extra", "0f"), ("twice", "ab"), ("mixed", "cd"), ("listed", "dc"), ("gapped", "fe"),
            ("renamed", "ef"), ("wgap", "ac"), ("vanish", "ca"), ("kept", "bd"), ("pre", "db"), ("shouty", "ae"),
            ("fenced", "ea"), ("inst", "af"), ("bold", "fa"), ("dep", "b2"), ("proofdep", "b3"), ("moved", "b1"))}
        sylow, basics = "Algebra/groups/sylow-theorems", "Algebra/groups/group-basics"
        seed = {"source": "mathgraph", "node": "mg_1", "revision": "r"}
        self.planned(f"{sylow}/sylow-counting.md", a["one"], {"org.atlas-wiki": {
            "kind": "theorem", "seed": seed, "counterpart": [{"mathlib": "Nat.Prime", "relation": "variant"}]}})
        self.planned(f"{sylow}/sylow-several.md", a["several"])
        self.planned(f"{basics}/two-prs.md", a["two"])
        self.planned(f"{basics}/node.md", a["node"], {"org.atlas-wiki": {"kind": "theorem"},
                                                     "org.autoform": {"not_ready": True}})
        self.planned(f"{basics}/edited.md", a["edited"])
        self.planned(f"{basics}/hidden.md", a["hidden"])
        self.planned(f"{basics}/a-definition.md", a["def"], {"org.atlas-wiki": {"kind": "def"}})
        self.planned(f"{sylow}/far.md", a["far"])
        self.planned(f"{sylow}/shared-one.md", a["s1"])
        self.planned(f"{sylow}/shared-two.md", a["s2"])
        self.planned(f"{basics}/held.md", a["held"], {"org.atlas-wiki": {"held": {
            "declaration": "Ext.held_decl", "reason": "false", "issue": 1}}})
        self.planned(f"{sylow}/kindless.md", a["kindless"], {})
        self.planned("Algebra/groups/in-field.md", a["field"])
        self.write(f"graph/roadmap/{sylow}/part-01/README.md", "# Part 1\n\n")
        readme = self.root / "graph/roadmap" / sylow / "README.md"
        readme.write_text(readme.read_text() + "- [Part 1](part-01/README.md)\n")
        links = self.root / "graph/links/Algebra.jsonl"
        links.write_text(links.read_text() + json.dumps({"subject": [{"type": "generic", "uri": (
            f"../roadmap/{sylow}/part-01/README.md")}], "id": "af_" + "c0" * 12}) + "\n")
        self.planned(f"{sylow}/part-01/in-part.md", a["part"])
        self.planned(f"{sylow}/unlisted.md", a["unlisted"], listed=False)
        self.planned(f"{sylow}/extra.md", a["extra"], {"org.atlas-wiki": {"kind": "theorem", "pending": []}})
        self.planned(f"{sylow}/twice.md", a["twice"])
        self.planned(f"{sylow}/mixed.md", a["mixed"])
        self.planned(f"{sylow}/gapped.md", a["gapped"], depends="sylow-several.md")
        self.planned(f"{sylow}/renamed.md", a["renamed"])
        # A page linked to a wanted statement, which records no proof, and a page whose proof needs it.
        self.write(f"graph/roadmap/{sylow}/pre-wanted.md", "# Pre wanted\n\nPre holds.\n")
        (self.root / "graph/roadmap" / sylow / "README.md").write_text(
            (self.root / "graph/roadmap" / sylow / "README.md").read_text() + "- [Pre wanted](pre-wanted.md)\n")
        links.write_text(links.read_text() + json.dumps({
            "subject": [{"type": "generic", "uri": f"../roadmap/{sylow}/pre-wanted.md"}], "id": a["pre"],
            "object": [{"location": {"declaration": "Ext.pre_wanted"}}]}) + "\n")
        self.add_text("library/WantedExt/Algebra/SylowWanted.lean", "/-- Pre holds. -/\ntheorem_wanted pre_wanted : True")
        digests = json.loads((self.root / "scripts/wiki-sync.json").read_text())
        digests["docstrings"]["Ext.pre_wanted"] = sync.digest("Pre holds.")
        self.write("scripts/wiki-sync.json", json.dumps(digests, indent=0) + "\n")
        self.planned(f"{sylow}/wanted-gap.md", a["wgap"], proof="pre-wanted.md")
        self.planned(f"{sylow}/vanish.md", a["vanish"])
        self.planned(f"{sylow}/kept.md", a["kept"], {})
        # Dependency sections the sync's exact match would miss, or cut from inside a code block.
        self.planned(f"{sylow}/shouty.md", a["shouty"], depends=True)
        shouty = self.root / "graph/roadmap" / sylow / "shouty.md"
        shouty.write_text(shouty.read_text().replace("## Depends on", "## DEPENDS ON"))
        self.planned(f"{sylow}/fenced.md", a["fenced"])
        fenced = self.root / "graph/roadmap" / sylow / "fenced.md"
        fenced.write_text(fenced.read_text().replace("Fenced holds.\n", "Fenced holds.\n\n```\n## Depends on\n```\n\n"
                                                                          "More prose.\n"))
        self.planned(f"{sylow}/inst.md", a["inst"], {"org.atlas-wiki": {"kind": "instance"}})
        # Pages whose own `## Depends on`, or `## Proof depends on`, links a linked page, which the declaration's Lean
        # may not record.
        self.planned(f"{sylow}/dep.md", a["dep"], depends=True)
        self.planned(f"{sylow}/proof-dep.md", a["proofdep"], proof="sylow.md")
        self.planned(f"{sylow}/moved.md", a["moved"])
        groups, wanted = "library/MathlibExt/Algebra/Groups.lean", "library/WantedExt/Algebra/SylowWanted.lean"
        (self.root / groups).write_text((self.root / groups).read_text().replace(
            "end Ext", "theorem held_decl : True := trivial\n\nend Ext"))
        self.base = self.commit("planned pages")
        before = self.rows()
        # One documented declaration in the page's topic, which the module's placement gives: linked.
        self.merge(1, lambda: self.add(wanted, "count_one"), f"Graph: {a['one']}\n")
        # Two there, in a module a `Place:` line puts there: neither, and no page for either.
        self.merge(2, lambda: self.module("library/MathlibExt/Algebra/Several.lean", ["several_a", "several_b"]),
                   f"Graph: {a['several']} new\nPlace: MathlibExt/Algebra/Several -> Algebra/groups | Sylow theorems\n")
        # A page two pull requests name.
        self.merge(3, lambda: self.add(groups, "two_a"), f"Graph: {a['two']}\n")
        self.merge(4, lambda: self.add(groups, "two_b"), f"Graph: {a['two']}\n")
        # A linked page, a folder page and an id no row has: left as they are, and the pull request's declaration gets
        # its page.
        self.merge(5, lambda: self.module("library/MathlibExt/Algebra/RingFacts.lean", ["rings_thm"]),
                   f"Graph: af_{5:024x}, af_{3:024x}, af_{'f' * 24}, new\n"
                   "Place: MathlibExt/Algebra/RingFacts -> Algebra/rings\n")
        # A description edited after the merge, and a line GitHub shows in a `<details>`: left out, with a note, and
        # their declarations get their pages.
        self.merge(6, lambda: self.add(groups, "edited_thm"))
        self.bodies["6"] = {"body": f"Graph: {a['edited']}\n", "html": rendered(f"Graph: {a['edited']}\n"),
                            "edited": True}
        self.merge(7, lambda: self.add(groups, "hidden_thm"))
        self.bodies["7"] = {"body": f"<details>\n<summary>More</summary>\n\nGraph: {a['hidden']}\n\n</details>\n",
                            "html": f'<details><summary>More</summary>\n<p dir="auto">Graph: {a["hidden"]}</p>\n'
                                    "</details>"}
        # A theorem, for the page of a definition: no candidate, and the theorem gets its page.
        self.merge(8, lambda: self.add(groups, "mismatch_thm"), f"Graph: {a['def']}\n")
        # A declaration whose module is placed in another topic: no page.
        self.merge(9, lambda: self.module("library/MathlibExt/Algebra/Far.lean", ["far_thm"]),
                   f"Graph: {a['far']}\nPlace: MathlibExt/Algebra/Far -> Algebra/rings | Far results\n")
        # One declaration that may state either of two pages: neither.
        self.merge(10, lambda: self.add(wanted, "shared_thm"), f"Graph: {a['s1']} {a['s2']}\n")
        # Pages the batch does not link, as an editor's call: one that holds a declaration back, one that records no
        # kind, one its folder page does not list, and one whose row holds more than its kind, its counterparts and its
        # seed.
        self.merge(11, lambda: self.add(groups, "held_fix"), f"Graph: {a['held']}\n")
        self.merge(12, lambda: self.add(wanted, "kindless_thm"), f"Graph: {a['kindless']}\n")
        self.merge(13, lambda: self.add(wanted, "unlisted_thm"), f"Graph: {a['unlisted']}\n")
        self.merge(14, lambda: self.add(wanted, "extra_thm"), f"Graph: {a['extra']}\n")
        # A page right in the field's folder is in no topic; one in a part of the topic's folder is in it.
        self.merge(15, lambda: self.add(groups, "field_thm"), f"Graph: {a['field']}\n")
        self.merge(16, lambda: self.add(wanted, "part_thm"), f"Graph: {a['part']}\n")
        # Two pull requests name a page, but one description was edited after its merge: the other one counts.
        self.merge(17, lambda: self.add(wanted, "twice_a"))
        self.bodies["17"] = {"body": f"Graph: {a['twice']}\n", "html": rendered(f"Graph: {a['twice']}\n"),
                             "edited": True}
        self.merge(18, lambda: self.add(wanted, "twice_b"), f"Graph: {a['twice']}\n")
        # A node still to expand, which an editor expands or links: its candidate is withheld.
        self.merge(19, lambda: self.add(groups, "node_thm"), f"Graph: {a['node']}\n")
        # One candidate in the page's topic and one elsewhere: the first is linked, and the other gets its page.
        self.merge(20, lambda: (self.add(wanted, "mixed_near"), self.add(groups, "mixed_far")), f"Graph: {a['mixed']}\n")
        # A `Graph:` line in a list, which GitHub shows in the list: left out, with a note.
        self.merge(21, lambda: self.add(groups, "listed_thm"))
        self.bodies["21"] = {"body": f"- Graph: {a['listed']}\n",
                             "html": f'<ul dir="auto">\n<li>Graph: {a["listed"]}</li>\n</ul>'}
        # A page whose own `## Depends on` links a planned page: not linked.
        self.merge(22, lambda: self.add(wanted, "gap_thm"), f"Graph: {a['gapped']}\n")
        # Two candidates as the merge added them, though later Lean takes one away: not linked.
        self.merge(23, lambda: (self.add(wanted, "ren_a"), self.add(wanted, "ren_b")), f"Graph: {a['renamed']}\n")
        self.merge(24, lambda: self.remove(wanted, "ren_b"))
        # A wanted statement for a page whose own `## Proof depends on` links a page: not linked.
        self.merge(25, lambda: self.add_text(wanted, "/-- wgap_stmt holds. -/\ntheorem_wanted wgap_stmt : True"),
                   f"Graph: {a['wgap']}\n")
        # The one candidate, renamed by a later pull request: not linked, and what it became gets no page.
        self.merge(26, lambda: self.add(wanted, "van_a"), f"Graph: {a['vanish']}\n")
        self.merge(27, lambda: (self.remove(wanted, "van_a"), self.add(wanted, "van_b")))
        # A pull request whose description is not known: a note, and its declaration gets its page.
        self.merge(28, lambda: self.add(groups, "nobody_thm"))
        del self.bodies["28"]
        # A page the batch may not link, named by a pull request with no candidate: left as it is.
        self.merge(29, lambda: self.add_text(groups, "theorem undocumented_thm : True := trivial"), f"Graph: {a['kept']}\n")
        self.merge(30, lambda: self.add(wanted, "shouty_thm"), f"Graph: {a['shouty']}\n")
        self.merge(31, lambda: self.add(wanted, "fenced_thm"), f"Graph: {a['fenced']}\n")
        # A page of an instance, which gets no page: a definition in its topic is no match for it.
        self.merge(32, lambda: self.add_text(wanted, "/-- inst_helper holds. -/\ndef inst_helper : Nat := 0"),
                   f"Graph: {a['inst']}\n")
        # A label in bold, which GitHub shows as markup: left out, with a note.
        self.merge(33, lambda: self.add(groups, "bold_thm"))
        self.bodies["33"] = {"body": f"**Graph:** {a['bold']}\n",
                             "html": f'<p dir="auto"><strong>Graph:</strong> {a["bold"]}</p>'}
        # One candidate each, but the page's own dependency sections link a page: not linked.
        self.merge(34, lambda: self.add(wanted, "dep_thm"), f"Graph: {a['dep']}\n")
        self.merge(35, lambda: self.add(wanted, "proofdep_thm"), f"Graph: {a['proofdep']}\n")
        # A word that is no article id, and a label in another case: notes, and the declarations get their pages.
        self.merge(36, lambda: self.add(groups, "odd_thm"), "Graph: af_ABC123, new\n")
        self.merge(37, lambda: self.add(groups, "cased_thm"), f"graph: af_{'e' * 24}\n")
        # The one candidate, renamed into another module of the topic by a later pull request: not linked, and what it
        # became gets no page.
        self.merge(38, lambda: self.add(wanted, "mv_a"), f"Graph: {a['moved']}\n")
        self.merge(39, lambda: (self.remove(wanted, "mv_a"),
                                self.module("library/MathlibExt/Algebra/SylowMore.lean", ["mv_b"])),
                   "Graph: new\nPlace: MathlibExt/Algebra/SylowMore -> Algebra/groups | Sylow theorems\n")
        text = self.description("--base", self.base)
        commit = self.git("rev-parse", "HEAD")
        rows = self.rows()
        self.assertEqual(json.dumps(rows[a["one"]]), json.dumps({
            "subject": before[a["one"]]["subject"], "id": a["one"],
            "object": [{"location": {"declaration": "Ext.count_one"}}], "extensions": {"org.atlas-wiki": {"seed": seed}}}))
        linked = {a["one"]: "Ext.count_one", a["part"]: "Ext.part_thm", a["twice"]: "Ext.twice_b",
                  a["mixed"]: "Ext.mixed_near"}
        for article, name in linked.items():
            self.assertEqual(rows[article]["object"], [{"location": {"declaration": name}}])
        self.assertEqual({article: row for article, row in rows.items() if article in before and article not in linked},
                         {article: row for article, row in before.items() if article not in linked})
        roadmap = self.root / "graph/roadmap"
        page = (roadmap / sylow / "sylow-counting.md").read_text()
        self.assertEqual(page, "# Sylow counting\n\nSylow counting holds.\n\n## Sources\n\n- A book.\n")
        pages = {path.name for path in roadmap.rglob("*.md")}
        withheld = ["far_thm", "held_fix", "several_a", "several_b", "shared_thm", "two_a", "two_b", "kindless_thm",
                    "unlisted_thm", "extra_thm", "field_thm", "node_thm", "gap_thm", "ren_a", "wgap_stmt", "van_b",
                    "shouty_thm", "fenced_thm", "inst_helper", "dep_thm", "proofdep_thm", "mv_b"]
        for name in ["count_one", "part_thm", "twice_b", "mixed_near", *withheld]:
            self.assertNotIn(name.replace("_", "-") + ".md", pages)
        for name in ("rings-thm.md", "edited-thm.md", "hidden-thm.md", "mismatch-thm.md", "twice-a.md", "mixed-far.md",
                     "listed-thm.md", "nobody-thm.md", "bold-thm.md", "odd-thm.md", "cased-thm.md"):
            self.assertIn(name, pages)
        state = json.loads((self.root / "scripts/wiki-sync.json").read_text())["docstrings"]
        for name in ["count_one", "part_thm", "twice_b", "mixed_near", *withheld]:
            self.assertEqual(state[f"Ext.{name}"], sync.digest(f"{name} holds."))
        self.assertNotIn("van-a.md", pages)
        self.assertNotIn("mv-a.md", pages)
        self.assertIn("- 4 planned pages that merged pull requests' `Graph:` lines name linked to a declaration; 21 "
                      "left for an editor, and 22 declarations that may state them given no page.", text)
        self.assertEqual((roadmap / sylow / "fenced.md").read_text(), "# Fenced\n\nFenced holds.\n\n```\n## Depends on\n"
                         "```\n\nMore prose.\n\n## Sources\n\n- A book.\n")
        for line in (f"- linked `{a['one']}` (kind `theorem`) to `Ext.count_one` (a Lean `theorem`), from #1's `Graph:` "
                     f"line: `{sylow}/sylow-counting.md`\n",
                     f"- linked `{a['part']}` (kind `theorem`) to `Ext.part_thm` (a Lean `theorem`), from #16's `Graph:` "
                     f"line: `{sylow}/part-01/in-part.md`\n",
                     f"- linked `{a['twice']}` (kind `theorem`) to `Ext.twice_b` (a Lean `theorem`), from #18's `Graph:` "
                     f"line: `{sylow}/twice.md`\n",
                     f"- linked `{a['mixed']}` (kind `theorem`) to `Ext.mixed_near` (a Lean `theorem`), from #20's "
                     f"`Graph:` line: `{sylow}/mixed.md`\n",
                     f"`{a['node']}` (`{basics}/node.md`): #19 names it; it is a node still to expand: expanding or "
                     "linking it is an editor's call; given no page: `Ext.node_thm`",
                     f"`{a['several']}` (`{sylow}/sylow-several.md`): #2 adds 2 documented declarations in its topic "
                     "that could state it; given no page: `Ext.several_a`, `Ext.several_b`",
                     f"`{a['two']}` (`{basics}/two-prs.md`): #3, #4 name it, and the batch does not choose between them; "
                     "given no page: `Ext.two_a`, `Ext.two_b`",
                     f"`{a['far']}` (`{sylow}/far.md`): #9 adds no documented declaration in its topic that could state it, "
                     "only elsewhere; given no page: `Ext.far_thm`",
                     f"`{a['s1']}` (`{sylow}/shared-one.md`): #10 names it; `Ext.shared_thm`, its one candidate, may "
                     "also state another page that a `Graph:` line names; given no page: `Ext.shared_thm`",
                     f"`{a['s2']}` (`{sylow}/shared-two.md`): #10 names it; `Ext.shared_thm`, its one candidate, may "
                     "also state another page that a `Graph:` line names; given no page: `Ext.shared_thm`",
                     f"`{a['held']}` (`{basics}/held.md`): #11 names it; it holds `Ext.held_decl` back: relinking it is an "
                     "editor's call; given no page: `Ext.held_fix`",
                     f"`{a['kindless']}` (`{sylow}/kindless.md`): #12 names it; it records no kind, so the batch cannot "
                     "tell what sort of declaration states it; given no page: `Ext.kindless_thm`",
                     f"`{a['unlisted']}` (`{sylow}/unlisted.md`): #13 names it; its folder page does not list it: listing "
                     "and linking it are an editor's call; given no page: `Ext.unlisted_thm`",
                     f"`{a['extra']}` (`{sylow}/extra.md`): #14 names it; its row holds more than its kind, its "
                     "counterparts and its seed: linking it is an editor's call; given no page: `Ext.extra_thm`",
                     f"`{a['field']}` (`Algebra/groups/in-field.md`): #15 adds documented declarations that could state "
                     "it, but the page sits right in a field's folder, in no topic; given no page: `Ext.field_thm`",
                     f"`{a['gapped']}` (`{sylow}/gapped.md`): #22 names it; its own dependency sections link 1 page(s), "
                     "such as `sylow-several.md`, and the batch cannot tell whether the declaration's Lean records them: "
                     "linking it is an editor's call; given no page: `Ext.gap_thm`",
                     f"`{a['dep']}` (`{sylow}/dep.md`): #34 names it; its own dependency sections link 1 page(s), such as "
                     "`../sylow-theorems/sylow.md`, and the batch cannot tell whether the declaration's Lean records them: "
                     "linking it is an editor's call; given no page: `Ext.dep_thm`",
                     f"`{a['proofdep']}` (`{sylow}/proof-dep.md`): #35 names it; its own dependency sections link 1 "
                     "page(s), such as `sylow.md`, and the batch cannot tell whether the declaration's Lean records them: "
                     "linking it is an editor's call; given no page: `Ext.proofdep_thm`",
                     "#36: 1 word(s) of its `Graph:` line that start like an article id left out: an article id is "
                     "`af_` and 24 lower-case hexadecimal digits",
                     "#37: 1 line(s) labelled as a `Graph:` line in another case left out: only `Graph:` counts",
                     f"`{a['renamed']}` (`{sylow}/renamed.md`): #23 adds 2 documented declarations in its topic that "
                     "could state it; given no page: `Ext.ren_a`",
                     f"`{a['wgap']}` (`{sylow}/wanted-gap.md`): #25 names it; its own dependency sections link 1 "
                     "page(s), such as `pre-wanted.md`, and the batch cannot tell whether the declaration's Lean records "
                     "them: linking it is an editor's call; given no page: `Ext.wgap_stmt`",
                     f"`{a['shouty']}` (`{sylow}/shouty.md`): #30 names it; its own dependency sections link 1 page(s), "
                     "such as `../sylow-theorems/sylow.md`, and the batch cannot tell whether the declaration's Lean "
                     "records them: linking it is an editor's call; given no page: `Ext.shouty_thm`",
                     f"`{a['fenced']}` (`{sylow}/fenced.md`): #31 names it; the batch cannot drop its own dependency "
                     "sections exactly as Autoform reads them: linking it is an editor's call; given no page: "
                     "`Ext.fenced_thm`",
                     f"`{a['inst']}` (`{sylow}/inst.md`): #32 names it; it records the kind `instance`, and an instance "
                     "gets no page, so no candidate can state it: linking it is an editor's call; given no page: "
                     "`Ext.inst_helper`",
                     "#33: 1 article id(s) of a `Graph:` line left out: GitHub does not show them on a line of plain "
                     "text",
                     f"`{a['vanish']}` (`{sylow}/vanish.md`): `Ext.van_a`, the one declaration in its topic that #26 "
                     "adds and that could state it, is gone or deprecated on `main` now, and the pull requests that took "
                     "it away add these in its topic; given no page: `Ext.van_b`",
                     f"`{a['moved']}` (`{sylow}/moved.md`): `Ext.mv_a`, the one declaration in its topic that #38 "
                     "adds and that could state it, is gone or deprecated on `main` now, and the pull requests that "
                     "took it away add these in its topic; given no page: `Ext.mv_b`",
                     f"{a['kept']} (#29): it records no kind, so the batch cannot tell what sort of declaration states "
                     "it; #29 adds no candidate the batch would give a page\n",
                     "#28: its `Place:` and `Graph:` lines are left out: its description is not known",
                     f"{a['def']} (#8): #8 adds no documented declaration that could state it\n",
                     f"Pages linked already, 1, by the pull request that names them:\n\n```text\n#5: af_{5:024x}\n```",
                     f"af_{3:024x} (#5): it is a folder page\n",
                     f"af_{'f' * 24} (#5): no row has this article id\n",
                     "#6: its `Graph:` line is left out: its description was edited after the merge",
                     "#7: 1 article id(s) of a `Graph:` line left out: GitHub does not show them on a line of plain text",
                     "#17: its `Graph:` line is left out: its description was edited after the merge",
                     "#21: 1 article id(s) of a `Graph:` line left out: GitHub does not show them on a line of plain "
                     "text"):
            with self.subTest(line=line):
                self.assertIn(line, text)
        for article in (a["edited"], a["hidden"], a["listed"], a["bold"]):
            self.assertNotIn(f"`{article}`", text)
        # verify agrees from main, and prints what make wrote.
        written = self.root.parent / f"{self.root.name}-verify-body.md"
        self.addCleanup(written.unlink, True)
        result = self.tool("verify", commit, "--body", str(written))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("once the 4 planned pages of the link plan are linked, withholding 22 declarations",
                      result.stdout)
        self.assertIn("The declarations it withholds, so with no page: Ext.dep_thm, Ext.extra_thm, Ext.far_thm, ",
                      result.stdout)
        self.assertEqual(written.read_text(), text)

    def test_what_replaced_a_candidate_is_withheld_for_any_page_left_unlinked(self) -> None:
        sylow, wanted = "Algebra/groups/sylow-theorems", "library/WantedExt/Algebra/SylowWanted.lean"
        kept, two, several = ("af_" + digits * 12 for digits in ("c1", "c2", "c3"))
        self.planned(f"{sylow}/kept-renamed.md", kept, depends=True)
        self.planned(f"{sylow}/two-renamed.md", two)
        self.planned(f"{sylow}/several-renamed.md", several)
        self.base = self.commit("planned pages")
        # A page the batch keeps for an editor, whose one candidate a later pull request renames.
        self.merge(1, lambda: self.add(wanted, "kr_a"), f"Graph: {kept}\n")
        self.merge(2, lambda: (self.remove(wanted, "kr_a"), self.add(wanted, "kr_b")))
        # A page two pull requests name, one of whose candidates a later pull request renames.
        self.merge(3, lambda: self.add(wanted, "mr_a"), f"Graph: {two}\n")
        self.merge(4, lambda: self.add(wanted, "mr_c"), f"Graph: {two}\n")
        self.merge(5, lambda: (self.remove(wanted, "mr_a"), self.add(wanted, "mr_a2")))
        # A page with two candidates in its topic, one of which a later pull request renames.
        self.merge(6, lambda: (self.add(wanted, "ar_1"), self.add(wanted, "ar_2")), f"Graph: {several}\n")
        self.merge(7, lambda: (self.remove(wanted, "ar_1"), self.add(wanted, "ar_3")))
        text = self.description("--base", self.base)
        pages = {path.name for path in (self.root / "graph/roadmap").rglob("*.md")}
        for name in ("kr-b.md", "mr-a2.md", "mr-c.md", "ar-2.md", "ar-3.md"):
            self.assertNotIn(name, pages)
        for line in (f"- `{kept}` (`{sylow}/kept-renamed.md`): #1 names it; its own dependency sections link 1 page(s), "
                     "such as `../sylow-theorems/sylow.md`, and the batch cannot tell whether the declaration's Lean "
                     "records them: linking it is an editor's call; `Ext.kr_a` is gone or deprecated on `main` now, and "
                     "the pull requests that took it away add `Ext.kr_b` in its topic; given no page: `Ext.kr_b`\n",
                     f"- `{two}` (`{sylow}/two-renamed.md`): #3, #4 name it, and the batch does not choose between them; "
                     "`Ext.mr_a` is gone or deprecated on `main` now, and the pull requests that took it away add "
                     "`Ext.mr_a2` in its topic; given no page: `Ext.mr_a2`, `Ext.mr_c`\n",
                     f"- `{several}` (`{sylow}/several-renamed.md`): #6 adds 2 documented declarations in its topic that "
                     "could state it; `Ext.ar_1` is gone or deprecated on `main` now, and the pull requests that took it "
                     "away add `Ext.ar_3` in its topic; given no page: `Ext.ar_2`, `Ext.ar_3`\n"):
            with self.subTest(line=line):
                self.assertIn(line, text)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_what_replaced_a_candidate_is_followed_through_moves_renames_and_topics(self) -> None:
        sylow, groups = "Algebra/groups/sylow-theorems", "library/MathlibExt/Algebra/Groups.lean"
        wanted, more = "library/WantedExt/Algebra/SylowWanted.lean", "library/MathlibExt/Algebra/SylowMore.lean"
        moved, far, reverted = ("af_" + digits * 12 for digits in ("d1", "d2", "d3"))
        self.planned(f"{sylow}/moved-then-renamed.md", moved)
        self.planned(f"{sylow}/far-renamed.md", far)
        self.planned(f"{sylow}/reverted.md", reverted)
        self.base = self.commit("planned pages")
        # A page whose one candidate a later pull request moves to another module of its topic, which two more rename.
        self.merge(1, lambda: self.add(wanted, "mv_a"), f"Graph: {moved}\n")
        self.merge(2, lambda: (self.remove(wanted, "mv_a"), self.module(more, ["mv_a"])),
                   "Graph: none\nPlace: MathlibExt/Algebra/SylowMore -> Algebra/groups | Sylow theorems\n")
        self.merge(3, lambda: (self.remove(more, "mv_a"), self.add(more, "mv_b")))
        self.merge(4, lambda: (self.remove(more, "mv_b"), self.add(more, "mv_c")))
        # A page whose one candidate is in another topic, which a later pull request renames, adding a module of
        # another field too, whose declaration is no successor.
        self.merge(5, lambda: self.add(groups, "far_a"), f"Graph: {far}\n")
        self.merge(6, lambda: (self.remove(groups, "far_a"), self.add(groups, "far_b"),
                               self.module("library/MathlibExt/Algebra/RingFacts.lean", ["ring_fact"])),
                   "Graph: none\nPlace: MathlibExt/Algebra/RingFacts -> Algebra/rings | Ring facts\n")
        # A page whose one candidate a later pull request renames, another renames again, a third reverts, and a fourth
        # renames once more: the name that came back is followed again.
        self.merge(7, lambda: self.add(wanted, "cy_a"), f"Graph: {reverted}\n")
        self.merge(8, lambda: (self.remove(wanted, "cy_a"), self.add(wanted, "cy_b")))
        self.merge(9, lambda: (self.remove(wanted, "cy_b"), self.add(wanted, "cy_c")))
        self.merge(10, lambda: (self.remove(wanted, "cy_c"), self.add(wanted, "cy_b")))
        self.merge(11, lambda: (self.remove(wanted, "cy_b"), self.add(wanted, "cy_d")))
        text = self.description("--base", self.base)
        pages = {path.name for path in (self.root / "graph/roadmap").rglob("*.md")}
        for name in ("mv-a.md", "mv-b.md", "mv-c.md", "far-a.md", "far-b.md", "cy-d.md"):
            self.assertNotIn(name, pages)
        self.assertIn("ring-fact.md", pages)
        self.assertIn(f"- `{reverted}` (`{sylow}/reverted.md`): `Ext.cy_a`, the one declaration in its topic that #7 adds "
                      "and that could state it, is gone or deprecated on `main` now, and the pull requests that took it "
                      "away add these in its topic; given no page: `Ext.cy_d`\n", text)
        for line in (f"- `{moved}` (`{sylow}/moved-then-renamed.md`): `Ext.mv_a`, the one declaration in its topic that "
                     "#1 adds and that could state it, is gone or deprecated on `main` now, and the pull requests that "
                     "took it away add these in its topic; given no page: `Ext.mv_c`\n",
                     f"- `{far}` (`{sylow}/far-renamed.md`): `Ext.far_a`, the one declaration that #5 adds and that could "
                     "state it, is gone or deprecated on `main` now, and the pull requests that took it away add these; "
                     "given no page: `Ext.far_b`\n"):
            with self.subTest(line=line):
                self.assertIn(line, text)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_helper_added_with_a_rename_is_not_followed(self) -> None:
        # A rename that also adds a helper definition, which a later pull request renames while it adds a theorem for
        # another page: the helper is of no theorem page's sort, so neither it nor what replaces it is a successor,
        # and that theorem states the page that names it.
        sylow, wanted = "Algebra/groups/sylow-theorems", "library/WantedExt/Algebra/SylowWanted.lean"
        old, separate = ("af_" + digits * 12 for digits in ("3a", "4b"))
        self.planned(f"{sylow}/old-statement.md", old)
        self.planned(f"{sylow}/separate-statement.md", separate)
        self.base = self.commit("two planned theorems")
        self.merge(1, lambda: self.add(wanted, "original_result"), f"Graph: {old}\n")

        def rename_with_helper() -> None:
            self.remove(wanted, "original_result")
            self.add(wanted, "renamed_result")
            path = self.root / wanted
            path.write_text(path.read_text().replace("end Ext", "/-- Helper number. -/\ndef helper : Nat := 0\n\nend Ext"))

        def rename_helper_and_add() -> None:
            path = self.root / wanted
            path.write_text(path.read_text().replace("helper", "renamed_helper"))
            self.add(wanted, "separate_result")

        self.merge(2, rename_with_helper)
        self.merge(3, rename_helper_and_add, f"Graph: {separate}\n")
        text = self.description("--base", self.base)
        self.assertIn(f"- linked `{separate}` (kind `theorem`) to `Ext.separate_result`", text)
        self.assertIn(f"- `{old}` (`{sylow}/old-statement.md`): `Ext.original_result`, the one declaration in its topic "
                      "that #1 adds and that could state it, is gone or deprecated on `main` now, and the pull requests "
                      "that took it away add these in its topic; given no page: `Ext.renamed_result`\n", text)
        self.assertEqual(self.rows()[separate]["object"], [{"location": {"declaration": "Ext.separate_result"}}])
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_make_stops_on_a_math_delimiter_the_site_would_refuse(self) -> None:
        groups = "library/MathlibExt/Algebra/Groups.lean"
        self.merge(1, lambda: self.add_text(groups, "/-- Here $\\Psi = $ `LSeries ψ`. -/\ntheorem psi_sum : True := "
                                                    "trivial"))
        head = self.git("rev-parse", "HEAD")
        result = self.tool("make", "--base", self.base)
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        line = next(number for number, text in enumerate((self.root / groups).read_text().splitlines(), 1)
                    if text.startswith("theorem psi_sum"))
        self.assertIn("the site's check would refuse the batch's pages: 1 math delimiter on them does not pair, leaving "
                      "`$` in the text (`Algebra/groups/group-basics/psi-sum.md`, the docstring of `Ext.psi_sum`, "
                      f"declared at {groups}:{line}: “Here $\\Psi = $”). Fix each docstring on main, in a Lean pull "
                      "request",
                      result.stderr)
        self.assertIn("nothing is committed", result.stderr)
        self.assertEqual(self.git("rev-parse", "HEAD"), head)
        # verify refuses such a batch too, as made without the check.
        self.git("reset", "-q", "--hard")
        self.git("clean", "-q", "-fd", "graph")
        result = self.tool("make", "--base", self.base, setup="batch.math_issues = lambda *args: ([], [])")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("the site's check would refuse the batch's pages: 1 math delimiter on them", result.stderr)

    def test_make_and_verify_warn_of_math_the_site_shows_as_typed(self) -> None:
        groups = "library/MathlibExt/Algebra/Groups.lean"
        self.merge(1, lambda: self.add_text(groups, "/-- Here $G = $ `LSeries g`. -/\ntheorem g_sum : True := trivial"))
        result = self.tool("make", "--base", self.base)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        line = next(number for number, text in enumerate((self.root / groups).read_text().splitlines(), 1)
                    if text.startswith("theorem g_sum"))
        warning = ("warning: 1 math span on the batch's pages opens or closes on a space, so the site shows it as "
                   "typed, `$` signs and all, though its check lets it pass (`Algebra/groups/group-basics/g-sum.md`, "
                   f"the docstring of `Ext.g_sum`, declared at {groups}:{line}: “Here $G = $”). Fix each docstring "
                   "on main")
        self.assertIn(warning, result.stderr)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(warning, result.stderr)

    def test_the_math_main_had_is_not_the_batchs(self) -> None:
        # A folder page and a planned page that main has with math the site refuses, or shows as typed; the batch
        # extends the one and links the other, cutting its dependency sections, and is made all the same.
        basics, sylow = "Algebra/groups/group-basics", "Algebra/groups/sylow-theorems"
        readme = self.root / "graph/roadmap" / basics / "README.md"
        readme.write_text(readme.read_text() + "\nHere $\\Psi = $ `x` and $G = $ `y`.\n")
        article = "af_" + "e1" * 12
        self.planned(f"{sylow}/with-math.md", article)
        (self.root / "graph/roadmap" / sylow / "with-math.md").write_text(
            "# With math\n\nHere $H = $ `z` holds.\n\n## Depends on\n\nNothing yet.\n")
        self.base = self.commit("pages with math")
        self.merge(1, lambda: self.add("library/WantedExt/Algebra/SylowWanted.lean", "with_math"), f"Graph: {article}\n")
        self.merge(2, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "clean_fact"))
        text = self.description("--base", self.base)
        self.assertIn(f"- linked `{article}` (kind `theorem`) to `Ext.with_math`", text)
        self.assertIn("- [Clean fact](clean-fact.md)", readme.read_text())
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertNotIn("math", result.stderr)

    def test_what_replaced_a_candidate_stays_in_what_may_be_kept(self) -> None:
        sylow, groups = "Algebra/groups/sylow-theorems", "library/MathlibExt/Algebra/Groups.lean"
        wanted = "library/WantedExt/Algebra/SylowWanted.lean"
        bridged, unplaced, into, out, multi, away = ("af_" + digits * 12
                                                     for digits in ("e2", "e3", "e4", "e5", "e6", "e7"))
        self.planned(f"{sylow}/bridged.md", bridged, depends=True)
        self.planned(f"{sylow}/unplaced-renamed.md", unplaced)
        self.planned(f"{sylow}/into-topic.md", into)
        self.planned(f"{sylow}/moved-out.md", out)
        self.planned(f"{sylow}/two-named.md", multi)
        self.planned(f"{sylow}/moved-away-renamed.md", away)
        self.base = self.commit("planned pages")
        # A kept page's candidate, renamed by a pull request that also adds a declaration in another topic, which an
        # unrelated later one renames into the page's topic: no successor, and it gets its page.
        self.merge(1, lambda: self.add(wanted, "br_a"), f"Graph: {bridged}\n")
        self.merge(2, lambda: (self.remove(wanted, "br_a"), self.add(wanted, "br_b"), self.add(groups, "br_x")))
        self.merge(3, lambda: (self.remove(groups, "br_x"), self.add(wanted, "br_y")))
        # A page whose one candidate is in a module nothing places, which a later pull request renames into another
        # such module of the same subject, whose pages go to the same folder.
        self.merge(4, lambda: self.module("library/MathlibExt/Algebra/Unplaced1.lean", ["u_a"]), f"Graph: {unplaced}\n")
        self.merge(5, lambda: (self.remove("library/MathlibExt/Algebra/Unplaced1.lean", "u_a"),
                               self.module("library/MathlibExt/Algebra/Unplaced2.lean", ["u_b"])))
        # A page whose one candidate is in another topic, which a later pull request renames into the page's topic.
        self.merge(6, lambda: self.add(groups, "in_a"), f"Graph: {into}\n")
        self.merge(7, lambda: (self.remove(groups, "in_a"), self.add(wanted, "in_b")))
        # A page whose one candidate a later pull request renames in its topic, and another moves out of it: what
        # replaced the candidate is judged where it was then, as a candidate is.
        self.merge(8, lambda: self.add(wanted, "s_a"), f"Graph: {out}\n")
        self.merge(9, lambda: (self.remove(wanted, "s_a"), self.add(wanted, "s_b")))
        self.merge(10, lambda: (self.remove(wanted, "s_b"), self.add(groups, "s_b")))
        # A page two pull requests name, one with a candidate in its topic, the other with one elsewhere that a later
        # pull request renames there: each pull request's own candidates count.
        self.merge(11, lambda: self.add(wanted, "s_near"), f"Graph: {multi}\n")
        self.merge(12, lambda: self.add(groups, "s_far"), f"Graph: {multi}\n")
        self.merge(13, lambda: (self.remove(groups, "s_far"), self.add(groups, "s_far2")))
        # A page whose one candidate, in its topic, a later pull request moves to another topic, and a third renames
        # there: what it became is followed into that topic.
        self.merge(14, lambda: self.add(wanted, "mo_a"), f"Graph: {away}\n")
        self.merge(15, lambda: (self.remove(wanted, "mo_a"), self.add(groups, "mo_a")))
        self.merge(16, lambda: (self.remove(groups, "mo_a"), self.add(groups, "mo_b")))
        text = self.description("--base", self.base)
        pages = {path.name for path in (self.root / "graph/roadmap").rglob("*.md")}
        for name in ("br-b.md", "u-b.md", "in-b.md", "s-b.md", "s-far2.md", "s-near.md", "mo-b.md"):
            self.assertNotIn(name, pages)
        self.assertIn("br-y.md", pages)
        for line in (f"`Ext.br_a` is gone or deprecated on `main` now, and the pull requests that took it away add "
                     "`Ext.br_b` in its topic; given no page: `Ext.br_b`\n",
                     f"- `{unplaced}` (`{sylow}/unplaced-renamed.md`): `Ext.u_a`, the one declaration that #4 adds and "
                     "that could state it, is gone or deprecated on `main` now, and the pull requests that took it away "
                     "add these; given no page: `Ext.u_b`\n",
                     f"- `{into}` (`{sylow}/into-topic.md`): `Ext.in_a`, the one declaration that #6 adds and that could "
                     "state it, is gone or deprecated on `main` now, and the pull requests that took it away add these in "
                     "its topic; given no page: `Ext.in_b`\n",
                     f"- `{away}` (`{sylow}/moved-away-renamed.md`): `Ext.mo_a`, the one declaration in its topic that #14 "
                     "adds and that could state it, is gone or deprecated on `main` now, and the pull requests that took "
                     "it away add these; given no page: `Ext.mo_b`\n",
                     f"- `{out}` (`{sylow}/moved-out.md`): `Ext.s_a`, the one declaration in its topic that #8 adds and "
                     "that could state it, is gone or deprecated on `main` now, and the pull requests that took it away "
                     "add these in its topic; given no page: `Ext.s_b`\n",
                     f"- `{multi}` (`{sylow}/two-named.md`): #11, #12 name it, and the batch does not choose between them; "
                     "`Ext.s_far` is gone or deprecated on `main` now, and the pull requests that took it away add "
                     "`Ext.s_far2`; given no page: `Ext.s_far2`, `Ext.s_near`\n"):
            with self.subTest(line=line):
                self.assertIn(line, text)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_make_stops_on_a_description_past_its_bound(self) -> None:
        self.merge(1, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "cosets_more"))
        head = self.git("rev-parse", "HEAD")
        body = self.root.parent / f"{self.root.name}-body.md"
        self.addCleanup(body.unlink, True)
        result = self.tool("make", "--base", self.base, "--body", str(body), setup="batch.BODY_LIMIT = 300")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("split the range, choosing an earlier end commit", result.stderr)
        self.assertIn("`git reset --hard HEAD^` takes the commit away", result.stderr)
        # Before make's own verify, which would print what the batch is.
        self.assertNotIn("is the batch from", result.stdout)
        self.assertEqual(self.git("rev-parse", "HEAD^"), head)
        self.assertFalse(body.exists())

    def test_the_map_levels_are_counted_as_autoform_audit_counts_them(self) -> None:
        # A topic folder whose two transparent parts hold 16 folders each draws 32 parts in the map, past its 30; the
        # parts themselves are no parts of the map, and a folder with none below it draws none.
        topic = "Algebra/groups/wide-topic"
        rows = []
        pages = [(f"{topic}/README.md", None)]
        for part in (1, 2):
            pages.append((f"{topic}/part-0{part}/README.md", "transparent"))
            pages += [(f"{topic}/part-0{part}/t{index:02}/README.md", None) for index in range(16)]
        for number, (page, navigation) in enumerate(pages):
            self.write(f"graph/roadmap/{page}", f"# Folder {number}\n")
            rows.append({"subject": [{"type": "generic", "uri": f"../roadmap/{page}"}], "id": f"af_{0x7a00 + number:024x}",
                         **({"extensions": {"org.autoform": {"navigation": navigation}}} if navigation else {})})
        links = self.root / "graph/links/Algebra.jsonl"
        links.write_text(links.read_text() + "".join(json.dumps(row) + "\n" for row in rows))
        self.git("add", "-A")
        self.git("commit", "-q", "--amend", "--no-edit")
        with sync.relocated(root=self.root):
            levels = batch.map_levels("HEAD")
            # Each read gets its own copies: one changed leaves the next as read.
            batch.roadmap_articles("HEAD")[1].clear()
            self.assertIn(f"{topic}/README.md", batch.roadmap_articles("HEAD")[0].values())
            self.assertTrue(batch.roadmap_articles("HEAD")[1])
        self.assertEqual(levels[f"{topic}/README.md"], 32)
        self.assertEqual(levels[f"{topic}/part-01/t00/README.md"], 0)
        self.assertNotIn(f"{topic}/part-01/README.md", levels)
        self.assertNotIn("README.md", levels)

    def test_a_path_shows_as_written_in_its_code_span(self) -> None:
        self.assertEqual(batch.code_span("Algebra/groups/README.md"), "`Algebra/groups/README.md`")
        self.assertEqual(batch.code_span("a`b/README.md"), "``a`b/README.md``")
        self.assertEqual(batch.code_span("`x``"), "``` `x`` ```")

    def test_the_folders_a_batch_takes_past_autoforms_limit(self) -> None:
        # The folder of Sylow's theorems holds 24 articles; a module a pull request places in its topic takes it past.
        folder = "Algebra/groups/sylow-theorems/README.md"
        with sync.relocated(root=self.root):
            have = batch.folder_sizes("HEAD")[folder][0]
        for number in range(24 - have):
            self.planned(f"Algebra/groups/sylow-theorems/filler-{number:02}.md", "af_" + "9e" * 11 + f"{number:02x}")
        self.git("add", "-A")
        self.git("commit", "-q", "--amend", "--no-edit")
        self.base = self.git("rev-parse", "HEAD")
        self.merge(1, lambda: self.module("library/MathlibExt/Algebra/SylowMore.lean", ["more_a", "more_b"]),
                   "Graph: new\nPlace: MathlibExt/Algebra/SylowMore -> Algebra/groups | Sylow theorems\n")
        text = self.description("--base", self.base)
        commit = self.git("rev-parse", "HEAD")
        with sync.relocated(root=self.root):
            count, limit = batch.folder_sizes(commit)[folder]
        self.assertEqual(limit, 24)
        self.assertGreater(count, 24)
        line = f"- `{folder}`: {count} articles, past its limit of 24 (24 before)\n"
        self.assertIn("- 1 folders left past `autoform audit`'s size limit, for an editor to regroup.\n", text)
        self.assertIn(line, text)
        # verify lists it too, from main.
        written = self.root.parent / f"{self.root.name}-verify-body.md"
        self.addCleanup(written.unlink, True)
        result = self.tool("verify", commit, "--body", str(written))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(line, result.stdout)
        self.assertEqual(written.read_text(), text)

    def test_verify_from_a_newer_main_keeps_the_link(self) -> None:
        article = "af_" + "a" * 24
        self.planned("Algebra/groups/sylow-theorems/sylow-counting.md", article)
        self.base = self.commit("a planned page")
        self.merge(1, lambda: self.add("library/WantedExt/Algebra/SylowWanted.lean", "count_one"), f"Graph: {article}\n")
        through = self.git("rev-parse", "HEAD")
        made = self.description("--base", self.base)
        commit = self.git("rev-parse", "HEAD")
        # main merges more Lean after the batch was made: the batch still merges, with its link.
        self.git("reset", "-q", "--hard", through)
        self.merge(2, lambda: self.module("library/MathlibExt/Algebra/Other.lean", ["other"]))
        written = self.root.parent / f"{self.root.name}-verify-body.md"
        self.addCleanup(written.unlink, True)
        result = self.tool("verify", commit, "--body", str(written))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("once the 1 planned pages of the link plan are linked", result.stdout)
        self.assertIn("merges cleanly into", result.stdout)
        self.assertEqual(written.read_text(), made)

    def test_a_linking_batch_from_before_the_move_verifies_from_main_after_it(self) -> None:
        # The batch links a planned page while the wiki is in one folder; main then moves it to the other. verify, run
        # from that main, rebuilds the batch's synthetic base with the link's edits in the batch's own folder.
        old = batch.graph_folder.checkout(self.root)
        new = {"blueprint": "graph", "graph": "blueprint"}[old]
        article = "af_" + "a" * 24
        self.planned("Algebra/groups/sylow-theorems/sylow-counting.md", article)
        self.base = self.commit("a planned page")
        self.merge(1, lambda: self.add("library/WantedExt/Algebra/SylowWanted.lean", "count_one"), f"Graph: {article}\n")
        self.description("--base", self.base)
        commit = self.git("rev-parse", "HEAD")
        self.land(8, "batch")
        self.merge(9, lambda: self.git("mv", old, new), "The wiki's move\n")
        self.assertTrue((self.root / new / "roadmap").is_dir())
        result = self.tool("verify", commit)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("once the 1 planned pages of the link plan are linked", result.stdout)

    def test_verify_refuses_a_link_that_is_not_the_plans(self) -> None:
        article = "af_" + "a" * 24
        self.planned("Algebra/groups/sylow-theorems/sylow-counting.md", article)
        # A `## Depends on` that links nothing, which a linked page loses.
        page = self.root / "graph/roadmap/Algebra/groups/sylow-theorems/sylow-counting.md"
        page.write_text(page.read_text().replace("\n## Sources", "\n## Depends on\n\nNothing named yet.\n\n## Sources"))
        self.base = self.commit("a planned page")
        self.merge(1, lambda: self.add("library/WantedExt/Algebra/SylowWanted.lean", "count_one"), f"Graph: {article}\n")
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        self.assertEqual(self.rows()[article]["object"], [{"location": {"declaration": "Ext.count_one"}}])
        message = self.git("log", "-1", "--format=%B")
        # The page keeps its own dependency sections: not what the batch writes.
        self.git("checkout", "HEAD^", "--", "graph/roadmap/Algebra/groups/sylow-theorems/sylow-counting.md")
        self.git("commit", "-q", "--amend", "-m", message)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("does not find the batch's wiki exactly the sync's", result.stderr)
        # Nor is a batch that leaves the page planned and gives its declaration a page of its own.
        self.git("reset", "-q", "--hard", "HEAD^")
        self.bodies["1"] = "Graph: new\n"
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        self.assertTrue((self.root / "graph/roadmap/Algebra/groups/sylow-theorems/count-one.md").is_file())
        self.bodies["1"] = f"Graph: {article}\n"
        result = self.tool("verify")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("does not find the batch's wiki exactly the sync's", result.stderr)

    def test_an_editors_link_lets_the_next_batch_give_the_others_their_pages(self) -> None:
        article = "af_" + "b" * 24
        page = "Algebra/groups/sylow-theorems/sylow-several.md"
        self.planned(page, article)
        self.base = self.commit("a planned page")
        self.merge(1, lambda: self.module("library/MathlibExt/Algebra/Several.lean", ["several_a", "several_b"]),
                   f"Graph: {article} new\nPlace: MathlibExt/Algebra/Several -> Algebra/groups | Sylow theorems\n")
        self.assertIn("given no page: `Ext.several_a`, `Ext.several_b`", self.description("--base", self.base))
        self.land(2, "batch-1")

        # An editor links the page to the declaration that states it, in a graph pull request.
        def link() -> None:
            links = self.root / "graph/links/Algebra.jsonl"
            links.write_text(links.read_text().replace(
                f'"id": "{article}", "extensions": {{"org.atlas-wiki": {{"kind": "theorem"}}}}',
                f'"id": "{article}", "object": [{{"location": {{"declaration": "Ext.several_a"}}}}]'))

        self.merge(3, link, f"Graph: {article}\n")
        self.assertEqual(self.rows()[article]["object"], [{"location": {"declaration": "Ext.several_a"}}])
        # A batch from the same base gives the other its page, beside the linked one.
        text = self.description("--base", self.base)
        roadmap = self.root / "graph/roadmap/Algebra/groups/sylow-theorems"
        self.assertTrue((roadmap / "several-b.md").is_file())
        self.assertFalse((roadmap / "several-a.md").exists())
        self.assertIn(f"```text\n#1: {article}\n#3: {article}\n```", text)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_the_pages_an_editor_splits_wait_for_the_pages_their_splits_need(self) -> None:
        # The eight planned pages whose split needs pages for some of their own withheld candidates first: each named
        # by a pull request that adds the declaration that states it and those it then leaves out, which the batch
        # maker releases for the pull request that splits it.
        sylow, wanted = "Algebra/groups/sylow-theorems", "library/WantedExt/Algebra/SylowWanted.lean"
        articles = {slug: f"af_{'d' * 22}{at:02d}" for at, (slug, *_) in enumerate(DEADLOCK, 1)}
        for slug, kind, _, _ in DEADLOCK:
            self.planned(f"{sylow}/{slug}.md", articles[slug], {"org.atlas-wiki": {"kind": kind}})
        self.base = self.commit("planned pages an editor splits")
        releases = []
        for at, (slug, kind, main, extras) in enumerate(DEADLOCK, 1):
            keyword = "theorem" if kind == "theorem" else "def"
            self.merge(at, lambda names=(main, *extras), keyword=keyword: [self.declare(wanted, keyword, name)
                                                                            for name in names],
                       f"Graph: {articles[slug]}\n")
            releases += ["--release", f"{articles[slug]}@{100 + at}:Ext.{main}=" + ",".join(f"Ext.{name}" for name in extras)]
        text = self.description("--base", self.base, *releases)
        rows, credited = self.rows(), self.credited()
        message = self.git("log", "-1", "--format=%B") + "\n"
        for at, (slug, kind, main, extras) in enumerate(DEADLOCK, 1):
            article, page, released = articles[slug], f"{sylow}/{slug}.md", sorted(f"Ext.{name}" for name in extras)
            with self.subTest(page=slug):
                # The page stays planned, as it was; what the split needs gets pages, and the declaration that states
                # it stays withheld, for the split pull request to link.
                self.assertEqual(rows[article]["extensions"], {"org.atlas-wiki": {"kind": kind}})
                self.assertNotIn("object", rows[article])
                self.assertLessEqual(set(released), credited)
                self.assertNotIn(f"Ext.{main}", credited)
                # The eight pages share a folder and their rows stand together, so the batch writes a row beside
                # every page's row but the first's, which no new page's path follows: each split's refresh but that
                # one's conflicts once the batch merges.
                rebase = (f"; #{100 + at}'s refresh after this batch merges conflicts in the links file, as the batch "
                          f"changes a line beside the page's row, which #{100 + at} changes") if at > 1 else ""
                self.assertIn(f"- `{article}` (`{page}`), narrowed and linked to `Ext.{main}` by #{100 + at}: released "
                              + ", ".join(f"`{name}`" for name in released)
                              + f"; still withheld: `Ext.{main}`{rebase}\n", text)
                self.assertIn(f"given no page: `Ext.{main}`\n", text)
                self.assertIn(f"Graph-sync-release: {article}@{100 + at}:Ext.{main}={','.join(released)}\n", message)
        count = sum(len(extras) for *_, extras in DEADLOCK)
        self.assertIn(f"; {count} more, which may state 8 of them, released for the pull requests that split those "
                      "pages, and given pages.", text)
        self.assertIn(f"withholding 8 declarations and releasing {count} for 8 planned pages an editor splits", text)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("The declarations it releases for the planned pages an editor splits, so with pages: ",
                      result.stdout)
        self.assertIn("### Planned pages released for a split", result.stdout)
        # With every list at its shortest, a release's line gives counts, and still names the declaration its split
        # links the page to.
        shortest = self.root.parent / f"{self.root.name}-shortest.md"
        self.addCleanup(shortest.unlink, True)
        result = self.tool("verify", "--body", str(shortest),
                           setup="batch.BODY_LIMIT = 1; batch.body_problem = lambda text: None")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"- `{articles['preemptive-schedules']}` (`{sylow}/preemptive-schedules.md`, #105, linked to "
                      "`Ext.JobSchedule`): 6 released, 1 still withheld", shortest.read_text())

    def test_the_split_after_a_release_leaves_the_next_batch_nothing_to_sync(self) -> None:
        sylow, wanted = "Algebra/groups/sylow-theorems", "library/WantedExt/Algebra/SylowWanted.lean"
        article = "af_" + "da" * 12
        self.planned(f"{sylow}/awgn-capacity.md", article)
        self.base = self.commit("a planned page an editor splits")
        self.merge(1, lambda: [self.add(wanted, name) for name in ("awgn_value", "awgn_gaussian", "awgn_kernel")],
                   f"Graph: {article}\n")
        # A release of the declaration that states the page, which the split links the page to, would give it a page
        # of its own, credited twice once the split merges: refused, with nothing written.
        head = self.git("rev-parse", "HEAD")
        result = self.tool("make", "--base", self.base, "--release",
                           f"{article}@3:Ext.awgn_value=Ext.awgn_value,Ext.awgn_gaussian")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("releases `Ext.awgn_value`, the declaration it names as the one that states the page: that one "
                      "stays withheld, for the split pull request to link the page to", result.stderr)
        self.assertEqual((self.git("rev-parse", "HEAD"), self.git("status", "--porcelain")), (head, ""))
        self.description("--base", self.base, "--release", f"{article}@3:Ext.awgn_value=Ext.awgn_gaussian,Ext.awgn_kernel")
        self.assertNotIn("Ext.awgn_value", self.credited())
        self.land(2, "batch-1")

        # The split pull request narrows the page and links it to the declaration still withheld.
        def split() -> None:
            links = self.root / "graph/links/Algebra.jsonl"
            links.write_text(links.read_text().replace(
                f'"id": "{article}", "extensions": {{"org.atlas-wiki": {{"kind": "theorem"}}}}',
                f'"id": "{article}", "object": [{{"location": {{"declaration": "Ext.awgn_value"}}}}]'))

        self.merge(3, split, f"Graph: {article}\n")
        result = self.tool("make", "--base", self.base)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Nothing to sync: the graph is in step with the Lean merged up to here.", result.stdout)
        self.assertLessEqual({"Ext.awgn_value", "Ext.awgn_gaussian", "Ext.awgn_kernel"}, self.credited())

    def test_make_refuses_a_release_it_cannot_apply(self) -> None:
        sylow, wanted = "Algebra/groups/sylow-theorems", "library/WantedExt/Algebra/SylowWanted.lean"
        one, shared_a, shared_b, late, lone, renamed, relinked, fresh, linked = (
            "af_" + digits * 12 for digits in ("e1", "e2", "e3", "e4", "e5", "e6", "e7", "e8", "e9"))
        for name, article in (("one", one), ("shared-a", shared_a), ("shared-b", shared_b), ("lone", lone),
                              ("renamed", renamed), ("relinked", relinked)):
            self.planned(f"{sylow}/{name}.md", article)
        rows = self.root / "graph/links/Algebra.jsonl"
        planned_row = '"id": "{}", "extensions": {{"org.atlas-wiki": {{"kind": "theorem"}}}}'
        linked_row = '"id": "{}", "object": [{{"location": {{"declaration": "Ext.rl_old"}}}}]'
        # A page linked at the base, which a later graph pull request unlinks.
        self.add(wanted, "rl_old")
        rows.write_text(rows.read_text().replace(planned_row.format(relinked), linked_row.format(relinked)))
        self.base = self.commit("planned pages")
        self.merge(1, lambda: (self.add(wanted, "one_a"), self.add(wanted, "one_b")), f"Graph: {one}\n")
        # Two pages one pull request names, which withhold the same declarations.
        self.merge(2, lambda: (self.add(wanted, "sh_a"), self.add(wanted, "sh_b"), self.add(wanted, "sh_c")),
                   f"Graph: {shared_a} {shared_b}\n")
        # A planned page added after the base, which a later pull request names.
        self.merge(3, lambda: self.planned(f"{sylow}/late.md", late), "Graph: none\n")
        self.merge(4, lambda: (self.add(wanted, "late_a"), self.add(wanted, "late_b")), f"Graph: {late}\n")
        # A page the batch links, to its one candidate.
        self.merge(5, lambda: self.add(wanted, "lone_a"), f"Graph: {lone}\n")
        # A page whose candidate a later pull request renames, since its release was planned.
        self.merge(6, lambda: (self.add(wanted, "rn_a"), self.add(wanted, "rn_b")), f"Graph: {renamed}\n")
        self.merge(7, lambda: (self.remove(wanted, "rn_b"), self.add(wanted, "rn_c")))
        # The page linked at the base, unlinked, and then named with two candidates.
        self.merge(8, lambda: rows.write_text(rows.read_text().replace(linked_row.format(relinked),
                                                                       planned_row.format(relinked))),
                   f"Graph: {relinked}\n")
        self.merge(9, lambda: (self.add(wanted, "rl_a"), self.add(wanted, "rl_b")), f"Graph: {relinked}\n")
        # A planned page added after the base, which the batch links to the one candidate a pull request adds.
        self.merge(10, lambda: self.planned(f"{sylow}/fresh.md", fresh), "Graph: none\n")
        self.merge(11, lambda: self.add(wanted, "fr_a"), f"Graph: {fresh}\n")
        # A page added after the base already linked, which a pull request names.
        self.merge(12, lambda: (self.planned(f"{sylow}/linked.md", linked), rows.write_text(rows.read_text().replace(
            planned_row.format(linked), linked_row.format(linked).replace("rl_old", "sylow_conj")))),
            f"Graph: {linked}\n")
        self.merge(13, lambda: (self.add(wanted, "ln_a"), self.add(wanted, "ln_b")), f"Graph: {linked}\n")
        cases = (([f"{one}@200:Ext.one_a=Ext.other"], 1, f"--release releases `Ext.other` for {one} (`{sylow}/one.md`), which "
                  "the batch does not withhold for it: it withholds `Ext.one_a`, `Ext.one_b`"),
                 # The declaration named as the one that states the page is not one the batch withholds for it.
                 ([f"{one}@200:Ext.other=Ext.one_a,Ext.one_b"], 1, "--release names `Ext.other` as the declaration "
                  f"that states {one} (`{sylow}/one.md`), which the batch does not withhold for it: it withholds "
                  "`Ext.one_a`, `Ext.one_b`, and #200 links the page to one of them"),
                 # Nor is it released: it stays withheld, for the split pull request to link the page to.
                 ([f"{one}@200:Ext.one_a=Ext.one_a"], 2, "releases `Ext.one_a`, the declaration it names as the one "
                  "that states the page: that one stays withheld, for the split pull request to link the page to"),
                 # A page whose row at the base is no planned page's, though the batch leaves it for an editor.
                 ([f"{relinked}@200:Ext.rl_b=Ext.rl_a"], 1, f"--release releases {relinked} (`{sylow}/relinked.md`), which "
                  f"has a row at the batch's base {self.base} but is no planned page there"),
                 # A page created after the base that the batch does not leave for an editor, as it links it.
                 ([f"{fresh}@200:Ext.fr_b=Ext.fr_a"], 1, f"--release releases {fresh}, which is no planned page this batch "
                  "leaves for an editor: it withholds nothing for it"),
                 # A page created after the base and linked at head already.
                 ([f"{linked}@200:Ext.ln_b=Ext.ln_a"], 1, f"--release releases {linked}, which is no planned page this batch "
                  "leaves for an editor: it withholds nothing for it"),
                 ([f"{lone}@200:Ext.lone_b=Ext.lone_a"], 1, f"--release releases {lone}, which is no planned page this batch "
                  "leaves for an editor: it withholds nothing for it"),
                 ([f"af_{'f' * 24}@200:Ext.one_b=Ext.one_a"], 1, "which is no planned page this batch leaves for an editor"),
                 ([f"{one}@200:Ext.one_b=Ext.one_a", f"{one}@201:Ext.one_a=Ext.one_b"], 1, f"--release releases {one} more than once"),
                 # The pull request named has merged: a split pull request is open when the batch is made.
                 ([f"{one}@1:Ext.one_b=Ext.one_a"], 1, f"--release names #1 for {one} (`{sylow}/one.md`), which has merged "
                  "already: name the open pull request that narrows the page and links it"),
                 # Two splits that link their pages to one declaration: it would be credited twice.
                 ([f"{shared_a}@200:Ext.sh_b=Ext.sh_a", f"{shared_b}@201:Ext.sh_b=Ext.sh_a"], 1, "--release names "
                  f"`Ext.sh_b` as the declaration that states each of {shared_a}, {shared_b}: a declaration has one "
                  "page, so two splits cannot both link to it"),
                 # A declaration one split links its page to, which another release gives a page.
                 ([f"{shared_a}@200:Ext.sh_b=Ext.sh_a", f"{shared_b}@201:Ext.sh_a=Ext.sh_b"], 1, "--release releases "
                  f"`Ext.sh_b` for {shared_b}, though it names it as the declaration that states {shared_a}, whose "
                  "split links the page to it: that one stays withheld"),
                 ([f"{shared_a}@200:Ext.sh_b=Ext.sh_a"], 1, f"--release releases `Ext.sh_a` for {shared_a} "
                  f"(`{sylow}/shared-a.md`), which the batch also withholds for {shared_b} (`{sylow}/shared-b.md`): "
                  "release it for both pages or for neither"),
                 # The plan named the candidate a later pull request renamed: what replaced it is withheld instead.
                 ([f"{renamed}@200:Ext.rn_a=Ext.rn_b"], 1, f"--release releases `Ext.rn_b` for {renamed} "
                  f"(`{sylow}/renamed.md`), which the batch does not withhold for it: it withholds `Ext.rn_a`, "
                  "`Ext.rn_c`"),
                 (["af_x@200:Ext.one_b=Ext.one_a"], 2, "is not a release"),
                 ([f"{one}@200:Ext.one_b=Ext.one_a,Ext.one_a"], 2, "names a declaration twice"))
        for releases, status, said in cases:
            with self.subTest(releases=releases):
                result = self.tool("make", "--base", self.base, *[arg for value in releases
                                                                  for arg in ("--release", value)])
                self.assertEqual(result.returncode, status, result.stdout + result.stderr)
                self.assertIn(said, result.stderr)
                self.assertEqual(self.git("status", "--porcelain"), "")
        # Released for both pages, the declaration they share gets its page, beside the others released.
        # A page created after the base is released when the batch leaves it for an editor.
        text = self.description("--base", self.base, "--release", f"{shared_a}@200:Ext.sh_b=Ext.sh_a", "--release",
                                f"{shared_b}@201:Ext.sh_c=Ext.sh_a", "--release", f"{renamed}@202:Ext.rn_a=Ext.rn_c",
                                "--release", f"{one}@203:Ext.one_a=Ext.one_b", "--release",
                                f"{late}@204:Ext.late_b=Ext.late_a")
        credited = self.credited()
        self.assertLessEqual({"Ext.sh_a", "Ext.rn_c", "Ext.one_b", "Ext.lone_a", "Ext.late_a", "Ext.fr_a"}, credited)
        self.assertFalse({"Ext.sh_b", "Ext.sh_c", "Ext.rn_a", "Ext.one_a", "Ext.late_b", "Ext.rl_a", "Ext.rl_b"}
                         & credited)
        # Its row stands beside the one the batch links, which its split pull request edits too.
        self.assertIn(f"- `{late}` (`{sylow}/late.md`), created after the batch base; left for an editor at head; "
                      "narrowed and linked to `Ext.late_b` by #204: released `Ext.late_a`; still withheld: `Ext.late_b`; #204's "
                      "refresh after this batch merges conflicts in the links file, as the batch changes a line beside "
                      "the page's row, which #204 changes\n", text)
        self.assertEqual(text.count("created after the batch base"), 1)
        # The batch links the page whose row is right after this one's, which a split pull request then edits too.
        self.assertIn(f"- `{shared_b}` (`{sylow}/shared-b.md`), narrowed and linked to `Ext.sh_c` by #201: released "
                      "`Ext.sh_a`; "
                      "still withheld: `Ext.sh_b`, `Ext.sh_c`; #201's refresh after this batch merges conflicts in the links "
                      "file, as the batch changes a line beside the page's row, which #201 changes\n", text)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_pages_an_earlier_batch_left_the_same_way_are_counted_under_it_past_the_bound(self) -> None:
        sylow, wanted = "Algebra/groups/sylow-theorems", "library/WantedExt/Algebra/SylowWanted.lean"
        old = [f"af_{'c7' * 11}{number:02d}" for number in range(10)]
        released, changed, new = ("af_" + digits * 12 for digits in ("c8", "c9", "ca"))
        for number, article in enumerate(old):
            self.planned(f"{sylow}/old-left-{number}.md", article)
        self.planned(f"{sylow}/released-left.md", released)
        self.planned(f"{sylow}/changed-left.md", changed)
        self.base = self.commit("planned pages")
        # The first batch leaves them all for an editor: each pull request adds two candidates in their topic.
        self.merge(1, lambda: (self.add(wanted, "ol_a"), self.add(wanted, "ol_b")), f"Graph: {' '.join(old)}\n")
        self.merge(2, lambda: (self.add(wanted, "rl_a"), self.add(wanted, "rl_b")), f"Graph: {released}\n")
        self.merge(3, lambda: (self.add(wanted, "cl_a"), self.add(wanted, "cl_b")), f"Graph: {changed}\n")
        self.description("--base", self.base)
        self.land(4, "batch-1")
        # After it merged, a second pull request names one of them, so its reason changes, and a new planned page is
        # named.
        self.merge(5, lambda: (self.add(wanted, "cl_c"), self.add(wanted, "cl_d")), f"Graph: {changed}\n")
        self.merge(6, lambda: self.planned(f"{sylow}/new-left.md", new), "Graph: none\n")
        self.merge(7, lambda: (self.add(wanted, "nl_a"), self.add(wanted, "nl_b")), f"Graph: {new}\n")
        # A batch from the same base whose description passes the bound with every list at its shortest, and fits
        # once the pages the first batch left the same way are counted.
        setup = "batch.BODY_LIMIT = 1; batch.body_problem = lambda text: None"
        counting = f"{setup}; batch.too_long = lambda text: 'also left;' not in text"
        body = self.root.parent / f"{self.root.name}-counted.md"
        self.addCleanup(body.unlink, True)
        result = self.tool("make", "--base", self.base, "--release", f"{released}@99:Ext.rl_b=Ext.rl_a", "--body", str(body),
                           setup=counting)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("The description counts 10 planned pages that earlier batches left for an editor the same way "
                      "under those batches", result.stdout)
        text, commit = body.read_text(), self.git("rev-parse", "HEAD")
        # The pages the first batch left the same way are counted under it.
        self.assertIn(f"- 10 pages that batch #4 also left; `python3 scripts/graph/graph_batch.py verify {commit}` prints "
                      "them\n", text)
        self.assertNotIn(f"`{sylow}/old-left-0.md`", text)
        # A page this batch releases declarations for, a page whose reason changed and a page newly left keep their
        # lines.
        for line in (f"- `{sylow}/released-left.md`, #2: several candidates in its topic; 1 given no page\n",
                     f"- `{sylow}/changed-left.md`, #3, #5: several pull requests name it; 4 given no page\n",
                     f"- `{sylow}/new-left.md`, #7: several candidates in its topic; 2 given no page\n"):
            with self.subTest(line=line):
                self.assertIn(line, text)
        # verify prints every list in full, and writes the same bounded description.
        again = self.root.parent / f"{self.root.name}-verified.md"
        self.addCleanup(again.unlink, True)
        verified = self.tool("verify", "--body", str(again), setup=counting)
        self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
        self.assertEqual(again.read_text(), text)
        self.assertIn(f"- `{old[0]}` (`{sylow}/old-left-0.md`): #1 adds 2 documented declarations in its topic that "
                      "could state it; given no page: `Ext.ol_a`, `Ext.ol_b`\n", verified.stdout)
        self.assertIn("it counts 10 planned pages that earlier batches left for an editor the same way under those "
                      "batches.", verified.stdout)
        self.assertIn("The description counts these planned pages under the batch merged in #4, which left them the "
                      f"same way: {', '.join(sorted(old))}\n", verified.stdout)
        # Past the bound even with them counted: every page by its id, on a line for each kind of reason, which verify
        # writes the same.
        self.git("reset", "-q", "--hard", "HEAD^")
        result = self.tool("make", "--base", self.base, "--release", f"{released}@99:Ext.rl_b=Ext.rl_a", "--body", str(body),
                           setup=setup)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("The description gives the 13 planned pages left for an editor by their article ids, on a line "
                      "for each kind of reason, to stay within GitHub's limit: `verify` prints them in full.",
                      result.stdout)
        text = body.read_text()
        self.assertIn("- several candidates in its topic (12): " + ", ".join(
            [f"`{article}` (#1)" for article in old] + [f"`{released}` (#2)", f"`{new}` (#7)"]) + "\n", text)
        self.assertIn(f"- several pull requests name it (1): `{changed}` (#3, #5)\n", text)
        self.assertNotIn("also left;", text)
        verified = self.tool("verify", "--body", str(again), setup=setup)
        self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
        self.assertEqual(again.read_text(), text)
        self.assertIn(f"- `{old[0]}` (`{sylow}/old-left-0.md`): #1 adds 2 documented declarations", verified.stdout)
        self.assertIn("it gives the 13 planned pages left for an editor by their article ids, on a line for each kind "
                      "of reason.", verified.stdout)
        # verify names the form the description took: no count under the first batch, which it did not use.
        self.assertNotIn("The description counts these planned pages under the batch merged in #4", verified.stdout)
        self.assertNotIn("planned pages that earlier batches left", verified.stdout + result.stdout)

    def test_a_bodies_file_without_an_earlier_range_counts_no_page_there_and_notes_reach_stderr(self) -> None:
        sylow, wanted = "Algebra/groups/sylow-theorems", "library/WantedExt/Algebra/SylowWanted.lean"
        pages = [f"af_{'e7' * 11}{number:02d}" for number in range(3)]
        for number, article in enumerate(pages):
            self.planned(f"{sylow}/gap-left-{number}.md", article)
        start = self.commit("planned pages")
        inside = self.merge(1, lambda: (self.add(wanted, "gp_a"), self.add(wanted, "gp_b")), f"Graph: {pages[0]}\n")
        self.merge(2, lambda: (self.add(wanted, "gq_a"), self.add(wanted, "gq_b")), f"Graph: {' '.join(pages)}\n")
        self.description("--base", start)
        self.land(3, "batch-1")
        self.merge(4, lambda: self.add(wanted, "later_one"), "Graph: none\n")
        # A batch from a base inside the first batch's range, past the bound, with a file that lacks #1: make warns
        # before the sync, and that batch counts no page, which a note says, as when no file is given; make commits.
        setup = "batch.BODY_LIMIT = 1; batch.body_problem = lambda text: None"
        first = self.bodies.pop("1")
        result = self.tool("make", "--base", inside, setup=setup)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("-bodies.json has no description for #1, merged in the range of the batch merged in #3: should "
                      "the description be too long to list every planned page left for an editor, that batch counts "
                      "no page in it", result.stderr)
        gap = "note: the batch merged in #3 counts no page: the descriptions of #1 are not known\n"
        self.assertIn(gap, result.stderr)
        # verify, with the same file, says the same, with --body too, which writes the description.
        verified = self.tool("verify", setup=setup)
        self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
        self.assertIn(gap, verified.stderr)
        written = self.root.parent / f"{self.root.name}-written.md"
        self.addCleanup(written.unlink, True)
        verified = self.tool("verify", "--body", str(written), setup=setup)
        self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
        self.assertIn(gap, verified.stderr)
        self.assertTrue(written.exists())
        self.git("reset", "-q", "--hard", "HEAD^")
        # The notes of batches that count no page go to stderr, in make and in verify, never into the description.
        self.bodies["1"] = first
        setup += ("; batch.earlier_left = lambda *args, **kwargs: ({}, ['the batch merged in #3 counts no page: a "
                  "test note'])")
        body = self.root.parent / f"{self.root.name}-noted.md"
        self.addCleanup(body.unlink, True)
        made = self.tool("make", "--base", inside, "--body", str(body), setup=setup)
        self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
        self.assertIn("note: the batch merged in #3 counts no page: a test note\n", made.stderr)
        verified = self.tool("verify", setup=setup)
        self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
        self.assertIn("note: the batch merged in #3 counts no page: a test note\n", verified.stderr)
        self.assertNotIn("test note", body.read_text() + verified.stdout)

    def test_verify_reads_the_releases_from_the_batch_commit(self) -> None:
        sylow, wanted = "Algebra/groups/sylow-theorems", "library/WantedExt/Algebra/SylowWanted.lean"
        article = "af_" + "db" * 12
        self.planned(f"{sylow}/working-set.md", article)
        self.base = self.commit("a planned page an editor splits")
        self.merge(1, lambda: [self.add(wanted, name) for name in ("ws_set", "ws_size", "ws_bound")],
                   f"Graph: {article}\n")
        # make checks that the commit it wrote records the releases it applied.
        result = self.tool("make", "--base", self.base, "--release", f"{article}@9:Ext.ws_set=Ext.ws_size",
                           setup="batch.release_values = lambda plan: []")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("the batch's Graph-sync-release trailers are not the releases make applied", result.stderr)
        self.git("reset", "-q", "--hard", "HEAD^")
        # Nor does it pass a trailer that names another declaration as the one that states the page.
        result = self.tool("make", "--base", self.base, "--release", f"{article}@9:Ext.ws_set=Ext.ws_size",
                           setup="batch.release_values = lambda plan: [item.value.replace(':Ext.ws_set=', "
                                 "':Ext.ws_gone=') for item in plan.released]")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("the batch's Graph-sync-release trailers are not the releases make applied", result.stderr)
        self.git("reset", "-q", "--hard", "HEAD^")
        self.description("--base", self.base, "--release", f"{article}@9:Ext.ws_set=Ext.ws_size")
        message = self.git("log", "-1", "--format=%B") + "\n"
        self.assertIn(f"Graph-sync-release: {article}@9:Ext.ws_set=Ext.ws_size\n", message)
        batch_tree, parent = self.git("rev-parse", "HEAD^{tree}"), self.git("rev-parse", "HEAD^")
        for changed, said in ((message.replace(f"Graph-sync-release: {article}@9:Ext.ws_set=Ext.ws_size\n", ""),
                               "the scoped check does not find the batch's wiki exactly the sync's"),
                              (message.replace("=Ext.ws_size", "=Ext.ws_bound"), "the scoped check does not find"),
                              (message.replace(":Ext.ws_set=", ":Ext.ws_other="),
                               "its Graph-sync-release trailer names `Ext.ws_other` as the declaration that states"),
                              (message.replace("=Ext.ws_size", "=Ext.ws_size,Ext.ws_set"),
                               "releases `Ext.ws_set`, the declaration it names as the one that states the page"),
                              (message.replace("=Ext.ws_size", "=Ext ws_size"), "trailer cannot be read")):
            with self.subTest(said=said):
                commit = subprocess.run(["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@t",
                                         "commit-tree", batch_tree, "-p", parent, "-F", "-"], input=changed,
                                        capture_output=True, text=True, check=True).stdout.strip()
                self.git("reset", "-q", "--hard", commit)
                result = self.tool("verify")
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                self.assertIn(said, result.stderr)
        # The batch as make wrote it checks.
        original = subprocess.run(["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@t",
                                   "commit-tree", batch_tree, "-p", parent, "-F", "-"], input=message,
                                  capture_output=True, text=True, check=True).stdout.strip()
        self.git("reset", "-q", "--hard", original)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_split_beside_a_row_the_batch_adds_has_a_refresh_that_conflicts(self) -> None:
        sylow, wanted = "Algebra/groups/sylow-theorems", "library/WantedExt/Algebra/SylowWanted.lean"
        beside, apart, filler = ("af_" + digits * 12 for digits in ("f1", "f2", "f3"))
        # The first page's released declaration gets a page whose path comes right after the page's own, so the batch
        # writes its row right after the page's row; the second's goes elsewhere. A page between them, which nothing
        # names, keeps the rows the batch writes apart from the second page's row.
        self.planned(f"{sylow}/awgn-capacity.md", beside)
        self.planned(f"{sylow}/filler.md", filler)
        self.planned(f"{sylow}/zz-split.md", apart)
        self.base = self.commit("planned pages an editor splits")
        self.merge(1, lambda: (self.add(wanted, "awgn_value"), self.add(wanted, "awgn_gaussian")),
                   f"Graph: {beside}\n")
        self.merge(2, lambda: (self.add(wanted, "zz_value"), self.add(wanted, "t_extra")), f"Graph: {apart}\n")

        # Each split pull request is open, made on main before the batch, and links its page.
        def split(number: int, article: str, declaration: str) -> None:
            self.git("switch", "-q", "-c", f"topic-{number}")
            links = self.root / "graph/links/Algebra.jsonl"
            links.write_text(links.read_text().replace(
                f'"id": "{article}", "extensions": {{"org.atlas-wiki": {{"kind": "theorem"}}}}',
                f'"id": "{article}", "object": [{{"location": {{"declaration": "{declaration}"}}}}]'))
            self.commit(f"Pull request {number}")
            self.git("switch", "-q", "main")

        split(3, beside, "Ext.awgn_value")
        split(4, apart, "Ext.zz_value")
        body = self.root.parent / f"{self.root.name}-body.md"
        self.addCleanup(body.unlink, True)
        result = self.tool("make", "--base", self.base, "--release", f"{beside}@3:Ext.awgn_value=Ext.awgn_gaussian",
                           "--release", f"{apart}@4:Ext.zz_value=Ext.t_extra", "--body", str(body))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"warning: #3's refresh after this batch merges will conflict in the links file: the batch "
                      f"changes a line beside the row of {beside}, which #3 changes to link the page", result.stderr)
        self.assertNotIn("#4's refresh", result.stderr)
        self.assertIn("Before the batch is queued, confirm that each of #3, #4 is open and approved", result.stdout)
        text = body.read_text()
        self.assertIn(f"- `{beside}` (`{sylow}/awgn-capacity.md`), narrowed and linked to `Ext.awgn_value` by #3: "
                      "released "
                      "`Ext.awgn_gaussian`; still withheld: `Ext.awgn_value`; #3's refresh after this batch merges "
                      "conflicts in the links file, as the batch changes a line beside the page's row, which #3 "
                      "changes\n", text)
        self.assertIn(f"- `{apart}` (`{sylow}/zz-split.md`), narrowed and linked to `Ext.zz_value` by #4: "
                      "released `Ext.t_extra`; still "
                      "withheld: `Ext.zz_value`\n", text)
        verified = self.tool("verify")
        self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
        self.assertIn("#3's refresh after this batch merges conflicts in the links file", verified.stdout)
        self.land(5, "batch-1")
        # As the merge queue would merge them right after the batch: the second merges cleanly, the first does not.
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #4 from someone/topic-4", "topic-4")
        self.bodies["4"] = f"Graph: {apart}\n"
        conflict = subprocess.run(["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@t", "merge",
                                   "-q", "--no-ff", "-m", "Merge pull request #3 from someone/topic-3", "topic-3"],
                                  capture_output=True, text=True)
        self.assertNotEqual(conflict.returncode, 0, conflict.stdout + conflict.stderr)
        self.assertIn("graph/links/Algebra.jsonl", conflict.stdout + conflict.stderr)
        self.git("merge", "--abort")
        # The next batch from the same base finds the split that merged in step with the release.
        result = self.tool("make", "--base", self.base)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Nothing to sync: the graph is in step with the Lean merged up to here.", result.stdout)

    def test_a_split_conflict_is_found_in_a_links_file_of_bare_carriage_returns(self) -> None:
        # The sync reads a bare CR as the end of a row, so the trial edit of the page's row reads the file the same
        # way: in a links file whose rows end in CR alone, a split beside a row the batch adds still conflicts.
        sylow, wanted = "Algebra/groups/sylow-theorems", "library/WantedExt/Algebra/SylowWanted.lean"
        article = "af_" + "f1" * 12
        self.planned(f"{sylow}/awgn-capacity.md", article)
        links = self.root / "graph/links/Algebra.jsonl"
        links.write_bytes(links.read_bytes().replace(b"\n", b"\r"))
        self.base = self.commit("planned page, rows ending in CR")
        self.merge(1, lambda: (self.add(wanted, "awgn_value"), self.add(wanted, "awgn_gaussian")), f"Graph: {article}\n")
        self.git("switch", "-q", "-c", "topic-2")
        rows = links.read_bytes().split(b"\r")
        at = next(number for number, row in enumerate(rows) if row and json.loads(row).get("id") == article)
        row = json.loads(rows[at])
        row.pop("extensions", None)
        row["object"] = [{"location": {"declaration": "Ext.awgn_value"}}]
        rows[at] = json.dumps(row).encode()
        links.write_bytes(b"\r".join(rows))
        self.commit("Pull request 2")
        self.git("switch", "-q", "main")
        result = self.tool("make", "--base", self.base, "--release", f"{article}@2:Ext.awgn_value=Ext.awgn_gaussian")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"warning: #2's refresh after this batch merges will conflict in the links file: the batch "
                      f"changes a line beside the row of {article}, which #2 changes to link the page", result.stderr)
        verified = self.tool("verify")
        self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
        self.assertIn("#2's refresh after this batch merges conflicts in the links file", verified.stdout)
        merged = subprocess.run(["git", "-C", str(self.root), "merge-tree", "--write-tree", "--name-only", "HEAD",
                                 "topic-2"], capture_output=True, text=True)
        self.assertEqual(merged.returncode, 1, merged.stdout + merged.stderr)

    def test_a_declaration_released_for_two_pages_counts_once(self) -> None:
        # One declaration released for the splits of two planned pages gets one page, and every count says one.
        sylow, wanted = "Algebra/groups/sylow-theorems", "library/WantedExt/Algebra/SylowWanted.lean"
        first, second = ("af_" + digits * 12 for digits in ("e1", "e2"))
        self.planned(f"{sylow}/shared-0.md", first)
        self.planned(f"{sylow}/shared-1.md", second)
        self.base = self.commit("two planned pages")
        self.merge(1, lambda: (self.add(wanted, "shared_release"), self.add(wanted, "keep_a"),
                               self.add(wanted, "keep_b")), f"Graph: {first} {second}\n")
        text = self.description("--base", self.base, "--release", f"{first}@2:Ext.keep_a=Ext.shared_release",
                                "--release", f"{second}@3:Ext.keep_b=Ext.shared_release")
        credited = [row for row in self.rows().values()
                    if row.get("object") == [{"location": {"declaration": "Ext.shared_release"}}]]
        self.assertEqual(len(credited), 1)
        self.assertIn("1 withheld declarations released for 2 planned pages an editor splits",
                      " ".join(self.git("log", "-1", "--format=%B").split()))
        self.assertIn("; 1 more, which may state 2 of them, released for the pull requests that split those pages",
                      text)
        self.assertIn("releasing 1 for 2 planned pages an editor splits", text)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("releasing 1 for 2 planned pages an editor splits", result.stdout)

    def graph_pr(self, number: int, change, body: str = "Graph: new\n") -> str:
        """Merge a graph pull request whose branch makes *change* and runs the scoped sync for its own declarations,
        which writes their pages, rows and docstring digests."""
        def synced() -> None:
            change()
            result = subprocess.run([sys.executable, "scripts/graph/sync_wiki.py", "declarations", "--base", "main"],
                                    cwd=self.root, capture_output=True, text=True)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

        return self.merge(number, synced, body)

    def conflicted(self, onto: str, commit: str) -> list[str]:
        """The files `git merge-tree` cannot merge when *commit* is merged into *onto*."""
        result = subprocess.run(["git", "-C", str(self.root), "merge-tree", "--write-tree", "--no-messages",
                                 "--name-only", onto, commit], capture_output=True, text=True)
        return result.stdout.split()[1:] if result.returncode == 1 else []

    def refresh(self, commit: str, *args: str) -> tuple[str, str]:
        """The refresh refresh commits for *commit*, which must succeed, and the description it prints."""
        result = self.tool("refresh", commit, *args)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return re.search(r"Committed the refresh as ([0-9a-f]{40})", result.stdout).group(1), result.stdout

    def batch_on_main(self) -> tuple[str, str]:
        """A batch of lean_only_merges, made and left aside, main back where it was made: (the batch, that commit)."""
        self.lean_only_merges()
        through = self.git("rev-parse", "HEAD")
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        commit = self.git("rev-parse", "HEAD")
        self.git("reset", "-q", "--hard", through)
        return commit, through

    def held_pages(self) -> tuple[str, str, str]:
        """Two planned pages that #51 and #52 name, each with one candidate in its topic, which a batch links; and an
        id that no `Graph:` line names: (the first, the second, that id)."""
        sylow, wanted = "Algebra/groups/sylow-theorems", "library/WantedExt/Algebra/SylowWanted.lean"
        held, other, idle = ("af_" + digits * 12 for digits in ("d1", "d2", "d3"))
        self.planned(f"{sylow}/held.md", held)
        self.planned(f"{sylow}/other.md", other)
        self.base = self.commit("planned pages")
        self.merge(51, lambda: self.add(wanted, "hd_a"), f"Graph: {held}\n")
        self.merge(52, lambda: self.add(wanted, "ot_a"), f"Graph: {other}\n")
        return held, other, idle

    def hold_list(self, *articles: str) -> str:
        path = self.root.parent / f"{self.root.name}-held.txt"
        self.addCleanup(path.unlink, True)
        path.write_text("# The hold list.\n" + "".join(f"{article}\n" for article in articles))
        return str(path)

    def withhold_list(self, *names: str) -> str:
        """A --withhold file naming *names*, each with a comment, under a header and a blank line: its path."""
        handle, name = tempfile.mkstemp(prefix=f"{self.root.name}-withhold-", suffix=".txt", dir=self.root.parent)
        os.close(handle)
        path = Path(name)
        self.addCleanup(path.unlink, True)
        path.write_text("# Withheld by request.\n\n" + "".join(f"{name}  # not titled yet\n" for name in names))
        return str(path)

    def test_a_declaration_withheld_by_request_gets_no_page(self) -> None:
        # --withhold gives the declarations it names no page and no row, and the batch commit records them in
        # trailers, from which verify reads them, taking no file; the description names them. A trailer taken away
        # leaves verify a wiki that is not the sync's.
        self.lean_only_merges()
        body = self.root.parent / f"{self.root.name}-withheld.md"
        self.addCleanup(body.unlink, True)
        result = self.tool("make", "--base", self.base, "--withhold",
                           self.withhold_list("Ext.units_ne_zero", "Ext.fields_domain"), "--body", str(body))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Withheld by request, so with no page: Ext.fields_domain, Ext.units_ne_zero", result.stdout)
        credited = self.credited()
        self.assertTrue({"Ext.fields", "Ext.units"} <= credited, credited)
        self.assertFalse({"Ext.fields_domain", "Ext.units_ne_zero"} & credited)
        roadmap = self.root / "graph/roadmap/Algebra"
        self.assertFalse((roadmap / "not-yet-classified/fields/fields-domain.md").exists())
        self.assertFalse((roadmap / "rings/units-of-a-ring/units-ne-zero.md").exists())
        message = self.git("log", "-1", "--format=%B")
        self.assertTrue(message.endswith("\nGraph-sync-withheld: Ext.fields_domain\nGraph-sync-withheld: "
                                         "Ext.units_ne_zero"), message)
        self.assertIn("2 declarations are withheld by request and get no page: `Ext.fields_domain`, "
                      "`Ext.units_ne_zero`.", body.read_text())
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("The declarations withheld by request, so with no page: Ext.fields_domain, Ext.units_ne_zero",
                      result.stdout)
        self.assertIn(", giving 2 declarations no page by request, as its Graph-sync-withheld trailers say.",
                      result.stdout)
        self.git("commit", "-q", "--amend", "-m", message.rsplit("\n", 1)[0])
        result = self.tool("verify")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("the scoped check does not find the batch's wiki exactly the sync's, in step", result.stderr)

    def test_a_withhold_list_names_only_declarations_the_batch_would_give_a_new_page(self) -> None:
        # make refuses a name that is no declaration, one withheld for a planned page already, one the batch would
        # give no new page anyway (it has one, or is not documented), and a name given twice.
        held, _, _ = self.held_pages()
        wanted = "library/WantedExt/Algebra/SylowWanted.lean"
        self.merge(53, lambda: self.add_text(wanted, "theorem undocumented_one : True := trivial"), "Graph: none\n")
        head = self.git("rev-parse", "HEAD")
        twice = self.root.parent / f"{self.root.name}-twice.txt"
        self.addCleanup(twice.unlink, True)
        twice.write_text("Ext.ot_a\nExt.ot_a\n")
        stale = ("names {}, which the batch would give no new page anyway: a page stands for it already, it is not "
                 "documented, or no Lean the batch covers declares it; nothing is committed")
        cases = [
            ("no declaration", [self.withhold_list("Ext.nowhere")],
             "cannot be applied: Ext.nowhere is no declaration where the batch is made; nothing is written"),
            ("withheld for a planned page", [self.withhold_list("Ext.hd_a"), "--held", self.hold_list(held)],
             "cannot be applied: Ext.hd_a is withheld for a planned page left for an editor already"),
            ("a page already", [self.withhold_list("Ext.lagrange")], stale.format("Ext.lagrange")),
            ("not documented", [self.withhold_list("Ext.undocumented_one")], stale.format("Ext.undocumented_one")),
            ("twice", [str(twice)], f"the withhold list {twice}, line 2, names Ext.ot_a again, as line 1 does"),
        ]
        for name, extra, problem in cases:
            with self.subTest(case=name):
                try:
                    result = self.tool("make", "--base", self.base, "--withhold", *extra)
                    self.assertEqual(result.returncode, 1, result.stdout)
                    self.assertIn(problem, result.stderr)
                    self.assertEqual(self.git("rev-parse", "HEAD"), head)
                finally:
                    self.git("reset", "-q", "--hard", head)
                    self.git("clean", "-q", "-fd", "graph")

    def test_verify_refuses_withheld_trailers_make_would_not_write(self) -> None:
        # verify takes the declarations withheld by request from the trailers alone, and refuses trailers make would
        # not write: out of order, a name twice, a name that is no declaration, one the batch gives no new page
        # anyway, or one that is no declaration name at all. make checks that its own commit records the names it
        # withheld.
        self.lean_only_merges()
        listed = self.withhold_list("Ext.units_ne_zero", "Ext.fields_domain")
        result = self.tool("make", "--base", self.base, "--withhold", listed)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        made = self.git("rev-parse", "HEAD")
        message = self.git("log", "-1", "--format=%B")
        lead, _, _ = message.partition("\nGraph-sync-withheld:")
        trailer = "the batch's Graph-sync-withheld trailers"
        cases = [
            ("out of order", ["Ext.units_ne_zero", "Ext.fields_domain"],
             f"{trailer} are not one a declaration, sorted by name"),
            ("a name twice", ["Ext.fields_domain", "Ext.fields_domain", "Ext.units_ne_zero"],
             f"{trailer} are not one a declaration, sorted by name"),
            ("no declaration", ["Ext.fields_domain", "Ext.nowhere", "Ext.units_ne_zero"],
             f"{trailer} cannot be: Ext.nowhere is no declaration where the batch is made"),
            ("a page already", ["Ext.fields_domain", "Ext.lagrange", "Ext.units_ne_zero"],
             f"{trailer} name Ext.lagrange, which the batch gives no new page anyway"),
            ("no name", ["Ext.fields_domain", "Ext.units_ne_zero", "Ext.x#y"],
             "the batch's Graph-sync-withheld trailer cannot be read: `Ext.x#y` is no declaration name"),
        ]
        for name, names, problem in cases:
            with self.subTest(case=name):
                self.git("reset", "-q", "--hard", made)
                self.git("commit", "-q", "--amend", "--cleanup=verbatim", "-m",
                         lead + "".join(f"\nGraph-sync-withheld: {item}" for item in names) + "\n")
                result = self.tool("verify")
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(f"error: {problem}", result.stderr)
        self.git("reset", "-q", "--hard", made)
        self.assertEqual(self.tool("verify").returncode, 0)
        self.git("reset", "-q", "--hard", "HEAD^")
        result = self.tool("make", "--base", self.base, "--withhold", listed,
                           setup="write = batch.message_for; batch.message_for = lambda *args: write(*args).replace("
                                 "'Graph-sync-withheld: Ext.units_ne_zero\\n', '')")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(f"{trailer} are not the declarations make withheld by request", result.stderr)

    def test_a_declaration_a_release_gives_a_page_cannot_be_withheld(self) -> None:
        # A release gives a page to a declaration the batch would withhold for a planned page an editor splits; the
        # same name withheld by request would be given a page and withheld at once: make refuses it, before anything is
        # written, and verify a batch whose trailers do the same.
        sylow, wanted = "Algebra/groups/sylow-theorems", "library/WantedExt/Algebra/SylowWanted.lean"
        article = "af_" + "dc" * 12
        self.planned(f"{sylow}/working-set.md", article)
        self.base = self.commit("a planned page an editor splits")
        self.merge(1, lambda: [self.add(wanted, name) for name in ("ws_set", "ws_size", "ws_bound")],
                   f"Graph: {article}\n")
        head = self.git("rev-parse", "HEAD")
        release = f"{article}@9:Ext.ws_set=Ext.ws_size"
        problem = ("Ext.ws_size is given a page by a release (--release, `Graph-sync-release:`), so cannot be withheld "
                   "by request")
        result = self.tool("make", "--base", self.base, "--release", release, "--withhold",
                           self.withhold_list("Ext.ws_size"))
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(f"cannot be applied: {problem}; nothing is written", result.stderr)
        self.assertEqual((self.git("rev-parse", "HEAD"), self.git("status", "--porcelain")), (head, ""))
        result = self.tool("make", "--base", self.base, "--release", release)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        message = self.git("log", "-1", "--format=%B")
        self.git("commit", "-q", "--amend", "--cleanup=verbatim", "-m",
                 message.rstrip("\n") + "\nGraph-sync-withheld: Ext.ws_size\n")
        result = self.tool("verify")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"error: the batch's Graph-sync-withheld trailers cannot be: {problem}", result.stderr)

    def test_a_refresh_keeps_the_declarations_withheld_by_request(self) -> None:
        # The refresh of a batch that withholds a declaration by request carries no trailer: verify of the refreshed
        # head reads them from the batch commit, as it reads the hold list.
        self.lean_only_merges()
        through = self.git("rev-parse", "HEAD")
        result = self.tool("make", "--base", self.base, "--withhold", self.withhold_list("Ext.fields_domain"))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        commit = self.git("rev-parse", "HEAD")
        self.git("reset", "-q", "--hard", through)
        self.graph_pr(9, self.cosets)
        refreshed, _ = self.refresh(commit)
        self.assertNotIn("Graph-sync-withheld", self.git("log", "-1", "--format=%B", refreshed))
        result = self.tool("verify", refreshed)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("The declarations withheld by request, so with no page: Ext.fields_domain", result.stdout)
        self.assertNotIn("Ext.fields_domain", {row["object"][0]["location"]["declaration"]
                                               for row in map(json.loads, self.shown(refreshed, "graph/links/"
                                                                                                "Algebra.jsonl")
                                                              .decode().splitlines()) if row.get("object")})

    def test_a_held_page_is_left_for_an_editor_and_its_candidate_gets_no_page(self) -> None:
        sylow = "Algebra/groups/sylow-theorems"
        held, other, idle = self.held_pages()
        made = self.tool("make", "--base", self.base, "--held", self.hold_list(held, idle))
        self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
        self.assertIn(f"On the hold list, so left unlinked: 1 planned pages that `Graph:` lines name: {held}; 1 ids of "
                      "the list name no planned page this batch's pull requests name, and change nothing.", made.stdout)
        message = self.git("log", "-1", "--format=%B")
        self.assertTrue(message.endswith(f"\nGraph-sync-held: {held}"), message)
        self.assertIn("1 planned pages on a hold list left unlinked.", " ".join(message.split()))
        rows, credited = self.rows(), self.credited()
        # The held page stays planned, its one candidate gets no page; the other page is linked as before.
        self.assertNotIn("object", rows[held])
        self.assertEqual(rows[other]["object"], [{"location": {"declaration": "Ext.ot_a"}}])
        self.assertNotIn("Ext.hd_a", credited)
        self.assertFalse((self.root / "graph/roadmap/Algebra/not-yet-classified").exists()
                         and "hd_a" in "".join(path.name for path in (self.root / "graph/roadmap").rglob("*.md")))
        body = self.root.parent / f"{self.root.name}-verified.md"
        self.addCleanup(body.unlink, True)
        result = self.tool("verify", "--body", str(body))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"The planned pages on its hold list, so left unlinked: {held}\n", result.stdout)
        self.assertIn(", leaving 1 planned pages on a hold list unlinked, as its Graph-sync-held trailers say.",
                      result.stdout)
        text = body.read_text()
        self.assertIn(f"- `{held}` (`{sylow}/held.md`): #51 names it; it is on a hold list (`Graph-sync-held:`), so the "
                      "batch does not link it; given no page: `Ext.hd_a`\n", text)
        self.assertIn("- 1 planned pages on a hold list left unlinked, among those left for an editor, as the batch "
                      "commit's `Graph-sync-held:` trailers record.\n", text)
        self.assertIn("A page on a hold list (`--held`), which its reason says, is left the same way whatever its "
                      "candidates", text)
        self.assertIn(", leaving 1 planned pages on a hold list unlinked, as its `Graph-sync-held:` trailers say.",
                      text)
        self.assertNotIn(idle, text + result.stdout)

    def test_a_hold_list_that_names_no_claimed_page_changes_nothing(self) -> None:
        held, other, idle = self.held_pages()
        plain = self.description("--base", self.base)
        first = self.git("rev-parse", "HEAD")
        self.git("reset", "-q", "--hard", "HEAD^")
        listed = self.description("--base", self.base, "--held", self.hold_list(idle))
        second = self.git("rev-parse", "HEAD")
        self.assertEqual(self.git("log", "-1", "--format=%B", first), self.git("log", "-1", "--format=%B", second))
        self.assertEqual(plain.replace(first, second), listed)
        # The trees are the same, the fresh article ids of the new pages' rows aside.
        for path in self.git("diff", "--name-only", first, second).split():
            with self.subTest(path=path):
                self.assertTrue(path.startswith("graph/links/") and path.endswith(".jsonl"), path)
                rows = [[{key: value for key, value in json.loads(line).items() if key != "id"}
                         for line in self.git("show", f"{commit}:{path}").splitlines()] for commit in (first, second)]
                self.assertEqual(rows[0], rows[1])
        self.assertNotIn("Graph-sync-held", self.git("log", "-1", "--format=%B", second))

    def test_verify_reads_the_hold_list_from_the_batch_commit(self) -> None:
        held, other, idle = self.held_pages()
        self.description("--base", self.base, "--held", self.hold_list(held))
        commit = self.git("rev-parse", "HEAD")
        message = self.git("log", "-1", "--format=%B")
        self.git("reset", "-q", "--hard", "HEAD^")
        tree, parent = self.git("rev-parse", f"{commit}^{{tree}}"), self.git("rev-parse", "HEAD")
        result = self.tool("verify", commit)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        wrong = ("the batch's Graph-sync-held trailers are not the held pages of its link plan, one a page, in the "
                 "order of their ids")
        cases = (
            # Without its trailer the plan links the held page, which the batch does not.
            (message.replace(f"\nGraph-sync-held: {held}", ""), "the scoped check does not find the batch's wiki"),
            (message + f"\nGraph-sync-held: {idle}", f"{wrong}: no `Graph:` line of a pull request its range merged "
                                                    f"names {idle} as a planned page"),
            (message + f"\nGraph-sync-held: {held}", wrong),
            # A page the batch links, which the trailer says it holds.
            (message + f"\nGraph-sync-held: {other}", "the scoped check does not find the batch's wiki"),
            (message + "\nGraph-sync-held: everything", "the batch's Graph-sync-held trailer cannot be read"))
        for text, said in cases:
            with self.subTest(said=said):
                forged = self.git("commit-tree", tree, "-p", parent, "-m", text)
                result = self.tool("verify", forged)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(said, result.stderr)

    def test_only_a_hold_git_reads_as_a_trailer_holds_a_page(self) -> None:
        # The same batch tree, on the same parent, under three messages: as make writes it; without its hold trailer;
        # and with that line only in a paragraph of its own in the middle, before prose and the real trailer block.
        held, other, idle = self.held_pages()
        self.description("--base", self.base, "--held", self.hold_list(held))
        commit, message = self.git("rev-parse", "HEAD"), self.git("log", "-1", "--format=%B")
        self.git("reset", "-q", "--hard", "HEAD^")
        tree, parent = self.git("rev-parse", f"{commit}^{{tree}}"), self.git("rev-parse", "HEAD")
        removed = message.replace(f"\nGraph-sync-held: {held}", "")
        prose = removed.replace("\n\nGraph-sync-base:", f"\n\nGraph-sync-held: {held}\n\nHold history note.\n\n"
                                                         "Graph-sync-base:")
        for text, holds, code in ((message, [held], 0), (removed, [], 1), (prose, [], 1)):
            with self.subTest(holds=holds, prose=text is prose):
                forged = self.git("commit-tree", tree, "-p", parent, "-m", text)
                self.assertEqual(self.git("log", "-1", "--format=%(trailers:key=Graph-sync-held,valueonly)", forged)
                                 .split(), holds)
                self.assertEqual(batch.held_trailers(self.git("log", "-1", "--format=%B", forged)), holds)
                result = self.tool("verify", forged)
                self.assertEqual(result.returncode, code, result.stdout + result.stderr)
                if code:
                    # Read as git reads it, the plan links the page, which the batch does not.
                    self.assertIn("the scoped check does not find the batch's wiki", result.stderr)
                    self.assertNotIn("hold list", result.stdout)
                else:
                    self.assertIn(f"The planned pages on its hold list, so left unlinked: {held}\n", result.stdout)

    def test_a_trailer_block_after_a_line_git_does_not_read_as_blank_is_none(self) -> None:
        # r33's control: the separator line before a batch's trailers holds only U+00A0, or U+3000, which git reads as
        # text, so git sees no trailer at all, not even the base and the through: verify refuses the commit, and base,
        # merged, takes it for no batch. A line of blanks and tabs is blank to git, and the batch stands.
        held, other, idle = self.held_pages()
        through = self.git("rev-parse", "HEAD")
        self.description("--base", self.base, "--held", self.hold_list(held))
        commit, message = self.git("rev-parse", "HEAD"), self.git("log", "-1", "--format=%B")
        self.git("reset", "-q", "--hard", through)
        tree = self.git("rev-parse", f"{commit}^{{tree}}")
        subject = message.split("\n", 1)[0]
        for number, (separator, batch_too) in enumerate((("\u00a0", False), ("\u3000", False), (" \t ", True),
                                                          ("subject", False)), 61):
            with self.subTest(separator=separator):
                text = message.replace("\n\nGraph-sync-base:", f"\n{separator}\nGraph-sync-base:")
                if separator == "subject":
                    # A subject line that goes on past a U+2028, which git reads as one line, is not make's subject.
                    text = message.replace(subject, subject + "\u2028continued", 1)
                forged = self.git("commit-tree", tree, "-p", through, "-m", text)
                self.assertEqual(bool(self.git("log", "-1", "--format=%(trailers:only)", forged)),
                                 batch_too or separator == "subject")
                self.assertEqual(bool(batch.trailers(self.git("log", "-1", "--format=%B", forged))),
                                 batch_too or separator == "subject")
                result = self.tool("verify", forged)
                self.assertEqual(result.returncode, 0 if batch_too else 1, result.stdout + result.stderr)
                if not batch_too:
                    self.assertIn(f"{forged} is not a batch of this checkout's main", result.stderr)
                    self.assertNotIn("hold list", result.stdout)
                self.git("switch", "-q", "-c", f"batch-{number}", forged)
                self.git("switch", "-q", "main")
                self.git("merge", "-q", "--no-ff", "-m", f"Merge pull request #{number} from someone/batch-{number}",
                         f"batch-{number}")
                self.bodies[str(number)] = "Graph: batch\n"
                said = self.tool("base")
                self.assertEqual(f"The next batch starts from {through}." in said.stdout, batch_too,
                                 said.stdout + said.stderr)
                self.git("reset", "-q", "--hard", through)

    def test_a_batch_key_in_another_case_holds_no_trailer(self) -> None:
        # r33's control: on a tree where make linked both pages, a hold trailer for one of them is refused, whichever
        # case its key is in, as git reads it in any; so is a second through in another case. The canonical spelling
        # fails the scoped check, as the plan then holds the page; any other leaves no batch, to verify and to base.
        held, other, idle = self.held_pages()
        through = self.git("rev-parse", "HEAD")
        self.description("--base", self.base)
        commit, message = self.git("rev-parse", "HEAD"), self.git("log", "-1", "--format=%B")
        self.git("reset", "-q", "--hard", through)
        tree = self.git("rev-parse", f"{commit}^{{tree}}")
        self.assertEqual(self.tool("verify", commit).returncode, 0)
        cases = ((f"Graph-sync-held: {held}", "Graph-sync-held", [held]),
                 (f"Graph-Sync-Held: {held}", "Graph-sync-held", [held]),
                 (f"graph-sync-held: {held}", "Graph-sync-held", [held]),
                 (f"Graph-Sync-Through: {self.base}", "Graph-sync-through", [through, self.base]))
        for number, (line, key, git_reads) in enumerate(cases, 71):
            with self.subTest(line=line):
                forged = self.git("commit-tree", tree, "-p", through, "-m", f"{message}\n{line}")
                self.assertEqual(self.git("log", "-1", f"--format=%(trailers:key={key},valueonly)", forged).split(),
                                 git_reads)
                result = self.tool("verify", forged)
                self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
                if line.startswith("Graph-sync-held"):
                    self.assertIn("the scoped check does not find the batch's wiki", result.stderr)
                    continue
                self.assertIn(f"{forged} is not a batch of this checkout's main", result.stderr)
                self.git("switch", "-q", "-c", f"batch-{number}", forged)
                self.git("switch", "-q", "main")
                self.git("merge", "-q", "--no-ff", "-m", f"Merge pull request #{number} from someone/batch-{number}",
                         f"batch-{number}")
                self.bodies[str(number)] = "Graph: batch\n"
                said = self.tool("base")
                self.assertNotIn(f"The next batch starts from {through}.", said.stdout, said.stdout + said.stderr)
                self.git("reset", "-q", "--hard", through)

    def test_a_hold_trailer_outside_the_trailer_block_holds_nothing(self) -> None:
        held, other, idle = self.held_pages()
        self.description("--base", self.base, "--held", self.hold_list(held, other))
        commit, message = self.git("rev-parse", "HEAD"), self.git("log", "-1", "--format=%B")
        self.assertTrue(message.endswith(f"\nGraph-sync-held: {held}\nGraph-sync-held: {other}"), message)
        self.git("reset", "-q", "--hard", "HEAD^")
        tree, parent = self.git("rev-parse", f"{commit}^{{tree}}"), self.git("rev-parse", "HEAD")
        result = self.tool("verify", commit)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"The planned pages on its hold list, so left unlinked: {held}, {other}\n", result.stdout)
        footer = f"\nGraph-sync-held: {held}\nGraph-sync-held: {other}"
        cases = (
            # One hold moved out of the footer into the paragraph before it: git reads one trailer, and so does
            # verify, whose plan then links the page the batch leaves.
            (message.replace(footer, f"\nGraph-sync-held: {held}").replace(
                "\n\nGraph-sync-base:", f"\nGraph-sync-held: {other}\n\nGraph-sync-base:"),
             "the scoped check does not find the batch's wiki"),
            # The two holds out of the order of their ids.
            (message.replace(footer, f"\nGraph-sync-held: {other}\nGraph-sync-held: {held}"),
             "the batch's Graph-sync-held trailers are not the held pages of its link plan, one a page, in the order "
             "of their ids"))
        for text, said in cases:
            with self.subTest(said=said):
                forged = self.git("commit-tree", tree, "-p", parent, "-m", text)
                self.assertEqual(batch.held_trailers(self.git("log", "-1", "--format=%B", forged)),
                                 [held] if "scoped" in said else [other, held])
                self.assertEqual(self.git("log", "-1", "--format=%(trailers:key=Graph-sync-held,valueonly)", forged)
                                 .split(), batch.held_trailers(text))
                result = self.tool("verify", forged)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(said, result.stderr)

    def test_make_refuses_a_release_of_a_held_page(self) -> None:
        held, other, idle = self.held_pages()
        head = self.git("rev-parse", "HEAD")
        result = self.tool("make", "--base", self.base, "--held", self.hold_list(held), "--release",
                           f"{held}@200:Ext.hd_x=Ext.hd_a")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn(f"error: --release releases {held} (`Algebra/groups/sylow-theorems/held.md`), which is on the "
                      "hold list (`Graph-sync-held:`): the batch leaves a held page whole, so release nothing for it",
                      result.stderr)
        self.assertEqual((self.git("rev-parse", "HEAD"), self.git("status", "--porcelain")), (head, ""))
        # So does verify, for a batch whose trailers hold and release one page.
        self.description("--base", self.base, "--held", self.hold_list(held))
        commit, message = self.git("rev-parse", "HEAD"), self.git("log", "-1", "--format=%B")
        self.git("reset", "-q", "--hard", "HEAD^")
        forged = self.git("commit-tree", self.git("rev-parse", f"{commit}^{{tree}}"), "-p", self.git("rev-parse", "HEAD"),
                          "-m", message.replace("\nGraph-sync-held:",
                                                f"\nGraph-sync-release: {held}@200:Ext.hd_x=Ext.hd_a\nGraph-sync-held:"))
        result = self.tool("verify", forged)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"error: its Graph-sync-release trailer releases {held}", result.stderr)

    def test_an_earlier_batchs_hold_list_is_read_from_its_trailers(self) -> None:
        # A batch leaves a held page for an editor and lands; a later batch from the same base holds it too. Past the
        # bound, make and verify recompute the first batch with its own `Graph-sync-held:` trailers, which left the page
        # the same way: it counts under that batch. Recomputed without them, the first batch would have linked it.
        held, other, idle = self.held_pages()
        self.description("--base", self.base, "--held", self.hold_list(held))
        first = self.git("rev-parse", "HEAD")
        self.land(60, "batch-1")
        self.merge(61, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "after_hold"))
        spy = ("batch.BODY_LIMIT = 1; batch.body_problem = lambda text: None; earlier = batch.earlier_left; "
               "batch.earlier_left = lambda *args: (lambda found: print(f'earlier: {found}', file=sys.stderr) or found)"
               "(earlier(*args))")
        counted = f"earlier: ({{'{held}': (60, '{first}')}}, [])"
        result = self.tool("make", "--base", self.base, "--held", self.hold_list(held), setup=spy)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(counted, result.stderr)
        verified = self.tool("verify", setup=spy)
        self.assertEqual(verified.returncode, 0, verified.stdout + verified.stderr)
        self.assertIn(counted, verified.stderr)
        # The first batch's trailer, gone, would make it link the page, which it did not.
        self.assertIn("planned pages on a hold list", self.git("log", "-1", "--format=%B", first))

    def test_a_refresh_keeps_the_hold_list(self) -> None:
        held, other, idle = self.held_pages()
        through = self.git("rev-parse", "HEAD")
        self.description("--base", self.base, "--held", self.hold_list(held))
        commit = self.git("rev-parse", "HEAD")
        self.git("reset", "-q", "--hard", through)
        main = self.graph_pr(9, self.cosets)
        self.assertEqual(self.conflicted(main, commit), ["scripts/wiki-sync.json"])
        refreshed, _ = self.refresh(commit)
        result = self.tool("verify", refreshed)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"The planned pages on its hold list, so left unlinked: {held}\n", result.stdout)
        self.assertIn(f"{refreshed} refreshes it with main at {main}", result.stdout)
        # The refresh's message carries none of the batch's trailers, and one that copies them in is refused, as any
        # refresh with its message edited.
        message = self.git("log", "-1", "--format=%B", refreshed)
        self.assertNotIn(batch.HELD_TRAILER, message)
        copied = self.git("commit-tree", self.git("rev-parse", f"{refreshed}^{{tree}}"), "-p", commit, "-p", main,
                          "-m", message.rstrip("\n") + f"\n\n{batch.HELD_TRAILER}: {held}\n")
        result = self.tool("verify", copied)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"{copied} is not the refresh of the batch {commit} with main at {main} that refresh writes: its "
                      "message differs from the one refresh writes", result.stderr)

    def test_a_refresh_merges_main_into_a_batch_whose_digests_conflict(self) -> None:
        commit, through = self.batch_on_main()
        # A graph pull request merged after the batch was made gives a new declaration its page: its digest line,
        # Ext.cosets, goes where the batch's Ext.fields lines go, which git cannot merge, and nothing else conflicts.
        main = self.graph_pr(9, self.cosets)
        cosets = json.loads((self.root / "scripts/wiki-sync.json").read_text())["docstrings"]["Ext.cosets"]
        self.assertEqual(self.conflicted(main, commit), ["scripts/wiki-sync.json"])
        # verify certifies the batch from that main, merging the file key by key.
        result = self.tool("verify", commit)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"It does not merge cleanly into {main}; merged as refresh would merge it, with "
                      "scripts/wiki-sync.json merged key by key and scripts/taxonomy.json placement by placement, it "
                      "takes 1 docstring digests and 0 placements from main: its pull request "
                      f"merges once refreshed (`python3 scripts/graph/graph_batch.py refresh {commit}`). The scoped check from "
                      f"{main} finds nothing that the merge of {commit} into {main} breaks.", result.stdout)
        # refresh commits the merge: the batch its first parent, so that the push fast-forwards the branch, and main its
        # second, by whoever runs it.
        body = self.root.parent / f"{self.root.name}-refresh.md"
        self.addCleanup(body.unlink, True)
        refreshed, printed = self.refresh(commit, "--body", str(body))
        self.assertEqual(self.git("rev-list", "--parents", "-n", "1", refreshed).split(), [refreshed, commit, main])
        self.assertEqual(self.git("log", "-1", "--format=%an <%ae>, %cn <%ce>, %s", refreshed),
                         "Batch maker <batch@example.invalid>, Batch maker <batch@example.invalid>, "
                         f"Refresh the graph-sync batch {commit[:12]} with main at {main[:12]}")
        self.assertEqual(self.git("rev-parse", "HEAD"), main)
        text = body.read_text()
        self.assertIn(text, printed)
        self.assertIn(f"Refreshes the graph-sync batch `{commit}`, made on `{through}`, with `main` at `{main}`", text)
        self.assertIn("- 1 digests taken from `main`: 1 added, 0 changed, 0 removed;", text)
        self.assertIn(f"```text\nExt.cosets: added {cosets}\n```", text)
        # Measured from its merge base with main, the pull request changes what the batch changes, and the digests.
        self.assertEqual(self.git("merge-base", main, refreshed), main)
        self.assertEqual(self.git("diff", "--name-only", main, refreshed), self.git("diff", "--name-only", through,
                                                                                    commit))
        # verify takes the refresh as the batch's head: the batch, and the refresh exactly as refresh writes it.
        result = self.tool("verify", refreshed)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"{commit} is the batch from {self.base} up to {through}", result.stdout)
        self.assertIn(f"{refreshed} refreshes it with main at {main}, exactly as refresh writes each. The scoped check "
                      f"from {main} finds nothing that the refresh {refreshed} breaks.", result.stdout)
        self.assertIn(f"Ext.cosets: added {cosets}", result.stdout)
        # The digests are those the sync writes: a batch made again on this main writes the same file, byte for byte.
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        self.assertEqual(self.git("show", "HEAD:scripts/wiki-sync.json"),
                         self.git("show", f"{refreshed}:scripts/wiki-sync.json"))
        self.git("reset", "-q", "--hard", main)
        # Merged through its refresh, the batch is the last one: the next starts where it ended.
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", refreshed)
        self.bodies["10"] = "Graph: batch\n"
        result = self.tool("base")
        self.assertIn(f"Last batch: {commit}, from {self.base} up to {through}.", result.stdout)
        result = self.tool("make")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"Batch from {through} up to ", result.stdout)

    def test_a_batch_from_before_the_move_is_refreshed_after_it(self) -> None:
        # A batch made while the wiki was in one folder (blueprint/; graph/ once the fixtures are there) is refreshed
        # once main has moved the wiki to the other and a graph pull request has written a digest beside the batch's:
        # refresh merges main into the batch, so that the refresh has the batch's pages, rows and digests in the new
        # folder and no entry in the old, and verify of the refresh passes from that main. So for a batch whose new
        # pages are in folders main moved, which git's own merge finds in conflict, and for one whose new pages are all
        # in a folder the batch creates, which git's own merge leaves in the old folder beside the new.
        old = batch.graph_folder.checkout(self.root)
        new = {"blueprint": "graph", "graph": "blueprint"}[old]

        def created_folder_only() -> tuple[str, str]:
            """A batch of one new module that nothing places, made and left aside: (the batch, the commit it was made
            on)."""
            self.merge(11, lambda: self.write("library/MathlibExt/Algebra/Fields.lean", "namespace Ext\n\n/-- Fields are "
                                              "rings. -/\ntheorem fields : True := trivial\n\nend Ext\n"))
            through = self.git("rev-parse", "HEAD")
            self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
            commit = self.git("rev-parse", "HEAD")
            self.git("reset", "-q", "--hard", through)
            return commit, through

        for name, made, number in (("new pages in folders main moves", self.batch_on_main, 20),
                                   ("new pages only in a folder the batch creates", created_folder_only, 30)):
            with self.subTest(case=name):
                self.git("reset", "-q", "--hard", self.base)
                commit, through = made()
                added = self.git("diff", "--name-only", "--diff-filter=A", through, commit).splitlines()
                self.assertTrue(added and all(path.startswith(f"{old}/roadmap/") for path in added), added)
                self.merge(number, lambda: self.git("mv", old, new), body="The wiki's move\n")
                main = self.graph_pr(number + 1, self.cosets)
                self.assertIn("scripts/wiki-sync.json", self.conflicted(main, commit))
                refreshed, _ = self.refresh(commit)
                self.assertEqual(self.git("rev-list", "--parents", "-n", "1", refreshed).split(),
                                 [refreshed, commit, main])
                self.assertNotIn(old, self.git("ls-tree", "--name-only", refreshed).splitlines())
                self.assertEqual(batch.graph_folder.at(refreshed, repo=self.root), new)
                files = self.git("ls-tree", "-r", "--name-only", refreshed).splitlines()
                # Each file the batch changes is in the refresh, in the new folder: as the batch writes it when main
                # has not changed it since the batch was made, and else with every line the batch adds, or for the
                # digests every digest the batch writes, beside main's.
                changed = self.git("diff", "--name-only", batch.graph_folder.laid_out(through, new, self.root),
                                   main).splitlines()
                for path in self.git("diff", "--name-only", through, commit).splitlines():
                    moved = batch.graph_folder.rebase(path, new)
                    self.assertIn(moved, files)
                    ours, merged = self.shown(commit, path), self.shown(refreshed, moved)
                    if moved not in changed:
                        self.assertEqual(merged, ours, path)
                    elif path == "scripts/wiki-sync.json":
                        before, mine, both = (json.loads(data)["docstrings"]
                                              for data in (self.shown(through, path), ours, merged))
                        written = {key: value for key, value in mine.items() if before.get(key) != value}
                        self.assertEqual({key: both.get(key) for key in written}, written)
                        self.assertIn("Ext.cosets", both)
                    else:
                        lines, kept = self.shown(through, path).decode().splitlines(), merged.decode().splitlines()
                        self.assertEqual([line for line in ours.decode().splitlines()
                                          if line not in lines and line not in kept], [], path)
                result = self.tool("verify", refreshed)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn(f"{commit} is the batch from {self.base} up to {through}", result.stdout)
                self.assertIn(f"{refreshed} refreshes it with main at {main}, exactly as refresh writes each.",
                              result.stdout)

    def test_a_batch_from_before_the_move_lands_only_once_refreshed(self) -> None:
        # A batch made before the move and a main that has only moved the wiki since: their merge laid out in main's
        # folder is clean, but it is not git's merge of the two, which is what lands (a conflict of file location on a
        # page the batch adds in a folder main moved, or a page it adds in a new folder left in the old one). So verify
        # never says the batch merges cleanly, refresh refreshes it, and the refresh, in main's folder alone, is what
        # git's own merge into main gives.
        old = batch.graph_folder.checkout(self.root)
        new = {"blueprint": "graph", "graph": "blueprint"}[old]

        def created_folder_only() -> tuple[str, str]:
            """A batch of one new module that nothing places, made and left aside: (the batch, its base)."""
            self.merge(11, lambda: self.write("library/MathlibExt/Algebra/Fields.lean", "namespace Ext\n\n/-- Fields are "
                                              "rings. -/\ntheorem fields : True := trivial\n\nend Ext\n"))
            through = self.git("rev-parse", "HEAD")
            self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
            commit = self.git("rev-parse", "HEAD")
            self.git("reset", "-q", "--hard", through)
            return commit, through

        for name, made, number in (("new pages in folders main moves", self.batch_on_main, 20),
                                   ("new pages only in a folder the batch creates", created_folder_only, 30)):
            with self.subTest(case=name):
                self.git("reset", "-q", "--hard", self.base)
                commit, through = made()
                main = self.merge(number, lambda: self.git("mv", old, new), body="The wiki's move\n")
                if name.startswith("new pages only"):
                    # git's own merge is clean, and leaves the batch's new folder in the old folder beside the new.
                    self.assertEqual(self.conflicted(main, commit), [])
                    merged = subprocess.run(["git", "-C", str(self.root), "merge-tree", "--write-tree", main, commit],
                                            capture_output=True, text=True, check=True).stdout.split()[0]
                    self.assertEqual(sorted({old, new} & set(self.git("ls-tree", "--name-only", merged).split())),
                                     sorted({old, new}))
                result = self.tool("verify", commit)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertNotIn("merges cleanly", result.stdout)
                self.assertIn(f"It does not merge cleanly into {main}", result.stdout)
                self.assertIn(f"its pull request merges once refreshed (`python3 scripts/graph/graph_batch.py refresh "
                              f"{commit}`)", result.stdout)
                refreshed, _ = self.refresh(commit)
                self.assertEqual(self.git("rev-list", "--parents", "-n", "1", refreshed).split(),
                                 [refreshed, commit, main])
                self.assertNotIn(old, self.git("ls-tree", "--name-only", refreshed).split())
                self.assertEqual(batch.graph_folder.at(refreshed, repo=self.root), new)
                self.assertEqual(self.conflicted(main, refreshed), [])
                result = self.tool("verify", refreshed)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn(f"{refreshed} refreshes it with main at {main}, exactly as refresh writes each.",
                              result.stdout)

    def test_a_refreshed_batch_is_refreshed_again_on_its_head(self) -> None:
        commit, _ = self.batch_on_main()
        self.graph_pr(9, self.cosets)
        refreshed, _ = self.refresh(commit)
        # Main writes one more digest beside the batch's: the refresh no longer merges either, though verify finds it
        # sound from that main.
        second = self.graph_pr(11, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "cosets_card"))
        self.assertEqual(self.conflicted(second, refreshed), ["scripts/wiki-sync.json"])
        result = self.tool("verify", refreshed)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"its pull request merges once refreshed (`python3 scripts/graph/graph_batch.py refresh {refreshed}`)",
                      result.stdout)
        # A refresh on that head fast-forwards it in turn, with the batch merged into the newer main.
        again, text = self.refresh(refreshed)
        self.assertEqual(self.git("rev-list", "--parents", "-n", "1", again).split(), [again, refreshed, second])
        self.assertIn(f"with `main` at `{second}`", text)
        self.assertIn("- 2 digests taken from `main`: 2 added", text)
        result = self.tool("verify", again)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"{again} refreshes it with main at {second}, after 1 earlier refreshes", result.stdout)
        # A head already merging needs no refresh, and refresh runs only from main.
        result = self.tool("refresh", again)
        self.assertEqual(result.returncode, 1)
        self.assertIn(f"{again} has {second} already: it needs no refresh", result.stderr)
        self.git("switch", "-q", "--detach", again)
        result = self.tool("refresh", commit)
        self.assertEqual(result.returncode, 1)
        self.assertIn("run refresh from an up-to-date checkout of main", result.stderr)

    def test_a_refresh_refuses_any_other_conflict(self) -> None:
        commit, through = self.batch_on_main()

        # A digest beside the batch's, and a folder page the batch extends: no refresh.
        def digest_and_page() -> None:
            self.cosets()
            self.write("graph/roadmap/Algebra/README.md", PAGES["Algebra/README.md"] + "- [Fields](fields/README.md)\n")

        self.graph_pr(9, digest_and_page)
        self.assertEqual(self.conflicted("main", commit), ["graph/roadmap/Algebra/README.md",
                                                           "scripts/wiki-sync.json"])
        for command in ("verify", "refresh"):
            result = self.tool(command, commit)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn("no longer merges cleanly into", result.stderr)
            self.assertIn("git cannot merge graph/roadmap/Algebra/README.md;", result.stderr)

        # A digest that the batch writes too, otherwise: no refresh either.
        def other_digest() -> None:
            state = self.root / "scripts/wiki-sync.json"
            digests = json.loads(state.read_text())["docstrings"]
            state.write_text(json.dumps({"docstrings": dict(sorted({**digests, "Ext.fields": "0" * 16}.items()))},
                                        indent=0, ensure_ascii=False) + "\n")

        self.git("reset", "-q", "--hard", through)
        self.merge(10, other_digest)
        self.assertEqual(self.conflicted("main", commit), ["scripts/wiki-sync.json"])
        for command in ("verify", "refresh"):
            result = self.tool(command, commit)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn("the batch and main change the docstring digest of 1 declaration differently in "
                          "scripts/wiki-sync.json: Ext.fields; make a new batch from a fresh main", result.stderr)
        # A batch that merges cleanly needs no refresh.
        self.git("reset", "-q", "--hard", through)
        self.merge(11, lambda: self.write("README.md", "Docs.\n"))
        result = self.tool("refresh", commit)
        self.assertEqual(result.returncode, 1)
        self.assertIn(f"{commit} merges cleanly into", result.stderr)

    def place(self, entries: dict) -> None:
        """Set the placements *entries* in scripts/taxonomy.json, None to drop one, each on a line as make writes it."""
        path = self.root / "scripts/taxonomy.json"
        text = path.read_text()
        placed = json.loads(text)["placements"]
        path.write_text(batch.edit_placements(text, {key: value for key, value in entries.items() if value is not None},
                                              [key for key in entries if key in placed]))

    def shown(self, commit: str, path: str) -> bytes:
        """The bytes of *path* at *commit*, final line feed included."""
        return subprocess.run(["git", "-C", str(self.root), "show", f"{commit}:{path}"], check=True,
                              capture_output=True).stdout

    def batch_edits(self, through: str, commit: str, text: str) -> str:
        """*text* with the placement edits of the batch *commit*, made on *through*, written as make writes them."""
        was, made = (json.loads(self.shown(rev, "scripts/taxonomy.json"))["placements"] for rev in (through, commit))
        own = sorted(key for key in was.keys() | made.keys() if was.get(key) != made.get(key))
        return batch.edit_placements(text, {key: made[key] for key in own if key in made},
                                     [key for key in own if key in was])

    def test_a_refresh_merges_placements_main_wrote_beside_the_batchs(self) -> None:
        # A graph pull request merged after the batch was made places MathlibExt/Algebra/Quotients on the line after
        # MathlibExt/Algebra/Groups, where the batch's placements go, and writes a digest beside the batch's: git cannot
        # merge either file, though no module is placed twice.
        commit, through = self.batch_on_main()
        quotients = {"to": "Algebra/groups", "title": "Group basics"}
        main = self.graph_pr(9, lambda: (self.cosets(), self.place({"MathlibExt/Algebra/Quotients": quotients})))
        self.assertEqual(self.conflicted(main, commit), ["scripts/taxonomy.json", "scripts/wiki-sync.json"])
        result = self.tool("verify", commit)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("it takes 1 docstring digests and 1 placements from main: its pull request merges once refreshed",
                      result.stdout)
        body = self.root.parent / f"{self.root.name}-refresh.md"
        self.addCleanup(body.unlink, True)
        refreshed, printed = self.refresh(commit, "--body", str(body))
        # The merged taxonomy has main's placement and the batch's, byte for byte main's file with the batch's edits
        # written as make writes them.
        merged = self.shown(refreshed, "scripts/taxonomy.json")
        made = json.loads(self.shown(commit, "scripts/taxonomy.json"))["placements"]
        self.assertEqual(json.loads(merged)["placements"], {**made, "MathlibExt/Algebra/Quotients": quotients})
        self.assertEqual(merged.decode(), self.batch_edits(through, commit,
                                                           self.shown(main, "scripts/taxonomy.json").decode()))
        text = body.read_text()
        self.assertIn("- 1 placements taken from `main`: 1 added, 0 changed, 0 removed; 4 the batch's own, and 0 set "
                      "alike by both.", text)
        self.assertIn('```text\nMathlibExt/Algebra/Quotients: added {"to": "Algebra/groups", "title": "Group basics"}\n'
                      "```\n", text)
        self.assertIn("1 docstring digests and 1 placements taken from main", " ".join(
            self.git("log", "-1", "--format=%B", refreshed).split()))
        result = self.tool("verify", refreshed)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"{refreshed} refreshes it with main at {main}, exactly as refresh writes each.", result.stdout)
        self.assertIn("MathlibExt/Algebra/Quotients: added", result.stdout)

    def test_a_second_refresh_merges_the_placements_main_wrote_since(self) -> None:
        # After a first refresh, main places another module beside the batch's placements: the second refresh is the
        # batch's own merge into the newer main, the same bytes as the head's own merge from the first, and verifies.
        commit, through = self.batch_on_main()
        first = self.graph_pr(9, lambda: (self.cosets(), self.place({"MathlibExt/Algebra/Quotients": {
            "to": "Algebra/groups", "title": "Group basics"}})))
        refreshed, _ = self.refresh(commit)
        torsion = {"to": "Algebra/groups", "title": "Group basics"}
        second = self.merge(10, lambda: self.place({"MathlibExt/Algebra/Torsion": torsion}))
        self.assertEqual(self.conflicted(second, refreshed), ["scripts/taxonomy.json"])
        result = self.tool("verify", refreshed)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"refresh {refreshed}`", result.stdout)
        again, text = self.refresh(refreshed)
        self.assertEqual(self.git("rev-list", "--parents", "-n", "1", again).split(), [again, refreshed, second])
        merged = self.shown(again, "scripts/taxonomy.json")
        self.assertEqual(merged.decode(), self.batch_edits(through, commit,
                                                           self.shown(second, "scripts/taxonomy.json").decode()))
        self.assertEqual(merged, batch.merge_placements(*(self.shown(rev, "scripts/taxonomy.json")
                                                          for rev in (first, refreshed, second))).data)
        self.assertEqual(json.loads(merged)["placements"]["MathlibExt/Algebra/Torsion"], torsion)
        self.assertIn("- 2 placements taken from `main`: 2 added", text)
        result = self.tool("verify", again)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"{again} refreshes it with main at {second}, after 1 earlier refreshes", result.stdout)

    def test_a_module_placed_differently_on_each_side_stops_a_refresh(self) -> None:
        # Main places a module the batch places, elsewhere; or changes the entry the batch drops: no refresh. Nor when
        # main also extends a folder page the batch extends, which git cannot merge.
        commit, through = self.batch_on_main()
        elsewhere = {"to": "Algebra/groups", "title": "Group basics"}
        cases = ((lambda: self.place({"MathlibExt/Algebra/Units": elsewhere}), "MathlibExt/Algebra/Units"),
                 (lambda: self.place({"WantedExt/Algebra/SylowWanted": elsewhere}), "WantedExt/Algebra/SylowWanted"))
        for number, (change, module) in enumerate(cases, 10):
            with self.subTest(module=module):
                self.git("reset", "-q", "--hard", through)
                self.merge(number, change)
                self.assertEqual(self.conflicted("main", commit), ["scripts/taxonomy.json"])
                for command in ("verify", "refresh"):
                    result = self.tool(command, commit)
                    self.assertEqual(result.returncode, 1, result.stdout)
                    self.assertIn("the batch and main place 1 module differently in scripts/taxonomy.json: "
                                  f"{module}; make a new batch from a fresh main", result.stderr)
        self.git("reset", "-q", "--hard", through)
        self.merge(12, lambda: (self.place({"MathlibExt/Algebra/Quotients": elsewhere}), self.write(
            "graph/roadmap/Algebra/README.md", PAGES["Algebra/README.md"] + "- [Fields](fields/README.md)\n")))
        self.assertEqual(self.conflicted("main", commit), ["graph/roadmap/Algebra/README.md",
                                                           "scripts/taxonomy.json"])
        for command in ("verify", "refresh"):
            result = self.tool(command, commit)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn("git cannot merge graph/roadmap/Algebra/README.md; make a new batch", result.stderr)
    def test_verify_refuses_a_refresh_that_is_not_exactly_the_tools(self) -> None:
        commit, _ = self.batch_on_main()
        main = self.graph_pr(9, self.cosets)
        refreshed, _ = self.refresh(commit)
        message = self.git("log", "-1", "--format=%B", refreshed)

        def tampered(path: str, edit) -> str:
            """The refresh with *path* edited by *edit*, its parents and message kept."""
            self.git("switch", "-q", "--detach", refreshed)
            target = self.root / path
            target.write_text(edit(target.read_text() if target.is_file() else ""))
            self.git("add", "-A")
            tree = self.git("write-tree")
            self.git("switch", "-q", "--discard-changes", "main")
            return self.git("commit-tree", tree, "-p", commit, "-p", main, "-m", message)

        state = json.loads(self.git("show", f"{refreshed}:scripts/wiki-sync.json"))["docstrings"]
        flipped = tampered("scripts/wiki-sync.json", lambda text: text.replace(state["Ext.cosets"], "f" * 16))
        other = tampered("README.md", lambda text: text + "More.\n")
        for head, path in ((flipped, "scripts/wiki-sync.json differs"), (other, "README.md differs")):
            result = self.tool("verify", head)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn(f"{head} is not the refresh of the batch {commit} with main at {main} that refresh writes: "
                          f"{path}", result.stderr)
            # Nor does it count as the batch once merged: it stops whoever reads main's batches.
            self.assertEqual(self.merged_batch(head), "refused")
        self.assertEqual(self.merged_batch(refreshed), commit)
        # The batch under a refresh is checked as any batch: one edited by hand is refused, refreshed or not.
        self.git("switch", "-q", "--detach", commit)
        page = self.root / "graph/roadmap/Algebra/not-yet-classified/fields/fields.md"
        page.write_text(page.read_text() + "\nMore prose.\n")
        self.git("commit", "-q", "-a", "--amend", "-m", self.git("log", "-1", "--format=%B", commit))
        edited = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "main")
        result = self.tool("verify", self.refresh(edited)[0])
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("does not find the batch's wiki exactly the sync's", result.stderr)


    def test_a_refresh_is_checked_alone_with_refresh_of(self) -> None:
        # verify --refresh-of checks a refresh, and a refresh of a refresh, of the batch it names, from the main the
        # last refresh merges and from a newer one, without checking the batch itself again, and says so.
        commit, through = self.batch_on_main()
        first = self.graph_pr(9, self.cosets)
        refreshed, _ = self.refresh(commit)
        of = f"--refresh-of={commit}"
        result = self.tool("verify", refreshed, of)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"{refreshed} refreshes the batch {commit}, from {self.base} up to {through}, with main at "
                      f"{first}, exactly as refresh writes each. The scoped check from {first} finds nothing that the "
                      f"refresh {refreshed} breaks.", result.stdout)
        self.assertIn(f"NOT VERIFIED HERE: the batch {commit} itself.", result.stdout)
        self.assertIn(f"A full `python3 scripts/graph/graph_batch.py verify {commit}`, run once from a checkout of {through} "
                      "or of any main, must be on record.", result.stdout)
        self.assertIn("- 1 digests taken from `main`: 1 added", result.stdout)
        self.assertNotIn("What the batch does", result.stdout)
        # From a newer main it does not merge into: the merge refresh would write, checked.
        second = self.graph_pr(11, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "cosets_card"))
        result = self.tool("verify", refreshed, of)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"It does not merge cleanly into {second}; merged as refresh would merge it, it takes 2 "
                      "docstring digests and 0 placements from main: its pull request merges once refreshed (`python3 "
                      f"scripts/graph/graph_batch.py refresh {refreshed}`). The scoped check from {second} finds nothing "
                      f"that the merge of {refreshed} into {second} breaks.", result.stdout)
        again, _ = self.refresh(refreshed)
        result = self.tool("verify", again, of)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"{again} refreshes the batch {commit}, from {self.base} up to {through}, with main at {second}, "
                      "after 1 earlier refreshes, exactly as refresh writes each.", result.stdout)

    def test_refresh_of_refuses_what_is_no_refresh_of_that_batch(self) -> None:
        commit, through = self.batch_on_main()
        main = self.graph_pr(9, self.cosets)
        refreshed, _ = self.refresh(commit)
        message = self.git("log", "-1", "--format=%B", refreshed)
        self.git("switch", "-q", "--detach", refreshed)
        state = self.root / "scripts/wiki-sync.json"
        state.write_text(state.read_text().replace(json.loads(state.read_text())["docstrings"]["Ext.cosets"], "f" * 16))
        self.git("add", "-A")
        tree = self.git("write-tree")
        self.git("switch", "-q", "--discard-changes", "main")
        flipped = self.git("commit-tree", tree, "-p", commit, "-p", main, "-m", message)
        edited = self.git("commit-tree", self.git("rev-parse", f"{refreshed}^{{tree}}"), "-p", commit, "-p", main, "-m",
                          message.rstrip("\n") + "\n\nOne more line.\n")
        cases = ((refreshed, f"--refresh-of={through}", f"{refreshed} refreshes the batch {commit}, not {through}"),
                 (commit, f"--refresh-of={commit}", f"{commit} is the batch itself: --refresh-of checks only a refresh "
                                                    "of it; verify the batch in full, without --refresh-of"),
                 (through, f"--refresh-of={commit}", f"{through} is no refresh of a batch of this checkout's main"),
                 (refreshed, f"--refresh-of={commit[:12]}", "--refresh-of takes the full commit name of the batch"),
                 (flipped, f"--refresh-of={commit}", f"{flipped} is not the refresh of the batch {commit} with main at "
                                                     f"{main} that refresh writes: scripts/wiki-sync.json differs"),
                 (edited, f"--refresh-of={commit}", f"{edited} is not the refresh of the batch {commit} with main at "
                                                    f"{main} that refresh writes: its message differs"))
        for head, of, said in cases:
            with self.subTest(said=said):
                result = self.tool("verify", head, of)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(said, result.stderr)
                self.assertNotIn("NOT VERIFIED HERE", result.stdout)

    def digest_pr(self, number: int, digests: dict) -> str:
        """Merge a pull request that sets the docstring digests *digests* in scripts/wiki-sync.json, None to remove one,
        written as the sync writes the file."""
        def edit() -> None:
            state = self.root / "scripts/wiki-sync.json"
            current = json.loads(state.read_text())["docstrings"]
            current.update(digests)
            state.write_text(json.dumps({"docstrings": dict(sorted((key, value) for key, value in current.items()
                                                                   if value is not None))},
                                        indent=0, ensure_ascii=False) + "\n")

        return self.merge(number, edit)

    def digests_at(self, commit: str) -> dict[str, str]:
        return json.loads(self.git("show", f"{commit}:scripts/wiki-sync.json"))["docstrings"]

    def test_a_second_refresh_is_the_batchs_own_merge_into_the_newer_main(self) -> None:
        commit, _ = self.batch_on_main()
        self.graph_pr(9, self.cosets)
        refreshed, _ = self.refresh(commit)
        made = self.digests_at(commit)
        self.assertIn("Ext.cosets", self.digests_at(refreshed))
        # Between the two refreshes main adds a digest beside the batch's, changes one the batch leaves as it is, and
        # removes the one the first refresh took from it.
        second = self.digest_pr(10, {"Ext.fields_a": "a" * 16, "Ext.lagrange": "c" * 16, "Ext.cosets": None})
        self.assertEqual(self.conflicted(second, refreshed), ["scripts/wiki-sync.json"])
        # verify of the head from that main merges it as refresh does, and says to refresh it.
        result = self.tool("verify", refreshed)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"refresh {refreshed}`", result.stdout)
        keys = self.root.parent / f"{self.root.name}-replies.md"
        body = self.root.parent / f"{self.root.name}-refresh-body.md"
        for path in (keys, keys.with_name(keys.stem + "-2.md"), body):
            self.addCleanup(path.unlink, True)
        result = self.tool("refresh", refreshed, "--keys-file", str(keys), "--body", str(body),
                           setup="batch.BODY_LIMIT = 700; batch.COMMENT_LIMIT = 262")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        again = re.search(r"Committed the refresh as ([0-9a-f]{40})", result.stdout).group(1)
        self.assertEqual(self.git("rev-list", "--parents", "-n", "1", again).split(), [again, refreshed, second])
        # The tree is the batch's own merge into the newer main, never the first refresh's: main's change, addition and
        # removal are main's, and the batch's digests are the batch's.
        digests = self.digests_at(again)
        self.assertEqual((digests["Ext.fields_a"], digests["Ext.lagrange"]), ("a" * 16, "c" * 16))
        self.assertNotIn("Ext.cosets", digests)
        self.assertEqual({key: digests[key] for key in made if key not in ("Ext.lagrange",)},
                         {key: value for key, value in made.items() if key != "Ext.lagrange"})
        # The digests taken from main, too many for the description here, are in two comments, by name.
        self.assertNotIn("Ext.fields_a", body.read_text())
        self.assertIn("2 digests, too many to list here: the 2 comments posted with this refresh name their "
                      "declarations", body.read_text())
        parts = [keys.read_text(), keys.with_name(keys.stem + "-2.md").read_text()]
        self.assertTrue(all(len(part) < 262 for part in parts), parts)
        self.assertEqual([part.split("```")[1].strip() for part in parts], ["Ext.fields_a", "Ext.lagrange"])
        self.assertIn(", part 2 of 2.", parts[1])
        # refresh prints them all, with their digests.
        self.assertIn(f"Ext.fields_a: added {'a' * 16}\nExt.lagrange: {made['Ext.lagrange']} -> {'c' * 16}\n",
                      result.stdout)
        result = self.tool("verify", again)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"{again} refreshes it with main at {second}, after 1 earlier refreshes", result.stdout)

    def test_a_digest_both_set_alike_that_main_then_changes_stops_a_second_refresh(self) -> None:
        # The review's fixture: main writes the batch's own digest of Ext.fields beside Ext.cosets, and the batch is
        # refreshed; main then changes that digest, or removes it, beside Ext.cosets_card. Merged from the batch alone,
        # the batch's digest would come back, so verify, which used to say to refresh, and refresh both refuse, alike.
        commit, through = self.batch_on_main()
        fields = self.digests_at(commit)["Ext.fields"]
        self.assertNotIn("Ext.fields", self.digests_at(through))
        first = self.digest_pr(9, {"Ext.fields": fields, "Ext.cosets": sync.digest("Cosets partition the group.")})
        refreshed, _ = self.refresh(commit)
        self.assertEqual(self.digests_at(refreshed)["Ext.fields"], fields)
        for number, change in ((10, sync.digest("A new editor digest for fields.")), (11, None)):
            with self.subTest(change=change):
                self.git("reset", "-q", "--hard", first)
                self.digest_pr(number, {"Ext.fields": change, "Ext.cosets_card": sync.digest("cosets_card holds.")})
                self.assertEqual(self.conflicted("main", refreshed), ["scripts/wiki-sync.json"])
                for command in ("verify", "refresh"):
                    result = self.tool(command, refreshed)
                    self.assertEqual(result.returncode, 1, result.stdout)
                    self.assertNotIn(f"graph_batch.py refresh {refreshed}", result.stdout)
                    self.assertIn(f"the batch and main had changed the docstring digest of 1 declaration alike by "
                                  f"{first}, both setting it or both removing it, which main changes, removes or "
                                  "restores after it: Ext.fields; make a new batch", result.stderr)

    def test_a_refresh_past_the_bound_lists_every_digest_in_its_comment(self) -> None:
        # The review's fixture: 1,050 digests main adds, too many for the description, which names none of them.
        commit, through = self.batch_on_main()
        added = {f"Ext.cosets_for_documentation_{at:04d}": sync.digest(f"Digest {at}") for at in range(1050)}
        self.digest_pr(9, added)
        body = self.root.parent / f"{self.root.name}-refresh-body.md"
        keys = self.root.parent / f"{self.root.name}-replies.md"
        for path in (body, keys, keys.with_name(keys.stem + "-2.md")):
            self.addCleanup(path.unlink, True)
        result = self.tool("refresh", commit, "--body", str(body), "--keys-file", str(keys))
        self.assertEqual(result.returncode, 0, result.stderr)
        printed = result.stdout
        refreshed = re.search(r"Committed the refresh as ([0-9a-f]{40})", printed).group(1)
        text = body.read_text()
        self.assertLess(len(text.encode()), batch.BODY_LIMIT)
        self.assertEqual(sum(name in text for name in added), 0)
        self.assertIn("- 1050 digests taken from `main`: 1050 added, 0 changed, 0 removed;", text)
        self.assertIn("1050 digests, too many to list here: the comment posted with this refresh names their "
                      "declarations", text)
        # refresh prints every one, with its digest, and the comment names every one, under the comment's bound.
        self.assertTrue(all(f"{name}: added {value}\n" in printed for name, value in added.items()))
        comment = keys.read_text()
        self.assertFalse(keys.with_name(keys.stem + "-2.md").exists())
        self.assertLess(len(comment), batch.COMMENT_LIMIT)
        self.assertTrue(comment.startswith(f"Docstring digests taken from `main` at `{self.git('rev-parse', 'main')}` "
                                           f"by the refresh `{refreshed}` of the graph-sync batch `{commit}`: 1050 "
                                           "declarations.\n\n```\n"))
        self.assertEqual(comment.split("```")[1].split(), sorted(added))
        self.assertIn("post the comment --keys-file writes with the push", printed)
        # So does verify of the head.
        result = self.tool("verify", refreshed)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertTrue(all(f"{name}: added {value}\n" in result.stdout for name, value in added.items()))


    def test_a_digest_both_removed_that_main_then_restores_stops_a_second_refresh(self) -> None:
        # The review's case: a digest the batch and main both remove, which main then restores. Merged from the batch
        # alone the restored digest would be erased, so verify and refresh both refuse.
        self.add("library/MathlibExt/Algebra/Groups.lean", "retired")
        retired = sync.digest("retired holds.")
        state = self.root / "scripts/wiki-sync.json"
        state.write_text(json.dumps({"docstrings": dict(sorted({**json.loads(state.read_text())["docstrings"],
                                                                  "Ext.retired": retired}.items()))},
                                    indent=0, ensure_ascii=False) + "\n")
        self.base = self.commit("a documented declaration with a digest and no page")
        self.lean_only_merges()
        self.merge(5, lambda: self.remove("library/MathlibExt/Algebra/Groups.lean", "retired"))
        through = self.git("rev-parse", "HEAD")
        self.assertEqual(self.tool("make", "--base", self.base).returncode, 0)
        commit = self.git("rev-parse", "HEAD")
        self.git("reset", "-q", "--hard", through)
        self.assertEqual(self.digests_at(through)["Ext.retired"], retired)
        self.assertNotIn("Ext.retired", self.digests_at(commit))
        first = self.digest_pr(9, {"Ext.retired": None, "Ext.cosets": sync.digest("Cosets partition the group.")})
        refreshed, _ = self.refresh(commit)
        self.assertNotIn("Ext.retired", self.digests_at(refreshed))
        self.digest_pr(10, {"Ext.retired": retired, "Ext.cosets_card": sync.digest("cosets_card holds.")})
        self.assertEqual(self.conflicted("main", refreshed), ["scripts/wiki-sync.json"])
        for command in ("verify", "refresh"):
            result = self.tool(command, refreshed)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertNotIn(f"graph_batch.py refresh {refreshed}", result.stdout)
            self.assertIn(f"the batch and main had changed the docstring digest of 1 declaration alike by {first}, both "
                          "setting it or both removing it, which main changes, removes or restores after it: "
                          "Ext.retired; make a new batch", result.stderr)

    def test_a_second_refresh_needs_its_own_head_to_conflict_only_in_the_digests(self) -> None:
        # The review's case: main renames a folder page the batch extends, and a first refresh follows the rename. Main
        # then removes the renamed page and writes a new one at its first path: the head no longer merges in that page,
        # though the batch alone does, so verify and refresh both refuse.
        commit, _ = self.batch_on_main()
        folder = "graph/roadmap/Algebra/groups/sylow-theorems"
        self.assertIn(f"{folder}/README.md", self.git("diff", "--name-only", f"{commit}^", commit).split())

        def rename() -> None:
            self.git("mv", f"{folder}/README.md", f"{folder}/index.md")
            self.cosets()

        self.graph_pr(9, rename)
        refreshed, _ = self.refresh(commit)
        self.assertIn("sylow-count.md", self.git("show", f"{refreshed}:{folder}/index.md"))

        def recreate() -> None:
            (self.root / folder / "index.md").unlink()
            self.write(f"{folder}/README.md", "# Sylow theorems\n\n" + "".join(
                f"A longer introduction to the Sylow theorems, line {at}.\n" for at in range(30))
                + "\n- [Sylow](sylow.md)\n")
            self.add("library/MathlibExt/Algebra/Groups.lean", "cosets_card")

        main = self.graph_pr(10, recreate)
        self.assertEqual(self.conflicted(main, commit), ["scripts/wiki-sync.json"])
        self.assertNotEqual(self.conflicted(main, refreshed), [])
        self.assertNotIn("scripts/wiki-sync.json", ", ".join(path for path in self.conflicted(main, refreshed)
                                                            if path != "scripts/wiki-sync.json"))
        for command in ("verify", "refresh"):
            result = self.tool(command, refreshed)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn(f"{refreshed} no longer merges cleanly into {main}: git cannot merge ", result.stderr)
            self.assertIn(f"{folder}/", result.stderr)

    def test_a_second_refresh_needs_the_batch_to_conflict_only_in_the_digests(self) -> None:
        # Main writes the folder page exactly as the batch extends it, and a first refresh takes it alike; main then
        # rewrites the batch's lines. The head merges that cleanly, but the batch, from which the refresh is computed,
        # does not, so verify and refresh both refuse.
        commit, _ = self.batch_on_main()
        page = "graph/roadmap/Algebra/groups/sylow-theorems/README.md"
        made = self.git("show", f"{commit}:{page}")
        self.assertIn("- [Sylow count](sylow-count.md)", made)
        self.graph_pr(9, lambda: (self.write(page, made + "\n"), self.cosets()))
        refreshed, _ = self.refresh(commit)
        main = self.graph_pr(10, lambda: (
            self.write(page, made.replace("- [Sylow count](sylow-count.md)", "- [Counting Sylow subgroups](sylow-count.md)")
                       + "\n"), self.add("library/MathlibExt/Algebra/Groups.lean", "cosets_card")))
        self.assertEqual(self.conflicted(main, refreshed), ["scripts/wiki-sync.json"])
        self.assertEqual(self.conflicted(main, commit), [page, "scripts/wiki-sync.json"])
        for command in ("verify", "refresh"):
            result = self.tool(command, refreshed)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn(f"the batch {commit} no longer merges cleanly into {main}: git cannot merge {page}; make a "
                          "new batch", result.stderr)

    def test_a_second_refresh_must_be_its_heads_own_merge_into_main(self) -> None:
        # Main writes the folder page exactly as the batch extends it, and a first refresh takes it alike; main then
        # puts the page back as it was. The head's merge drops the batch's lines, which the batch's own merge would
        # bring back, so verify and refresh both refuse.
        commit, through = self.batch_on_main()
        page = "graph/roadmap/Algebra/groups/sylow-theorems/README.md"
        made, before = self.git("show", f"{commit}:{page}"), self.git("show", f"{through}:{page}")
        self.assertNotEqual(made, before)
        self.graph_pr(9, lambda: (self.write(page, made + "\n"), self.cosets()))
        refreshed, _ = self.refresh(commit)
        main = self.graph_pr(10, lambda: (self.write(page, before + "\n"),
                                          self.add("library/MathlibExt/Algebra/Groups.lean", "cosets_card")))
        self.assertEqual(self.conflicted(main, refreshed), ["scripts/wiki-sync.json"])
        self.assertEqual(self.conflicted(main, commit), ["scripts/wiki-sync.json"])
        for command in ("verify", "refresh"):
            result = self.tool(command, refreshed)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn(f"merged into {main}, {refreshed} gives other files than the batch {commit} merged into it: "
                          f"{page}; make a new batch", result.stderr)

    def test_a_second_refresh_where_the_batch_merges_cleanly_is_the_batchs_clean_merge(self) -> None:
        # Main writes a digest beside the batch's, and a first refresh takes it and verifies; main then reverts that
        # pull request. The head still conflicts with main, but only in the digests, while the batch merges cleanly:
        # the second refresh is written, its tree git's clean merge of the batch, and verify of it passes.
        commit, _ = self.batch_on_main()
        first = self.graph_pr(9, self.cosets)
        refreshed, _ = self.refresh(commit)
        result = self.tool("verify", refreshed)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.git("revert", "--no-edit", "-m", "1", first)
        main = self.git("rev-parse", "HEAD")
        self.assertEqual(self.conflicted(main, refreshed), ["scripts/wiki-sync.json"])
        self.assertEqual(self.conflicted(main, commit), [])
        # verify of the head from that main says to refresh it, and refresh writes the refresh it previews.
        result = self.tool("verify", refreshed)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"refresh {refreshed}`", result.stdout)
        again, _ = self.refresh(refreshed)
        self.assertEqual(self.git("rev-list", "--parents", "-n", "1", again).split(), [again, refreshed, main])
        self.assertEqual(self.git("rev-parse", f"{again}^{{tree}}"), self.git("merge-tree", "--write-tree", main, commit))
        self.assertNotIn("Ext.cosets", self.digests_at(again))
        result = self.tool("verify", again)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"{again} refreshes it with main at {main}, after 1 earlier refreshes", result.stdout)
        # Merged, it counts as the batch.
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #11 from someone/batch-1", again)
        self.assertIn(f"Last batch: {commit}, ", self.tool("base").stdout)

    def test_a_merged_refresh_its_recheck_refuses_stops_make_and_verify(self) -> None:
        # A refresh with one digest flipped, merged into main as a pull request's head: whoever reads main's batches
        # cannot tell where the last one ended, so base, make and verify all stop, naming the merge, rather than take
        # the batch before it for the last one.
        commit, through = self.batch_on_main()
        main = self.graph_pr(9, self.cosets)
        refreshed, _ = self.refresh(commit)
        state = json.loads(self.git("show", f"{refreshed}:scripts/wiki-sync.json"))["docstrings"]
        self.git("switch", "-q", "--detach", refreshed)
        target = self.root / "scripts/wiki-sync.json"
        target.write_text(target.read_text().replace(state["Ext.cosets"], "f" * 16))
        self.git("add", "-A")
        tree = self.git("write-tree")
        self.git("switch", "-q", "--discard-changes", "main")
        tampered = self.git("commit-tree", tree, "-p", commit, "-p", main, "-m",
                            self.git("log", "-1", "--format=%B", refreshed))
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", tampered)
        merge = self.git("rev-parse", "HEAD")
        self.bodies["10"] = "Graph: batch\n"
        self.merge(11, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "cosets_card"))
        refusal = (f"{merge} merged {tampered}, whose message is a refresh's, but its re-check fails: {tampered} is not "
                   f"the refresh of the batch {commit} with main at {main} that refresh writes: scripts/wiki-sync.json "
                   "differs")
        for args in (("base",), ("make",)):
            result = self.tool(*args)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn(refusal, result.stderr)
            self.assertIn(f"Until that merge is resolved, no batch can tell where the last one ended: if it is "
                          f"understood, add {merge}, a space and the reason to scripts/graph-batch-resolved.txt in a "
                          "reviewed pull request", result.stderr)
            # What the re-check would tell the refresh's author is left out: no one can push to a merged head.
            self.assertNotIn("make a new batch", result.stderr)
        # A batch made on that main, as make made it before it fails closed, is refused by verify the same way.
        self.assertEqual(self.tool("make", "--base", through, setup="batch.refresh_problem = lambda *args: None")
                         .returncode, 0)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(refusal, result.stderr)
        # So is a merged head whose message is a refresh's but which is no refresh at all.
        self.git("reset", "-q", "--hard", "HEAD^")
        self.git("reset", "-q", "--hard", through)
        fake = self.git("commit-tree", self.git("rev-parse", f"{commit}^{{tree}}"), "-p", commit, "-m",
                        batch.refresh_subject(commit, through))
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #12 from someone/batch-1", fake)
        result = self.tool("base")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"merged {fake}, whose message is a refresh's, but its re-check fails: it is no refresh of a batch "
                      "of main", result.stderr)

    def test_verify_from_a_newer_main_stops_on_a_merged_refresh_its_recheck_refuses(self) -> None:
        # The review's case: a batch's pull request is open while main merges an unrelated one-parent head carrying a
        # refresh's subject. base and make stop on it; verify of the batch from that main stops with the same message.
        commit, through = self.batch_on_main()
        result = self.tool("verify", commit)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.git("switch", "-q", "-c", "topic-9")
        self.write("README.md", "Docs.\n")
        self.git("add", "README.md")
        self.git("commit", "-q", "-m", batch.refresh_subject(commit, through))
        fake = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #9 from someone/topic-9", "topic-9")
        merge = self.git("rev-parse", "HEAD")
        refusal = (f"{merge} merged {fake}, whose message is a refresh's, but its re-check fails: it is no refresh of a "
                   "batch of main")
        for args in (("base",), ("make", "--base", self.base), ("verify", commit)):
            result = self.tool(*args)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn(refusal, result.stderr)

    def test_a_twice_refreshed_batch_lands_and_the_next_batch_follows(self) -> None:
        # The review's positive control: a batch refreshed twice, verified before and after main moves on, lands; main
        # moves on again, and base, make and verify of the next batch start from the batch's own through.
        commit, through = self.batch_on_main()
        self.graph_pr(9, self.cosets)
        first, _ = self.refresh(commit)
        second_main = self.graph_pr(10, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "cosets_card"))
        second, _ = self.refresh(first)
        self.assertEqual(self.git("rev-list", "-n", "1", "--parents", second).split()[1:], [first, second_main])
        result = self.tool("verify", second)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"The scoped check from {second_main} finds nothing that the refresh {second} breaks.",
                      result.stdout)
        later = self.merge(11, lambda: self.write("notes.txt", "Unrelated update before landing.\n"), "Graph: none\n")
        result = self.tool("verify", second)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"The scoped check from {later} finds nothing that the merge of {second} into {later} breaks.",
                      result.stdout)
        self.git("merge", "--no-ff", "-q", "-m", "Merge pull request #12 from someone/batch-1", second)
        self.bodies["12"] = "Graph: batch\n"
        following = self.merge(13, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "third_followup"))
        result = self.tool("base")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"Last batch: {commit}, ", result.stdout)
        self.assertIn(f"The next batch starts from {through}.", result.stdout)
        result = self.tool("make")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"Batch from {through} up to {following}", result.stdout)
        made = self.git("rev-parse", "HEAD")
        self.git("reset", "-q", "--hard", following)
        result = self.tool("verify", made)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_only_a_refreshs_whole_first_line_makes_a_merged_head_a_refresh(self) -> None:
        # The review's case: after a refresh lands, an ordinary pull request whose head begins as a refresh's subject
        # does is ignored; a head with a refresh's whole first line that is no refresh, naming another batch or with
        # the wrong parents, stops base and make.
        commit, through = self.batch_on_main()
        main = self.graph_pr(9, self.cosets)
        refreshed, _ = self.refresh(commit)
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", refreshed)
        self.bodies["10"] = "Graph: batch\n"
        self.git("switch", "-q", "-c", "topic-11")
        self.write("README.md", "Docs.\n")
        self.git("add", "README.md")
        self.git("commit", "-q", "-m", "Refresh the graph-sync batch documentation")
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #11 from someone/topic-11", "topic-11")
        self.merge(15, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "some_new_declaration"))
        result = self.tool("base")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"Last batch: {commit}, from {self.base} up to {through}.", result.stdout)
        result = self.tool("make")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"Batch from {through} up to ", result.stdout)
        self.git("reset", "-q", "--hard", "HEAD^")
        tree = self.git("rev-parse", "HEAD^{tree}")
        for number, parents, subject in ((12, [commit, main], batch.refresh_subject("c" * 40, main)),
                                         (13, [main, commit], batch.refresh_subject(commit, main)),
                                         (14, [commit], batch.refresh_subject(commit, main))):
            with self.subTest(parents=parents, subject=subject):
                head = self.git("commit-tree", tree, *(part for parent in parents for part in ("-p", parent)), "-m",
                                subject)
                self.git("merge", "-q", "--no-ff", "-m", f"Merge pull request #{number} from someone/batch-2", head)
                for args in (("base",), ("make",)):
                    result = self.tool(*args)
                    self.assertEqual(result.returncode, 1, result.stdout)
                    self.assertIn(f"merged {head}, whose message is a refresh's, but its re-check fails: it is no "
                                  "refresh of a batch of main", result.stderr)
                self.git("reset", "-q", "--hard", "HEAD^")

    def land_head(self, number: int, message: str, text: str = "Documentation update.\n") -> tuple[str, str]:
        """Land a one-parent pull request that changes README.md, its head's message *message*: (its head, its
        merge)."""
        self.git("switch", "-q", "-c", f"topic-{number}")
        self.write("README.md", text)
        self.git("add", "README.md")
        self.git("commit", "-q", "--cleanup=verbatim", "-m", message)
        head = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", f"Merge pull request #{number} from someone/topic-{number}", head)
        self.bodies[str(number)] = "Graph: none\n"
        return head, self.git("rev-parse", "HEAD")

    def test_a_claim_is_its_messages_first_line_as_stored(self) -> None:
        # The review's cases: git's %s joins a message's first paragraph, but a claim is the stored first line alone.
        claim = "whose message is a refresh's, but its re-check fails"
        for mode in ("claim then a line", "subject over two lines", "refresh then a line"):
            with self.subTest(mode=mode):
                self.setUp()
                commit, _ = self.batch_on_main()
                main = self.graph_pr(9, self.cosets)
                refreshed, _ = self.refresh(commit)
                subject = batch.refresh_subject(commit, main)
                if mode == "refresh then a line":
                    # A refresh's tree and parents, with a line after its subject: refused before it lands, and after.
                    head = self.git("commit-tree", self.git("rev-parse", f"{refreshed}^{{tree}}"), "-p", commit, "-p",
                                    main, "-m", subject + "\nContinued on the second line.\n")
                    result = self.tool("verify", head)
                    self.assertEqual(result.returncode, 1, result.stdout)
                    self.assertIn(f"{head} is not the refresh of the batch {commit} with main at {main} that refresh "
                                  "writes: its message differs from the one refresh writes", result.stderr)
                    self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", head)
                    merge = self.git("rev-parse", "HEAD")
                elif mode == "claim then a line":
                    head, merge = self.land_head(10, subject + "\nExplaining the change on the next line.\n")
                else:
                    head, merge = self.land_head(10, subject.replace(" with main at ", "\nwith main at ") + "\n")
                # git's %s folds the first paragraph: a whole subject when it is split, a longer line when one follows.
                folded = self.git("log", "-1", "--format=%s", head)
                self.assertEqual(folded == subject, mode == "subject over two lines")
                base, verify = self.tool("base"), self.tool("verify", commit)
                if mode == "subject over two lines":
                    # No claim: an ordinary pull request, which neither base nor the open batch's verify minds.
                    self.assertIn("No batch on this branch yet", base.stdout)
                    self.assertNotIn(claim, base.stderr)
                    self.assertEqual(verify.returncode, 0, verify.stdout + verify.stderr)
                else:
                    for result in (base, verify):
                        self.assertEqual(result.returncode, 1, result.stdout)
                        self.assertIn(f"{merge} merged {head}, {claim}", result.stderr)
                self.doCleanups()

    def test_base_rechecks_the_heads_merged_after_the_batch_it_returns(self) -> None:
        # The review's case: a claim that is no refresh lands while a batch made before it is open, and the batch then
        # lands. base, make and verify all stop on the claim, though the batch landed after it.
        commit, through = self.batch_on_main()
        bad, merge = self.land_head(10, batch.refresh_subject(commit, through) + "\n", "Unrelated docs.\n")
        refusal = f"{merge} merged {bad}, whose message is a refresh's, but its re-check fails"
        result = self.tool("verify", commit)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(refusal, result.stderr)
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #11 from someone/batch-1", commit)
        self.bodies["11"] = "Graph: batch\n"
        self.merge(12, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "after_unresolved"))
        for args in (("base",), ("verify", commit), ("make",)):
            result = self.tool(*args)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn(refusal, result.stderr)

    def test_a_merged_refresh_is_rechecked_once_and_older_ones_not_at_all(self) -> None:
        # The re-check merges whole trees, so make runs it once a refresh, and not for a batch whose range ends before
        # the new one's base.
        commit, through = self.batch_on_main()
        self.graph_pr(9, self.cosets)
        refreshed, _ = self.refresh(commit)
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", refreshed)
        self.bodies["10"] = "Graph: batch\n"
        self.merge(11, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "cosets_card"))
        count = ("import atexit; calls = []; check = batch.check_refresh; "
                 "batch.check_refresh = lambda *args: calls.append(args) or check(*args); "
                 "atexit.register(lambda: print(f'rechecks: {len(calls)}', file=sys.stderr))")
        result = self.tool("make", setup=count)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"Batch from {through} up to ", result.stdout)
        self.assertIn("rechecks: 1\n", result.stderr)
        # Past the next batch, the refreshed one is older than the base: verify of the new batch re-checks it once, for
        # its base, and the description's count of earlier batches does not re-check it.
        result = self.tool("verify", setup=count + "; batch.BODY_LIMIT = 10")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("rechecks: 1\n", result.stderr)

    def test_a_taxonomy_git_cannot_read_is_the_runners_problem(self) -> None:
        # r33's case: a valid merged refresh whose batch's taxonomy blob is unavailable, its path and object still in
        # the tree. That is the runner's to fix, never the merge's: base stops on it, listed as resolved or not, and
        # does not lose the batch; once the object is back, base finds the batch again.
        commit, through = self.batch_on_main()
        self.graph_pr(9, self.cosets)
        refreshed, _ = self.refresh(commit)
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", refreshed)
        merge = self.git("rev-parse", "HEAD")
        self.bodies["10"] = "Graph: batch\n"
        found = f"Last batch: {commit}, from {self.base} up to {through}."
        self.assertIn(found, self.tool("base").stdout)
        sha = self.git("rev-parse", f"{commit}:scripts/taxonomy.json")
        loose = self.root / ".git/objects" / sha[:2] / sha[2:]
        self.assertTrue(loose.is_file())
        aside = self.root.parent / f"{self.root.name}-{sha}"
        loose.rename(aside)
        self.addCleanup(lambda: aside.is_file() and aside.rename(loose))
        for listed in (False, True):
            if listed:
                # Written with the object back, as committing the checkout's taxonomy, the same bytes, writes it.
                aside.rename(loose)
                self.resolve(11, f"{merge} Listed, though its refresh is sound.")
                loose.rename(aside)
            with self.subTest(listed=listed):
                result = self.tool("base")
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(f"git failed while the tool re-checked the refresh {refreshed}, which says nothing of it",
                              result.stderr)
                self.assertNotIn("re-check fails", result.stderr)
                self.assertNotIn("No batch", result.stdout)
        aside.rename(loose)
        self.assertIn(found, self.tool("base").stdout)

    def resolve(self, number: int, *lines: str) -> str:
        """Merge a pull request that writes scripts/graph-batch-resolved.txt with a comment and *lines*."""
        return self.merge(number, lambda: self.write(batch.RESOLVED_PATH, "# Resolved merges.\n" + "".join(
            f"{line}\n" for line in lines)), "Graph: none\n")

    def test_a_resolved_merge_is_passed_over_and_the_next_batch_follows(self) -> None:
        # The review's case: a pull request whose head copies a refresh's subject stops base, make and verify. Once a
        # reviewed pull request lists its merge with a reason, all three pass over it, and the next batch is made and
        # verified; a claim the list does not name still stops them.
        commit, through = self.batch_on_main()
        bad, merge = self.land_head(10, batch.refresh_subject(commit, through) + "\n")
        clear = f"add {merge}, a space and the reason to scripts/graph-batch-resolved.txt in a reviewed pull request"
        for args in (("base",), ("make", "--base", self.base), ("verify", commit)):
            result = self.tool(*args)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn(f"{merge} merged {bad}, whose message is a refresh's, but its re-check fails", result.stderr)
            self.assertIn(clear, result.stderr)
        self.resolve(11, f"{merge} A documentation pull request whose head copied a refresh's subject.")
        self.assertEqual(self.tool("verify", commit).returncode, 0)
        result = self.tool("base")
        self.assertIn("No batch on this branch yet", result.stdout)
        self.assertNotIn("error:", result.stderr)
        result = self.tool("make", "--base", self.base)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.land(12, "batch-1")
        self.merge(13, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "after_resolved"))
        result = self.tool("base")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(self.tool("make").returncode, 0)
        self.git("reset", "-q", "--hard", "HEAD^")
        other, second = self.land_head(14, batch.refresh_subject(commit, through) + "\n", "Other docs.\n")
        for args in (("base",), ("make",)):
            result = self.tool(*args)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn(f"{second} merged {other}, whose message is a refresh's", result.stderr)

    def test_a_malformed_resolved_list_stops_base_make_and_verify(self) -> None:
        commit, through = self.batch_on_main()
        bad, merge = self.land_head(10, batch.refresh_subject(commit, through) + "\n")
        shape = ("is not a merge's full commit name, `synced` and a commit's or `withhold-pr` and a pull request's "
                 "number, one space and a reason")
        cases = [
            ([f"{merge[:12]} Short."], 2, shape),
            ([f"{merge.upper()} Upper case."], 2, shape),
            ([merge], 2, shape),
            ([f"{merge}  Two spaces."], 2, shape),
            ([f"{merge} Once.", f"{merge} Twice."], 3, f"lists {merge} again"),
            ([f"{bad} The pull request's own commit."], 2,
             f"lists {bad}, which is no merge of main's first-parent history"),
            ([f"{self.base} A commit of main that merges nothing."], 2,
             f"lists {self.base}, which is no merge of main's first-parent history"),
        ]
        for number, (lines, line, problem) in enumerate(cases, 20):
            with self.subTest(lines=lines):
                self.git("reset", "-q", "--hard", merge)
                head = self.resolve(number, *lines)
                for args in (("base",), ("make", "--base", self.base), ("verify", commit)):
                    result = self.tool(*args)
                    self.assertEqual(result.returncode, 1, result.stdout)
                    self.assertIn(f"scripts/graph-batch-resolved.txt, line {line}, at {head}, {problem}: fix it in a "
                                  "reviewed pull request", result.stderr)

    def test_a_claim_merged_before_the_last_batchs_through_stops_nothing(self) -> None:
        # The review's case: a claim that fails its re-check, merged before the commit the last batch was made on, is
        # no longer base's or make's concern, nor the description's count of earlier batches (make --bodies).
        self.lean_only_merges()
        bad, merge = self.land_head(10, batch.refresh_subject(self.base, self.base) + "\n")
        self.merge(11, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "before_batch"))
        unseen = "batch.REFRESH_ENVELOPE = batch.re.compile('(?!)')"
        result = self.tool("make", "--base", self.base, setup=unseen)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.land(12, "batch-1")
        self.merge(13, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "after_batch"))
        for args in (("base",), ("make",)):
            result = self.tool(*args)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertNotIn(merge, result.stderr)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_refreshed_batch_older_than_the_last_one_is_not_rechecked(self) -> None:
        # The review's case for the bound: a refreshed batch lands, then another batch; make of the batch after that
        # re-checks no refresh, as the older one's range ends before its base.
        commit, _ = self.batch_on_main()
        self.graph_pr(9, self.cosets)
        refreshed, _ = self.refresh(commit)
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", refreshed)
        self.bodies["10"] = "Graph: batch\n"
        self.merge(11, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "cosets_card"))
        self.assertEqual(self.tool("make").returncode, 0)
        self.land(12, "batch-2")
        self.merge(13, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "after_two"))
        count = ("import atexit; calls = []; check = batch.check_refresh; "
                 "batch.check_refresh = lambda *args: calls.append(args) or check(*args); "
                 "atexit.register(lambda: print(f'rechecks: {len(calls)}', file=sys.stderr))")
        for args in (("base",), ("make",)):
            result = self.tool(*args, setup=count)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("rechecks: 0\n", result.stderr)
        result = self.tool("verify", setup=count + "; batch.BODY_LIMIT = 10")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("rechecks: 0\n", result.stderr)

    def test_a_runners_rename_settings_change_no_merge(self) -> None:
        # The review's case: main renames a folder page the batch extends, and the refresh follows the rename. A runner
        # whose git configuration turns rename detection off, counts copies or caps it gets the same refresh, and the
        # same verify and base once it lands.
        commit, _ = self.batch_on_main()
        folder = "graph/roadmap/Algebra/groups/sylow-theorems"

        def rename() -> None:
            self.git("mv", f"{folder}/README.md", f"{folder}/index.md")
            self.cosets()

        self.graph_pr(9, rename)
        refreshed, description = self.refresh(commit)
        self.assertIn("sylow-count.md", self.git("show", f"{refreshed}:{folder}/index.md"))
        self.git("reset", "-q", "--hard", "HEAD")
        for key, value in (("merge.renames", "false"), ("diff.renames", "copies"), ("merge.directoryRenames", "true"),
                           ("merge.renameLimit", "1"), ("diff.renameLimit", "1")):
            self.git("config", key, value)
        self.assertNotEqual(self.conflicted("main", commit), ["scripts/wiki-sync.json"])
        again, repeated = self.refresh(commit)
        self.assertEqual(self.git("rev-parse", f"{again}^{{tree}}"), self.git("rev-parse", f"{refreshed}^{{tree}}"))
        self.assertEqual(repeated.replace(again, refreshed), description)
        result = self.tool("verify", refreshed)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", refreshed)
        self.bodies["10"] = "Graph: batch\n"
        self.merge(11, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "after_rename"))
        result = self.tool("base")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(commit, result.stdout)

    def test_every_command_reads_the_resolved_list_of_the_main_it_checks(self) -> None:
        # The review's case: a batch is made while a claim's merge is listed as resolved, and the listing is withdrawn
        # on main while that batch is open. base, make and verify of the batch then all refuse alike, by the list of the
        # main they check, though the claim lies before the batch's through. A valid batch listed too still counts.
        commit, through = self.batch_on_main()
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #9 from someone/batch-1", commit)
        direct = self.git("rev-parse", "HEAD")
        self.bodies["9"] = "Graph: batch\n"
        bad, merge = self.land_head(10, batch.refresh_subject(commit, through) + "\n", "Docs-only correction.\n")
        valid = f"{direct} A valid batch, listed to check that it still counts."
        self.resolve(11, f"{merge} A documentation pull request whose head copied a refresh's subject.", valid)
        result = self.tool("base")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"Last batch: {commit}, from {self.base} up to {through}.", result.stdout)
        later = self.merge(12, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "after_resolution"))
        result = self.tool("make")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        made = self.git("rev-parse", "HEAD")
        self.git("reset", "-q", "--hard", later)
        self.assertEqual(self.tool("verify", made).returncode, 0)
        self.resolve(13, valid)
        for args in (("base",), ("make",), ("verify", made)):
            result = self.tool(*args)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn(f"{merge} merged {bad}, whose message is a refresh's, but its re-check fails", result.stderr)

    def test_a_runners_merge_configuration_changes_no_merge(self) -> None:
        # The review's case: with merge.default=union, git merges the batch's digest lines with main's, so the refresh
        # looked needless, and once landed failed its re-check. Every setting that changes a merge is pinned and the
        # attributes come from the tree alone, so a runner with union as its default driver, renormalization, another
        # conflict style, attributes from outside the tree or a merge driver nothing names gets the same refresh,
        # verify and base, a landed refresh listed as resolved included. A driver a merge would run, or attributes in
        # $GIT_DIR/info/attributes, stop the tool instead, even for a listed merge.
        commit, _ = self.batch_on_main()
        main = self.graph_pr(9, self.cosets)
        refreshed, description = self.refresh(commit)
        union = self.root.parent / f"{self.root.name}-union-attributes"
        union.write_text("* merge=union\n")
        self.addCleanup(union.unlink, True)

        def stored(kind: str, data: str) -> str:
            command = ["hash-object", "-w", "--stdin"] if kind == "blob" else ["mktree"]
            return subprocess.run(["git", "-C", str(self.root), *command], input=data, capture_output=True, text=True,
                                  check=True).stdout.strip()

        elsewhere = stored("tree", f"100644 blob {stored('blob', '* merge=union\n')}\t.gitattributes\n")
        for key, value in (("merge.default", "union"), ("merge.renormalize", "true"), ("core.autocrlf", "true"),
                           ("merge.conflictStyle", "diff3"), ("core.attributesFile", str(union)),
                           ("attr.tree", elsewhere), ("merge.unused.driver", "false")):
            self.git("config", key, value)
        hostile = {**os.environ, "GIT_ATTR_SOURCE": elsewhere}
        self.assertEqual(self.conflicted(main, commit), [])
        result = self.tool("refresh", commit, env=hostile)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        again = re.search(r"Committed the refresh as ([0-9a-f]{40})", result.stdout).group(1)
        self.assertEqual(self.git("rev-parse", f"{again}^{{tree}}"), self.git("rev-parse", f"{refreshed}^{{tree}}"))
        self.assertEqual(result.stdout.replace(again, refreshed), description)
        result = self.tool("verify", refreshed, env=hostile)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", refreshed)
        land = self.git("rev-parse", "HEAD")
        self.bodies["10"] = "Graph: batch\n"
        self.resolve(11, f"{land} A valid refresh, listed to check that it still counts.")
        for env in (hostile, None):
            result = self.tool("base", env=env)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn(f"Last batch: {commit}", result.stdout)
        self.git("config", "merge.text.driver", "true")
        result = self.tool("base", env=hostile)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("git's configuration defines the merge driver text, which a merge would run instead of git's "
                      "own", result.stderr)
        self.git("config", "--unset", "merge.text.driver")
        info = Path(self.git("rev-parse", "--path-format=absolute", "--git-path", "info/attributes"))
        info.parent.mkdir(parents=True, exist_ok=True)
        info.write_text("# A comment is no attribute.\n* merge=union\n")
        result = self.tool("base")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"{info}, line 2 (`* merge=union`), is an active line", result.stderr)
        info.write_text("# A comment is no attribute.\n")
        self.assertEqual(self.tool("base").returncode, 0)
        # A driver the tree's own attributes name is one a merge would run: refused too, while merge.unused stays
        # harmless.
        self.merge(12, lambda: self.write("graph/.gitattributes", "*.md merge=custom\n"), "Graph: none\n")
        self.git("config", "merge.custom.driver", "true")
        check = "batch.merge_outside(batch.commit_of('HEAD')); print('outside: nothing')"
        result = self.tool("base", setup=check)
        self.assertIn("defines the merge driver custom, which a merge would run", result.stderr)
        self.git("config", "--unset", "merge.custom.driver")
        self.assertIn("outside: nothing", self.tool("base", setup=check).stdout)

    def test_an_active_info_attributes_line_stops_every_command_first(self) -> None:
        # The review's cases: verify of a batch from the commit it was made on merges nothing, yet a rule in
        # $GIT_DIR/info/attributes checks its pages out with CRLF, so the scoped check blamed every page; and every
        # narrower rule had a hole: a macro the file defines reaches a tracked use, a name it sets is a macro that some
        # tree defines, and `-diff` steers merge-tree's rename detection. Every command now refuses, before it does
        # anything, any line there but blank and comment lines, naming the file and the line.
        commit, through = self.batch_on_main()
        info = Path(self.git("rev-parse", "--path-format=absolute", "--git-path", "info/attributes"))
        info.parent.mkdir(parents=True, exist_ok=True)
        self.addCleanup(info.unlink, True)
        for rules, number, line in (
                ("*.md text eol=crlf\n", 1, "*.md text eol=crlf"), ("*.json -text\n", 1, "*.json -text"),
                ("*.md binary\n", 1, "*.md binary"), ("*.md !merge\n", 1, "*.md !merge"),
                ("*.lean filter=lfs\n", 1, "*.lean filter=lfs"), ("*.md pageformat\n", 1, "*.md pageformat"),
                ("[attr]docpage text eol=crlf\n", 1, "[attr]docpage text eol=crlf"),
                ("# Exports.\nREADME.md export-ignore\n", 2, "README.md export-ignore"),
                ("*.md -diff\n", 1, "*.md -diff"), ("*.md linguist-documentation\n", 1, "*.md linguist-documentation"),
                ("*.lean whitespace=-trailing\n", 1, "*.lean whitespace=-trailing"),
                ('\n  "Notes for text editors.md" export-ignore\n', 2, '"Notes for text editors.md" export-ignore'),
                ('\ufeff"Notes for text editors.md" export-ignore\n', 1, '"Notes for text editors.md" export-ignore')):
            with self.subTest(rules=rules):
                info.write_text(rules, encoding="utf-8")
                for args in (("base",), ("make", "--base", self.base), ("verify", commit), ("refresh", commit)):
                    result = self.tool(*args)
                    self.assertEqual(result.returncode, 1, result.stdout)
                    self.assertIn(f"error: {info}, line {number} (`{line}`), is an active line: git applies that file "
                                  "above the tree's own attributes", result.stderr)
                    self.assertNotIn("scoped check", result.stderr)
        # Blank and comment lines pass, after a byte order mark too, through a refresh and its verify.
        info.write_text("\ufeff# Kept empty on purpose.\n\n   \t\n  # An indented comment.\n#*.md text\n",
                        encoding="utf-8")
        self.assertEqual(self.tool("verify", commit).returncode, 0)
        self.graph_pr(9, self.cosets)
        refreshed, _ = self.refresh(commit)
        result = self.tool("verify", refreshed)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_an_info_rule_naming_a_macro_of_the_batchs_own_tree_is_refused(self) -> None:
        # The review's case: git reserves neither `whitespace` nor `linguist-documentation`, and the tree the batch was
        # made on defines each as a macro that checks Markdown out with CRLF, which main has since removed. A local
        # `*.md whitespace` would then change the batch's own checkout: every command refuses it first, and the batch
        # verifies again once the line is gone.
        self.write(".gitattributes", "[attr]linguist-documentation text eol=crlf\n[attr]whitespace text eol=crlf\n")
        self.base = self.commit("Define Markdown formatting profiles")
        commit, _ = self.batch_on_main()
        self.merge(9, lambda: self.git("rm", "-q", ".gitattributes"), "Graph: none\n")
        self.assertEqual(self.tool("verify", commit).returncode, 0)
        info = Path(self.git("rev-parse", "--path-format=absolute", "--git-path", "info/attributes"))
        info.parent.mkdir(parents=True, exist_ok=True)
        page = "graph/roadmap/Algebra/README.md"
        for name in ("linguist-documentation", "whitespace"):
            with self.subTest(name=name):
                info.write_text(f"*.md {name}\n")
                self.assertEqual(self.git("check-attr", f"--source={commit}", "text", "eol", "--", page).splitlines(),
                                 [f"{page}: text: set", f"{page}: eol: crlf"])
                result = self.tool("verify", commit)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(f"error: {info}, line 1 (`*.md {name}`), is an active line", result.stderr)
                self.assertNotIn("scoped check", result.stderr)
        info.unlink()
        self.assertEqual(self.tool("verify", commit).returncode, 0)

    def test_a_minus_diff_info_rule_is_refused_before_a_renaming_refresh(self) -> None:
        # The review's case: with no tracked attributes, `*.md -diff` in $GIT_DIR/info/attributes turns merge-tree's
        # detection of a page renamed with its line ends normalised into a deletion and an addition, so refresh and
        # verify refused a valid refresh. Both now refuse the line first, and once it is gone they give the same tree.
        folder = "graph/roadmap/Algebra/groups/sylow-theorems"
        page = self.root / folder / "README.md"
        first, rest = page.read_bytes().split(b"\n", 1)
        notes = b"".join(f"Documentation line {at:03d}: topic {at * at:05d}, with editorial notes.".encode()
                         + (b"\r\n" if at < 70 else b"\n") for at in range(100))
        page.write_bytes(first + b"\n\n" + notes + b"\n" + rest)
        self.base = self.commit("Expand the subject's introduction")
        commit, through = self.batch_on_main()

        def move() -> None:
            self.git("mv", f"{folder}/README.md", f"{folder}/index.md")
            moved = self.root / folder / "index.md"
            moved.write_bytes(moved.read_bytes().replace(b"\r\n", b"\n"))
            self.cosets()

        main = self.graph_pr(9, move)
        self.assertIn("R0", self.git("diff", "--name-status", "--find-renames", through, main, "--", folder))
        refreshed, _ = self.refresh(commit)
        tree = self.git("rev-parse", f"{refreshed}^{{tree}}")
        info = Path(self.git("rev-parse", "--path-format=absolute", "--git-path", "info/attributes"))
        info.parent.mkdir(parents=True, exist_ok=True)
        info.write_text("*.md -diff\n")
        for args in (("refresh", commit), ("verify", refreshed)):
            result = self.tool(*args)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertIn(f"error: {info}, line 1 (`*.md -diff`), is an active line", result.stderr)
            self.assertNotIn("merges cleanly", result.stderr)
        info.unlink()
        again, _ = self.refresh(commit)
        self.assertEqual(self.git("rev-parse", f"{again}^{{tree}}"), tree)
        result = self.tool("verify", refreshed)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def fake_git(self, script: str) -> dict:
        """An environment whose `git` runs *script*, a shell fragment, before the real git."""
        folder = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, folder, True)
        (folder / "git").write_text(f"#!/bin/sh\n{script}\nexec {shutil.which('git')} \"$@\"\n")
        (folder / "git").chmod(0o755)
        return {**os.environ, "PATH": f"{folder}{os.pathsep}{os.environ['PATH']}"}

    def test_an_old_git_stops_every_command_first(self) -> None:
        # The review's case: every merge passes --attr-source, new in git 2.41, whose merge-tree crash 2.43 fixed. An
        # older git stops every command before it does anything, naming the version; git 2.43 runs.
        commit, _ = self.batch_on_main()
        refused = "error: the tool needs git 2.43 or later, for the --attr-source its merges pass: this runner has "
        for version, exit, says in (("git version 2.42.0", 0, "git version 2.42.0"),
                                    ("git version 2.40.1 (Apple Git-143)", 0, "git version 2.40.1 (Apple Git-143)"),
                                    ("git version unknown", 0, "git version unknown"),
                                    ("git version 2.43junk", 0, "git version 2.43junk"),
                                    ("git version 2.52.0", 1, "no git that runs and says its version")):
            with self.subTest(version=version, exit=exit):
                old = self.fake_git(f'[ "$1" = --version ] && {{ echo "{version}"; exit {exit}; }}')
                for args in (("base",), ("make", "--base", self.base), ("verify", commit), ("refresh", commit)):
                    result = self.tool(*args, env=old)
                    self.assertEqual(result.returncode, 1, result.stdout)
                    self.assertIn(refused + says, result.stderr)
        # No git at all is refused too, without a traceback.
        alone = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, alone, True)
        result = self.tool("base", env={**os.environ, "PATH": str(alone)})
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(refused + "no git that runs and says its version", result.stderr)
        self.assertNotIn("Traceback", result.stderr)
        for version in ("git version 2.43.0", "git version 2.43.0.windows.1", "git version 2.43.0-rc1"):
            with self.subTest(version=version):
                current = self.fake_git(f'[ "$1" = --version ] && {{ echo "{version}"; exit 0; }}')
                result = self.tool("verify", commit, env=current)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_git_failure_in_a_recheck_is_the_runners_error(self) -> None:
        # The review's case: a merge-tree that fails, as an old git's could, while base re-checks a merged valid
        # refresh, is the runner's error, never the refresh's, so it stops base whether or not the merge is listed.
        commit, through = self.batch_on_main()
        self.graph_pr(9, self.cosets)
        refreshed, _ = self.refresh(commit)
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", refreshed)
        land = self.git("rev-parse", "HEAD")
        self.bodies["10"] = "Graph: batch\n"
        failing = self.fake_git('for arg in "$@"; do [ "$arg" = merge-tree ] && { echo "fatal: simulated" >&2; '
                                'exit 128; }; done')
        for listed in (False, True):
            with self.subTest(listed=listed):
                if listed:
                    self.resolve(11, f"{land} A valid refresh, listed to check that a failing git still stops base.")
                result = self.tool("base", env=failing)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(f"error: git merge-tree could not merge {commit} into ", result.stderr)
                self.assertIn("(exit 128: fatal: simulated): git itself failed, which says nothing of the commits",
                              result.stderr)
                self.assertNotIn("its re-check fails", result.stderr)
                result = self.tool("base")
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn(f"Last batch: {commit}, from {self.base} up to {through}.", result.stdout)

    def test_a_failing_ancestry_query_is_the_runners_error(self) -> None:
        # The review's case: `git merge-base --is-ancestor` answers 0 yes and 1 no; any other exit is git's failure.
        # Read as "no", it made base accuse a landed valid refresh, unlisted, and lose its batch, listed. It now stops
        # base as the runner's error either way, and with git as it is base finds the batch.
        commit, through = self.batch_on_main()
        self.graph_pr(9, self.cosets)
        refreshed, _ = self.refresh(commit)
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", refreshed)
        land = self.git("rev-parse", "HEAD")
        self.bodies["10"] = "Graph: batch\n"
        failing = self.fake_git('for arg in "$@"; do [ "$arg" = --is-ancestor ] && { echo "fatal: simulated" >&2; '
                                'exit 128; }; done')
        for listed in (False, True):
            with self.subTest(listed=listed):
                if listed:
                    self.resolve(11, f"{land} A valid refresh, listed to check that a failing git still stops base.")
                result = self.tool("base", env=failing)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn("error: git merge-base --is-ancestor ", result.stderr)
                self.assertIn("failed (exit 128: fatal: simulated): git itself failed", result.stderr)
                self.assertNotIn("its re-check fails", result.stderr)
                result = self.tool("base")
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                self.assertIn(f"Last batch: {commit}, from {self.base} up to {through}.", result.stdout)
        # So does a git whose listing of merge drivers fails, which once read as "none configured".
        drivers = self.fake_git('for arg in "$@"; do [ "$arg" = --get-regexp ] && { echo "fatal: simulated" >&2; '
                                'exit 128; }; done')
        result = self.tool("base", env=drivers)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("error: git config could not list the merge drivers (exit 128: fatal: simulated)", result.stderr)

    def test_a_failing_ancestry_query_stops_base_on_a_plain_batch_too(self) -> None:
        commit, through = self.batch_on_main()
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", commit)
        self.bodies["10"] = "Graph: batch\n"
        failing = self.fake_git('for arg in "$@"; do [ "$arg" = --is-ancestor ] && { echo "fatal: simulated" >&2; '
                                'exit 128; }; done')
        result = self.tool("base", env=failing)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("failed (exit 128: fatal: simulated): git itself failed", result.stderr)
        result = self.tool("base")
        self.assertIn(f"Last batch: {commit}, from {self.base} up to {through}.", result.stdout)

    def test_a_merge_without_the_taxonomy_is_the_claims_problem(self) -> None:
        # The review's case: with stock git, a merged claim whose batch removes scripts/taxonomy.json merges into main
        # with only the expected digest conflict, but the merged tree has no taxonomy. Read with a failing lookup, that
        # was the runner's error, which no listing could clear. It is now the claim's problem, named as such, and a
        # reviewed listing clears it for base and make --base.
        commit, through = self.batch_on_main()
        self.git("switch", "-q", "--detach", commit)
        self.git("rm", "-q", "scripts/taxonomy.json")
        stripped = self.git("commit-tree", self.git("write-tree"), "-p", through, "-m",
                            self.git("log", "-1", "--format=%B", commit))
        self.git("switch", "-q", "--discard-changes", "main")
        main = self.graph_pr(9, self.cosets)
        self.assertEqual(self.conflicted(main, stripped), ["scripts/wiki-sync.json"])
        claim = self.git("commit-tree", self.git("rev-parse", f"{main}^{{tree}}"), "-p", stripped, "-p", main, "-m",
                         batch.refresh_subject(stripped, main))
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", claim)
        merge = self.git("rev-parse", "HEAD")
        self.bodies["10"] = "Graph: batch\n"
        result = self.tool("base")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"{merge} merged {claim}, whose message is a refresh's, but its re-check fails: merged into "
                      f"{main}, the batch leaves no scripts/taxonomy.json. Until that merge is resolved", result.stderr)
        self.resolve(11, f"{merge} A refresh whose batch removed the taxonomy, understood and passed over.")
        result = self.tool("base")
        self.assertIn("No batch on this branch yet", result.stdout)
        self.assertNotIn("error:", result.stderr)
        result = self.tool("make", "--base", self.base)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_claim_whose_batch_places_a_module_with_no_title_is_the_claims_problem(self) -> None:
        # r33's case: a batch-shaped commit whose taxonomy places a module with no title. refresh refuses it as the
        # batch's problem, verify too, and once a refresh claim of it lands, base and make stop on that merge, naming
        # why, until a reviewed listing passes over it: no traceback anywhere.
        commit, through = self.batch_on_main()
        self.git("switch", "-q", "--detach", commit)
        path = self.root / "scripts/taxonomy.json"
        entry = '"MathlibExt/Algebra/Units": {"to": "Algebra/rings", "title": "Units of a ring"}'
        self.assertIn(entry, path.read_text())
        path.write_text(path.read_text().replace(entry, '"MathlibExt/Algebra/Units": {"to": "Algebra/rings"}'))
        self.git("add", "-A")
        untitled = self.git("commit-tree", self.git("write-tree"), "-p", through, "-m",
                            self.git("log", "-1", "--format=%B", commit))
        self.git("switch", "-q", "--discard-changes", "main")
        main = self.graph_pr(9, self.cosets)
        self.assertEqual(self.conflicted(main, untitled), ["scripts/wiki-sync.json"])
        said = ('scripts/taxonomy.json on the batch places MathlibExt/Algebra/Units as {"to": "Algebra/rings"}, not as '
                "make writes a placement: `to` and `title`, with an optional `folder`, each a string that is not blank")
        for command in ("refresh", "verify"):
            result = self.tool(command, untitled)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertNotIn("Traceback", result.stderr)
            self.assertIn(f"{said}; make a new batch" if command == "refresh" else "the entries of "
                          "MathlibExt/Algebra/Units differ", result.stderr)
        claim = self.git("commit-tree", self.git("rev-parse", f"{main}^{{tree}}"), "-p", untitled, "-p", main, "-m",
                         batch.refresh_subject(untitled, main))
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", claim)
        merge = self.git("rev-parse", "HEAD")
        self.bodies["10"] = "Graph: batch\n"
        for command in (("base",), ("make", "--base", self.base)):
            result = self.tool(*command)
            self.assertEqual(result.returncode, 1, result.stdout)
            self.assertNotIn("Traceback", result.stderr)
            self.assertIn(f"{merge} merged {claim}, whose message is a refresh's, but its re-check fails: {said}. "
                          "Until that merge is resolved", result.stderr)
        self.resolve(11, f"{merge} A refresh whose batch placed a module with no title, understood and passed over.")
        result = self.tool("base")
        self.assertIn("No batch on this branch yet", result.stdout)
        self.assertNotIn("error:", result.stderr)
        result = self.tool("make", "--base", self.base)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_head_with_a_refresh_subject_that_is_no_refresh_is_refused(self) -> None:
        # Its subject names another batch, or a main commit no later than the batch's own: no refresh, for refresh and
        # verify alike. And refresh refuses a head that is no batch at all.
        commit, through = self.batch_on_main()
        main = self.graph_pr(9, self.cosets)
        tree = self.git("rev-parse", f"{commit}^{{tree}}")
        heads = [self.git("commit-tree", tree, "-p", commit, "-p", second, "-m", subject)
                 for subject, second in ((batch.refresh_subject("c" * 40, main), main),
                                         (batch.refresh_subject(commit, through), through))]
        other = self.git("commit-tree", self.git("rev-parse", f"{through}^{{tree}}"), "-p", through, "-m", "Other")
        self.merge(10, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "cosets_card"))
        for head in heads:
            with self.subTest(head=head):
                result = self.tool("verify", head)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(f"{head} is not a batch of this checkout's main", result.stderr)
                self.assertIn("nor a refresh of one", result.stderr)
                result = self.tool("refresh", head)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(f"{head} is neither a batch of this checkout's main nor a refresh of one", result.stderr)
        result = self.tool("refresh", other)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"{other} is neither a batch of this checkout's main nor a refresh of one", result.stderr)

    def test_a_clean_merge_is_no_refresh(self) -> None:
        commit, _ = self.batch_on_main()
        main = self.merge(9, lambda: self.write("README.md", "Docs.\n"))
        self.assertEqual(self.conflicted(main, commit), [])
        # A merge of main into the batch, made by hand with refresh's message and tree git's own merge, which refresh
        # would never write: verify refuses it, and merged, it stops whoever reads main's batches.
        tree = self.git("merge-tree", "--write-tree", main, commit)
        head = self.git("commit-tree", tree, "-p", commit, "-p", main, "-m",
                        f"Refresh the graph-sync batch {commit[:12]} with main at {main[:12]}")
        result = self.tool("verify", head)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"{commit} merges cleanly into {main}: it needs no refresh", result.stderr)
        self.assertEqual(self.merged_batch(head), "refused")
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", head)
        result = self.tool("base")
        self.assertEqual(result.returncode, 1)
        self.assertIn(f"merged {head}, whose message is a refresh's, but its re-check fails: {commit} merges cleanly",
                      result.stderr)

    def trailing_change(self) -> None:
        """What a graph pull request merged after a batch was made writes beside the batch's files: a declaration's
        page, row and docstring digest, a placement, and a planned page listed on a folder page the batch extends, so
        that git cannot merge the links file, that folder page, scripts/taxonomy.json or scripts/wiki-sync.json."""
        self.cosets()
        self.place({"MathlibExt/Algebra/Quotients": {"to": "Algebra/groups", "title": "Group basics"}})
        self.planned("Algebra/groups/sylow-theorems/later.md", "af_" + "e1" * 12)

    @staticmethod
    def wanted_lines(path: str, was: bytes | None, ours: bytes | None, theirs: bytes | None) -> Counter:
        """The lines a hand resolution of the file *path* that git cannot merge keeps, each as many times, from the
        merge base's file and the two sides': a links file's rows by article id, a folder page's non-blank lines; each
        the side's that changes it, ours where both do."""
        def keyed(data: bytes | None) -> dict[str, tuple[str, ...]]:
            found: dict[str, list[str]] = {}
            for line in (data or b"").decode().split("\n"):
                if path.endswith(".jsonl"):
                    key = json.loads(line).get("id", line) if line.strip() else line
                elif not line.strip():
                    continue
                else:
                    key = line
                found.setdefault(key, []).append(line)
            return {key: tuple(lines) for key, lines in found.items()}

        before, mine, other = keyed(was), keyed(ours), keyed(theirs)
        want: Counter = Counter()
        for key in before.keys() | mine.keys() | other.keys():
            x, y, z = (side.get(key, ()) for side in (before, mine, other))
            want.update(z if y == x else y)
        return want

    def trailing(self, head: str, onto: str, commit: str, change=None, subject: str | None = None,
                 trailers: str | None = None) -> str:
        """A trailing merge of *onto* into *head*, the batch *commit* or a trailing merge of it, made by hand as batch
        6's pull request trails main: git's merge, each file git cannot merge resolved as the three-way merge of the two
        sides from their merge base, the JSON files key by key (three_way) and the others by taking git's conflict
        markers out and every line one side removed from the merge base, then *change*, if given, run on the checkout;
        with the subject that names *onto* and the batch, or *subject*, and the batch's trailers, or *trailers*. main is
        left where it was."""
        def stage(number: int, path: str) -> bytes | None:
            result = subprocess.run(["git", "-C", str(self.root), "show", f":{number}:{path}"], capture_output=True)
            return result.stdout if result.returncode == 0 else None

        self.git("switch", "-q", "--detach", head)
        subprocess.run(["git", "-C", str(self.root), "-c", "merge.conflictStyle=merge", "merge", "-q", "--no-ff",
                        "--no-commit", onto], capture_output=True)
        for path in self.git("diff", "--name-only", "--diff-filter=U").split():
            target = self.root / path
            was, ours, theirs = (stage(number, path) for number in (1, 2, 3))
            if path.endswith(".json"):
                # As Workflow resolves them: what refresh writes for the merge; ours where the two conflict.
                writer = batch.merge_digests if path == "scripts/wiki-sync.json" else batch.merge_placements
                try:
                    target.write_bytes(writer(was, ours, theirs).data)
                except batch.BatchError:
                    target.write_bytes(ours)
            else:
                # git's merge with its conflict markers taken out, each line kept as many times as the three-way
                # merge keeps it, in git's order, which keeps each side's.
                want = self.wanted_lines(path, was, ours, theirs)
                kept = []
                for line in target.read_text().split("\n"):
                    if line.startswith(("<<<<<<< ", "=======", ">>>>>>> ")):
                        continue
                    if want[line] > 0 or (not line.strip() and not path.endswith(".jsonl")):
                        want[line] -= 1
                        kept.append(line)
                target.write_text("\n".join(kept))
        if change:
            change()
        self.git("add", "-A")
        if trailers is None:
            trailers = "".join(f"{line}\n" for line in self.git("log", "-1", "--format=%B", commit).splitlines()
                               if line.startswith("Graph-sync-"))
        subject = subject or f"Merge main at {onto[:12]} into the graph-sync batch {commit[:12]}"
        self.git("commit", "-q", "--cleanup=verbatim", "-m", f"{subject}\n" + (f"\n{trailers}" if trailers else ""))
        link = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "main")
        return link

    def merged_batches(self) -> list[list]:
        """What graph_batch.merged_batches finds merged into main: [number, batch, base, through] for each batch."""
        result = subprocess.run([sys.executable, "-c", "import json, sys; sys.path.insert(0, 'scripts/graph'); import "
                                 "graph_batch as batch; "
                                 "print(json.dumps(batch.merged_batches(batch.commit_of('HEAD'))))"],
                                cwd=self.root, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads(result.stdout)

    def test_a_batch_merged_through_a_trailing_merge_is_the_last_batch(self) -> None:
        # Batch 6's case: main moves on beside the batch's own pages, rows, placements and digests, and the batch's pull
        # request trails it, its head a merge of main made by hand, each file git cannot merge resolved as the three-way
        # merge of both sides from their merge base: the batch's own removal of a placement stays removed. Landed, it is
        # the last batch, ending where the batch ends, and the next batch starts there.
        commit, through = self.batch_on_main()
        main = self.graph_pr(9, self.trailing_change)
        self.assertEqual(self.conflicted(main, commit), ["graph/links/Algebra.jsonl",
                                                         "graph/roadmap/Algebra/groups/sylow-theorems/README.md",
                                                         "scripts/taxonomy.json", "scripts/wiki-sync.json"])
        head = self.trailing(commit, main, commit)
        self.assertEqual(self.git("rev-list", "--parents", "-n", "1", head).split()[1:], [commit, main])
        wanted = "WantedExt/Algebra/SylowWanted"
        self.assertIn(wanted, json.loads(self.shown(main, "scripts/taxonomy.json"))["placements"])
        self.assertNotIn(wanted, json.loads(self.shown(head, "scripts/taxonomy.json"))["placements"])
        self.assertEqual(self.merged_batch(head), commit)
        # Before it lands: verify refuses the trailing head, which is no refresh, and base, run on its landing
        # simulated, finds the batch, as it will once the head has landed.
        result = self.tool("verify", head)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"error: {head} is not a batch of this checkout's main", result.stderr)
        tree = self.git("merge-tree", "--write-tree", "main", head)
        landing = self.git("commit-tree", tree, "-p", "main", "-p", head, "-m",
                           "Merge pull request #10 from someone/batch-1")
        result = self.tool("base", landing)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"Last batch: {commit}, from {self.base} up to {through}.", result.stdout)
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", head)
        self.bodies["10"] = "Graph: batch\n"
        following = self.merge(11, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "after_trailing"))
        result = self.tool("base")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"Last batch: {commit}, from {self.base} up to {through}.\nThe next batch starts from {through}.",
                      result.stdout)
        self.assertEqual(self.merged_batches(), [[10, commit, self.base, through]])
        result = self.tool("make")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"Batch from {through} up to {following}", result.stdout)
        made = self.git("rev-parse", "HEAD")
        self.git("reset", "-q", "--hard", following)
        result = self.tool("verify", made)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_a_batch_merged_through_two_trailing_merges_is_the_last_batch(self) -> None:
        # The batch's pull request trails main twice, the second merge on the first: the chain leads to the batch, which
        # stays the last one, from its own base up to its own through.
        commit, through = self.batch_on_main()
        first_main = self.graph_pr(9, self.trailing_change)
        first = self.trailing(commit, first_main, commit)
        again = ("Algebra/groups/sylow-theorems/again.md", "af_" + "e2" * 12)
        second_main = self.graph_pr(10, lambda: (self.add("library/MathlibExt/Algebra/Groups.lean", "cosets_card"),
                                                 self.planned(*again)))
        self.assertNotEqual(self.conflicted(second_main, first), [])
        second = self.trailing(first, second_main, commit)
        self.assertEqual(self.git("rev-list", "--parents", "-n", "1", second).split()[1:], [first, second_main])
        self.assertEqual(self.merged_batch(second), commit)
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #11 from someone/batch-1", second)
        self.bodies["11"] = "Graph: batch\n"
        self.merge(12, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "after_two_trailing"))
        result = self.tool("base")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"Last batch: {commit}, from {self.base} up to {through}.\nThe next batch starts from {through}.",
                      result.stdout)
        self.assertEqual(self.merged_batches(), [[11, commit, self.base, through]])

    def test_a_trailing_merge_from_before_the_move_is_rechecked_after_it(self) -> None:
        # GraphFolderReads' trailing merge, end to end: a batch's pull request trails main, each file git cannot merge
        # resolved by hand, and lands before the wiki's move from one folder to the other (blueprint/ to graph/; the
        # reverse once the fixtures are in graph/); main then moves the wiki and merges more Lean. From main after the
        # move, the trailing merge is re-checked in its commits' own folder, as git names their files (check_trail):
        # base finds the batch, verify passes on it, make starts where it ended and writes in the new folder, and verify
        # passes on that batch. A resolution that drops main's row stops base after the move, which names the links
        # file as git names it, in the old folder.
        old = batch.graph_folder.checkout(self.root)
        new = {"blueprint": "graph", "graph": "blueprint"}[old]
        links = f"{old}/links/Algebra.jsonl"
        commit, through = self.batch_on_main()
        main = self.graph_pr(9, self.trailing_change)
        self.assertIn(links, self.conflicted(main, commit))
        later_row = next(line for line in self.shown(main, links).decode().splitlines() if "e1" * 12 in line)

        def landed_then_moved(head: str, number: int) -> str:
            """Land *head* as pull request *number* on main at the graph pull request, then the wiki's move and a Lean
            pull request after it: the merge that landed *head*."""
            self.git("reset", "-q", "--hard", main)
            self.git("merge", "-q", "--no-ff", "-m", f"Merge pull request #{number} from someone/batch-1", head)
            self.bodies[str(number)] = "Graph: batch\n"
            landed = self.git("rev-parse", "HEAD")
            self.merge(number + 1, lambda: self.git("mv", old, new), body="The wiki's move\n")
            self.merge(number + 2, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", f"after_move_{number}"))
            self.assertFalse((self.root / old).exists())
            return landed

        head = self.trailing(commit, main, commit)
        self.assertEqual(self.merged_batch(head), commit)
        landed_then_moved(head, 10)
        following = self.git("rev-parse", "HEAD")
        result = self.tool("base")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"Last batch: {commit}, from {self.base} up to {through}.\nThe next batch starts from {through}.",
                      result.stdout)
        result = self.tool("verify", commit)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"{commit} is the batch from {self.base} up to {through}", result.stdout)
        result = self.tool("make")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn(f"Batch from {through} up to {following}", result.stdout)
        made = self.git("rev-parse", "HEAD")
        changed = self.git("diff", "--name-only", following, made).splitlines()
        self.assertIn(f"{new}/roadmap/Algebra/groups/group-basics/after-move-10.md", changed)
        self.assertEqual([path for path in changed if path.startswith(f"{old}/")], [])
        result = self.tool("verify", made)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

        def drop_later_row() -> None:
            target = self.root / links
            self.assertEqual(target.read_text().count(later_row + "\n"), 1)
            target.write_text(target.read_text().replace(later_row + "\n", ""))

        bad = self.trailing(commit, main, commit, change=drop_later_row)
        landed = landed_then_moved(bad, 20)
        result = self.tool("base")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"{landed} merged {bad}, whose message is a trailing merge's, but its re-check fails: {bad} does "
                      f"not resolve {links} as the three-way merge of {commit} and {main} from {through}: its lines "
                      "are not the three-way merge of its parents' from their merge base, each as many times: it lacks "
                      "1 and has 0 more", result.stderr)

    def test_a_trailing_merge_its_recheck_refuses_stops_base_unless_resolved(self) -> None:
        # A merged head whose first line is a trailing merge's but that is no such merge, or whose re-check fails, stops
        # base, naming its merge, rather than let the next batch restart from the batch before; once a reviewed pull
        # request lists that merge as resolved, base passes over it. Among the resolutions refused: a union, which keeps
        # what one side removed, and any for a conflict that the three-way rule leaves to no one, a removal against a
        # change included. A trailing merge stands on the batch or on a trailing merge, never on a refresh, and each
        # merges a later commit of main than the one before.
        sylow = "Algebra/groups/sylow-theorems"
        gone, later = ((f"{sylow}/{name}.md", "af_" + digits * 12)
                       for name, digits in (("gone", "e0"), ("later", "e1")))
        self.planned(*gone)
        self.base = self.commit("a planned page that main removes later")
        commit, through = self.batch_on_main()
        main = self.graph_pr(9, self.trailing_change)
        topic = self.git("rev-parse", f"{main}^2")
        readme, links, digests, taxonomy = (f"graph/roadmap/{sylow}/README.md", "graph/links/Algebra.jsonl",
                                            "scripts/wiki-sync.json", "scripts/taxonomy.json")
        page, wanted = "graph/roadmap/Algebra/rings/units-of-a-ring/units.md", "WantedExt/Algebra/SylowWanted"
        cosets = json.loads(self.shown(main, digests))["docstrings"]["Ext.cosets"]
        row = json.dumps({"subject": [{"type": "generic", "uri": f"../roadmap/{sylow}/stray.md"}],
                          "id": "af_" + "f0" * 12})
        gone_row = next(line for line in self.shown(through, links).decode().splitlines() if gone[1] in line)
        later_row = next(line for line in self.shown(main, links).decode().splitlines() if "e1" * 12 in line)

        def edit(path: str, old: str, new: str) -> None:
            target = self.root / path
            self.assertEqual(target.read_text().count(old), 1)
            target.write_text(target.read_text().replace(old, new))

        def append(path: str, line: str) -> None:
            target = self.root / path
            target.write_text(target.read_text() + line + "\n")

        def placed(key: str, value: dict) -> None:
            state = json.loads((self.root / taxonomy).read_text())
            state["placements"][key] = value
            (self.root / taxonomy).write_text(self.taxonomy_text(state))

        def other_digest() -> None:
            state = self.root / digests
            values = json.loads(state.read_text())["docstrings"]
            state.write_text(json.dumps({"docstrings": dict(sorted({**values, "Ext.fields": "0" * 16}.items()))},
                                        indent=0, ensure_ascii=False) + "\n")

        def remove_gone() -> None:
            (self.root / "graph/roadmap" / gone[0]).unlink()
            edit(readme, "- [Gone](gone.md)\n", "")
            edit(links, gone_row + "\n", "")

        def main_with(number: int, change) -> str:
            self.git("reset", "-q", "--hard", through)
            return self.merge(number, change)

        def trail(setup=None, **options):
            def build() -> tuple[str, str]:
                onto = setup() if setup else main
                return self.trailing(commit, onto, commit, **options), onto
            return build

        def on_a_refresh() -> tuple[str, str]:
            self.git("reset", "-q", "--hard", through)
            self.graph_pr(130, self.cosets)
            refreshed, _ = self.refresh(commit)
            onto = self.graph_pr(131, lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "cosets_card"))
            return self.trailing(refreshed, onto, commit), onto

        def main_again() -> tuple[str, str]:
            first = self.trailing(commit, main, commit)
            return self.git("commit-tree", f"{first}^{{tree}}", "-p", first, "-p", main, "-m",
                            self.git("log", "-1", "--format=%B", first)), main

        shape = lambda head, onto: (
            "it is no trailing merge of a batch of main: a merge whose first parent is the batch or a trailing merge "
            "of it, whose second is a later commit of main's first-parent history than the one the first parent "
            "stands on, with the subject that names it and the batch")
        three_way = lambda path, why: lambda head, onto: (
            f"{head} does not resolve {path} as the three-way merge of {commit} and {onto} from {through}: {why}")
        entries, rows = ("its " + kind + " are not the three-way merge of its parents' from their merge base, each as "
                         "many times: it lacks {} and has {} more" for kind in ("entries", "lines"))
        written = "it is not, byte for byte, the file refresh writes for that merge, the "
        keys, placements = written + "digests merged key by key", written + "placements merged placement by placement"

        def reserialise(path: str) -> None:
            target = self.root / path
            target.write_text(json.dumps(json.loads(target.read_text()), indent=4, sort_keys=True) + "\n")

        def readme_main(number: int) -> str:
            """A main whose folder page git cannot merge with the batch's."""
            return main_with(number, lambda: (remove_gone(), self.planned(*later)))

        def lines_of(path: str, change) -> None:
            target = self.root / path
            target.write_text("\n".join(change(target.read_text().split("\n"))))

        cases = [
            ("reverses a folder page's entries",
             trail(lambda: readme_main(126), change=lambda: lines_of(readme, lambda lines: lines[::-1])),
             three_way(readme, "it does not keep the order its first parent gives its entries")),
            ("lists a folder page's entry twice",
             trail(lambda: readme_main(127), change=lambda: append(readme, "- [Later](later.md)")),
             three_way(readme, entries.format(0, 1))),
            ("lists a row twice", trail(change=lambda: append(links, later_row)), three_way(links, rows.format(0, 1))),
            ("writes a row with other spacing",
             trail(change=lambda: edit(links, later_row, json.dumps(json.loads(later_row), separators=(",", ":")))),
             three_way(links, rows.format(1, 1))),
            ("re-serialises the digests", trail(change=lambda: reserialise(digests)), three_way(digests, keys)),
            ("re-serialises the taxonomy", trail(change=lambda: reserialise(taxonomy)),
             three_way(taxonomy, placements)),
            ("makes a folder page executable",
             trail(lambda: readme_main(128), change=lambda: (self.root / readme).chmod(0o755)),
             lambda head, onto: f"{head} gives {readme} the mode 100755, where {commit} gives it 100644 and {onto} "
                                "100644: a trailing merge keeps a resolved file's mode"),
            ("drops a folder page's entry main added",
             trail(lambda: main_with(125, lambda: (remove_gone(), self.planned(*later))),
                   change=lambda: edit(readme, "- [Later](later.md)\n", "")),
             three_way(readme, entries.format(1, 0))),
            ("keeps a folder page's entry main removed",
             trail(lambda: main_with(122, remove_gone), change=lambda: append(readme, "- [Gone](gone.md)")),
             three_way(readme, entries.format(0, 1))),
            ("adds a row", trail(change=lambda: append(links, row)), three_way(links, rows.format(0, 1))),
            ("keeps a row main removed",
             trail(lambda: main_with(123, remove_gone), change=lambda: append(links, gone_row)),
             three_way(links, rows.format(0, 1))),
            ("drops a row main added", trail(change=lambda: edit(links, later_row + "\n", "")),
             three_way(links, rows.format(1, 0))),
            ("changes a digest", trail(change=lambda: edit(digests, cosets, "f" * 16)), three_way(digests, keys)),
            ("keeps a placement the batch removed",
             trail(change=lambda: placed(wanted, json.loads(self.shown(through, taxonomy))["placements"][wanted])),
             three_way(taxonomy, placements)),
            ("takes one of two digests both sides add", trail(lambda: main_with(120, other_digest)),
             three_way(digests, "the batch and main change the docstring digest of 1 declaration differently in "
                                "scripts/wiki-sync.json: Ext.fields")),
            ("resolves a placement the batch removes and main changes",
             trail(lambda: main_with(124, lambda: self.place({wanted: {"to": "Algebra/groups",
                                                                       "title": "Sylow, wanted"}}))),
             three_way(taxonomy, f"the batch and main place 1 module differently in scripts/taxonomy.json: {wanted}")),
            ("resolves a page", trail(lambda: main_with(121, lambda: self.write(page, "# Units\n\nAnother page.\n"))),
             lambda head, onto: f"git cannot merge {page} when {head} merges {onto} into {commit}, which a trailing "
                                "merge may not resolve"),
            ("changes a file git merges cleanly",
             trail(change=lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "smuggled")),
             lambda head, onto: f"{head} changes library/MathlibExt/Algebra/Groups.lean, which git merges cleanly from "
                                f"{commit} and {onto}"),
            ("merges a commit off main's first-parent history", trail(lambda: topic), shape),
            ("names another batch", trail(subject=f"Merge main at {main[:12]} into the graph-sync batch {'c' * 12}"),
             shape),
            ("names another commit of main",
             trail(subject=f"Merge main at {through[:12]} into the graph-sync batch {commit[:12]}"), shape),
            ("stands on a refresh", on_a_refresh, shape),
            ("merges the same commit of main again", main_again, shape),
            ("drops a trailer", trail(trailers=f"Graph-sync-base: {self.base}\n"),
             lambda head, onto: f"{head} does not carry the trailers of the batch {commit}, byte for byte"),
            ("adds a space to a trailer",
             trail(trailers=f"Graph-sync-base: {self.base} \nGraph-sync-through: {through}\n"),
             lambda head, onto: f"{head} does not carry the trailers of the batch {commit}, byte for byte"),
        ]
        for number, (name, build, problem) in enumerate(cases, 20):
            with self.subTest(case=name):
                self.git("reset", "-q", "--hard", main)
                head, onto = build()
                self.assertEqual(self.merged_batch(head), "refused")
                self.git("merge", "-q", "--no-ff", "-m", f"Merge pull request #{number} from someone/batch-1", head)
                merge = self.git("rev-parse", "HEAD")
                self.bodies[str(number)] = "Graph: batch\n"
                result = self.tool("base")
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(f"{merge} merged {head}, whose message is a trailing merge's, but its re-check fails: "
                              f"{problem(head, onto)}. Until that merge is resolved", result.stderr)
                self.resolve(number + 50, f"{merge} A trailing merge that the tool refuses, understood.")
                result = self.tool("base")
                self.assertIn("No batch on this branch yet", result.stdout)
                self.assertNotIn("re-check fails", result.stderr)

    def test_a_merged_head_that_carries_a_batchs_trailers_is_a_batch_or_stops_base(self) -> None:
        # Charles's condition: a merged head whose message carries a batch's trailers is a batch, a refresh or a
        # trailing merge, or base stops on it. The same merge of main into the batch, with the trailing merge's subject,
        # is the batch; with another subject, it stops base, as does a commit of one parent that copies the trailers;
        # without the trailers, it is an ordinary pull request, as is a subject that only starts as a trailing merge's.
        commit, through = self.batch_on_main()
        main = self.graph_pr(9, self.trailing_change)
        trailed = self.trailing(commit, main, commit)
        tree, trailers = self.git("rev-parse", f"{trailed}^{{tree}}"), self.git("log", "-1", "--format=%B", trailed)
        trailers = trailers.split("\n\n", 1)[1]
        plain = "Merge branch 'main' into viviencabannes/graph-sync-batch-6"
        heads = {subject: self.git("commit-tree", tree, *parents, "-m", subject)
                 for subject, parents in ((f"{plain}\n\n{trailers}", ("-p", commit, "-p", main)),
                                          (f"Copy the batch\n\n{trailers}", ("-p", main)),
                                          (plain, ("-p", commit, "-p", main)),
                                          (f"Merge main at {main[:12]}", ("-p", commit, "-p", main)))}
        self.assertEqual(self.merged_batch(trailed), commit)
        self.assertEqual([self.merged_batch(head) for head in heads.values()], ["refused", "refused", None, None])
        claim = heads[f"{plain}\n\n{trailers}"]
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #10 from someone/batch-1", claim)
        merge = self.git("rev-parse", "HEAD")
        result = self.tool("base")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"{merge} merged {claim}, whose message is a batch's, but its re-check fails: it carries "
                      "Graph-sync trailers, but it is neither a batch of main", result.stderr)
        self.git("reset", "-q", "--hard", main)
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #11 from someone/batch-1", heads[plain])
        result = self.tool("base")
        self.assertIn("No batch on this branch yet", result.stdout)
        self.assertNotIn("re-check fails", result.stderr)

    def squash(self, number: int, change, body: str) -> str:
        """Land pull request *number*, whose branch makes *change*, as a squash on main: one commit of one parent whose
        first line is `Squashes #N at <the pull request's head>`."""
        self.git("switch", "-q", "-c", f"topic-{number}")
        change()
        head = self.commit(f"Pull request {number}")
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--squash", head)
        self.bodies[str(number)] = body
        return self.commit(f"Squashes #{number} at {head}")

    def trees(self, pulls: list[tuple]) -> tuple[str, list[str]]:
        """Merge the pull requests *pulls*, each a number, a change, a description and, for a fix-merge, a review fix
        (review_fix), with the merge queue's merges on a line of integrated trees that starts from main, then that line
        onto main with a merge of trees: (that merge, the pull requests' merges)."""
        start = self.git("rev-parse", "main")
        self.git("switch", "-q", "-c", "trees")
        inner = []
        for number, change, body, *fix in pulls:
            self.git("switch", "-q", "-c", f"topic-{number}")
            change()
            self.commit(f"Pull request {number}")
            if fix:
                self.review_fix(fix[0])
            self.git("switch", "-q", "trees")
            self.git("merge", "-q", "--no-ff", "-m", f"Merge pull request #{number} from someone/topic-{number}",
                     f"topic-{number}")
            inner.append(self.git("rev-parse", "HEAD"))
            self.bodies[str(number)] = body
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", f"Merge internal-main trees 13 and 14 onto main {start[:12]}", "trees")
        return self.git("rev-parse", "HEAD"), inner

    def review_fix(self, fix) -> str:
        """Commit *fix*, run on the checkout, on the pull request's head as a review fix: one commit of one parent whose
        message starts as graph_batch.REVIEW_FIX says."""
        fix()
        self.git("add", "-A")
        self.git("commit", "-q", "--author=Atlas reviewers <reviewers@example.invalid>", "-m",
                 f"{batch.REVIEW_FIX} give the claimed page its declaration")
        return self.git("rev-parse", "HEAD")

    def fix_merge(self, number: int, change, fix, body: str) -> str:
        """Land pull request *number*, whose branch makes *change*, as a fix-merge on main: a merge queue's merge whose
        second parent is a review fix (review_fix) on the pull request's head."""
        self.git("switch", "-q", "-c", f"topic-{number}")
        change()
        self.commit(f"Pull request {number}")
        self.review_fix(fix)
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", f"Merge pull request #{number} from someone/topic-{number}",
                 f"topic-{number}")
        self.bodies[str(number)] = body
        return self.git("rev-parse", "HEAD")

    def merged_list(self, base: str, head: str = "HEAD") -> dict:
        """What scripts/landing/merged_list.py prints for the pull requests merged after *base*, up to *head*."""
        result = subprocess.run([sys.executable, str(SCRIPTS.parent / "landing" / "merged_list.py"), base, head], cwd=self.root,
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads(result.stdout)

    def merged_file(self, data: dict) -> str:
        path = self.root.parent / f"{self.root.name}-merged.json"
        self.addCleanup(path.unlink, True)
        path.write_text(json.dumps(data))
        return str(path)

    def test_a_merged_pr_list_adds_squashes_and_merges_of_trees(self) -> None:
        # Workflow's internal-main: besides the merge queue's merges, one pull request lands as a squash and two within
        # a merge of integrated trees. merged_list.py lists all of them from git alone; with that list, make reads the
        # squash's `Graph:` claim, linking the planned page to the declaration the squash added, and the squash's and
        # the tree's `Place:` lines, none of which it sees otherwise, and verify needs the same list.
        claimed = "af_" + "c5" * 12
        self.planned("Algebra/groups/group-basics/squashed-claim.md", claimed)
        self.base = self.commit("a planned page that a squashed pull request names")
        self.lean_only_merges()
        merges = self.git("log", "--first-parent", "--reverse", "--format=%H", f"{self.base}..HEAD").split()
        squashed = self.squash(5, lambda: (self.module("library/MathlibExt/Algebra/Squashed.lean", ["squashed_one"]),
                                           self.add("library/MathlibExt/Algebra/Groups.lean", "squashed_claim")),
                               f"Graph: {claimed}\nPlace: MathlibExt/Algebra/Squashed -> Algebra/rings\n")
        tree, inner = self.trees([(6, lambda: self.module("library/MathlibExt/Algebra/InTree.lean", ["in_tree"]),
                                   "Place: MathlibExt/Algebra/InTree -> Algebra/groups\n"),
                                  (7, lambda: self.write("notes.txt", "Notes.\n"), "Graph: none\n")])
        head = self.git("rev-parse", "HEAD")
        self.assertEqual(self.git("rev-list", "--parents", "-n", "1", squashed).split()[1:], [merges[-1]])
        self.assertEqual(self.git("rev-list", "--parents", "-n", "1", tree).split()[1:2], [squashed])
        listing = self.merged_list(self.base)
        self.assertEqual(listing, {"schema": "atlas-merged/v1", "head": head, "merged": [
            *({"number": number, "commit": commit, "kind": "merge"} for number, commit in enumerate(merges, 1)),
            {"number": 5, "commit": squashed, "kind": "squash"},
            {"number": 6, "commit": inner[0], "kind": "merge"}, {"number": 7, "commit": inner[1], "kind": "merge"}]})
        path = self.merged_file(listing)
        # They count as merged for a release's check too (merged_numbers), as the merge queue's merges do.
        counted = subprocess.run([sys.executable, "-c", "import sys; from pathlib import Path; sys.path.insert(0, "
                                  "'scripts/graph'); import graph_batch as batch; numbers = lambda: sorted(batch."
                                  "merged_numbers(sys.argv[3]) & {4, 5, 6, 7}); before = numbers(); batch.use_merged("
                                  "Path(sys.argv[1]), sys.argv[2], sys.argv[3], Path('bodies.json')); "
                                  "print(before, numbers())", path,
                                  self.base, head], cwd=self.root, capture_output=True, text=True)
        self.assertEqual(counted.stdout, "[4] [4, 5, 6, 7]\n", counted.stderr)
        placed = {}
        for extra in ((), ("--merged", path)):
            result = self.tool("make", "--base", self.base, *extra)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            placed[extra] = self.placements(), self.rows()[claimed]
            if extra:
                break
            self.git("reset", "-q", "--hard", head)
        # Without the list, the squash and the tree's pull requests are not read: their modules stay unplaced, and the
        # planned page the squash names stays planned.
        self.assertNotIn("object", placed[()][1])
        self.assertEqual(placed[("--merged", path)][1]["object"], [{"location": {"declaration": "Ext.squashed_claim"}}])
        placed = {extra: found for extra, (found, _) in placed.items()}
        self.assertNotIn("MathlibExt/Algebra/Squashed", placed[()])
        self.assertNotIn("MathlibExt/Algebra/InTree", placed[()])
        with_list = placed[("--merged", path)]
        self.assertEqual(with_list["MathlibExt/Algebra/Squashed"]["to"], "Algebra/rings")
        self.assertEqual(with_list["MathlibExt/Algebra/InTree"]["to"], "Algebra/groups")
        result = self.tool("verify", "--merged", path)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        result = self.tool("verify")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("the batch's scripts/taxonomy.json is not main's with the placement plan applied: the entries of "
                      "MathlibExt/Algebra/InTree, MathlibExt/Algebra/Squashed differ", result.stderr)

    def mixed_trees(self) -> tuple[str, dict[int, str], str]:
        """A merge of integrated trees onto main, shaped as Workflow's: on its line of trees, a merge queue's merge of
        #6, a fix-merge of #7, a squash of #8, `Squashes #8 at <head>`, a commit of one parent whose first line is the
        merge queue's merge's for #9, a `Merge branch` merge of a side line whose one commit claims to squash #10, and
        a plain commit: (the merge of trees, the commit of each pull request by its number, the side line's commit)."""
        start = self.git("rev-parse", "main")
        self.git("switch", "-q", "-c", "trees")
        commits = {}
        for number, change, body, fix in (
                (6, lambda: self.module("library/MathlibExt/Algebra/TreeMerged.lean", ["tree_merged"]),
                 "Place: MathlibExt/Algebra/TreeMerged -> Algebra/groups\n", None),
                (7, lambda: self.write("notes.txt", "Notes.\n"),
                 "Place: MathlibExt/Algebra/TreeFixed -> Algebra/groups\n",
                 lambda: self.module("library/MathlibExt/Algebra/TreeFixed.lean", ["tree_fixed"]))):
            self.git("switch", "-q", "-c", f"topic-{number}")
            change()
            self.commit(f"Pull request {number}")
            if fix:
                self.review_fix(fix)
            self.git("switch", "-q", "trees")
            self.git("merge", "-q", "--no-ff", "-m", f"Merge pull request #{number} from someone/topic-{number}",
                     f"topic-{number}")
            commits[number] = self.git("rev-parse", "HEAD")
            self.bodies[str(number)] = body
        self.git("switch", "-q", "-c", "topic-8")
        self.module("library/MathlibExt/Algebra/TreeSquashed.lean", ["tree_squashed"])
        pull = self.commit("Pull request 8")
        self.git("switch", "-q", "trees")
        self.git("merge", "-q", "--squash", pull)
        commits[8] = self.commit(f"Squashes #8 at {pull}")
        self.bodies["8"] = "Place: MathlibExt/Algebra/TreeSquashed -> Algebra/rings\n"
        self.module("library/MathlibExt/Algebra/TreeRebased.lean", ["tree_rebased"])
        commits[9] = self.commit("Merge pull request #9 from someone/topic-9")
        self.bodies["9"] = "Place: MathlibExt/Algebra/TreeRebased -> Algebra/rings\n"
        self.git("switch", "-q", "-c", "side")
        self.write("side.txt", "A side line.\n")
        side = self.commit(f"Squashes #10 at {pull[:12]}")
        self.git("switch", "-q", "trees")
        self.git("merge", "-q", "--no-ff", "-m", "Merge branch side", "side")
        self.write("tidy.txt", "Tidied.\n")
        self.commit("Tidy the line of trees")
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", f"Merge internal-main trees 21 to 23 onto main {start[:12]}",
                 "trees")
        return self.git("rev-parse", "HEAD"), commits, side

    def test_a_merge_of_trees_is_read_by_the_first_parent_rules(self) -> None:
        # merged_list.py reads a merge of trees' line by the rules of the first-parent history: merges, fix-merges and
        # both kinds of squash, nothing for a `Merge branch` merge or a plain commit. With that list, make reads the
        # descriptions of the squashes within the merge of trees, as of its merges, and verify agrees; without it,
        # neither.
        self.lean_only_merges()
        merges = self.git("log", "--first-parent", "--reverse", "--format=%H", f"{self.base}..HEAD").split()
        trees, commits, _ = self.mixed_trees()
        head = self.git("rev-parse", "HEAD")
        listing = self.merged_list(self.base)
        self.assertEqual(listing, {"schema": "atlas-merged/v1", "head": head, "merged": [
            *({"number": number, "commit": commit, "kind": "merge"} for number, commit in enumerate(merges, 1)),
            *({"number": number, "commit": commits[number], "kind": kind}
              for number, kind in ((6, "merge"), (7, "fix-merge"), (8, "squash"), (9, "squash")))]})
        path = self.merged_file(listing)
        result = self.tool("make", "--base", self.base, "--merged", path)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        placed = self.placements()
        self.assertEqual({module: placed[f"MathlibExt/Algebra/{module}"]["to"]
                          for module in ("TreeMerged", "TreeFixed", "TreeSquashed", "TreeRebased")},
                         {"TreeMerged": "Algebra/groups", "TreeFixed": "Algebra/groups",
                          "TreeSquashed": "Algebra/rings", "TreeRebased": "Algebra/rings"})
        result = self.tool("verify", "--merged", path)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.git("reset", "-q", "--hard", head)
        result = self.tool("make", "--base", self.base)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertFalse({f"MathlibExt/Algebra/{module}" for module in ("TreeMerged", "TreeSquashed")}
                         & self.placements().keys())

    def test_a_merged_pr_list_gives_every_entry_of_a_merge_of_trees(self) -> None:
        # The list is exactly git's own entries: make and verify refuse one that leaves out a merge or a squash within
        # a merge of trees, renumbers one, calls its fix-merge a merge, lists only the first-parent history's pull
        # requests, as a list made before merges of trees were read, or adds a commit git gives as no pull request's,
        # as the side line's commit that claims a squash.
        self.lean_only_merges()
        trees, commits, side = self.mixed_trees()
        head = self.git("rev-parse", "HEAD")
        good = self.merged_list(self.base)
        where = f"on the line of trees that {trees} merges on {head}'s first-parent history"

        def without(*numbers: int) -> dict:
            return {**good, "merged": [entry for entry in good["merged"] if entry["number"] not in numbers]}

        def with_entry(of: int, **fields) -> dict:
            return {**good, "merged": [{**entry, **fields} if entry["number"] == of else entry
                                       for entry in good["merged"]]}

        cases = [
            ("leaves out a merge within the merge of trees", without(6),
             f"leaves out {commits[6]}, the merge of #6 {where}"),
            ("leaves out a squash within the merge of trees", without(8),
             f"leaves out {commits[8]}, the squash of #8 {where}"),
            ("renumbers a squash within the merge of trees", with_entry(8, number=88),
             f"lists {commits[8]} as a squash of #88, which it is not"),
            ("renumbers a merge within the merge of trees", with_entry(6, number=66),
             f"lists {commits[6]} as the merge of #66, which it is not"),
            ("calls a fix-merge within the merge of trees a merge", with_entry(7, kind="merge"),
             f"lists {commits[7]} as the merge of #7, but it is the fix-merge of #7 {where}"),
            ("lists the first-parent history's pull requests alone", without(6, 7, 8, 9),
             f"leaves out {commits[6]}, the merge of #6 {where}"),
            ("adds a commit that is no pull request's", {**good, "merged": [*good["merged"], {
                "number": 10, "commit": side, "kind": "squash"}]},
             f"lists {side}, which git's history after {self.base} up to {head} gives as no pull request's merge or "
             "squash"),
        ]
        for name, data, problem in cases:
            with self.subTest(case=name):
                path = self.merged_file(data)
                result = self.tool("make", "--base", self.base, "--merged", path)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(f"error: --merged {path} {problem}", result.stderr)
                self.assertEqual((self.git("rev-parse", "HEAD"), self.git("status", "--porcelain")), (head, ""))
        # A squash may be listed as a fix-squash: git cannot tell the two apart.
        fix_squash = self.merged_file(with_entry(8, kind="fix-squash"))
        result = self.tool("make", "--base", self.base, "--merged", fix_squash)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        path = self.merged_file(cases[1][1])
        result = self.tool("verify", "--merged", path)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"error: --merged {path} {cases[1][2]}", result.stderr)

    def test_a_merge_of_trees_within_a_merge_of_trees_stops_the_list(self) -> None:
        # A merge of trees on the line another merges, one that is no landing carried onto an older main (its first
        # parent is the line's own commit, not a state of main): merged_list.py and the list's check stop on it, naming
        # it, rather than skip its pull requests.
        self.lean_only_merges()
        start = self.git("rev-parse", "main")
        self.git("switch", "-q", "-c", "trees")
        self.write("tree.txt", "The tree's own line.\n")
        self.commit("Start tree 21")
        self.git("switch", "-q", "-c", "inner-trees")
        self.write("inner.txt", "An inner line.\n")
        self.commit("An inner line of trees")
        self.git("switch", "-q", "trees")
        self.git("merge", "-q", "--no-ff", "-m", "Merge internal-main tree 20 into tree 21", "inner-trees")
        nested = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", f"Merge internal-main trees 21 onto main {start[:12]}", "trees")
        trees = self.git("rev-parse", "HEAD")
        result = subprocess.run([sys.executable, str(SCRIPTS.parent / "landing" / "merged_list.py"), self.base, "HEAD"], cwd=self.root,
                                capture_output=True, text=True)
        problem = (f"{nested} (`Merge internal-main tree 20 into tree 21`) merges trees on the line of trees that "
                   f"{trees} merges: a list reads no merge of trees within another, but a landing onto an older main "
                   "carried")
        self.assertEqual((result.returncode, result.stdout), (1, ""))
        self.assertEqual(result.stderr, f"merged_list.py: {problem}\n")
        merges = self.git("log", "--first-parent", "--reverse", "--format=%H", f"{self.base}..{start}").split()
        path = self.merged_file({"schema": "atlas-merged/v1", "head": trees, "merged": [
            {"number": number, "commit": commit, "kind": "merge"} for number, commit in enumerate(merges, 1)]})
        result = self.tool("make", "--base", self.base, "--merged", path)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"error: --merged {path} cannot be checked: {problem}", result.stderr)

    def test_a_landing_carried_onto_an_older_main_gives_its_pull_requests(self) -> None:
        # C26b's cut, carried: a line of trees landed onto main (a merge of trees whose first parent is main), a sync
        # commit after it, that landing carried onto a newer main, a revert after it, then the carry merged onto main.
        # Each landing's first parent is one of main's states, so the list reads its second parent's line by the same
        # rules, as many levels down as it goes, and lists its pull requests once, where the outer merge lands them.
        self.lean_only_merges()
        older = self.git("rev-parse", "main")
        self.git("switch", "-q", "-c", "trees")
        landed = {}
        for number in (31, 32):
            self.git("switch", "-q", "-c", f"topic-{number}")
            self.write(f"tree-{number}.txt", f"Pull request {number}.\n")
            self.commit(f"Pull request {number}")
            self.git("switch", "-q", "trees")
            self.git("merge", "-q", "--no-ff", "-m", f"Merge pull request #{number} from someone/topic-{number}",
                     f"topic-{number}")
            landed[number] = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "-c", "cut", older)
        self.git("merge", "-q", "--no-ff", "-m", f"Merge C1: 2 pull requests on {older[:8]}", "trees")
        self.write("synced.txt", "The sync's pages.\n")
        self.commit("Add the generated pages the graph sync writes for this landing")
        self.git("switch", "-q", "main")
        self.merge(33, lambda: self.write("thirty-three.txt", "Thirty-three.\n"))
        newer = self.git("rev-parse", "main")
        self.git("switch", "-q", "-c", "carry")
        self.git("merge", "-q", "--no-ff", "-m", f"Merge C1: carry onto main {newer[:8]}", "cut")
        self.git("revert", "--no-edit", "-m", "1", landed[32])
        self.git("switch", "-q", "main")
        self.merge(34, lambda: self.write("thirty-four.txt", "Thirty-four.\n"))
        self.git("merge", "-q", "--no-ff", "-m", "Merge C1: 2 pull requests and the cut rows", "carry")
        head = self.git("rev-parse", "HEAD")
        listed = self.merged_list(self.base)["merged"]
        self.assertEqual([entry["number"] for entry in listed], [1, 2, 3, 4, 33, 34, 31, 32])
        self.assertEqual([entry["commit"] for entry in listed[-2:]], [landed[31], landed[32]])
        path = self.merged_file(self.merged_list(self.base))
        check = subprocess.run([sys.executable, "-c", "import sys; from pathlib import Path; sys.path.insert(0, 'scripts/graph'); "
                                "import graph_batch as batch; "
                                f"print(len(batch.read_merged(Path({path!r}), {self.base!r}, {head!r}).merged))"],
                               cwd=self.root, capture_output=True, text=True)
        self.assertEqual((check.returncode, check.stdout), (0, "8\n"), check.stderr)
        # A merge of trees on a carried landing's own line that is no landing carried still stops the list.
        self.git("switch", "-q", "-c", "deeper", "trees")
        self.git("switch", "-q", "-c", "side-trees")
        self.write("side.txt", "A side line.\n")
        self.commit("A side line of trees")
        self.git("switch", "-q", "deeper")
        self.git("merge", "-q", "--no-ff", "-m", "Merge tree 2 into tree 1", "side-trees")
        nested = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "-c", "cut-2", newer)
        self.git("merge", "-q", "--no-ff", "-m", f"Merge C2: carry onto main {newer[:8]}", "deeper")
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", "Merge C2: the cut rows", "cut-2")
        refused = subprocess.run([sys.executable, str(SCRIPTS.parent / "landing" / "merged_list.py"), self.base, "HEAD"],
                                 cwd=self.root, capture_output=True, text=True)
        self.assertEqual(refused.returncode, 1, refused.stdout)
        self.assertIn(f"{nested} (`Merge tree 2 into tree 1`) merges trees on the line of trees", refused.stderr)

    def test_an_octopus_merge_of_trees_stops_the_list(self) -> None:
        # A merge of trees on the first-parent history that merges two lines of trees at once: the list reads a merge
        # of trees' second parent's line alone, so it refuses one of more parents rather than leave out the other
        # lines' pull requests, though both their files reach main.
        self.lean_only_merges()
        start = self.git("rev-parse", "main")
        for line, number in (("trees-a", 41), ("trees-b", 42)):
            self.git("switch", "-q", "-c", line, start)
            self.git("switch", "-q", "-c", f"topic-{number}")
            self.write(f"line-{number}.txt", f"Pull request {number}.\n")
            self.commit(f"Pull request {number}")
            self.git("switch", "-q", line)
            self.git("merge", "-q", "--no-ff", "-m", f"Merge pull request #{number} from someone/topic-{number}",
                     f"topic-{number}")
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", "Merge internal-main trees a and b onto main", "trees-a", "trees-b")
        octopus = self.git("rev-parse", "HEAD")
        self.assertEqual(len(self.git("rev-list", "--parents", "-n", "1", octopus).split()), 4)
        refused = subprocess.run([sys.executable, str(SCRIPTS.parent / "landing" / "merged_list.py"), self.base, "HEAD"],
                                 cwd=self.root, capture_output=True, text=True)
        self.assertEqual((refused.returncode, refused.stdout), (1, ""))
        self.assertIn(f"{octopus} (`Merge internal-main trees a and b onto main`) merges 2 lines of trees at once",
                      refused.stderr)

    def test_main_merged_back_into_a_tree_line_gives_nothing(self) -> None:
        # Push 22's tree 40 merged main (push 21) back into its line under a subject that is no `Merge branch`: a merge
        # of trees on the line of trees the next push merges. Everything it brings is already on main's own first-parent
        # line, so it gives nothing, and the list reads the tree's own pull requests around it; a merge on the line whose
        # second parent is not on main still stops the list (test_a_merge_of_trees_within_a_merge_of_trees_stops_the_list).
        self.lean_only_merges()
        self.git("switch", "-q", "-c", "trees")
        self.git("switch", "-q", "-c", "topic-11")
        self.write("eleven.txt", "Eleven.\n")
        self.commit("Pull request 11")
        self.git("switch", "-q", "trees")
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #11 from someone/topic-11", "topic-11")
        self.git("switch", "-q", "main")
        self.git("switch", "-q", "-c", "earlier-trees")
        self.git("switch", "-q", "-c", "topic-12")
        self.write("twelve.txt", "Twelve.\n")
        self.commit("Pull request 12")
        self.git("switch", "-q", "earlier-trees")
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #12 from someone/topic-12", "topic-12")
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", "Merge tree 39 into main (internal-main push 21)", "earlier-trees")
        pushed = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "trees")
        self.git("merge", "-q", "--no-ff", "-m", "Merge main (internal-main push 21) into tree-40", "main")
        back = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "-c", "topic-13")
        self.write("thirteen.txt", "Thirteen.\n")
        self.commit("Pull request 13")
        self.git("switch", "-q", "trees")
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #13 from someone/topic-13", "topic-13")
        self.git("switch", "-q", "main")
        # Main moves on after the merge-back: the tree's merge of main is an ancestor of the push's first parent, not
        # that first parent itself.
        self.merge(14, lambda: self.write("fourteen.txt", "Fourteen.\n"))
        self.git("merge", "-q", "--no-ff", "-m", "Merge tree 40 into main (internal-main push 22)", "trees")
        listed = self.merged_list(self.base)["merged"]
        self.assertEqual([entry["number"] for entry in listed], [1, 2, 3, 4, 12, 14, 11, 13])
        self.assertNotIn(back, [entry["commit"] for entry in listed])
        self.assertEqual(self.merged_list(self.base, pushed)["merged"], listed[:5])
        # read_merged, which make --merged and verify --merged run, accepts exactly the list the script prints.
        head = self.git("rev-parse", "HEAD")
        path = self.merged_file(self.merged_list(self.base))
        check = subprocess.run([sys.executable, "-c", "import sys; from pathlib import Path; sys.path.insert(0, 'scripts/graph'); "
                                "import graph_batch as batch; "
                                f"print(len(batch.read_merged(Path({path!r}), {self.base!r}, {head!r}).merged))"],
                               cwd=self.root, capture_output=True, text=True)
        self.assertEqual((check.returncode, check.stdout), (0, "8\n"), check.stderr)
        # An octopus on a tree's line that merges main back together with another line of trees brings a pull request
        # main's line does not list: it is still a merge of trees within another, and stops the list.
        self.git("switch", "-q", "-c", "other-trees", "main")
        self.git("switch", "-q", "-c", "topic-21")
        self.write("twenty-one.txt", "Twenty-one.\n")
        self.commit("Pull request 21")
        self.git("switch", "-q", "other-trees")
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #21 from someone/topic-21", "topic-21")
        self.git("switch", "-q", "main")
        self.merge(23, lambda: self.write("twenty-three.txt", "Twenty-three.\n"))
        pushed_23 = self.git("rev-parse", "main")
        for order, extra in (("main first", ["main", "other-trees"]), ("main last", ["other-trees", "main"])):
            with self.subTest(octopus=order):
                self.git("switch", "-q", "-C", "main", pushed_23)
                self.git("switch", "-q", "-C", "octopus-trees", "main")
                self.git("switch", "-q", "-C", "topic-22")
                self.write("twenty-two.txt", f"Twenty-two, {order}.\n")
                self.commit("Pull request 22")
                self.git("switch", "-q", "octopus-trees")
                self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #22 from someone/topic-22", "topic-22")
                # Main moves on after the tree branched, so the octopus keeps main as a parent of its own.
                self.git("switch", "-q", "main")
                self.merge(24 if order == "main first" else 25,
                           lambda: self.write("twenty-four.txt", f"Twenty-four, {order}.\n"))
                self.git("switch", "-q", "octopus-trees")
                self.git("merge", "-q", "--no-ff", "-m", "Merge main and tree 41b into tree-41", *extra)
                octopus = self.git("rev-parse", "HEAD")
                self.assertEqual(self.git("rev-list", "--parents", "-n", "1", octopus).split()[2:],
                                 [self.git("rev-parse", name) for name in extra])
                self.git("switch", "-q", "main")
                self.git("merge", "-q", "--no-ff", "-m", "Merge tree 41 into main (internal-main push 23)",
                         "octopus-trees")
                refused = subprocess.run([sys.executable, str(SCRIPTS.parent / "landing" / "merged_list.py"), self.base, "HEAD"],
                                         cwd=self.root, capture_output=True, text=True)
                self.assertEqual(refused.returncode, 1, refused.stdout)
                self.assertIn(f"{octopus} (`Merge main and tree 41b into tree-41`) merges trees on the line of trees",
                              refused.stderr)

    def test_a_merged_pr_list_that_drops_or_bends_a_merge_is_refused(self) -> None:
        # The list is git's own entries: make and verify refuse one that leaves out, renumbers or moves a merge queue's
        # merge, names a commit outside the range or twice, a kind its commit is not, or is not oldest first, before
        # anything is written.
        self.lean_only_merges()
        self.squash(5, lambda: self.module("library/MathlibExt/Algebra/Squashed.lean", ["squashed_one"]), "Graph: none\n")
        self.write("notes.txt", "A direct push.\n")
        direct = self.commit("CI: a direct push to main")
        head = self.git("rev-parse", "HEAD")
        good = self.merged_list(self.base)
        merges, squash = good["merged"][:4], good["merged"][4]
        topic = self.git("rev-parse", f"{merges[1]['commit']}^2")
        not_squash = ("lists {} as a {} of #{}, which it is not: a squash's first line is `Squashes #{} at <commit>`, "
                      "or `Merge pull request #{} from …`")

        def changed(entries: list[dict] | None = None, **fields) -> dict:
            return {**good, **fields, "merged": entries if entries is not None else good["merged"]}

        def entry(at: dict, **fields) -> dict:
            return {**at, **fields}

        cases = [
            ("leaves out a merge", changed([merges[0], *merges[2:], squash]),
             f"leaves out {merges[1]['commit']}, which merged #2 on {head}'s first-parent history"),
            ("lists a merge with another commit", changed([merges[0], entry(merges[1], commit=topic, kind="squash"),
                                                            *merges[2:], squash]),
             not_squash.format(topic, "squash", 2, 2, 2)),
            ("renumbers a squash", changed([*merges, entry(squash, number=99)]),
             not_squash.format(squash["commit"], "squash", 99, 99, 99)),
            ("leaves out a squash", changed(merges),
             f"leaves out {squash['commit']}, the squash of #5 on {head}'s first-parent history"),
            ("lists a direct push as a squash", changed([*merges, squash, {"number": 424243, "commit": direct,
                                                                             "kind": "squash"}]),
             not_squash.format(direct, "squash", 424243, 424243, 424243)),
            ("lists a direct push as a fix-squash", changed([*merges, squash, {"number": 6, "commit": direct,
                                                                                 "kind": "fix-squash"}]),
             not_squash.format(direct, "fix-squash", 6, 6, 6)),
            ("renumbers a merge", changed([merges[0], entry(merges[1], number=99), *merges[2:], squash]),
             f"lists {merges[1]['commit']} as the merge of #99, which it is not"),
            ("names a commit outside the range", changed([*merges, squash, {"number": 9, "commit": self.base,
                                                                              "kind": "squash"}]),
             f"lists {self.base}, not in {head}'s history after {self.base}"),
            ("lists a commit twice", changed([*merges, squash, entry(squash, number=6)]),
             f"lists the commit {squash['commit']} more than once"),
            ("calls a merge a squash", changed([entry(merges[0], kind="squash"), *merges[1:], squash]),
             f"lists {merges[0]['commit']} as a squash of #1, which has 2 parents, not one"),
            ("calls a squash a merge", changed([*merges, entry(squash, kind="merge")]),
             f"lists {squash['commit']} as the merge of #5, which it is not"),
            ("calls a plain merge a fix-merge", changed([entry(merges[0], kind="fix-merge"), *merges[1:], squash]),
             f"lists {merges[0]['commit']} as the fix-merge of #1, but its second parent "
             f"{self.git('rev-parse', merges[0]['commit'] + '^2')} is no review fix: a commit of one parent whose "
             f"message starts `{batch.REVIEW_FIX}`"),
            ("is not oldest first", changed([merges[1], merges[0], *merges[2:], squash]),
             f"lists {merges[0]['commit']} after {merges[1]['commit']}, which it is an ancestor of"),
            ("is made for another main", changed(head=merges[3]["commit"]),
             f"is made for {merges[3]['commit']}, not for {head}, the commit the batch is made on"),
            ("has another schema", changed(schema="atlas-merged/v2"), "is not a merged-PR list"),
        ]
        for name, data, problem in cases:
            with self.subTest(case=name):
                path = self.merged_file(data)
                result = self.tool("make", "--base", self.base, "--merged", path)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(f"error: --merged {path} {problem}", result.stderr)
                self.assertEqual(self.git("rev-parse", "HEAD"), head)
                self.assertEqual(self.git("status", "--porcelain"), "")
        # verify refuses such a list too, for a batch made with the good one.
        self.assertEqual(self.tool("make", "--base", self.base, "--merged", self.merged_file(good)).returncode, 0)
        path = self.merged_file(cases[0][1])
        result = self.tool("verify", "--merged", path)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"error: --merged {path} {cases[0][2]}", result.stderr)

    def test_a_pull_request_landed_as_one_commit_is_a_squash_and_no_message_stops_the_list(self) -> None:
        # A pull request landed as one commit whose first line is the merge queue's merge's, as a rebase lands one, is
        # #N for merged_pull_requests, which matches the first line alone: merged_list.py lists it as a squash, which
        # the list's check takes, and not as a merge. A commit whose message is not UTF-8 stops neither.
        self.lean_only_merges()
        self.module("library/MathlibExt/Algebra/Rebased.lean", ["rebased_one"])
        rebased = self.commit("Merge pull request #5 from someone/topic-5")
        self.bodies["5"] = "Place: MathlibExt/Algebra/Rebased -> Algebra/rings\n"
        latin = subprocess.run(["git", "-C", str(self.root), "commit-tree", self.git("rev-parse", "HEAD^{tree}"), "-p",
                                rebased], input=b"Caf\xe9: a direct push\n", capture_output=True, check=True)
        self.git("reset", "-q", "--hard", latin.stdout.decode().strip())
        head = self.git("rev-parse", "HEAD")
        listing = self.merged_list(self.base)
        self.assertEqual(listing["merged"][4:], [{"number": 5, "commit": rebased, "kind": "squash"}])
        path = self.merged_file(listing)
        result = self.tool("make", "--base", self.base, "--merged", path)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(self.placements()["MathlibExt/Algebra/Rebased"]["to"], "Algebra/rings")
        result = self.tool("verify", "--merged", path)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.git("reset", "-q", "--hard", head)
        as_merge = self.merged_file({**listing, "merged": [*listing["merged"][:4], {**listing["merged"][4],
                                                                                    "kind": "merge"}]})
        result = self.tool("make", "--base", self.base, "--merged", as_merge)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"lists {rebased} as the merge of #5, which it is not", result.stderr)

    def test_a_pull_request_merged_twice_is_listed_twice(self) -> None:
        # #25009's case on GitHub main: a pull request merged twice on the first-parent history, which
        # merged_pull_requests gives twice. merged_list.py lists it twice, the list is taken, and make and verify run
        # with it as without it; a list that leaves out either merge is refused. A `Merge branch …` merge with no
        # number (f455ee32's case) is no pull request's, for merged_list.py and for the list's check alike.
        self.lean_only_merges()
        self.git("switch", "-q", "topic-2")
        self.module("library/MathlibExt/Algebra/Again.lean", ["again_one"])
        self.commit("Pull request 2, again")
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", "Merge pull request #2 from someone/topic-2", "topic-2")
        again = self.git("rev-parse", "HEAD")
        branch = "viviencabannes/merge-queue-test-standard-runner"
        self.git("switch", "-q", "-c", branch)
        self.write("notes.txt", "The standard runner.\n")
        self.commit("Expect the standard runner in the tests that pin ci.yml's runners")
        self.git("switch", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", f"Merge branch {branch}", branch)
        head = self.git("rev-parse", "HEAD")
        listing = self.merged_list(self.base)
        self.assertEqual([(entry["number"], entry["kind"]) for entry in listing["merged"]],
                         [(1, "merge"), (2, "merge"), (3, "merge"), (4, "merge"), (2, "merge")])
        self.assertEqual(listing["merged"][-1]["commit"], again)
        path = self.merged_file(listing)
        compared = subprocess.run([sys.executable, "-c", "import sys; from pathlib import Path; sys.path.insert(0, "
                                   "'scripts/graph'); import graph_batch as batch; plain = batch.merged_pull_requests("
                                   "sys.argv[2], sys.argv[3]); batch.use_merged(Path(sys.argv[1]), sys.argv[2], "
                                   "sys.argv[3], Path('bodies.json')); listed = batch.merged_pull_requests("
                                   "sys.argv[2], sys.argv[3]); "
                                   "print(plain == listed, [number for number, _ in listed])", path, self.base, head],
                                  cwd=self.root, capture_output=True, text=True)
        self.assertEqual(compared.stdout, "True [1, 2, 3, 4, 2]\n", compared.stderr)
        for extra in ((), ("--merged", path)):
            result = self.tool("make", "--base", self.base, *extra)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            result = self.tool("verify", *extra)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.git("reset", "-q", "--hard", head)
        short = self.merged_file({**listing, "merged": listing["merged"][:-1]})
        result = self.tool("make", "--base", self.base, "--merged", short)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"error: --merged {short} leaves out {again}, which merged #2 on {head}'s first-parent history",
                      result.stderr)

    def test_a_fix_merge_brings_its_review_fix(self) -> None:
        # Workflow's default shape: a merge queue's merge whose second parent is a review fix on the pull request's
        # head, so that the merge's change from its first parent is the pull request's with the fix. merged_list.py
        # calls it a fix-merge, on the first-parent history and within a merge of trees; the declaration only #5's fix
        # adds takes the page #5's `Graph:` line names, and the module only #6's fix adds takes the place #6's `Place:`
        # line asks for, which make does not read without the list. A fix-merge listed as a plain merge is refused:
        # git's history tells the two apart.
        claimed = "af_" + "f1" * 12
        self.planned("Algebra/groups/group-basics/fixed-claim.md", claimed)
        self.base = self.commit("a planned page that a fix-merged pull request names")
        self.lean_only_merges()
        fixed = self.fix_merge(5, lambda: self.module("library/MathlibExt/Algebra/Reviewed.lean", ["reviewed_one"]),
                               lambda: self.add("library/MathlibExt/Algebra/Groups.lean", "fixed_claim"),
                               f"Graph: {claimed}\n")
        fix, pull = self.git("rev-parse", f"{fixed}^2", f"{fixed}^2^1").split()
        self.assertEqual(self.git("rev-list", "--parents", "-n", "1", fix).split()[1:], [pull])
        _, inner = self.trees([(6, lambda: self.write("notes.txt", "Notes.\n"),
                                "Place: MathlibExt/Algebra/FixedInTree -> Algebra/groups\n",
                                lambda: self.module("library/MathlibExt/Algebra/FixedInTree.lean", ["fixed_in_tree"]))])
        head = self.git("rev-parse", "HEAD")
        listing = self.merged_list(self.base)
        self.assertEqual([(entry["number"], entry["kind"]) for entry in listing["merged"]],
                         [(1, "merge"), (2, "merge"), (3, "merge"), (4, "merge"), (5, "fix-merge"), (6, "fix-merge")])
        self.assertEqual([entry["commit"] for entry in listing["merged"][4:]], [fixed, inner[0]])
        path = self.merged_file(listing)
        placed = {}
        for extra in ((), ("--merged", path)):
            result = self.tool("make", "--base", self.base, *extra)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            placed[extra] = self.placements(), self.rows()[claimed]
            if extra:
                break
            self.git("reset", "-q", "--hard", head)
        for found in placed.values():
            self.assertEqual(found[1]["object"], [{"location": {"declaration": "Ext.fixed_claim"}}])
        self.assertNotIn("MathlibExt/Algebra/FixedInTree", placed[()][0])
        self.assertEqual(placed[("--merged", path)][0]["MathlibExt/Algebra/FixedInTree"]["to"], "Algebra/groups")
        result = self.tool("verify", "--merged", path)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        as_merge = self.merged_file({**listing, "merged": [{**entry, "kind": "merge"} if entry["number"] == 5 else entry
                                                           for entry in listing["merged"]]})
        result = self.tool("verify", "--merged", as_merge)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(f"error: --merged {as_merge} lists {fixed} as the merge of #5, but it is the fix-merge of #5 on "
                      f"{head}'s first-parent history", result.stderr)

    def test_a_withheld_description_counts_for_nothing(self) -> None:
        # The descriptions feed withholds some descriptions: such an entry has an empty body and no rendering, beside
        # members make ignores. Its pull request's `Place:` and `Graph:` lines count for nothing, a note says so in
        # words fit for a public description, and make and verify agree. An entry that withholds its description but
        # gives text is refused; one whose route is "META" is read as one with no route.
        self.lean_only_merges()
        head = self.git("rev-parse", "HEAD")
        units = self.bodies["4"]
        extra = {"head": "0" * 40, "key_lines": ["Place: MathlibExt/Algebra/Units -> Algebra/rings"], "author": "a",
                 "title": "Units"}
        self.bodies["4"] = {"body": "", "author_route": "OUTSIDER", **extra}
        body = self.root.parent / f"{self.root.name}-withheld.md"
        self.addCleanup(body.unlink, True)
        result = self.tool("make", "--base", self.base, "--body", str(body))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        note = "#4: its `Place:` and `Graph:` lines are left out: its description is withheld"
        self.assertIn(note, body.read_text())
        self.assertNotIn("MathlibExt/Algebra/Units", self.placements())
        self.assertNotRegex(body.read_text(), r"(?i)\b(meta|internal|outsider|agent|lane)\b")
        verified = self.root.parent / f"{self.root.name}-withheld-verified.md"
        self.addCleanup(verified.unlink, True)
        result = self.tool("verify", "--body", str(verified))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(verified.read_text(), body.read_text())
        bodies = self.root.parent / f"{self.root.name}-bodies.json"
        for entry in ({"body": units, "author_route": "OUTSIDER"}, {"body": "", "html": "<p>Text</p>",
                                                                   "author_route": "OUTSIDER"}):
            with self.subTest(entry=entry):
                self.git("reset", "-q", "--hard", head)
                self.bodies["4"] = entry
                result = self.tool("make", "--base", self.base)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(f"error: {bodies}: the entry of #4 withholds its description (its author_route is not "
                              '"META") but gives text: a withheld entry\'s body, and its html if given, are empty',
                              result.stderr)
        self.git("reset", "-q", "--hard", head)
        self.bodies["4"] = {"body": units, "html": rendered(units), "author_route": "META", **extra}
        result = self.tool("make", "--base", self.base)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(self.placements()["MathlibExt/Algebra/Units"]["to"], "Algebra/rings")

    def test_a_merged_pr_list_takes_every_description_from_the_bodies_file(self) -> None:
        # With --merged, the descriptions come from --bodies alone: an entry for every pull request merged in the range,
        # and the rendering of every one the file does not withhold. make refuses otherwise, naming the pull requests,
        # before anything is written; and it refuses --merged without --bodies, which would fetch with gh.
        self.lean_only_merges()
        squash = "Place: MathlibExt/Algebra/Squashed -> Algebra/rings\n"
        self.squash(5, lambda: self.module("library/MathlibExt/Algebra/Squashed.lean", ["squashed_one"]), squash)
        head = self.git("rev-parse", "HEAD")
        path = self.merged_file(self.merged_list(self.base))
        bodies = self.root.parent / f"{self.root.name}-bodies.json"
        no_html = (f"error: --bodies {bodies} gives #5 no rendering: with --merged, every description the file does "
                   'not withhold comes with its "html", empty only for an empty description')
        cases = [
            ("no entry", None, f"error: --bodies {bodies} has no entry for #5, merged after {self.base} up to {head}: "
                               "with --merged, every pull request merged in the batch's range has one"),
            ("no rendering", {"body": squash}, no_html),
            ("no rendering, route given", {"body": squash, "author_route": "META"}, no_html),
            ("an empty rendering", {"body": squash, "html": "", "author_route": "META"}, no_html),
        ]
        for name, entry, problem in cases:
            with self.subTest(case=name):
                self.bodies.pop("5", None)
                if entry is not None:
                    self.bodies["5"] = entry
                result = self.tool("make", "--base", self.base, "--merged", path)
                self.assertEqual(result.returncode, 1, result.stdout)
                self.assertIn(problem, result.stderr)
                self.assertEqual(self.git("rev-parse", "HEAD"), head)
                self.assertEqual(self.git("status", "--porcelain"), "")
        script = [sys.executable, str(self.root / "scripts" / "graph" / "graph_batch.py")]
        refusal = ("error: --merged needs --bodies: with a merged-PR list, every description comes from the "
                   "descriptions file")
        result = subprocess.run([*script, "make", "--base", self.base, "--merged", path], cwd=self.root,
                                capture_output=True, text=True)
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(refusal, result.stderr)
        # A withheld entry needs no rendering: the squash's `Place:` line then counts for nothing, as without the list.
        self.bodies["5"] = {"body": "", "author_route": "OUTSIDER"}
        result = self.tool("make", "--base", self.base, "--merged", path)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertNotIn("MathlibExt/Algebra/Squashed", self.placements())
        result = self.tool("verify", "--merged", path)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        made = self.git("rev-parse", "HEAD")
        self.git("switch", "-q", "--detach", head)
        result = subprocess.run([*script, "verify", made, "--merged", path], cwd=self.root, capture_output=True,
                                text=True)
        self.git("switch", "-q", "main")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn(refusal, result.stderr)

    def test_make_and_verify_agree_with_and_without_a_merged_pr_list_on_merges_alone(self) -> None:
        # On a main that merges every pull request with the merge queue's merges, the list adds nothing: make writes
        # the same batch, message and description with it as without, fresh article ids and the batch's own commit name
        # aside, and verify passes either way.
        self.lean_only_merges()
        head = self.git("rev-parse", "HEAD")
        path = self.merged_file(self.merged_list(self.base))
        made = {}

        def fresh(text: str) -> str:
            return re.sub(r"af_[0-9a-f]{24}", "af_<id>", text.replace(self.git("rev-parse", "HEAD"), "<batch>"))

        for extra in ((), ("--merged", path)):
            body = self.root.parent / f"{self.root.name}-body{len(extra)}.md"
            self.addCleanup(body.unlink, True)
            result = self.tool("make", "--base", self.base, "--body", str(body), *extra)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            files = {name: fresh(self.shown("HEAD", name).decode())
                     for name in self.git("diff", "--name-only", head, "HEAD").split()}
            made[extra] = (files, self.git("log", "-1", "--format=%B"), fresh(body.read_text()), fresh(result.stdout))
            for check in ((), ("--merged", path)):
                result = self.tool("verify", *check)
                self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.git("reset", "-q", "--hard", head)
        self.assertEqual(made[()], made[("--merged", path)])

    def merged_batch(self, head: str) -> str | None:
        """The batch that graph_batch.merged_batch finds *head* merges, run on main: None for no batch, and "refused"
        when it refuses a head whose message is a refresh's."""
        result = subprocess.run([sys.executable, "-c", "import sys; sys.path.insert(0, 'scripts/graph'); import graph_batch "
                                 "as batch\ntry:\n found = batch.merged_batch(sys.argv[1], batch.commit_of('HEAD'))\n"
                                 "except batch.BatchError:\n found = ['refused']\nprint(found[0] if found else None)",
                                 head], cwd=self.root, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        return None if result.stdout.strip() == "None" else result.stdout.strip()
class PageMarkupCopy(unittest.TestCase):
    """page_markup, which math_findings reads a page with, holds what the site's check read of a built page, and the
    batch tool imports no code of the site."""

    NAMES = ("VERBATIM", "DELIMITER", "ESCAPED", "LITERAL_DOLLAR", "DOLLAR_REFERENCES", "VOID", "BLOCK", "BOUNDARY",
             "PageParser")

    @staticmethod
    def definitions(source: str) -> dict[str, str]:
        """The top-level assignments and classes of *source*, by name: each one's source text."""
        import ast

        found = {}
        for node in ast.parse(source).body:
            if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
                found[node.targets[0].id] = ast.get_source_segment(source, node)
            elif isinstance(node, ast.ClassDef):
                found[node.name] = ast.get_source_segment(source, node)
        return found

    def test_the_copy_holds_the_site_checks_definitions(self) -> None:
        copy = self.definitions((SCRIPTS / "page_markup.py").read_text(encoding="utf-8"))
        self.assertEqual(sorted(copy), sorted(self.NAMES))

    def test_the_batch_tool_reads_pages_with_the_copy(self) -> None:
        self.assertEqual(Path(batch.page_markup.__file__).resolve(), SCRIPTS / "page_markup.py")
        self.assertNotIn("check_blueprint_site", vars(batch))
        self.assertEqual(batch.math_findings("Here $ G$ is a group.\n"), ([], ["Here $ G$ is a group."]))


if __name__ == "__main__":
    unittest.main()
