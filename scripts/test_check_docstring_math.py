#!/usr/bin/env python3
"""Tests for scripts/check_docstring_math.py, on small repositories of Lean files whose commits add or change
docstrings, and against `graph_batch.py make` on the repository scripts/test_graph_batch.py makes batches on. Run with a
Python that has Autoform installed and the site's Markdown, as scripts/test_graph_batch.py."""

from __future__ import annotations

import contextlib
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

if __package__:
    from . import check_docstring_math as check
    from . import generate_wiki as wiki
    from . import test_graph_batch as batches
else:
    import check_docstring_math as check
    import generate_wiki as wiki
    import test_graph_batch as batches

SCRIPTS = Path(__file__).resolve().parent
ROOT = SCRIPTS.parent
# No global or system configuration (an excludes file, a signing key) reaches the fixtures.
GIT_ENV = {"GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1", "GIT_AUTHOR_NAME": "t",
           "GIT_AUTHOR_EMAIL": "t@example.com", "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.com"}
MODULE = "MathlibExt/Algebra/DocstringMath.lean"
# #18066's pattern: a list item's continuation line that starts with an operator splits the formula.
BROKEN = "**First rule.** For all $a$:\n\n* $\\alpha = a\n  + \\beta$;\n* $y = 1$."


def taxonomy() -> str:
    """The repository's subjects with no placement, written as scripts/taxonomy.json is."""
    subjects = json.loads((ROOT / "scripts/taxonomy.json").read_text(encoding="utf-8"))["subjects"]
    head = json.dumps({"schema": wiki.TAXONOMY_SCHEMA, "subjects": subjects}, indent=1)[:-2]
    return f'{head},\n "placements": {{\n }},\n "mathlib_exclusions": {{}}\n}}\n'


def lean(*docstrings: str, module_doc: str = "") -> str:
    """A module of the theorems `DocstringMath.rule_1`, `DocstringMath.rule_2`, ..., one for each docstring."""
    parts = ["/-\nCopyright (c) Meta Platforms, Inc. and affiliates.\n-/\n"]
    if module_doc:
        parts.append(f"/-!\n{module_doc}\n-/\n")
    parts.append("namespace DocstringMath\n")
    for number, docstring in enumerate(docstrings, 1):
        parts.append(f"/-- {docstring} -/\ntheorem rule_{number} : True := trivial\n")
    parts.append("end DocstringMath\n")
    return "\n".join(parts)


class Repository(unittest.TestCase):
    """A Git repository whose commits hold Lean files, checked as the working tree's tools check them."""

    def setUp(self) -> None:
        folder = tempfile.TemporaryDirectory(prefix="docstring-math-")
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        environment = patch.dict(os.environ, GIT_ENV)
        environment.start()
        self.addCleanup(environment.stop)
        self.git("init", "-q", "-b", "main")
        self.base = self.commit({"README.md": "x\n", "scripts/taxonomy.json": taxonomy()})

    def git(self, *args: str) -> str:
        return subprocess.run(["git", "-C", str(self.root), *args], check=True, capture_output=True,
                              text=True).stdout.strip()

    def commit(self, files: dict[str, str | None]) -> str:
        for path, text in files.items():
            if text is None:
                (self.root / path).unlink()
                continue
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text, encoding="utf-8")
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", "change")
        return self.git("rev-parse", "HEAD")

    def check(self, base: str, head: str) -> tuple[int, str]:
        """The check's exit status and output for *head* against *base*, run at the fixture's root."""
        output = io.StringIO()
        with patch.object(wiki, "ROOT", self.root), contextlib.redirect_stdout(output):
            status = check.main(["--base", base, "--head", head])
        return status, output.getvalue()


class Docstrings(Repository):
    def test_a_list_item_whose_continuation_starts_with_an_operator_is_flagged(self) -> None:
        # The pattern that stopped a batch: Markdown reads the continuation as a nested list item, which splits the
        # math span in two.
        for operator in ("+", "-"):
            with self.subTest(operator=operator):
                head = self.commit({MODULE: lean(f"**First rule.** For all $a$ and $b$:\n\n"
                                                 f"* $\\alpha = a\n  {operator} \\beta$;\n* $y = 1$.")})
                status, output = self.check(self.base, head)
                self.assertEqual(status, 1, output)
                self.assertIn(f"{MODULE}:", output)
                self.assertIn("DocstringMath.rule_1: a math delimiter that does not pair", output)
                self.assertIn("“$\\alpha = a”", output)
                self.assertIn("“\\beta$;”", output)
                self.assertIn("1 docstring added or changed in 1 Lean file", output)
                self.assertIn("1 with a math delimiter that does not pair", output)

    def test_the_same_continuation_ending_the_line_before_with_the_operator_passes(self) -> None:
        head = self.commit({MODULE: lean("**First rule.** For all $a$ and $b$:\n\n"
                                         "* $\\alpha = a +\n  \\beta$;\n* $y = 1$.")})
        status, output = self.check(self.base, head)
        self.assertEqual(status, 0, output)
        self.assertNotIn("does not pair, which", output)

    def test_a_paragraph_line_that_starts_with_plus_passes(self) -> None:
        # Python-Markdown lets no list interrupt a paragraph.
        head = self.commit({MODULE: lean("**First rule.** For all $a$ and $b$ we have $\\alpha = a\n+ \\beta$, "
                                         "and so on.")})
        status, output = self.check(self.base, head)
        self.assertEqual(status, 0, output)
        self.assertNotIn("DocstringMath.rule_1:", output)
        self.assertIn("1 docstring added or changed in 1 Lean file", output)

    def test_display_math_across_lines_passes(self) -> None:
        for display in ("$$\n\\alpha = a\n+ \\beta\n$$", "$$\\alpha = a\n+ \\beta$$"):
            with self.subTest(display=display):
                head = self.commit({MODULE: lean(f"**First rule.** For all $a$ and $b$,\n\n{display}\n\nholds.")})
                status, output = self.check(self.base, head)
                self.assertEqual(status, 0, output)
                self.assertNotIn("DocstringMath.rule_1:", output)
                self.assertIn("1 docstring added or changed in 1 Lean file", output)

    def test_an_unchanged_docstring_is_ignored(self) -> None:
        broken = BROKEN
        old = self.commit({MODULE: lean(broken)})
        # Its proof changes, a new declaration comes, and its docstring stays as it was.
        head = self.commit({MODULE: lean(broken, "**Second rule.** For all $a$, $a = a$.")
                            .replace("theorem rule_1 : True := trivial", "theorem rule_1 : True := by trivial")})
        status, output = self.check(old, head)
        self.assertEqual(status, 0, output)
        self.assertNotIn("DocstringMath.rule_1", output)
        self.assertIn("1 docstring added or changed in 1 Lean file", output)
        # Changed, it counts again.
        changed = self.commit({MODULE: lean(broken.replace("$y = 1$", "$y = 2$"),
                                            "**Second rule.** For all $a$, $a = a$.")})
        status, output = self.check(head, changed)
        self.assertEqual(status, 1, output)
        self.assertIn("DocstringMath.rule_1: a math delimiter that does not pair", output)

    def test_the_sources_on_the_page_are_checked_too(self) -> None:
        # The page lists the docstring's sources, each on a line of its own.
        head = self.commit({MODULE: lean("**First rule.** For all $a$, $a = a$.\n\n"
                                         "Source: A. Author, Rules, Eq. $\\alpha_1.")})
        status, output = self.check(self.base, head)
        self.assertEqual(status, 1, output)
        self.assertIn("DocstringMath.rule_1: a math delimiter that does not pair, which fails the site's build: "
                      "“A. Author, Rules, Eq. $\\alpha_1.”", output)

    def test_a_deprecated_declaration_counts_only_once_undeprecated(self) -> None:
        # The sync gives a deprecated declaration no page, and one the changes undeprecate a page.
        broken = BROKEN
        deprecated = self.commit({MODULE: lean(broken).replace(
            "theorem rule_1", '@[deprecated (since := "2026-12-01")]\ntheorem rule_1')})
        status, output = self.check(self.base, deprecated)
        self.assertEqual(status, 0, output)
        self.assertIn("0 docstrings added or changed in 1 Lean file", output)
        undeprecated = self.commit({MODULE: lean(broken)})
        status, output = self.check(deprecated, undeprecated)
        self.assertEqual(status, 1, output)
        self.assertIn("DocstringMath.rule_1: a math delimiter that does not pair", output)

    def test_a_span_on_a_space_is_only_a_warning(self) -> None:
        head = self.commit({MODULE: lean("**First rule.** Here $G = $ the group, and $x$ more.")})
        status, output = self.check(self.base, head)
        self.assertEqual(status, 0, output)
        self.assertIn("DocstringMath.rule_1: warning: a math span that opens or closes on a space", output)
        self.assertIn("0 with a math delimiter that does not pair, 1 with a math span on a space", output)

    def test_a_module_docstring_is_out_of_scope(self) -> None:
        # The sync puts only its heading on a page, and only one with no math.
        head = self.commit({MODULE: lean("**First rule.** For all $a$, $a = a$.",
                                         module_doc="# Rules\n\n* $\\alpha = a\n  + \\beta$;\n* $y = 1$.")})
        status, output = self.check(self.base, head)
        self.assertEqual(status, 0, output)
        self.assertIn("1 docstring added or changed in 1 Lean file", output)

    def test_the_base_counts_from_where_the_branch_leaves_it(self) -> None:
        # What the base gains after the branch leaves it is not the branch's.
        branch = self.commit({MODULE: lean("**First rule.** For all $a$, $a = a$.")})
        self.git("checkout", "-q", "-b", "later", self.base)
        later = self.commit({"MathlibExt/Algebra/Later.lean":
                             lean("**Later.** Broken:\n\n* $\\alpha = a\n  + \\beta$;")})
        status, output = self.check(later, branch)
        self.assertEqual(status, 0, output)
        self.assertIn(f"1 docstring added or changed in 1 Lean file since {self.base[:12]}", output)

    def test_no_lean_change(self) -> None:
        head = self.commit({"README.md": "y\n"})
        self.assertEqual(self.check(self.base, head), (0, f"0 docstrings added or changed in 0 Lean files since "
                                                           f"{self.base[:12]}: 0 with a math delimiter that does not "
                                                           "pair, 0 with a math span on a space.\n"))

    def test_an_unknown_revision_is_an_error(self) -> None:
        with contextlib.redirect_stderr(io.StringIO()) as errors:
            self.assertEqual(self.check(self.base, "no-such-revision")[0], 2)
        self.assertIn("error:", errors.getvalue())

    def test_a_taxonomy_without_placements_is_an_error(self) -> None:
        head = self.commit({"scripts/taxonomy.json": json.dumps({"schema": wiki.TAXONOMY_SCHEMA, "subjects": {}}),
                            MODULE: lean("**First rule.** For all $a$, $a = a$.")})
        with contextlib.redirect_stderr(io.StringIO()) as errors:
            self.assertEqual(self.check(self.base, head)[0], 2)
        self.assertIn("is no taxonomy with subjects and placements", errors.getvalue())


# #18066 added these modules; #18382 fixed two of their docstrings, whose list items had continuation lines starting
# with `+` or `-`.
BEFORE_18066 = "d140ec8393e6e8b97bb43b79532c649d962d592b"
MAIN_BEFORE_18382 = "34bdc18ea068a3b9b1f786856bfa388a93044eaa"
MERGE_18382 = "e94f33715588c1b0524f1ed4b332a80a33c81d6e"
FILES_18066 = ["Domains/Biology/CancerGenomics/MultiphaseCahnHilliardDarcy.lean",
               "Domains/Biology/CancerGenomics/TwoPhaseSharpInterface.lean",
               "WantedExt/Biology/CancerGenomics/MultiphaseCahnHilliardDarcyWanted.lean"]


def real(revision: str, path: str) -> str | None:
    """*path* at *revision* of this repository, or None when the clone lacks it, as a shallow one does."""
    result = subprocess.run(["git", "-C", str(ROOT), "show", f"{revision}:{path}"], capture_output=True,
                            env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})
    return result.stdout.decode("utf-8") if result.returncode == 0 else None


class RealControls(Repository):
    """#18066's modules as main had them before #18382 and at its merge, committed on a base without them."""

    def setUp(self) -> None:
        sides = {revision: {path: real(revision, path) for path in FILES_18066}
                 for revision in (MAIN_BEFORE_18382, MERGE_18382)}
        if any(text is None for files in sides.values() for text in files.values()):
            self.skipTest("this clone lacks the commits of #18066 and #18382")
        super().setUp()
        self.broken = self.commit(sides[MAIN_BEFORE_18382])
        self.fixed = self.commit(sides[MERGE_18382])

    def test_before_18382_both_docstrings_are_flagged(self) -> None:
        status, output = self.check(self.base, self.broken)
        self.assertEqual(status, 1, output)
        flagged = {line.split(": ")[1].rsplit(".", 1)[-1] for line in output.splitlines()
                   if "does not pair, which" in line}
        self.assertEqual(flagged, {"IsSharpInterfaceJump", "IsSmoothSolution"})
        self.assertIn("Domains/Biology/CancerGenomics/TwoPhaseSharpInterface.lean:372: ", output)
        self.assertIn("Domains/Biology/CancerGenomics/MultiphaseCahnHilliardDarcy.lean:311: ", output)

    def test_at_18382_nothing_is_reported_for_them(self) -> None:
        for base in (self.base, self.broken):
            with self.subTest(base=base):
                status, output = self.check(base, self.fixed)
                self.assertEqual(status, 0, output)
                self.assertNotIn("IsSharpInterfaceJump", output)
                self.assertNotIn("IsSmoothSolution", output)
        # #18382's own change: the two docstrings, and a module docstring that no page shows.
        self.assertIn("2 docstrings added or changed in 2 Lean files", self.check(self.broken, self.fixed)[1])


class AgainstMake(unittest.TestCase):
    """The check against `graph_batch.py make` itself, on the repository scripts/test_graph_batch.py makes batches on,
    for a module in a folder with no subject."""

    MODULE = "MathlibExt/UnassignedArea/Fresh"

    def setUp(self) -> None:
        self.case = batches.Batches()
        self.case.setUp()
        self.addCleanup(self.case.doCleanups)
        # make wants a clean checkout: the check is on main, beside the scripts it runs.
        self.case.write("scripts/check_docstring_math.py", (SCRIPTS / "check_docstring_math.py").read_text())
        self.case.base = self.case.commit("The check")

    def run_both(self, head: str) -> tuple[subprocess.CompletedProcess, subprocess.CompletedProcess]:
        checked = subprocess.run([sys.executable, "scripts/check_docstring_math.py", "--base", self.case.base,
                                  "--head", head], cwd=self.case.root, capture_output=True, text=True)
        return checked, self.case.tool("make", "--base", self.case.base)

    def test_a_new_module_a_place_line_places_is_checked_as_placed(self) -> None:
        source = f"namespace Ext\n\n/-- {BROKEN} -/\ntheorem new_rule : True := trivial\n\nend Ext\n"
        head = self.case.merge(42, lambda: self.case.write(f"{self.MODULE}.lean", source),
                               f"Graph: new\nPlace: {self.MODULE} -> Algebra/rings | A fresh topic\n")
        checked, made = self.run_both(head)
        self.assertEqual(made.returncode, 1, made.stdout + made.stderr)
        self.assertIn("2 math delimiters on them do not pair", made.stderr)
        self.assertIn("the docstring of `Ext.new_rule`", made.stderr)
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertEqual(checked.stdout.count("Ext.new_rule: a math delimiter that does not pair"), 2, checked.stdout)
        self.assertIn(f"note: {self.MODULE} has no place yet", checked.stdout)
        # Without the line, the batch gives it no page; the check, which cannot read the description, still checks it,
        # as CONTRIBUTING.md asks for the line.
        self.case.git("reset", "-q", "--hard", self.case.base)
        head = self.case.merge(43, lambda: self.case.write(f"{self.MODULE}.lean", source))
        checked, made = self.run_both(head)
        self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertIn(f"note: {self.MODULE} has no place yet", checked.stdout)

    def test_a_new_module_placed_where_its_declarations_were_is_checked(self) -> None:
        # No `Place:` line: the batch places the module where the declaration it takes was placed.
        def move() -> None:
            text = (self.case.root / "MathlibExt/Algebra/Groups.lean").read_text()
            (self.case.root / "MathlibExt/Algebra/Groups.lean").unlink()
            self.case.write(f"{self.MODULE}.lean", text.replace(
                "end Ext", f"/-- {BROKEN} -/\ntheorem new_rule : True := trivial\n\nend Ext"))

        checked, made = self.run_both(self.case.merge(42, move))
        self.assertEqual(made.returncode, 1, made.stdout + made.stderr)
        self.assertIn("`Algebra/groups/group-basics/new-rule.md`, the docstring of `Ext.new_rule`", made.stderr)
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertEqual(checked.stdout.count("Ext.new_rule: a math delimiter that does not pair"), 2, checked.stdout)
        self.assertNotIn("Ext.lagrange", checked.stdout)
        self.assertNotIn("no place yet", checked.stdout)
        self.assertIn("1 docstring added or changed in 2 Lean files", checked.stdout)

    def check(self, base: str, head: str) -> subprocess.CompletedProcess:
        return subprocess.run([sys.executable, "scripts/check_docstring_math.py", "--base", base, "--head", head],
                              cwd=self.case.root, capture_output=True, text=True)

    def after_a_batch(self, first, body: str) -> tuple[subprocess.CompletedProcess, subprocess.CompletedProcess]:
        """A batch lands, pull request 102 makes the change *first* with the description *body*, and the next one adds
        #18066's pattern to the module: the check of that branch against where it leaves main, and make, with no base,
        once it merges."""
        self.case.merge(100, self.case.cosets)
        made = self.case.tool("make", "--base", self.case.base)
        self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
        self.case.land(101, "previous-batch")
        fork = self.case.merge(102, first, body)
        self.case.merge(103, lambda: self.case.add_text(
            f"{self.MODULE}.lean", f"/-- {BROKEN} -/\ntheorem new_rule : True := trivial"))
        return self.check(fork, self.case.git("rev-parse", "topic-103")), self.case.tool("make")

    def test_a_module_an_earlier_pull_request_added_since_the_last_batch_is_checked(self) -> None:
        # Placed by the earlier pull request's `Place:` line, which the check cannot read: checked as placed.
        def add() -> None:
            self.case.write(f"{self.MODULE}.lean",
                            "namespace Ext\n\n/-- First. -/\ntheorem first_rule : True := trivial\n\nend Ext\n")

        checked, made = self.after_a_batch(add, f"Graph: new\nPlace: {self.MODULE} -> Algebra/rings | A fresh topic\n")
        self.assertEqual(made.returncode, 1, made.stdout + made.stderr)
        self.assertIn("2 math delimiters on them do not pair", made.stderr)
        self.assertIn("the docstring of `Ext.new_rule`", made.stderr)
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertEqual(checked.stdout.count("Ext.new_rule: a math delimiter that does not pair"), 2, checked.stdout)
        self.assertIn(f"note: {self.MODULE} has no place yet", checked.stdout)
        self.assertIn("1 docstring added or changed in 1 Lean file", checked.stdout)

    def test_a_module_placed_by_an_earlier_pull_request_since_the_last_batch_is_checked(self) -> None:
        # No `Place:` line: the earlier pull request moved a placed declaration into the module.
        def move() -> None:
            self.case.write(f"{self.MODULE}.lean", (self.case.root / "MathlibExt/Algebra/Groups.lean").read_text())
            (self.case.root / "MathlibExt/Algebra/Groups.lean").unlink()

        checked, made = self.after_a_batch(move, "Graph: new\n")
        self.assertEqual(made.returncode, 1, made.stdout + made.stderr)
        self.assertIn("`Algebra/groups/group-basics/new-rule.md`, the docstring of `Ext.new_rule`", made.stderr)
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertEqual(checked.stdout.count("Ext.new_rule: a math delimiter that does not pair"), 2, checked.stdout)
        self.assertNotIn("no place yet", checked.stdout)

    def test_a_module_older_than_the_last_batch_in_a_folder_with_no_subject_gets_no_pages(self) -> None:
        def add() -> None:
            self.case.write(f"{self.MODULE}.lean",
                            "namespace Ext\n\n/-- Old. -/\ntheorem old_rule : True := trivial\n\nend Ext\n")

        self.case.merge(99, add)
        self.case.base = self.case.git("rev-parse", "HEAD")
        checked, made = self.after_a_batch(lambda: self.case.add("MathlibExt/Algebra/Groups.lean", "conj"),
                                           "Graph: new\n")
        self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
        self.assertNotIn("new-rule.md", made.stdout)
        self.assertEqual(checked.returncode, 0, checked.stdout + checked.stderr)
        self.assertIn(f"note: {self.MODULE} gets no pages", checked.stdout)
        self.assertIn("0 docstrings added or changed in 1 Lean file", checked.stdout)

    def test_a_branch_that_merged_main_starts_from_the_newest_batch_it_holds(self) -> None:
        # The module is at the first batch's through, gone at the second's, and back on main with a `Place:` line; a
        # branch from before the second batch merges main and adds #18066's pattern to it. The branch's own
        # first-parent history holds only the first batch; make, on main, starts from the second.
        def first() -> None:
            self.case.cosets()
            self.case.module(f"{self.MODULE}.lean", ["old_rule"])

        def drop() -> None:
            (self.case.root / f"{self.MODULE}.lean").unlink()
            self.case.add("MathlibExt/Algebra/Groups.lean", "harmless")

        self.case.merge(100, first)
        made = self.case.tool("make", "--base", self.case.base)
        self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
        self.case.land(101, "first-batch")
        self.case.git("branch", "topic")
        self.case.merge(102, drop)
        made = self.case.tool("make")
        self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
        self.case.land(103, "second-batch")
        main = self.case.merge(104, lambda: self.case.module(f"{self.MODULE}.lean", ["new_family"]),
                               f"Graph: new\nPlace: {self.MODULE} -> Algebra/rings | Fresh rules\n")
        self.case.git("switch", "-q", "topic")
        self.case.write("notes.txt", "Topic work.\n")
        self.case.commit("Topic work")
        self.case.git("merge", "-q", "--no-ff", "-m", "Merge main into topic", "main")
        self.case.add_text(f"{self.MODULE}.lean", f"/-- {BROKEN} -/\ntheorem additional_rule : True := trivial")
        topic = self.case.commit("A declaration in the module main brought back")
        checked = self.check(main, topic)
        self.case.git("switch", "-q", "main")
        self.case.git("merge", "-q", "--no-ff", "-m", "Merge pull request #105 from someone/topic", "topic")
        self.case.bodies["105"] = "Graph: new\n"
        made = self.case.tool("make")
        self.assertEqual(made.returncode, 1, made.stdout + made.stderr)
        self.assertIn("2 math delimiters on them do not pair", made.stderr)
        self.assertIn("the docstring of `Ext.additional_rule`", made.stderr)
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertEqual(checked.stdout.count("Ext.additional_rule: a math delimiter that does not pair"), 2,
                         checked.stdout)
        self.assertIn(f"note: {self.MODULE} has no place yet", checked.stdout)
        self.assertNotIn("gets no pages", checked.stdout)

    def test_a_batch_only_the_branch_holds_says_nothing_of_main(self) -> None:
        # Main's batch ends before the module exists; a staging branch lands its own later batch, which gives the
        # module no page, merges main and adds #18066's pattern. Merged into main, its batch is none of main's, so
        # make starts before the module and places it as the `Place:` line asks.
        def edit() -> None:
            groups = self.case.root / "MathlibExt/Algebra/Groups.lean"
            groups.write_text(groups.read_text().replace("divides the order of the group.", "divides the group order."))

        staging = self.case.merge(400, edit)
        made = self.case.tool("make", "--base", self.case.base)
        self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
        self.case.land(401, "main-batch")
        main = self.case.git("rev-parse", "HEAD")
        self.case.git("switch", "-q", "-c", "staging", staging)
        self.case.module(f"{self.MODULE}.lean", ["old_rule"])
        before = self.case.commit("A module with no subject")
        made = self.case.tool("make", "--base", self.case.base)
        self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
        own = self.case.git("rev-parse", "HEAD")
        self.case.git("reset", "-q", "--hard", before)
        self.case.git("merge", "-q", "--no-ff", "-m", "Merge pull request #402 from someone/staging-batch", own)
        self.case.git("merge", "-q", "--no-ff", "-m", "Merge main into staging", "main")
        self.case.add_text(f"{self.MODULE}.lean", f"/-- {BROKEN} -/\ntheorem additional_rule : True := trivial")
        topic = self.case.commit("A declaration in the module")
        self.assertEqual(self.case.git("diff", "--name-only", main, topic), f"{self.MODULE}.lean")
        checked = self.check(main, topic)
        self.case.git("switch", "-q", "main")
        self.case.git("merge", "-q", "--no-ff", "-m", "Merge pull request #403 from someone/staging", "staging")
        self.case.bodies["403"] = f"Graph: new\nPlace: {self.MODULE} -> Algebra/rings | Fresh rules\n"
        made = self.case.tool("make")
        self.assertEqual(made.returncode, 1, made.stdout + made.stderr)
        self.assertIn("the docstring of `Ext.additional_rule`", made.stderr)
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertEqual(checked.stdout.count("Ext.additional_rule: a math delimiter that does not pair"), 2,
                         checked.stdout)
        self.assertIn(f"note: {self.MODULE} has no place yet", checked.stdout)
        self.assertNotIn("gets no pages", checked.stdout)

    def test_a_branch_ahead_of_the_main_it_is_compared_with(self) -> None:
        # Both batches landed on main, but the check compares with a main from before the second: the branch's own
        # batch is not on that main, so the module is checked as placed, as make, with both, then places it.
        def first() -> None:
            self.case.cosets()
            self.case.module(f"{self.MODULE}.lean", ["old_rule"])

        def drop() -> None:
            (self.case.root / f"{self.MODULE}.lean").unlink()
            self.case.add("MathlibExt/Algebra/Groups.lean", "harmless")

        self.case.merge(200, first)
        self.assertEqual(self.case.tool("make", "--base", self.case.base).returncode, 0)
        self.case.land(201, "first-batch")
        older = self.case.git("rev-parse", "HEAD")
        self.case.merge(202, drop)
        self.assertEqual(self.case.tool("make").returncode, 0)
        self.case.land(203, "second-batch")
        self.case.merge(204, lambda: self.case.module(f"{self.MODULE}.lean", ["reborn"]),
                        f"Graph: new\nPlace: {self.MODULE} -> Algebra/rings | Reborn\n")
        self.case.merge(205, lambda: self.case.add_text(
            f"{self.MODULE}.lean", f"/-- {BROKEN} -/\ntheorem additional_rule : True := trivial"))
        checked = self.check(older, self.case.git("rev-parse", "topic-205"))
        made = self.case.tool("make")
        self.assertEqual(made.returncode, 1, made.stdout + made.stderr)
        self.assertIn("the docstring of `Ext.additional_rule`", made.stderr)
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertEqual(checked.stdout.count("Ext.additional_rule: a math delimiter that does not pair"), 2,
                         checked.stdout)

    def test_batches_neither_after_the_other(self) -> None:
        # Two lines of batches from one commit, joined: no batch is surely the last, so the module, older than both, is
        # checked as placed.
        start = self.case.base
        self.case.merge(300, lambda: self.case.add("MathlibExt/Algebra/Groups.lean", "left_rule"))
        self.assertEqual(self.case.tool("make", "--base", start).returncode, 0)
        self.case.land(301, "left-batch")
        left = self.case.git("rev-parse", "HEAD")
        self.case.git("reset", "-q", "--hard", start)
        self.case.merge(302, lambda: self.case.add("MathlibExt/Algebra/Groups.lean", "right_rule"))
        self.assertEqual(self.case.tool("make", "--base", start).returncode, 0)
        self.case.land(303, "right-batch")
        self.case.module(f"{self.MODULE}.lean", ["old_rule"])
        main = self.case.commit("A module with no subject")
        join = self.case.git("commit-tree", f"{main}^{{tree}}", "-p", left, "-p", main, "-m", "Join both lines")
        self.case.git("switch", "-q", "-c", "joined", join)
        self.case.add_text(f"{self.MODULE}.lean", f"/-- {BROKEN} -/\ntheorem joined_rule : True := trivial")
        checked = self.check(main, self.case.commit("A declaration in the module"))
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertEqual(checked.stdout.count("Ext.joined_rule: a math delimiter that does not pair"), 2,
                         checked.stdout)
        self.assertIn(f"note: {self.MODULE} has no place yet", checked.stdout)

    def test_a_declaration_a_removed_duplicate_leaves_alone_is_checked(self) -> None:
        # A batch made before #103 lands after it, so the branch holds a batch main's line, as compared, does not: no
        # window. #103 gives the module a `Place:` line and a declaration a test module declares too, which the index
        # leaves out; the branch only removes the test module's copy, and the module's file stays as it was.
        self.case.merge(100, self.case.cosets)
        self.assertEqual(self.case.tool("make", "--base", self.case.base).returncode, 0)
        self.case.land(101, "first-batch")
        through = self.case.merge(102, lambda: self.case.add("MathlibExt/Algebra/Groups.lean", "another_safe"))
        self.assertEqual(self.case.tool("make").returncode, 0)
        self.case.git("branch", "pending-batch", "HEAD")
        self.case.git("reset", "-q", "--hard", through)
        copy = "MathlibExtTest/Algebra/Copy.lean"

        def both() -> None:
            self.case.write(f"{self.MODULE}.lean",
                            f"namespace Ext\n\n/-- {BROKEN} -/\ntheorem eligible : True := trivial\n\nend Ext\n")
            self.case.write(copy, "namespace Ext\n\ntheorem eligible : True := trivial\n\nend Ext\n")

        main = self.case.merge(103, both, f"Graph: new\nPlace: {self.MODULE} -> Algebra/rings | Fresh rules\n")
        self.case.git("merge", "-q", "--no-ff", "-m", "Merge pull request #104 from someone/pending-batch",
                      "pending-batch")
        self.case.bodies["104"] = "Graph: batch\n"
        landed = self.case.git("rev-parse", "HEAD")
        self.case.merge(105, lambda: (self.case.root / copy).unlink())
        topic = self.case.git("rev-parse", "topic-105")
        self.assertEqual(self.case.git("diff", "--name-only", main, topic, "--", "*.lean"), copy)
        checked, confirmed, made = self.check(main, topic), self.check(landed, topic), self.case.tool("make")
        self.assertEqual(made.returncode, 1, made.stdout + made.stderr)
        self.assertIn("the docstring of `Ext.eligible`", made.stderr)
        for result in (checked, confirmed):
            self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
            self.assertEqual(result.stdout.count("Ext.eligible: a math delimiter that does not pair"), 2, result.stdout)
            self.assertIn(f"note: {self.MODULE} has no place yet", result.stdout)

    def test_a_batch_of_the_branch_that_main_never_got_counts_even_when_older(self) -> None:
        # The branch's own last batch ends before main's but never landed on main: it says nothing of main, so an old
        # module with no subject is checked as placed rather than called pageless.
        old = "MathlibExt/UnassignedArea/LongStanding"
        self.case.module(f"{old}.lean", ["old_rule"])
        start = self.case.commit("An old module with no subject")
        earlier = self.case.merge(500, self.case.cosets)
        self.case.merge(501, lambda: self.case.add("MathlibExt/Algebra/Groups.lean", "main_rule"))
        self.assertEqual(self.case.tool("make", "--base", start).returncode, 0)
        self.case.land(502, "main-batch")
        main = self.case.git("rev-parse", "HEAD")
        self.case.git("switch", "-q", "-c", "staging", earlier)
        self.assertEqual(self.case.tool("make", "--base", start).returncode, 0)
        own = self.case.git("rev-parse", "HEAD")
        self.case.git("reset", "-q", "--hard", earlier)
        self.case.git("merge", "-q", "--no-ff", "-m", "Merge pull request #503 from someone/own-batch", own)
        join = self.case.git("commit-tree", f"{main}^{{tree}}", "-p", "HEAD", "-p", main, "-m", "Take main's tree")
        self.case.git("switch", "-q", "-c", "joined", join)
        self.case.add_text(f"{old}.lean", f"/-- {BROKEN} -/\ntheorem extra_rule : True := trivial")
        checked = self.check(main, self.case.commit("A declaration in the old module"))
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertEqual(checked.stdout.count("Ext.extra_rule: a math delimiter that does not pair"), 2, checked.stdout)
        self.assertIn(f"note: {old} has no place yet", checked.stdout)

    def test_with_no_batch_yet_a_module_in_a_folder_with_no_subject_is_checked_as_placed(self) -> None:
        # With no batch to say how old a module is, the check takes it as one the next batch may place.
        self.case.write(f"{self.MODULE}.lean",
                        "namespace Ext\n\n/-- Old. -/\ntheorem old_rule : True := trivial\n\nend Ext\n")
        self.case.base = self.case.commit("An older module with no subject")
        head = self.case.merge(42, lambda: self.case.add_text(
            f"{self.MODULE}.lean", f"/-- {BROKEN} -/\ntheorem new_rule : True := trivial"))
        checked = self.check(self.case.base, head)
        self.assertEqual(checked.returncode, 1, checked.stdout + checked.stderr)
        self.assertIn(f"note: {self.MODULE} has no place yet", checked.stdout)


if __name__ == "__main__":
    unittest.main()
