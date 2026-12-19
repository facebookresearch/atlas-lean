"""The author's precheck (scripts/graph/precheck.py): its rules are still where the docs state them, and its checks
find, in a change of their own making, what they look for and nothing that the rules allow."""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from scripts.graph import precheck

ROOT = Path(__file__).resolve().parents[2]


def git(*args: str, cwd: Path = ROOT) -> str:
    return subprocess.run(["git", "-C", str(cwd), *args], capture_output=True, text=True, check=True).stdout.strip()


class RulesAreInTheDocs(unittest.TestCase):
    """Every rule a check quotes is still in its doc at the current revision: its section, by anchor, and the
    sentence that holds its phrase."""

    def test_every_rule_is_found(self):
        head = git("rev-parse", "HEAD")
        for name, rule in precheck.RULES.items():
            with self.subTest(rule=name, doc=rule.doc, anchor=rule.anchor):
                self.assertTrue((ROOT / rule.doc).is_file(), f"{rule.doc} is gone")
                text = (ROOT / rule.doc).read_text(encoding="utf-8")
                section = precheck.section_text(text, rule.anchor)
                self.assertIsNotNone(section, f"{rule.doc} has no heading with the anchor #{rule.anchor}")
                stated = precheck.sentence(section, rule.phrase)
                self.assertIsNotNone(stated, f"{rule.where()} no longer says \"{rule.phrase}\"")
                self.assertIn(rule.phrase, stated)
                # As the check reads it, from this checkout's copy of the doc.
                self.assertEqual(precheck.rule_text(rule), stated)
                # And as the current revision has it, from Git's objects.
                committed = git("show", f"{head}:{rule.doc}")
                self.assertIsNotNone(precheck.sentence(precheck.section_text(committed, rule.anchor) or "",
                                                       rule.phrase), f"{rule.where()} at {head[:12]}")

    def test_every_check_quotes_known_rules(self):
        for check, (_title, rules) in precheck.CHECKS.items():
            with self.subTest(check=check):
                self.assertTrue(rules)
                self.assertEqual([name for name in rules if name not in precheck.RULES], [])

    def test_anchor_is_githubs(self):
        self.assertEqual(precheck.anchor("Writing pages"), "writing-pages")
        self.assertEqual(precheck.anchor("Lean and graph pull requests in detail"),
                         "lean-and-graph-pull-requests-in-detail")
        self.assertEqual(precheck.anchor("The `Graph:` line"), "the-graph-line")
        self.assertEqual(precheck.anchor("Mathlib-credited pages"), "mathlib-credited-pages")

    def test_sentence_cuts_at_sentence_ends(self):
        text = "- **Leave no gaps.** A planned page writes them.\n  It links a page only once\n  ready; it then drops" \
               " those sections.\n- Next item. Another.\n"
        self.assertEqual(precheck.sentence(text, "it then drops"), "It links a page only once ready; it then drops "
                         "those sections.")
        self.assertIsNone(precheck.sentence(text, "absent phrase"))

    def test_section_stops_at_the_next_heading_of_its_level(self):
        text = "# T\n## A\none\n### A.1\ntwo\n## B\nthree\n"
        self.assertEqual(precheck.section_text(text, "a"), "one\n### A.1\ntwo")
        self.assertEqual(precheck.section_text(text, "a1"), "two")
        self.assertIsNone(precheck.section_text(text, "c"))


class Heuristics(unittest.TestCase):
    def test_code_and_lean_names(self):
        text = "Let $G$ be a group with `IsFoo G`, and let Finset.card count; IsBar holds for treeLTS.\n"
        self.assertEqual(precheck.code_in(text), ["`IsFoo G`"])
        self.assertEqual(precheck.lean_names_in(text), ["Finset.card", "IsBar", "treeLTS"])
        # Math, links and plain words are no Lean names.
        self.assertEqual(precheck.lean_names_in("For $\\mathrm{IsFoo}$ and Kripke structures, see [x](a.md)."), [])
        # A name the change declares counts when it has a Lean shape.
        self.assertEqual(precheck.lean_names_in("the map stateAt and the rate", {"stateAt", "rate"}), ["stateAt"])

    def test_derivation_but_not_derived_here(self):
        self.assertTrue(precheck.derivation_hits("The map is constant. The proof runs by induction on $n$."))
        self.assertTrue(precheck.derivation_hits("It lies in $P$: a machine that outputs $b$ computes it."))
        self.assertEqual(precheck.derivation_hits("The map is in $P$. Derived here, and proved in the linked Lean; "
                                                  "hence nothing more."), [])
        self.assertEqual(precheck.derivation_hits("For every $n$, the set $S_n$ is finite."), [])

    def test_titles(self):
        self.assertFalse(precheck.untitled("A. Author, *A Title*, J. Math. 1 (2000), Theorem 2."))
        self.assertFalse(precheck.untitled("A. Author, \"A title\", J. Math. 1 (2000), Theorem 2."))
        self.assertFalse(precheck.untitled("[A. Author, *A Title* (Thm 2)][author2000]."))
        self.assertTrue(precheck.untitled("G. Sevillya, O. Adato and S. Snir, BMC Genomics 21 (2020), 106."))
        # A credit to the project's own derivation needs no title.
        self.assertFalse(precheck.untitled("derived here, and proved in the linked Lean."))
        self.assertFalse(precheck.untitled("Mathlib, `Finset.card_le_card`."))


WANTED_FIXTURE = """import Batteries.Util.ProofWanted

namespace PrecheckFixture

/-- **Mixing rate.** The map `rate x = x / 2`, written with IsFoo.

Source: A. Author, J. Math. 1 (2000), Theorem 2. -/
def rate (x : Nat) : Nat := x / 2

/-- **The target holds.** For every natural number $n$, the property $P(n)$ holds.

Source: A. Author, *A Title*, J. Math. 1 (2000), Theorem 2. -/
def TargetHolds (n : Nat) : Prop := n = n

/-- **Corrected target.** For every natural number $n$, $P(n)$ holds. This corrects the source's system,
whose second equation has the opposite sign; the source does not prove the corrected form.

Source: A. Author, *A Title*, J. Math. 1 (2000), Theorem 2; the correction is derived here. -/
theorem_wanted corrected_target (n : Nat) : TargetHolds n

end PrecheckFixture
"""

PAGE_FIXTURE = """# Precheck fixture page

For every natural number $n$, $P(n)$ holds.

## Depends on

- [Groups](../README.md)

## Sources

- A. Author, *A Title*, J. Math. 1 (2000), Theorem 2.
- B. Author, J. Math. 2 (2001), Lemma 3.
"""

FIXTURE_ID = "af_" + "e" * 24
MODULE = "library/WantedExt/GroupTheory/PrecheckFixtureWanted.lean"
PAGE = "graph/roadmap/GroupTheory/precheck-fixture-page.md"


class Checks(unittest.TestCase):
    """The checks on a change of their own: a commit on HEAD made in a temporary object directory, so nothing reaches
    the repository."""

    @classmethod
    def setUpClass(cls):
        env = {**os.environ, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t", "GIT_COMMITTER_NAME": "t",
               "GIT_COMMITTER_EMAIL": "t@t"}
        cls.enterClassContext(precheck.scratch_objects())
        with tempfile.TemporaryDirectory(prefix="atlas-precheck-index-") as folder:
            index_env = {**env, **{key: os.environ[key] for key in os.environ if key.startswith("GIT_")},
                         "GIT_INDEX_FILE": str(Path(folder) / "index")}

            def run(*args: str, data: str | None = None) -> str:
                return subprocess.run(["git", "-C", str(ROOT), *args], input=data, capture_output=True, text=True,
                                      check=True, env=index_env).stdout.strip()

            links = run("show", "HEAD:graph/links/GroupTheory.jsonl")
            row = json.dumps({"id": FIXTURE_ID, "subject": [{"type": "generic",
                                                             "uri": "../roadmap/GroupTheory/precheck-fixture-page.md"}],
                              "object": [{"location": {"declaration": "PrecheckFixture.corrected_target"}}]})
            run("read-tree", "HEAD")
            for path, text in ((MODULE, WANTED_FIXTURE), (PAGE, PAGE_FIXTURE),
                               ("graph/links/GroupTheory.jsonl", links + "\n" + row + "\n")):
                blob = run("hash-object", "-w", "--stdin", data=text)
                run("update-index", "--add", "--cacheinfo", f"100644,{blob},{path}")
            tree = run("write-tree")
            cls.head = run("commit-tree", tree, "-p", "HEAD", "-m", "precheck fixture")
        cls.result = precheck.run("HEAD", cls.head, None)
        # Again with colour forced on for every git command, as a user's configuration may ask.
        colour = {"GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "color.ui", "GIT_CONFIG_VALUE_0": "always"}
        saved = {key: os.environ.get(key) for key in colour}
        os.environ.update(colour)
        try:
            cls.coloured = precheck.run("HEAD", cls.head, None)
        finally:
            for key, value in saved.items():
                if value is None:
                    os.environ.pop(key, None)
                else:
                    os.environ[key] = value

    def found(self, check: str) -> list[precheck.Finding]:
        return [finding for finding in self.result.findings if finding.check == check]

    def test_the_repository_gains_no_object(self):
        self.assertNotEqual(subprocess.run(["git", "-C", str(ROOT), "cat-file", "-e", self.head],
                                           capture_output=True, env={k: v for k, v in os.environ.items()
                                                                     if not k.startswith("GIT_")}).returncode, 0)

    def test_linked_page_keeps_its_dependency_section(self):
        found = self.found("linked-page-sections")
        self.assertEqual([finding.path for finding in found], [PAGE])
        self.assertIn("## Depends on", found[0].message)

    def test_code_in_a_docstring_that_becomes_a_page(self):
        found = self.found("page-docstring-code")
        self.assertTrue(any("`rate x = x / 2`" in finding.message and not finding.unsure for finding in found))
        self.assertTrue(any("IsFoo" in finding.message and finding.unsure for finding in found))
        # The wanted statement's page is the linked page: its docstring becomes no page.
        self.assertFalse(any("corrected_target" in finding.message for finding in self.result.findings
                             if finding.check in ("page-docstring-code", "credit")))

    def test_credits(self):
        messages = [finding.message for finding in self.found("credit")]
        self.assertTrue(any("PrecheckFixture.rate" in message and "no title" in message for message in messages))
        self.assertFalse(any("TargetHolds" in message for message in messages))
        # On the page the change adds, read through the lines it adds: the credit without a title, not the other.
        on_page = [finding for finding in self.found("credit") if finding.path == PAGE]
        self.assertEqual(len(on_page), 1, on_page)
        self.assertIn("B. Author", on_page[0].message)

    def test_wanted_contents_allow_predicates_and_corrected_targets(self):
        found = self.found("wanted-contents")
        self.assertEqual(len(found), 1, found)
        self.assertIn("`def rate`", found[0].message)

    def test_wanted_contents_reads_wantedext_where_the_libraries_are(self):
        # WantedExt is read where lakefile.toml's srcDir keeps the libraries (generate_wiki.source_folder). Under any
        # other prefix, such as `WantedExt/` from before the libraries moved into library/, the check would find
        # nothing in the fixture's module, and say nothing.
        folder = precheck.wiki.source_folder("WantedExt") + "/"
        self.assertEqual(precheck.WANTED_FOLDER, folder)
        self.assertTrue(MODULE.startswith(folder))
        self.assertTrue((ROOT / folder / "README.md").is_file())
        self.assertTrue(any(finding.path.startswith(MODULE + ":") for finding in self.found("wanted-contents")))

    def test_colour_in_the_configuration_changes_nothing(self):
        self.assertTrue(self.result.findings)
        self.assertEqual([finding.line() for finding in self.coloured.findings],
                         [finding.line() for finding in self.result.findings])
        self.assertEqual(self.coloured.counted, self.result.counted)

    def test_the_base_is_required(self):
        result = subprocess.run([sys.executable, str(ROOT / "scripts/graph/precheck.py"), "--head", "HEAD"],
                                capture_output=True, text=True, cwd=ROOT)
        self.assertEqual(result.returncode, 2)
        self.assertIn("--base", result.stderr)

    def test_the_command_on_no_change(self):
        result = subprocess.run([sys.executable, str(ROOT / "scripts/graph/precheck.py"), "--base", "HEAD",
                                 "--head", "HEAD"], capture_output=True, text=True, cwd=ROOT)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("0 warnings", result.stdout)

    def test_a_revision_git_cannot_read(self):
        result = subprocess.run([sys.executable, str(ROOT / "scripts/graph/precheck.py"), "--base", "no-such-rev"],
                                capture_output=True, text=True, cwd=ROOT)
        self.assertEqual(result.returncode, 2)
        self.assertIn("cannot run", result.stderr)


if __name__ == "__main__":
    unittest.main()
