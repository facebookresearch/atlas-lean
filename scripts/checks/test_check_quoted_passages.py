#!/usr/bin/env python3
"""Tests of check_quoted_passages.py on small Git repositories: what it reports, and what it leaves out.

Each case that a rule leaves out has a twin without that one feature, which is reported, so that a rule
that stops working, or starts allowing too much, fails a test.
"""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().with_name("check_quoted_passages.py")
PAGE = "graph/roadmap/Algebra/groups/a-page.md"
LEAN = "library/MathlibExt/Algebra/Example.lean"
QUOTE = "every finite group of odd order is solvable"  # 43 bytes, 8 words
OTHER = "a second passage of the same work quoted here"
BASE_PAGE = "# A page\n\nThe statement.\n\nA remark.\n"
BASE_LEAN = "/-- A definition. -/\ndef x : Nat := 1\n"


class Repo:
    def __init__(self, root: Path) -> None:
        self.root = root
        root.mkdir()
        self.env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "HOME": str(root), "LANG": "C.UTF-8",
                    "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull}
        self.git("init", "-q", "-b", "main")

    def git(self, *args: str) -> str:
        run = subprocess.run(["git", *args], cwd=self.root, env=self.env, check=True, capture_output=True, text=True)
        return run.stdout.strip()

    def write(self, path: str, text: str) -> None:
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8")

    def commit(self) -> str:
        self.git("add", "-A")
        self.git("-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "--allow-empty", "-m", "change")
        return self.git("rev-parse", "HEAD")

    def run(self, *args: str, **env: str) -> subprocess.CompletedProcess[str]:
        return subprocess.run([sys.executable, "-I", str(SCRIPT), *args], cwd=self.root, env={**self.env, **env},
                              capture_output=True, text=True, check=False)


class QuotedPassagesTest(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Repo(Path(tmp.name) / "repo")
        self.repo.write(PAGE, BASE_PAGE)
        self.repo.write(LEAN, BASE_LEAN)
        self.repo.commit()

    def change(self, path: str, text: str, base: str | None = None) -> list[str]:
        """Commit <base> at <path> (when given), then <text>, and return the reports for the last commit."""
        if base is not None:
            self.repo.write(path, base)
            self.repo.commit()
        self.repo.write(path, text)
        self.repo.commit()
        result = self.repo.run()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return [line for line in result.stdout.splitlines() if line.startswith("REPORT [quotes]: ")]

    def page(self, body: str) -> list[str]:
        return self.change(PAGE, BASE_PAGE + "\n" + body + "\n", base=BASE_PAGE)

    def assertReported(self, body: str, count: int = 1) -> None:
        self.assertEqual(len(self.page(body)), count, body)

    def assertNotReported(self, body: str) -> None:
        self.assertEqual(self.page(body), [], body)

    def test_a_new_straight_quote_is_reported_by_place_and_length_only(self) -> None:
        reports = self.page(f'He wrote "{QUOTE}".')
        self.assertEqual(reports, [f"REPORT [quotes]: {PAGE}:7: a new quoted passage of 43 bytes, 8 words"])

    def test_a_new_curly_quote_is_reported(self) -> None:
        self.assertReported(f"He wrote \u201c{QUOTE}\u201d.")

    def test_a_quote_over_two_lines_is_reported_at_its_first_line(self) -> None:
        reports = self.page('He wrote "every finite group\nof odd order is solvable".')
        self.assertEqual(len(reports), 1)
        self.assertIn(f"{PAGE}:7:", reports[0])

    def test_the_length_and_word_thresholds(self) -> None:
        self.assertReported('A "abcd efgh ijkl mnopq" here.')  # 20 bytes, four words
        self.assertNotReported('A "abcd efgh ijkl mnop" here.')  # 19 bytes
        self.assertNotReported('A "abcdefghij klmnopqrstu vwxyz" here.')  # three words

    def test_a_quote_on_an_unchanged_line_is_not_reported(self) -> None:
        quoted = BASE_PAGE + f'\nHe wrote "{QUOTE}".\n'
        self.assertEqual(self.change(PAGE, quoted.replace("A remark.", "Another remark."), base=quoted), [])

    def test_quotes_paired_anew_on_unchanged_lines_are_not_reported(self) -> None:
        # Removing one quote mark on line 7 pairs the quotes after it anew; the new span between them lies on
        # line 8, which the change leaves as it was.
        tail = '\nx "removed" y\na "p1 p2 p3 p4" between the words here and there "q1 q2 q3 q4" c\n'
        self.assertEqual(self.change(PAGE, BASE_PAGE + tail.replace('x "removed"', 'x removed"'),
                                     base=BASE_PAGE + tail), [])

    def test_a_re_wrapped_or_moved_quote_is_not_reported(self) -> None:
        quoted = BASE_PAGE + f'\nHe wrote "{QUOTE}".\n'
        wrapped = BASE_PAGE + '\nHe wrote "every finite group of odd\norder is solvable".\n'
        self.assertEqual(self.change(PAGE, wrapped, base=quoted), [])
        self.repo.git("rm", "-q", PAGE)
        self.assertEqual(self.change("graph/roadmap/Algebra/moved.md", "A new line.\n" + wrapped), [])

    def test_a_licence_with_an_attribution_allows_the_quote(self) -> None:
        for licence in ("in the public domain", "CC BY 4.0", "CC BY-SA 4.0", "CC-BY-SA", "CC0", "Apache License 2.0",
                        "Apache-2.0", "the MIT License", "BSD-3-Clause"):
            with self.subTest(licence=licence):
                self.assertNotReported(f'The notes (https://example.org/notes), {licence}, say "{QUOTE}".')
                self.assertReported(f'The notes, {licence}, say "{QUOTE}".')
        for attribution in ("[the notes](https://example.org/notes)", "\u00a9 A. Author", "(c) A. Author",
                            "Copyright A. Author", "doi:10.1000/xyz"):
            with self.subTest(attribution=attribution):
                self.assertNotReported(f'The notes, {attribution}, CC BY 4.0, say "{QUOTE}".')
        self.assertReported(f'The notes (https://example.org/notes), MIT Press, say "{QUOTE}".')

    def test_a_noncommercial_or_noderivatives_licence_allows_nothing(self) -> None:
        for licence in ("CC BY-NC 4.0", "CC BY-ND 4.0", "CC BY-NC-SA 4.0", "CC BY-NC-ND 4.0", "CC BY NC", "CC-BY-nd",
                        "CC BY 4.0 (NonCommercial)", "CC BY 4.0, no derivatives", "CC BY-SA, Non-Commercial use"):
            with self.subTest(licence=licence):
                self.assertReported(f'The notes (https://example.org/notes), {licence}, say "{QUOTE}".')

    def test_a_citation_allows_its_first_quoted_span_only(self) -> None:
        self.assertNotReported(f'## Sources\n\n- A. Author, "{QUOTE}", J. Algebra 1 (2000).')
        self.assertNotReported(f'## Sources\n\n- A. Author, "{QUOTE}", J. Algebra 1 (2000).\n'
                               f'- B. Author, "{OTHER}", J. Algebra 2 (2001).')
        self.assertNotReported(f'## Source\n\n- A. Author, "{QUOTE}", J. Algebra 1 (2000).')
        self.assertNotReported(f'## References\n\n- A. Author, "{QUOTE}", J. Algebra 1 (2000).')
        self.assertNotReported(f'Source: A. Author, "{QUOTE}", J. Algebra 1 (2000).')
        self.assertNotReported(f'See also A. Author, "{QUOTE}", J. Algebra 1 (2000).')
        self.assertNotReported(f'- A. Author, "{QUOTE}", J. Algebra, doi:10.1000/xyz.')
        self.assertNotReported(f'- A. Author, "{QUOTE}", arXiv:2001.00001.')
        self.assertReported(f'## Sources\n\n- A. Author, "{QUOTE}", J. Algebra 1 (2000), says "{OTHER}".')
        self.assertReported(f'Source: A. Author, "{QUOTE}", where we read "{OTHER}".')
        self.assertReported(f'## Remarks\n\n- A. Author, "{QUOTE}", J. Algebra 1 (2000).')
        self.assertReported(f'## Sources of error\n\n- A. Author, "{QUOTE}", J. Algebra 1 (2000).')
        self.assertReported(f'## Sources\n\n# Remarks\n\n- A. Author, "{QUOTE}", J. Algebra 1 (2000).')
        self.assertReported(f'A. Author writes "{QUOTE}", doi:10.1000/xyz.')

    def test_code_and_mathematics_hide_quotes(self) -> None:
        for body in (f'Run `say "{QUOTE}"` here.', f'```\nsay "{QUOTE}"\n```', f'Here $\\text{{"{QUOTE}"}}$.',
                     f'$$\n\\text{{"{QUOTE}"}}\n$$', f'Here \\(\\text{{"{QUOTE}"}}\\).',
                     f'Here \\[\\text{{"{QUOTE}"}}\\].', f'\\[\n\\text{{"{QUOTE}"}}\n\\]'):
            with self.subTest(body=body):
                self.assertNotReported(body)
        self.assertReported(f'Run say "{QUOTE}" here.')

    def test_a_docstring_is_read_and_lean_code_is_not(self) -> None:
        reports = self.change(LEAN, BASE_LEAN + f'\n/-- He wrote "{QUOTE}". -/\ndef y : Nat := 2\n', base=BASE_LEAN)
        self.assertEqual(reports, [f"REPORT [quotes]: {LEAN}:4: a new quoted passage of 43 bytes, 8 words"])
        for code in (f'def s : String := "{QUOTE}"\n', f'-- He wrote "{QUOTE}".\n', f'/- He wrote "{QUOTE}". -/\n',
                     f'def s : String := "/-- He wrote \\"{QUOTE}\\". -/"\n'):
            with self.subTest(code=code):
                self.assertEqual(self.change(LEAN, BASE_LEAN + code, base=BASE_LEAN), [])
        # A character literal holding a quote mark opens no string, so the doc comment after it is read.
        reports = self.change(LEAN, BASE_LEAN + "def c : Char := '\"'\n" + f'/-- He wrote "{QUOTE}". -/\n',
                              base=BASE_LEAN)
        self.assertEqual(len(reports), 1)

    def test_a_module_doc_is_read(self) -> None:
        reports = self.change(LEAN, BASE_LEAN + f'\n/-! # Notes\n\nHe wrote "{QUOTE}". -/\n', base=BASE_LEAN)
        self.assertEqual(len(reports), 1)
        self.assertIn(f"{LEAN}:6:", reports[0])

    def test_files_outside_the_scope_are_not_read(self) -> None:
        self.assertEqual(self.change("docs/notes.md", f'He wrote "{QUOTE}".\n'), [])
        self.assertEqual(self.change("graph/notes.md", f'He wrote "{QUOTE}".\n'), [])
        self.assertEqual(self.change("autoform/tests/A.lean", f'/-- He wrote "{QUOTE}". -/\n'), [])

    def test_a_quote_in_a_new_page_or_lean_file_is_reported(self) -> None:
        self.assertEqual(self.change("graph/roadmap/Algebra/new-page.md", f'# New\n\nHe wrote "{QUOTE}".\n'),
                         [f"REPORT [quotes]: graph/roadmap/Algebra/new-page.md:3: a new quoted passage of 43 bytes,"
                          " 8 words"])
        self.assertEqual(len(self.change("library/MathlibExt/New.lean", f'/-- He wrote "{QUOTE}". -/\ndef z : Nat := 3\n')), 1)

    def test_report_mode_never_fails_and_enforce_does(self) -> None:
        self.repo.write(PAGE, BASE_PAGE + f'\nHe wrote "{QUOTE}".\n')
        self.repo.commit()
        report = self.repo.run()
        self.assertEqual(report.returncode, 0)
        self.assertIn("report mode: not failing", report.stdout)
        self.assertIn("HEAD's first parent", report.stdout)
        enforce = self.repo.run("--enforce")
        self.assertEqual(enforce.returncode, 1)
        self.assertIn(f"FAIL [quotes]: {PAGE}:7:", enforce.stdout)
        self.assertEqual(self.repo.run(ATLAS_QUOTE_CHECK="enforce").returncode, 1)
        self.assertEqual(self.repo.run(ATLAS_QUOTE_CHECK="report").returncode, 0)
        self.assertEqual(self.repo.run(ATLAS_QUOTE_CHECK="off").returncode, 2)
        self.assertEqual(self.repo.run("--base", "HEAD~1", "--enforce").returncode, 1)
        self.assertEqual(self.repo.run("--base", "HEAD", "--enforce").returncode, 0)

    def test_the_base_can_come_from_the_environment(self) -> None:
        start = self.repo.git("rev-parse", "HEAD")
        self.repo.write(PAGE, BASE_PAGE + f'\nHe wrote "{QUOTE}".\n')
        self.repo.commit()
        self.repo.write("graph/roadmap/Algebra/other.md", "# Other\n")
        self.repo.commit()
        self.assertEqual(self.repo.run("--enforce").returncode, 0)  # HEAD's first parent: only the last commit
        result = self.repo.run("--enforce", ATLAS_QUOTE_BASE=start)
        self.assertEqual(result.returncode, 1)
        self.assertIn(f"FAIL [quotes]: {PAGE}:7:", result.stdout)
        self.assertEqual(self.repo.run("--enforce", ATLAS_QUOTE_BASE=start, ATLAS_QUOTE_CHECK="report").returncode, 1)
        self.assertEqual(self.repo.run(ATLAS_QUOTE_BASE=start, ATLAS_QUOTE_CHECK="enforce").returncode, 1)
        self.assertEqual(self.repo.run("--base", "HEAD", "--enforce", ATLAS_QUOTE_BASE=start).returncode, 0)
        self.assertEqual(self.repo.run(ATLAS_QUOTE_BASE="nonexistent").returncode, 2)
        self.assertIn(f"{start[:12]}", self.repo.run(ATLAS_QUOTE_BASE=start).stdout)

    def test_no_base_checks_nothing_and_says_so(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        lone = Repo(Path(tmp.name) / "lone")
        lone.write(PAGE, f'He wrote "{QUOTE}".\n')
        lone.commit()
        result = lone.run("--enforce")
        self.assertEqual(result.returncode, 0)
        self.assertIn("no base", result.stdout)
        self.assertEqual(lone.run("--base", "nonexistent").returncode, 2)


if __name__ == "__main__":
    unittest.main()
