"""Checks of the repository's Markdown files: the top-level ones, docs/ and the agents' skills in .agents/.

    python3 -m unittest discover -s scripts/checks -p test_docs.py -v

scripts/test_scripts.sh runs them for every change, a change to the docs alone included. They read each file as Git's
index holds it, from its blob, so they never follow a symbolic link or read a file Git does not track, and a finding
names its place, `path:line`, and the rule it breaks, never the line itself. They parse no Markdown: the only lines
that may name a retired data file are those between two marker lines, in the two files that are about the cutover.
"""

from __future__ import annotations

import os
import re
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
# The files read: the top-level Markdown files, and those in docs/ and .agents/ at any depth.
PATHSPECS = (":(glob)*.md", ":(glob)docs/**/*.md", ":(glob).agents/**/*.md")
# Git's modes for a regular file; a symbolic link (120000) or a submodule (160000) is no file to read.
REGULAR = (b"100644", b"100755")

# A name of a combined data file that the cutover to files of one entity each retired, by the rule it breaks.
RETIRED = {
    "names scripts/taxonomy.json, which graph/taxonomy.json and graph/taxonomy/ replaced": re.compile(
        r"scripts/taxonomy\.json"),
    "names a references.bib, which graph/references/ replaced": re.compile(r"references\.bib"),
    "names a graph/links/*.jsonl file, which graph/links/<id[3:5]>/<id>.json files replaced": re.compile(
        r"graph/links/[^/\s`]*\.jsonl"),
    "shows a row's page as ../roadmap/, which a row's own file gives as ../../roadmap/": re.compile(
        r'"uri": "\.\./roadmap/'),
}
# The two files about the retired files, how a pull request made before the cutover comes across it and how to roll
# the cutover back, and the lines that open and close the one block of each that may name them. Each marker is a whole
# line, in the first column; neither name may appear anywhere else.
ALLOWED = ("docs/graph/maintaining.md", "docs/graph/rules.md")
BEGIN, END = "<!-- retired-paths:begin -->", "<!-- retired-paths:end -->"
MARKERS = ("retired-paths:begin", "retired-paths:end")


def markdown_files(root: Path) -> dict[str, str]:
    """The Markdown files of the repository at *root* as Git's index holds them, by path. Only a regular file's blob
    is read, from Git's objects: a symbolic link, a submodule, a path in conflict or a file Git does not track is
    not."""
    git = ["git", "-C", str(root)]
    listing = subprocess.run([*git, "ls-files", "--stage", "-z", "--", *PATHSPECS], capture_output=True,
                             check=True).stdout
    blobs = {}
    for entry in filter(None, listing.split(b"\0")):
        mode, blob, stage = entry.split(b"\t", 1)[0].split(b" ")
        if mode in REGULAR and stage == b"0":
            blobs[entry.split(b"\t", 1)[1].decode("utf-8")] = blob.decode("ascii")
    data = subprocess.run([*git, "cat-file", "--batch"], input="".join(f"{blob}\n" for blob in blobs.values()).encode(),
                          capture_output=True, check=True).stdout
    files, at = {}, 0
    for path, blob in blobs.items():
        end = data.index(b"\n", at)
        name, kind, size = data[at:end].decode("ascii").split(" ")
        if (name, kind) != (blob, "blob"):
            raise ValueError(f"git cat-file gave {name} {kind} for {path}'s blob {blob}")
        files[path] = data[end + 1:end + 1 + int(size)].decode("utf-8")
        at = end + 1 + int(size) + 1
    return files


def source_lines(text: str) -> list[str]:
    """*text*'s lines as Git and an editor number them: split at each line feed alone, each without the one carriage
    return that may precede its line feed (a CRLF ending). A line or paragraph separator, a form feed, a vertical tab,
    a next-line character or any other carriage return stays inside its line, a last one without a line feed
    included."""
    lines = text.split("\n")
    last = lines.pop()  # what follows the last line feed: a last line without one, unless empty
    return [line.removesuffix("\r") for line in lines] + ([last] if last else [])


def allowed_lines(path: str, lines: list[str]) -> tuple[range, list[str]]:
    """The line numbers of *path* that may name a retired file, and what is wrong with its markers. Outside ALLOWED no
    line may hold a marker's name. In an allowed file, one line is exactly BEGIN, one later line exactly END, and no
    other line holds either name; anything else leaves no line allowed."""
    marked = [(number, line) for number, line in enumerate(lines, 1) if any(name in line for name in MARKERS)]
    if path not in ALLOWED:
        return range(0), [f"{path}:{number}: holds a retired-paths marker, which only {' and '.join(ALLOWED)} may hold"
                          for number, _ in marked]
    problems = [f"{path}:{number}: holds a retired-paths marker that is not a whole line of its own"
                for number, line in marked if line not in (BEGIN, END)]
    begins = [number for number, line in marked if line == BEGIN]
    ends = [number for number, line in marked if line == END]
    if len(begins) != 1 or len(ends) != 1 or begins[0] > ends[0]:
        problems.append(f"{path}: needs one line {BEGIN} and, after it, one line {END}")
    return (range(0) if problems else range(begins[0] + 1, ends[0])), problems


def retired_names(files: dict[str, str]) -> list[str]:
    """What *files* get wrong: a misplaced marker, or a line that names a combined data file the cutover retired
    outside an allowed block, as `path:line: <the rule>`."""
    found = []
    for path, text in sorted(files.items()):
        lines = source_lines(text)
        allowed, problems = allowed_lines(path, lines)
        found += problems
        found += [f"{path}:{number}: {rule}" for number, line in enumerate(lines, 1) if number not in allowed
                  for rule, pattern in RETIRED.items() if pattern.search(line)]
    return found


class Repository:
    """A Git repository of Markdown files, for the checks' own tests."""

    def __init__(self, root: Path) -> None:
        self.root = root
        root.mkdir(parents=True)
        self.git("init", "-q")

    def git(self, *arguments: str) -> None:
        subprocess.run(["git", "-C", str(self.root), *arguments], check=True, capture_output=True,
                       env={**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1"})

    def write(self, path: str, text: str) -> None:
        (self.root / path).parent.mkdir(parents=True, exist_ok=True)
        (self.root / path).write_text(text, encoding="utf-8")


class DocsNameTheDataFiles(unittest.TestCase):
    """The docs, the skills and the repository's top-level Markdown files name the data files, never the combined files
    the cutover retired, but between the markers of the two files about them. A row they show refers to its page from
    its own folder, graph/links/<id[3:5]>/."""

    def test_no_retired_file(self) -> None:
        self.assertEqual(retired_names(markdown_files(ROOT)), [])

    def test_both_files_mark_their_block(self) -> None:
        files = markdown_files(ROOT)
        for path in ALLOWED:
            with self.subTest(path=path):
                allowed, problems = allowed_lines(path, source_lines(files[path]))
                self.assertEqual(problems, [])
                self.assertTrue(allowed)

    def test_a_finding_names_its_place_and_rule_and_reads_no_link(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            repo, outside = Repository(Path(temporary) / "repo"), Path(temporary) / "outside.md"
            repo.write("docs/guide.md", "# Guide\n\nA sentence of the guide.\nThe old docs/references.bib file.\n")
            repo.write("README.md", 'A row: {"uri": "../roadmap/Algebra/one.md"}\n')
            repo.write("docs/notes.txt", "scripts/taxonomy.json\n")  # not a Markdown file
            outside.write_text("A line outside the repository: scripts/taxonomy.json\n", encoding="utf-8")
            (repo.root / "docs/linked.md").symlink_to(outside)
            (repo.root / ".agents/skills").mkdir(parents=True)
            (repo.root / ".agents/skills/folder.md").symlink_to(outside)
            repo.git("add", "-A")
            repo.write("docs/untracked.md", "graph/links/Algebra.jsonl\n")
            files = markdown_files(repo.root)
            self.assertEqual(sorted(files), ["README.md", "docs/guide.md"])
            found = retired_names(files)
        _, bibliography, _, subject = RETIRED
        self.assertEqual(found, [f"README.md:1: {subject}", f"docs/guide.md:4: {bibliography}"])
        self.assertNotIn("sentence", "\n".join(found))
        self.assertNotIn("outside", "\n".join(found))

    def test_only_the_lines_between_the_markers_may_name_them(self) -> None:
        taxonomy, bibliography, links, _ = RETIRED
        rules = (f"# Rules\nscripts/taxonomy.json\n{BEGIN}\ndocs/references.bib\n```\n# a comment\n"
                 f"graph/links/Algebra.jsonl\n```\n{END}\n```\ndocs/references.bib\n```\n")
        self.assertEqual(retired_names({"docs/graph/rules.md": rules}),
                         [f"docs/graph/rules.md:2: {taxonomy}", f"docs/graph/rules.md:11: {bibliography}"])
        self.assertEqual(retired_names({"docs/guide.md": "```\ngraph/links/Algebra.jsonl\n```\n"}),
                         [f"docs/guide.md:2: {links}"])

    def test_markers_out_of_place_allow_nothing(self) -> None:
        taxonomy, *_ = RETIRED
        path, inside = "docs/graph/maintaining.md", "scripts/taxonomy.json"
        needs = f"{path}: needs one line {BEGIN} and, after it, one line {END}"
        loose = f"{path}:{{}}: holds a retired-paths marker that is not a whole line of its own"
        for name, lines, problems in (
                ("no begin", [inside, END], [needs]),
                ("no end", [BEGIN, inside], [needs]),
                ("reversed", [END, inside, BEGIN], [needs]),
                ("two begins", [BEGIN, BEGIN, inside, END], [needs]),
                ("two ends", [BEGIN, inside, END, END], [needs]),
                ("indented", [" " + BEGIN, inside, END], [loose.format(1), needs]),
                ("inline", [BEGIN, inside, f"The end. {END}"], [loose.format(3), needs]),
                ("trailing space", [BEGIN + " ", inside, END], [loose.format(1), needs]),
                ("a third marker", [BEGIN, inside, END, "retired-paths:begin in prose"], [loose.format(4)]),
        ):
            with self.subTest(name):
                number = lines.index(inside) + 1
                self.assertEqual(retired_names({path: "\n".join(lines) + "\n"}),
                                 [*problems, f"{path}:{number}: {taxonomy}"])

    def test_a_line_is_what_git_counts_as_one(self) -> None:
        # Only a line feed ends a line, as in `git diff` and an editor: a marker after any other break character is
        # inside a longer line, so it marks nothing, and a finding keeps Git's line number.
        taxonomy, *_ = RETIRED
        path = "docs/graph/rules.md"
        loose = f"{path}:1: holds a retired-paths marker that is not a whole line of its own"
        needs = f"{path}: needs one line {BEGIN} and, after it, one line {END}"
        for separator in ("\u2028", "\u2029", "\x0c", "\x0b", "\x85", "\r", "\x1c", "\x1d", "\x1e"):
            with self.subTest(separator=repr(separator)):
                text = f"intro{separator}{BEGIN}\nscripts/taxonomy.json\n{END}\n"
                self.assertEqual(retired_names({path: text}), [loose, needs, f"{path}:2: {taxonomy}"])
        for newline in ("\n", "\r\n"):
            with self.subTest(newline=repr(newline)):
                text = newline.join(["intro", BEGIN, "scripts/taxonomy.json", END, "scripts/taxonomy.json", ""])
                self.assertEqual(retired_names({path: text}), [f"{path}:5: {taxonomy}"])
        self.assertEqual(retired_names({"docs/guide.md": "intro\u2028prose\nscripts/taxonomy.json\n"}),
                         [f"docs/guide.md:2: {taxonomy}"])

    def test_lines_end_at_a_line_feed_alone(self) -> None:
        for text, lines in (("", []), ("\n", [""]), ("x\n", ["x"]), ("x\r\n", ["x"]), ("x", ["x"]), ("x\r", ["x\r"]),
                            ("\r", ["\r"]), ("x\r\ny\r", ["x", "y\r"]), ("x\r\r\n", ["x\r"]), ("x\ny", ["x", "y"])):
            with self.subTest(text=repr(text)):
                self.assertEqual(source_lines(text), lines)

    def test_an_end_marker_with_a_carriage_return_of_its_own_marks_nothing(self) -> None:
        # A carriage return not followed by a line feed is part of the line, at the end of the file too.
        taxonomy, *_ = RETIRED
        path = "docs/graph/rules.md"
        loose = f"{path}:3: holds a retired-paths marker that is not a whole line of its own"
        needs = f"{path}: needs one line {BEGIN} and, after it, one line {END}"
        for ending, valid in (("", True), ("\n", True), ("\r\n", True), ("\r", False), ("\r\r\n", False)):
            with self.subTest(ending=repr(ending)):
                found = retired_names({path: f"{BEGIN}\nscripts/taxonomy.json\n{END}{ending}"})
                self.assertEqual(found, [] if valid else [loose, needs, f"{path}:2: {taxonomy}"])

    def test_a_marker_elsewhere_is_refused(self) -> None:
        taxonomy, *_ = RETIRED
        guide = f"# Guide\n{BEGIN}\nscripts/taxonomy.json\n{END}\n```\nretired-paths:end\n```\n"
        only = "holds a retired-paths marker, which only docs/graph/maintaining.md and docs/graph/rules.md may hold"
        self.assertEqual(retired_names({"docs/guide.md": guide}),
                         [f"docs/guide.md:{line}: {only}" for line in (2, 4, 6)] + [f"docs/guide.md:3: {taxonomy}"])


if __name__ == "__main__":
    unittest.main()
