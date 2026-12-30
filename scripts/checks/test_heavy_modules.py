#!/usr/bin/env python3
"""Keep scripts/heavy-modules.txt and scripts/heavy-modules-alone.txt strict, and ci.yml's step that reads them safe.

The build job of .github/workflows/ci.yml builds the modules the first file lists before the full build: one at a time
on the standard runner, two at a time on the 16-core runner, where those the second file lists too still build alone.
The files are data that a change outside .github/ can edit, so the step refuses each unless it is a regular file (not
a link, nor in a linked scripts folder) of printable ASCII lines; stops on any line that is not a module name or a
comment, and on a name that only the second file lists, before it builds anything; warns about a name with no file,
and about a list where no name resolves, instead of failing; and passes each name to lake as one argument. The step
runs here with a stand-in for `lake`, under bash as GitHub runs it. This test reads a list only through read_list,
which makes the same checks on the raw bytes before it parses them, and reports a problem by file and line, never with
the file's text.

Run with: python3 -m unittest discover -s scripts/checks -p test_heavy_modules.py
"""

from __future__ import annotations

import itertools
import os
import re
import stat
import subprocess
import tempfile
import textwrap
import tomllib
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LIST = ROOT / "scripts" / "heavy-modules.txt"
ALONE = ROOT / "scripts" / "heavy-modules-alone.txt"
CI = ROOT / ".github" / "workflows" / "ci.yml"
LAKEFILE = ROOT / "lakefile.toml"
STEP = "      - name: Build memory-heavy modules first\n"
WHERE = "scripts/heavy-modules.txt"
WHERE_ALONE = "scripts/heavy-modules-alone.txt"
# A module name: dot-separated components of letters, digits and underscores, none starting with a digit. No space,
# quote, `$`, `;`, `/` or any other character the shell or a path would read.
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
STEP_NAME = "^[A-Za-z_][A-Za-z0-9_]*([.][A-Za-z_][A-Za-z0-9_]*)*$"
# The bytes a list may hold: printable ASCII and the newline (no NUL, CR, tab or other control byte, nothing over 0x7E).
ALLOWED = frozenset(b"\n" + bytes(range(0x20, 0x7F)))
BOTH = "for list in scripts/heavy-modules.txt scripts/heavy-modules-alone.txt; do\n"
GUARD = 'if [[ -L scripts || -L "$list" || ! -f "$list" ]]; then\n'
PREPASS = "if ! bad=$(LC_ALL=C tr -d '\\n -~' < \"$list\" | wc -c); then\n"
NOT_REGULAR = "::error file={}::not a regular file (a link, a folder, a pipe or missing)\n"
UNREADABLE = "::error file={}::cannot read the file\n"
NOT_ASCII = "::error file={}::only printable ASCII characters and newlines are allowed\n"
NONE_RESOLVED = f"::warning file={WHERE}::no listed module resolved, so none is built first\n"


class ListError(Exception):
    """A list that the step would refuse, or that breaks the file's format. The message names the file and a line,
    never the file's text."""


def read_list(path: Path) -> bytes:
    """The raw bytes of a list file, read only if it is a regular file and not a symbolic link, in a folder that is not
    a link either: checked before it is opened, then opened without following a link or waiting on a pipe."""
    where = f"scripts/{path.name}"
    try:
        folder, info = os.lstat(path.parent), os.lstat(path)
    except OSError:
        raise ListError(f"{where}: missing") from None
    if not stat.S_ISDIR(folder.st_mode) or not stat.S_ISREG(info.st_mode):
        raise ListError(f"{where}: not a regular file (a link, a folder, a pipe or other), or in a linked folder")
    try:
        descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError:
        raise ListError(f"{where}: cannot be opened as a regular file") from None
    with os.fdopen(descriptor, "rb") as handle:
        if not stat.S_ISREG(os.fstat(handle.fileno()).st_mode):
            raise ListError(f"{where}: not a regular file")
        return handle.read()


def parse_list(data: bytes, listed: list[str] | None = None) -> list[str]:
    """The module names in a list's bytes, in order: printable ASCII and newlines only, one final newline, each line a
    module name, a comment (starting with #) or empty, no module twice, and at least one module. Given `listed`, the
    first list's names, the bytes are the second list's: each name must be one of them, and there may be none."""
    where = WHERE if listed is None else WHERE_ALONE
    if any(byte not in ALLOWED for byte in data):
        raise ListError(f"{where}: a byte that is not printable ASCII or a newline (a NUL, CR, tab or non-ASCII byte)")
    if not data.endswith(b"\n") or data.endswith(b"\n\n"):
        raise ListError(f"{where}: the file must end with exactly one newline")
    names: list[str] = []
    for number, line in enumerate(data[:-1].decode("ascii").split("\n"), 1):
        if not line or line.startswith("#"):
            continue
        if not NAME.fullmatch(line):
            raise ListError(f"{where}, line {number}: not a module name or a comment")
        if line in names:
            raise ListError(f"{where}, line {number}: a module listed twice")
        if listed is not None and line not in listed:
            raise ListError(f"{where}, line {number}: a module that {WHERE} does not list")
        names.append(line)
    if not names and listed is None:
        raise ListError(f"{where}: no module listed")
    return names


def load_list(path: Path = LIST, listed: list[str] | None = None) -> list[str]:
    """The module names in a list file, read through the guarded reader."""
    return parse_list(read_list(path), listed)


def step_text() -> str:
    """ci.yml's step that builds the listed modules."""
    text = CI.read_text(encoding="utf-8")
    start = text.index(STEP)
    return text[start:text.index("\n      - ", start + 1)]


def step_script() -> str:
    """The step's `run:` script."""
    lines = []
    for line in step_text().split("        run: |\n", 1)[1].split("\n"):
        if line.strip() and not line.startswith(" " * 10):
            break  # the comments of the next step
        lines.append(line)
    return textwrap.dedent("\n".join(lines)).strip("\n") + "\n"


def stand_in(root: Path, module: str) -> None:
    """An empty source file for `module` under root/library."""
    path = root / "library" / (module.replace(".", "/") + ".lean")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("")


class TheFile(unittest.TestCase):
    def test_the_committed_lists_pass_the_guarded_loader(self) -> None:
        try:
            names = load_list()
            load_list(ALONE, names)
        except ListError as error:
            self.fail(str(error))  # the file and a line, never its text
        self.assertTrue(names)

    def test_two_at_a_time_exactly_where_the_job_runs_on_the_16_core_runner(self) -> None:
        text = CI.read_text(encoding="utf-8")
        job = text[text.index("\n  build:\n"):text.index(STEP)].split("\n    steps:\n", 1)[0]
        runs_on = re.search(r"(?m)^    runs-on: \$\{\{ (.+) && '16-core-ubuntu' \|\| 'ubuntu-24\.04' \}\}$", job)
        self.assertIsNotNone(runs_on, "the build job picks its runner in another way: let the step follow it")
        head = step_text().split("        run: |\n")[0]
        self.assertIn(f"          LARGE_RUNNER: ${{{{ {runs_on.group(1)} }}}}\n", head)

    def test_the_step_takes_the_names_this_test_takes(self) -> None:
        pattern = re.search(r"(?m)^name='([^']*)'$", step_script())
        self.assertIsNotNone(pattern, "the step keeps its pattern in `name`")
        self.assertEqual(pattern.group(1), STEP_NAME)
        self.assertEqual(STEP_NAME.replace("[.]", r"\.").replace("(", "(?:")[1:-1], NAME.pattern)

    def test_the_step_looks_in_the_libraries_source_folders(self) -> None:
        libraries = tomllib.loads(LAKEFILE.read_text(encoding="utf-8"))["lean_lib"]
        self.assertEqual({library["srcDir"] for library in libraries}, {"library", "library/tests"},
                         "lakefile.toml has a new source folder: let the step look there too")
        self.assertIn('if [[ -f "library/$path" || -f "library/tests/$path" ]]; then\n', step_script())

    def test_the_step_checks_the_file_before_it_reads_it_and_quotes_each_name(self) -> None:
        script = step_script()
        for text in (BOTH, GUARD, PREPASS, 'if [[ "$bad" -ne 0 ]]; then\n', "done < scripts/heavy-modules.txt\n",
                     "done < scripts/heavy-modules-alone.txt\n", '  lake build "$module" || status=1\n',
                     '  lake build "${rest[@]:i:2}" || status=1\n'):
            self.assertIn(text, script)
        self.assertLess(script.index(BOTH), script.index(GUARD))
        self.assertLess(script.index(GUARD), script.index(PREPASS))
        self.assertLess(script.index(PREPASS), script.index("while IFS= read -r module"))
        self.assertEqual([script.count(text) for text in ('< "$list"', f"< {WHERE}\n", f"< {WHERE_ALONE}\n")],
                         [1, 1, 1], "only the byte check and one loop read each list")
        self.assertEqual(script.count("lake "), 2, "one call for a module alone, one for a pair")
        self.assertEqual(script.count("$module"), sum(map(script.count, ('"$module"', '" $module "', '"$module "',
                                                                         "$module: no such"))),
                         "every use of a name is quoted, or follows the check in a warning")


class TheLoader(unittest.TestCase):
    """read_list and parse_list on lists in a temporary checkout, with a sibling folder outside it."""

    MARKER = "Zq7Marker"

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        base = Path(self.tmp.name)
        self.root, self.outside = base / "checkout", base / "outside"
        (self.root / "scripts").mkdir(parents=True)
        self.outside.mkdir()
        self.list = self.root / "scripts" / "heavy-modules.txt"
        (self.outside / "heavy-modules.txt").write_text(f"# {self.MARKER}\nA.B\n{self.MARKER}.C\n")

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def clear(self) -> None:
        if os.path.islink(self.list) or (os.path.lexists(self.list) and not self.list.is_dir()):
            os.unlink(self.list)
        elif self.list.is_dir():
            self.list.rmdir()

    def refused(self) -> None:
        with self.assertRaises(ListError) as caught:
            load_list(self.list)
        self.assertTrue(str(caught.exception).startswith(WHERE))
        self.assertNotIn(self.MARKER, str(caught.exception), "the message holds no text of the file")

    def test_a_link_or_another_kind_of_file_is_refused_unread(self) -> None:
        cases = {
            "a link to a file outside the checkout": lambda: os.symlink(self.outside / "heavy-modules.txt", self.list),
            "a link to a folder": lambda: os.symlink(self.outside, self.list),
            "a folder": lambda: self.list.mkdir(),
            "a named pipe": lambda: os.mkfifo(self.list),
            "missing": lambda: None,
        }
        for label, make in cases.items():
            with self.subTest(label):
                try:
                    make()
                    self.refused()
                finally:
                    self.clear()

    def test_a_list_in_a_linked_scripts_folder_is_refused_unread(self) -> None:
        (self.root / "scripts").rmdir()
        os.symlink(self.outside, self.root / "scripts")
        self.refused()

    def test_raw_bytes_are_checked_and_never_echoed(self) -> None:
        marker = self.MARKER.encode()
        cases = {
            "CRLF line ends": b"A.B\r\n" + marker + b".C\r\n",
            "a NUL inside a name": b"A.B\n" + marker + b"\x00.C\n",
            "a tab": b"A.B\t" + marker + b"\n",
            "a non-ASCII byte in a comment": b"# " + marker + b" caf\xc3\xa9\nA.B\n",
            "a non-ASCII letter in a name": b"A.B\n" + marker + b".\xc3\xa9\n",
            "no final newline": b"A.B\n" + marker + b".C",
            "a blank last line": b"A.B\n" + marker + b".C\n\n",
            "a line that is not a name": b"A.B\n" + marker + b" C\n",
            "a module twice": b"A.B\n" + marker + b".C\nA.B\n",
            "only comments": b"# " + marker + b"\n",
        }
        for label, data in cases.items():
            with self.subTest(label):
                self.list.write_bytes(data)
                self.refused()

    def test_a_good_list(self) -> None:
        self.list.write_bytes(b"# a comment\n\nA.B\nATest.C\n# another # comment\n")
        self.assertEqual(load_list(self.list), ["A.B", "ATest.C"])

    def test_the_second_list_names_only_modules_of_the_first(self) -> None:
        alone = self.root / "scripts" / "heavy-modules-alone.txt"
        for data, names in ((b"# a comment\nATest.C\n", ["ATest.C"]), (b"# none\n", [])):
            alone.write_bytes(data)
            self.assertEqual(load_list(alone, ["A.B", "ATest.C"]), names)
        marker = self.MARKER.encode()
        for data in (b"A.B\n" + marker + b".C\n", b"A.B\nA.B\n", b"A.B\n" + marker + b" C\n", b"A.B\r\n", b"A.B"):
            with self.subTest(data=data):
                alone.write_bytes(data)
                with self.assertRaises(ListError) as caught:
                    load_list(alone, ["A.B", "ATest.C"])
                self.assertTrue(str(caught.exception).startswith(WHERE_ALONE))
                self.assertNotIn(self.MARKER, str(caught.exception), "the message holds no text of the file")


class TheStep(unittest.TestCase):
    """Run the step with a stand-in for lake that logs its arguments one per line, and that another one runs too."""

    MARKER = "Zq7Marker"
    # A good first list with every name the second list's cases use.
    GOOD = b"A.B.C\nATest.E\nA.D\n"

    def setUp(self) -> None:
        self.script = step_script()
        self.tmp = tempfile.TemporaryDirectory()
        base = Path(self.tmp.name)
        self.dir, self.outside = base / "checkout", base / "outside"
        for folder in ("bin", "scripts", "library"):
            (self.dir / folder).mkdir(parents=True)
        self.outside.mkdir()
        for module in ("A.B.C", "A.D", f"{self.MARKER}.X"):
            stand_in(self.dir, module)
        (self.dir / "library" / "tests" / "ATest").mkdir(parents=True)
        (self.dir / "library" / "tests" / "ATest" / "E.lean").write_text("")
        # Lists outside the checkout whose names all resolve: a step that followed a link to one would build them.
        for name in ("heavy-modules.txt", "heavy-modules-alone.txt"):
            (self.outside / name).write_text(f"# {self.MARKER}\nA.B.C\n{self.MARKER}.X\n")
        self.list = self.dir / "scripts" / "heavy-modules.txt"
        self.alone = self.dir / "scripts" / "heavy-modules-alone.txt"
        self.alone.write_bytes(b"# none\n")
        self.log = base / "calls.log"
        lake = self.dir / "bin" / "lake"
        lake.write_text('#!/usr/bin/env bash\nprintf "%s\\n" "--" "$@" >> "$LOG"\n'
                        'mkdir "$LOG.busy" 2>/dev/null || echo "another lake is running" >&2\n'
                        'sleep "${LAKE_TAKES:-0}"\nrmdir "$LOG.busy" 2>/dev/null\n'
                        'for module in "$@"; do [ "$module" != "${LAKE_FAILS:-none}" ] || exit 1; done\n')
        lake.chmod(0o755)

    def tearDown(self) -> None:
        for path in (self.list, self.alone):
            if path.exists() and not os.path.islink(path):
                path.chmod(0o644)
        self.tmp.cleanup()

    def run_step(self, listing: bytes | None, alone: bytes | None = None, large: str = "false",
                 **env: str) -> tuple[subprocess.CompletedProcess, list[list[str]]]:
        """Run the step on these lists, or on what is there; `large` is what the workflow's condition gives it."""
        for path, data in ((self.list, listing), (self.alone, alone)):
            if data is not None:
                path.write_bytes(data)
        self.log.write_text("")
        environment = dict(os.environ, LOG=str(self.log), PATH=f"{self.dir / 'bin'}:{os.environ['PATH']}",
                           LARGE_RUNNER=large, **env)
        proc = subprocess.run(["bash", "--noprofile", "--norc", "-eo", "pipefail", "-c", self.script], cwd=self.dir,
                              env=environment, capture_output=True, text=True, errors="replace", timeout=20)
        calls = [call.split("\n") for call in self.log.read_text().split("--\n")[1:]]
        return proc, [[argument for argument in call if argument] for call in calls]

    def run_with(self, where: str, data: bytes) -> tuple[subprocess.CompletedProcess, list[list[str]]]:
        """Run the step on the 16-core runner with `data` in the list `where`, and a good other list."""
        return self.run_step(data, b"# none\n", "true") if where == WHERE else self.run_step(self.GOOD, data, "true")

    def test_listed_modules_build_in_order_one_argument_each(self) -> None:
        proc, calls = self.run_step(b"# a comment\n\nA.B.C\nATest.E\n# another\nA.D")  # the last line has no newline
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(calls, [["build", "A.B.C"], ["build", "ATest.E"], ["build", "A.D"]])

    def test_a_name_with_no_file_warns_and_is_skipped(self) -> None:
        proc, calls = self.run_step(b"A.B.C\nA.Gone\nA.D\n")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(calls, [["build", "A.B.C"], ["build", "A.D"]])
        self.assertIn(f"::warning file={WHERE},line=2::A.Gone: no such module here, skipped\n", proc.stdout)
        self.assertNotIn(NONE_RESOLVED, proc.stdout)

    def test_names_not_yet_on_main_warn_while_the_others_build_in_order(self) -> None:
        proc, calls = self.run_step(b"A.B.C\nA.Later.One\nATest.E\nA.Later.Two\nA.D\nA.Later.Three\nA.Later.Four\n")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(calls, [["build", "A.B.C"], ["build", "ATest.E"], ["build", "A.D"]])
        for line, module in ((2, "A.Later.One"), (4, "A.Later.Two"), (6, "A.Later.Three"), (7, "A.Later.Four")):
            self.assertIn(f"::warning file={WHERE},line={line}::{module}: no such module here, skipped\n", proc.stdout)
        self.assertNotIn(NONE_RESOLVED, proc.stdout, "some names resolved")

    def test_a_list_where_no_name_resolves_warns(self) -> None:
        for listing in (b"A.Gone\nA.Also.Gone\n", b"# nothing listed\n"):
            with self.subTest(listing=listing):
                proc, calls = self.run_step(listing)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                self.assertEqual(calls, [])
                self.assertIn(NONE_RESOLVED, proc.stdout)

    def test_any_other_line_stops_the_step_before_a_build(self) -> None:
        lines = ("A.B.C; touch pwned", "$(touch pwned)", "`touch pwned`", "A.B.C pwned", "'A.B.C'", "A.B.C ",
                     " A.B.C", "A..C", "A.B.", ".A", "A/B/C", "../A", "-A", "A.1B", "A.B.C*", "A.B.C|x",
                     "A.B.C&&touch pwned", "A.B.C>pwned", "A{B,C}", "~A", "A.B.C#x", "$HOME", "A=B", "A.B.C\\")
        for where, line in itertools.product((WHERE, WHERE_ALONE), lines):
            with self.subTest(where=where, line=line):
                proc, calls = self.run_with(where, f"A.D\n# fine\n{line}\nA.B.C\n".encode())
                self.assertEqual(proc.returncode, 1)
                self.assertEqual(calls, [], "nothing builds before every line is checked")
                self.assertIn(f"::error file={where},line=3::not a module name\n", proc.stdout)
                self.assertNotIn(line, proc.stdout + proc.stderr, "the line itself is not echoed")
                self.assertFalse((self.dir / "pwned").exists())

    def test_bytes_other_than_printable_ascii_stop_the_step_before_a_build(self) -> None:
        cases = {
            # Bash's read drops a NUL: without the byte check, ATe<NUL>st.E would build as ATest.E.
            "a NUL inside a name": b"A.B.C\nATe\x00st.E\n",
            "CRLF line ends": b"A.B.C\r\nA.D\r\n",
            "a CR at the end of a name": b"A.D\nA.B.C\r\n",
            "a tab in a comment": b"# a\tcomment\nA.B.C\n",
            "a non-ASCII byte in a comment": b"# caf\xc3\xa9\nA.B.C\n",
            "a non-ASCII letter in a name": b"A.B.C\nA.\xc3\xa9\n",
            "a DEL byte": b"A.B.C\nA.D\x7f\n",
            "a form feed": b"A.B.C\n\x0c\nA.D\n",
        }
        for where, (label, data) in itertools.product((WHERE, WHERE_ALONE), cases.items()):
            with self.subTest(label, where=where):
                proc, calls = self.run_with(where, data)
                self.assertEqual(proc.returncode, 1)
                self.assertEqual(calls, [])
                self.assertIn(NOT_ASCII.format(where), proc.stdout)

    def test_a_link_or_another_kind_of_list_stops_the_step_unread(self) -> None:
        cases = {
            "a link to a list outside the checkout": lambda path: os.symlink(self.outside / path.name, path),
            "a link to a folder": lambda path: os.symlink(self.outside, path),
            "a folder": lambda path: path.mkdir(),
            "a named pipe": os.mkfifo,
            "missing": lambda path: None,
        }
        for path, (label, make) in itertools.product((self.list, self.alone), cases.items()):
            with self.subTest(label, path=path.name):
                self.list.write_bytes(self.GOOD)
                self.alone.write_bytes(b"# none\n")
                path.unlink()
                try:
                    make(path)
                    proc, calls = self.run_step(None, None, "true")
                    self.assertEqual(proc.returncode, 1)
                    self.assertEqual(calls, [], "nothing builds")
                    self.assertIn(NOT_REGULAR.format(f"scripts/{path.name}"), proc.stdout)
                    self.assertNotIn(self.MARKER, proc.stdout + proc.stderr, "the linked list is not read")
                finally:
                    if path.is_dir() and not os.path.islink(path):
                        path.rmdir()
                    elif os.path.lexists(path):
                        os.unlink(path)

    def test_lists_in_a_linked_scripts_folder_stop_the_step_unread(self) -> None:
        (self.dir / "scripts").rename(self.dir / "elsewhere")
        os.symlink(self.outside, self.dir / "scripts")
        proc, calls = self.run_step(None, None, "true")
        self.assertEqual(proc.returncode, 1)
        self.assertEqual(calls, [], "nothing builds")
        self.assertIn(NOT_REGULAR.format(WHERE), proc.stdout)
        self.assertNotIn(self.MARKER, proc.stdout + proc.stderr, "the linked lists are not read")

    @unittest.skipIf(os.geteuid() == 0, "root reads a file whatever its mode")
    def test_an_unreadable_list_stops_the_step(self) -> None:
        for path in (self.list, self.alone):
            with self.subTest(path=path.name):
                self.list.write_bytes(self.GOOD)
                path.chmod(0)
                proc, calls = self.run_step(None, None, "true")
                path.chmod(0o644)
                self.assertEqual(proc.returncode, 1)
                self.assertEqual(calls, [])
                self.assertIn(UNREADABLE.format(f"scripts/{path.name}"), proc.stdout)

    def test_a_name_that_only_the_second_list_has_stops_the_step_before_a_build(self) -> None:
        # In part of a listed name too: only a whole name counts.
        for name in (f"{self.MARKER}.X", "A.B", "B.C", "A.B.C.D"):
            with self.subTest(name=name):
                proc, calls = self.run_with(WHERE_ALONE, f"A.D\n{name}\n".encode())
                self.assertEqual(proc.returncode, 1)
                self.assertEqual(calls, [])
                self.assertEqual(proc.stdout, f"::error file={WHERE_ALONE},line=2::not in {WHERE}\n")

    def test_the_16_core_runner_builds_two_at_a_time_after_those_alone(self) -> None:
        a, b, c, d, e = names = [f"A.M{number}" for number in range(1, 6)]
        for name in (*names, f"{a}.Part"):
            stand_in(self.dir, name)
        pairs = {
            "an even number": ((a, b, c, d), (), [[a, b], [c, d]]),
            "an odd number ends with one alone": ((a, b, c, d, e), (), [[a, b], [c, d], [e]]),
            "those alone first, never in a pair": ((a, b, c, d, e), (b, e), [[b], [e], [a, c], [d]]),
            "in the first list's order, not the second's": ((a, b, c, d), (d, a), [[a], [d], [b, c]]),
            "a name with no file takes no place in a pair": ((a, "A.Gone", b, c), ("A.Gone",), [[a, b], [c]]),
            "part of a name that builds alone": ((a, f"{a}.Part", b), (f"{a}.Part",), [[f"{a}.Part"], [a, b]]),
            "all alone": ((a, b, c), (a, b, c), [[a], [b], [c]]),
        }
        for label, (listed, alone, calls) in pairs.items():
            with self.subTest(label):
                proc, made = self.run_step("".join(f"{name}\n" for name in listed).encode(),
                                           "".join(f"{name}\n" for name in alone).encode(), "true")
                self.assertEqual(proc.returncode, 0, proc.stderr)
                self.assertEqual(made, [["build", *call] for call in calls])

    def test_one_at_a_time_unless_the_condition_is_true(self) -> None:
        for large in ("false", "", "0", "1", "True", "true "):
            with self.subTest(large=large):
                proc, calls = self.run_step(self.GOOD, b"ATest.E\n", large)
                self.assertEqual(proc.returncode, 0, proc.stderr)
                self.assertEqual(calls, [["build", "A.B.C"], ["build", "ATest.E"], ["build", "A.D"]])

    def test_one_lake_runs_at_a_time(self) -> None:
        for large in ("true", "false"):
            with self.subTest(large=large):
                proc, calls = self.run_step(self.GOOD + f"{self.MARKER}.X\n".encode(), b"", large, LAKE_TAKES="0.05")
                self.assertEqual((proc.returncode, proc.stderr), (0, ""))
                self.assertEqual(len(calls), 2 if large == "true" else 4)

    def test_a_failed_build_fails_the_step_after_the_others(self) -> None:
        proc, calls = self.run_step(b"A.B.C\nA.D\nATest.E\n", LAKE_FAILS="A.D")
        self.assertEqual(proc.returncode, 1)
        self.assertEqual(calls, [["build", "A.B.C"], ["build", "A.D"], ["build", "ATest.E"]])

    def test_a_failed_pair_or_module_alone_fails_the_step_after_the_others(self) -> None:
        last = f"{self.MARKER}.X"
        for name in ("A.B.C", "ATest.E", "A.D", last):  # the one alone, the first and second of the pair, the odd one
            with self.subTest(name=name):
                proc, calls = self.run_step(self.GOOD + f"{last}\n".encode(), b"A.B.C\n", "true", LAKE_FAILS=name)
                self.assertEqual(proc.returncode, 1)
                self.assertEqual(calls, [["build", "A.B.C"], ["build", "ATest.E", "A.D"], ["build", last]])

    def test_what_the_loader_accepts_the_step_builds(self) -> None:
        for data in (b"A.B.C\nA.D\n", b"# c\n\nATest.E\n", b"A.B.C\r\nA.D\r\n", b"A.B.C\nATe\x00st.E\n",
                     b"# \t\nA.D\n", b"A.D\n\n", b"A.D", b"A.D\nA.D\n", b"A.D \n", b"# x\n"):
            with self.subTest(data=data):
                try:
                    names = parse_list(data)
                except ListError:
                    names = None
                proc, calls = self.run_step(data)
                if names is not None:
                    self.assertEqual((proc.returncode, calls), (0, [["build", name] for name in names]))
                if proc.returncode != 0:
                    self.assertIsNone(names, "the loader accepted a list the step refuses")

    def test_the_committed_lists_pass_the_step(self) -> None:
        data, second = read_list(LIST), read_list(ALONE)
        names = parse_list(data)
        alone = [name for name in names if name in parse_list(second, names)]
        rest = [name for name in names if name not in alone]
        for name in names:
            stand_in(self.dir, name)
        for large, calls in (("false", [[name] for name in names]),
                             ("true", [[name] for name in alone] + [rest[i:i + 2] for i in range(0, len(rest), 2)])):
            with self.subTest(large=large):
                proc, made = self.run_step(data, second, large)
                self.assertTrue(proc.returncode == 0, "the step refused the committed lists")
                self.assertTrue(made == [["build", *call] for call in calls],
                                "the step did not build every listed module in order")
                self.assertTrue("::warning" not in proc.stdout, "a listed module did not resolve where all exist")


if __name__ == "__main__":
    unittest.main()
