#!/usr/bin/env python3
"""Tests for import_policy.py: the policy it reads from check_axioms.lean, the import headers it reads, the imports it
refuses, the command over a tree, a commit and a blobless clone, and its wiring: check_axioms.lean applies the table as
the script does, and check.sh runs it on every Lean file."""
from __future__ import annotations

import contextlib
import io
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))

import import_policy  # noqa: E402
from import_policy import Unreadable  # noqa: E402

CHECK_AXIOMS = (ROOT / import_policy.POLICY_PATH).read_text(encoding="utf-8")
POLICY = import_policy.parse_policy(CHECK_AXIOMS)

# A policy in check_axioms.lean's form, laid out otherwise: A may import B; ATest may import A and B.
SMALL = """/- A copyright header. -/
import Lean.Elab.Command

private def libraryRoots : Array Lean.Name :=
  #[`A, `ATest, `B, `C.Sub, `«Q"--"R»]

-- private def mayImport (source target : Lean.Name) : Bool := true

/-- Which library may import which. /- A nested comment. -/ -/
private def mayImport (source target : Lean.Name) : Bool :=
  (source == `A && target == `B) ||
    -- a test library imports its own and what that one imports
    (source == `ATest &&
      (target == `A || `B == target))

run_cmd do
  let note := "a string that holds -- and /- marks, and an old definition:
private def libraryRoots : Array Lean.Name := #[`Old]"
  let quote := '"'
  pure ()
"""


def git(cwd: Path, *args: str) -> str:
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
               GIT_COMMITTER_EMAIL="t@t", GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1")
    return subprocess.run(["git", "-C", str(cwd), *args], check=True, capture_output=True, text=True, env=env).stdout


def names(pairs) -> set[tuple[str, str]]:
    return {(import_policy.dotted(source), import_policy.dotted(target)) for source, target in pairs}


class PolicyTests(unittest.TestCase):
    def test_the_policy_of_check_axioms(self):
        self.assertEqual(len(POLICY.roots), 11)
        self.assertEqual({target for source, target in names(POLICY.allowed) if source == "MathlibExt"}, set())
        self.assertIn(("CSLibExt", "MathlibExt"), names(POLICY.allowed))
        self.assertIn(("MathlibExtTest", "MathlibExt"), names(POLICY.allowed))
        self.assertNotIn(("MathlibExtTest", "CSLibExt"), names(POLICY.allowed))

    def test_open_conjecture_imports(self):
        allowed = names(POLICY.allowed)
        proved = {"MathlibExt", "CSLibExt", "PhyslibExt", "Domains"}
        self.assertEqual({dst for src, dst in allowed if src == "OpenConjectures"}, proved)
        self.assertEqual({dst for src, dst in allowed if src == "OpenConjecturesTest"}, proved | {"OpenConjectures"})
        self.assertEqual({src for src, dst in allowed if dst == "OpenConjectures"}, {"OpenConjecturesTest"})
        self.assertFalse(any(dst == "OpenConjecturesTest" for _, dst in allowed))

    def test_a_policy_laid_out_otherwise(self):
        small = import_policy.parse_policy(SMALL)
        self.assertEqual([import_policy.dotted(root) for root in small.roots], ["A", "ATest", "B", "C.Sub", 'Q"--"R'])
        self.assertEqual(names(small.allowed), {("A", "B"), ("ATest", "A"), ("ATest", "B")})
        self.assertEqual(small.violations('Q"--"R/Demo.lean', "import A.X\n"),  # a quote in a «» name opens nothing
                         [(1, 'Q"--"R.Demo must not import A.X (Q"--"R may import no other audited library)')])
        renamed = SMALL.replace("(source target", "(s t").replace("source ==", "s ==").replace("target ==", "t ==")
        self.assertEqual(import_policy.parse_policy(renamed.replace("== target", "== t")).allowed, small.allowed)

    def test_policies_it_refuses(self):
        mutations = {
            "no roots": SMALL.replace("def libraryRoots", "def libraryRootz", 1),
            "roots that are not a literal array": SMALL.replace("#[`A,", "roots ++ #[`A,"),
            "two arrays joined": SMALL.replace("#[`A, `ATest,", "#[`A]++#[`ATest,"),
            "a resolved root": SMALL.replace("#[`A,", "#[``A,"),
            "an empty element": SMALL.replace("`B, `C.Sub", "`B, , `C.Sub"),
            "no root at all": re.sub(r"#\[[^\]]*\]", "#[]", SMALL),
            "two definitions": SMALL + "\nprivate def mayImport (source target : Lean.Name) : Bool :=\n  false\n",
            "a call": SMALL.replace("(source == `A && target == `B)", "allowed source target"),
            "a negation": SMALL.replace("(source == `A &&", "(!(source == `A) &&"),
            "an inequality": SMALL.replace("target == `B)", "target != `B)"),
            "an unclosed parenthesis": SMALL.replace("`B == target))", "`B == target)"),
            "a resolved name": SMALL.replace("target == `B)", "target == ``B)"),
            "a constant": SMALL.replace("`B == target))", "`B == target)) || true"),
            "an unterminated comment": SMALL + "\n/- never closed\n",
            "an unterminated string": SMALL + '\n#eval "never closed\n',
            # The definition takes a form this script does not read: the one quoted in a string must not stand in.
            "a definition in another form": SMALL.replace("libraryRoots : Array Lean.Name :=", "libraryRoots :=", 1),
        }
        for case, text in mutations.items():
            with self.subTest(case), self.assertRaises(Unreadable):
                import_policy.parse_policy(text)


class HeaderTests(unittest.TestCase):
    def imports(self, text: str) -> list[tuple[int, str]]:
        return [(line, import_policy.dotted(name)) for line, name in import_policy.header_imports(text)]

    def test_the_forms_of_an_import(self):
        text = ("/-\nCopyright header.\n-/\n\nmodule\n\npublic import A.B\nimport all C\nmeta import D\n"
                "public meta import E.F\n-- a line comment\nimport\n  «G H».I\nimport J -- why\n"
                "import /- a /- nested -/ note -/ K\n\ndef x := 1\n")
        self.assertEqual(self.imports(text), [(7, "A.B"), (8, "C"), (9, "D"), (10, "E.F"), (13, "G H.I"), (14, "J"),
                                              (15, "K")])
        self.assertEqual(self.imports("prelude\nimport A\n"), [(2, "A")])
        self.assertEqual(self.imports("\ufeffimport A\nimport«B».C\n"), [(1, "A"), (2, "B.C")])  # a byte order mark

    def test_the_header_ends_at_the_first_command(self):
        for text in ("import A\n\nopen B\nimport C\n", "import A\npublic section\nimport C\n",
                     "import A\n/-! A module doc: MathlibExt does not import CSLibExt. -/\nimport C\n",
                     "import A\n/-- A doc comment. -/\ndef x := 1\nimport C\n", "import A\nmeta def x := 1\n",
                     'import A\n#check("«")\nimport C\n', "import A\ntheorem «unclosed\n"):  # what follows is never read
            with self.subTest(text):
                self.assertEqual(self.imports(text), [(1, "A")])
        self.assertEqual(self.imports("def x := 1\nimport A\n"), [])

    def test_headers_it_cannot_read(self):
        for text in ("/- never closed\nimport A\n", "import A\nimport", "import A\nimport «B\n", "import A..B\n",
                     "import A.B.\n", "import «A»B\n"):
            with self.subTest(text), self.assertRaises(Unreadable):
                import_policy.header_imports(text)


class CheckTests(unittest.TestCase):
    def refused(self, path: str, text: str) -> list[tuple[int, str]]:
        return POLICY.violations(path, text)

    def test_an_allowed_import(self):
        self.assertEqual(self.refused("library/CSLibExt/Code.lean", "module\n\npublic import MathlibExt.Basic\n"), [])

    def test_an_import_across_layers(self):
        self.assertEqual(self.refused("library/MathlibExt/Coding/Code.lean", "/- c -/\n\npublic import CSLibExt.Coding.Linear\n"),
                         [(3, "MathlibExt.Coding.Code must not import CSLibExt.Coding.Linear "
                              "(MathlibExt may import no other audited library)")])
        self.assertEqual([line for line, _ in self.refused("MathlibExt.lean", "import «CSLibExt».Code\n")], [1])

    def test_a_test_library(self):
        self.assertEqual(self.refused("library/tests/MathlibExtTest/Coding.lean", "import MathlibExt.Basic\nimport CSLibExt.Code\n"),
                         [(2, "MathlibExtTest.Coding must not import CSLibExt.Code "
                              "(of the other audited libraries, MathlibExtTest may import only MathlibExt)")])

    def test_imports_that_the_policy_leaves_alone(self):
        text = "import MathlibExt.Other\nimport Mathlib.Data.Nat.Basic\nimport Batteries\nimport Lean\nimport MathlibExtX\n"
        self.assertEqual(self.refused("library/MathlibExt/Basic.lean", text), [])  # its own library, and outside every library
        for path in ("scripts/Probe.lean", "MathlibExtX/Probe.lean", "library/MathlibExt/README.md"):
            self.assertEqual(self.refused(path, "import CSLibExt.Code\n"), [], path)
        self.assertEqual(self.refused("library/MathlibExt/Basic.lean", "import Mathlib\n/-! MathlibExt does not import "
                                      "PhyslibExt. -/\n"), [])


class CommandTests(unittest.TestCase):
    FILES = {
        import_policy.POLICY_PATH: CHECK_AXIOMS,
        "library/MathlibExt/Good.lean": "module\n\npublic import Mathlib.Data.Nat.Basic\n",
        "library/MathlibExt/Bad.lean": "/- header -/\n\npublic import CSLibExt.Code\n",
        "library/CSLibExt/Code.lean": "import MathlibExt.Good\n",
        "library/tests/MathlibExtTest/T.lean": "import MathlibExt.Good\nimport CSLibExt.Code\n",
        "docs/Example.lean": "import CSLibExt.Code\n",
    }
    BAD = "library/MathlibExt/Bad.lean:3: MathlibExt.Bad must not import CSLibExt.Code"
    TEST = "library/tests/MathlibExtTest/T.lean:2: MathlibExtTest.T must not import CSLibExt.Code"

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name, "repo")
        self.write(self.FILES)

    def write(self, files: dict[str, str]) -> None:
        for path, text in files.items():
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text, encoding="utf-8")

    def run_main(self, *args: str, root: Path | None = None) -> tuple[int, list[str], str]:
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            status = import_policy.main(["--root", str(root or self.root), *args])
        return status, [line.split(" (")[0] for line in out.getvalue().splitlines()], err.getvalue()

    def commit(self) -> str:
        git(self.root, "add", "-A")
        git(self.root, "commit", "-q", "-m", "c")
        return git(self.root, "rev-parse", "HEAD").strip()

    def test_every_lean_file_of_a_tree(self):
        status, lines, err = self.run_main()
        self.assertEqual((status, lines), (1, [self.BAD, self.TEST]))
        self.assertIn("FAIL [imports]: 2 finding(s) in 4 Lean file(s)", err)

    def test_listed_files(self):
        status, lines, _ = self.run_main("--files", "library/MathlibExt/Good.lean", "./library/CSLibExt/Code.lean", "docs/Example.lean",
                                         "library/MathlibExt/Gone.lean", "README.md")
        self.assertEqual((status, lines), (0, ["ok [imports]: the 2 Lean file(s) checked import only what the import "
                                               "policy allows."]))
        listing = Path(self.tmp.name, "changed.txt")
        listing.write_text("README.md\n\nlibrary/MathlibExt/Bad.lean\nlibrary/MathlibExt/Good.lean\n", encoding="utf-8")
        self.assertEqual(self.run_main("--files-from", str(listing))[:2], (1, [self.BAD]))
        self.assertEqual(self.run_main("--files", "../outside.lean")[0], 2)

    def test_the_policy_it_reads(self):
        edge = "(source == `CSLibExt && target == `MathlibExt) ||"
        loose = CHECK_AXIOMS.replace(edge, edge + " (source == `MathlibExt && target == `CSLibExt) ||")
        Path(self.tmp.name, "loose.lean").write_text(loose, encoding="utf-8")
        self.assertEqual(self.run_main("--policy", str(Path(self.tmp.name, "loose.lean")))[:2], (1, [self.TEST]))
        self.write({import_policy.POLICY_PATH: CHECK_AXIOMS.replace("&&", "and", 1)})
        status, lines, err = self.run_main()
        self.assertEqual((status, lines), (2, []))
        self.assertIn("mayImport", err)
        (self.root / import_policy.POLICY_PATH).unlink()
        self.assertEqual(self.run_main()[0], 2)
        # A folder at the policy's path, holding an old table: no policy, in the working tree and at a commit.
        self.write({import_policy.POLICY_PATH + "/archived.lean": CHECK_AXIOMS})
        self.assertEqual(self.run_main()[0], 2)
        git(self.root, "init", "-q")
        self.commit()
        self.assertEqual(self.run_main("--rev", "HEAD")[0], 2)

    def test_a_commit(self):
        git(self.root, "init", "-q")
        first = self.commit()
        self.write({"library/MathlibExt/Bad.lean": "import Mathlib\n"})  # fixed in the working tree, not in the commit
        self.assertEqual(self.run_main("--rev", "HEAD")[:2], (1, [self.BAD, self.TEST]))
        (self.root / "library/MathlibExt/Bad.lean").unlink()
        second = self.commit()
        self.assertEqual(self.run_main("--rev", first, "--files", "library/MathlibExt/Bad.lean")[:2], (1, [self.BAD]))
        self.assertEqual(self.run_main("--rev", second, "--files", "library/MathlibExt/Bad.lean")[0], 0)  # deleted there
        self.assertEqual(self.run_main("--rev", "no-such-commit")[0], 2)

    def test_the_guard_jobs_command(self):
        """The command a guard job runs from its base checkout: the base's table by a relative --policy, the head's
        files from a NUL-separated list; a policy that is a symbolic link, even to a sound table, stops it."""
        git(self.root, "init", "-q")
        self.commit()
        listing = Path(self.tmp.name, "changed.nul")
        listing.write_bytes(b"library/MathlibExt/Bad.lean\0library/tests/MathlibExtTest/T.lean\0library/CSLibExt/Code.lean\0")
        command = ("--rev", "HEAD", "--policy", import_policy.POLICY_PATH, "--files-from", str(listing), "--null")
        policy = self.root / import_policy.POLICY_PATH
        with contextlib.chdir(self.root):
            self.assertEqual(self.run_main(*command)[:2], (1, [self.BAD, self.TEST]))
            policy.rename(self.root / "table.lean")
            policy.symlink_to("../../table.lean")
            self.assertEqual(self.run_main(*command)[0], 2)
            self.assertEqual(self.run_main("--rev", "HEAD", "--policy", str(policy))[0], 2)  # by its absolute path too

    def test_a_blobless_clone_downloads_the_files_in_one_request(self):
        git(self.root, "init", "-q")
        for key in ("uploadpack.allowFilter", "uploadpack.allowAnySHA1InWant"):
            git(self.root, "config", key, "true")
        self.commit()
        clone = Path(self.tmp.name, "clone.git")
        git(Path(self.tmp.name), "clone", "-q", "--bare", "--filter=blob:none", f"file://{self.root}", str(clone))
        packs = len(list((clone / "objects" / "pack").glob("*.pack")))
        status, lines, _ = self.run_main("--rev", "HEAD", "--policy", str(self.root / import_policy.POLICY_PATH),
                                         "--files", "library/MathlibExt/Bad.lean", "library/tests/MathlibExtTest/T.lean", "library/CSLibExt/Code.lean",
                                         root=clone)
        self.assertEqual((status, lines), (1, [self.BAD, self.TEST]))
        self.assertEqual(len(list((clone / "objects" / "pack").glob("*.pack"))), packs + 1)

    def test_names_that_a_line_cannot_hold_and_files_it_must_not_read(self):
        """Names with a quote or a line break, from a NUL-separated list; a symbolic link (to a file, to a folder, or on
        the way to one), a file that is not UTF-8: each a finding, in the working tree and at a commit alike, never
        followed; a folder that cannot be read stops the run."""
        self.write({'library/MathlibExt/Case"Study.lean': "import CSLibExt.Code\n",
                    "library/MathlibExt/New\nLine.lean": "import CSLibExt.Code\n"})
        (self.root / "library/MathlibExt/Latin.lean").write_bytes(b"import Caf\xe9\n")
        (self.root / "library/MathlibExt/Link.lean").symlink_to("../../docs/Example.lean")
        (self.root / "docs/empty").mkdir()
        (self.root / "library/MathlibExt/DirectoryRef.lean").symlink_to("../../docs/empty", target_is_directory=True)
        (self.root / "library/MathlibExt/Folder").symlink_to("../CSLibExt", target_is_directory=True)
        listing = Path(self.tmp.name, "changed.nul")
        listing.write_bytes(b"\0".join(path.encode() for path in (
            'library/MathlibExt/Case"Study.lean', "library/MathlibExt/New\nLine.lean", "library/MathlibExt/Latin.lean", "library/MathlibExt/Link.lean",
            "library/MathlibExt/DirectoryRef.lean", "library/MathlibExt/Bad.lean")) + b"\0")
        quoted, broken = ('library/MathlibExt/Case"Study.lean:1: MathlibExt.Case"Study must not import CSLibExt.Code',
                          "library/MathlibExt/New\\nLine.lean:1: MathlibExt.New\\nLine must not import CSLibExt.Code")
        not_a_file = import_policy.NOT_A_FILE.split(" (")[0]
        unreadable = ["library/MathlibExt/Latin.lean: the file is not UTF-8", f"library/MathlibExt/Link.lean: {not_a_file}",
                      f"library/MathlibExt/DirectoryRef.lean: {not_a_file}"]
        listed = sorted([self.BAD, quoted, broken] + unreadable)
        everything = sorted(listed + [self.TEST, f"library/MathlibExt/Folder: {not_a_file}"])
        self.assertEqual(self.run_main("--files-from", str(listing), "--null")[:2], (1, listed))
        self.assertEqual(self.run_main("--files", "library/MathlibExt/Folder/Code.lean")[:2],
                         (1, [f"library/MathlibExt/Folder/Code.lean: {not_a_file}"]))
        self.assertEqual(self.run_main()[:2], (1, everything))
        git(self.root, "init", "-q")
        self.commit()
        self.assertEqual(self.run_main("--rev", "HEAD", "--files-from", str(listing), "--null")[:2], (1, listed))
        self.assertEqual(self.run_main("--rev", "HEAD")[:2], (1, everything))
        # A submodule, which a checkout leaves empty or fills with its own repository's files: the index and the
        # commit both record it, and it is never entered.
        first = git(self.root, "rev-parse", "HEAD").strip()
        git(self.root, "update-index", "--add", "--cacheinfo", f"160000,{first},library/MathlibExt/Dependency")
        git(self.root, "commit", "-q", "-m", "a submodule")
        self.write({"library/MathlibExt/Dependency/Inner.lean": "import CSLibExt.Code\n"})
        with_submodule = sorted(everything + [f"library/MathlibExt/Dependency: {not_a_file}"])
        self.assertEqual(self.run_main()[:2], (1, with_submodule))
        self.assertEqual(self.run_main("--rev", "HEAD")[:2], (1, with_submodule))
        if os.geteuid():  # a folder that its owner cannot read, unless that owner is root
            locked = self.root / "library/MathlibExt/Locked"
            locked.mkdir(mode=0)
            self.addCleanup(locked.chmod, 0o755)
            self.assertEqual(self.run_main()[0], 2)


class WiringTests(unittest.TestCase):
    def test_check_axioms_applies_the_table_as_the_script_does(self):
        """A module belongs to the first root that prefixes its name, and only an import of another library's module
        that mayImport does not allow is refused. Update import_policy.py with any change to these lines."""
        code = " ".join(import_policy.strip_comments(CHECK_AXIOMS).split())
        for line in ("libraryRoots.find? (·.isPrefixOf name)",
                     "let some library := libraryOf? moduleName | continue",
                     "let some importedLibrary := libraryOf? imported.module | continue",
                     "if importedLibrary != library && !mayImport library importedLibrary then"):
            self.assertIn(line, code)

    def test_preflight_checks_every_lean_file(self):
        self.assertIn('run_check "import policy" python3 -I scripts/checks/import_policy.py\n',
                      (ROOT / "scripts/check.sh").read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
