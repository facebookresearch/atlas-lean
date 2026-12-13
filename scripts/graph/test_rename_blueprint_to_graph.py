#!/usr/bin/env python3
"""Tests for scripts/graph/rename_blueprint_to_graph.py, the stage-1 move of the wiki's folder from blueprint/ to
graph/: run, as the publisher runs it, on a small repository with a copy of the script."""
from __future__ import annotations

import importlib.util
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().with_name("rename_blueprint_to_graph.py")
_SPEC = importlib.util.spec_from_file_location("rename_blueprint_to_graph", SCRIPT)
RENAME = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(RENAME)
PINNED = ("https://github.com/facebookresearch/atlas-lean/blob/86b45a283eed5188c224012e0d00b2095b7699c8/"
          "blueprint/roadmap/A/p.md")
FILES = {
    "blueprint/README.md": "# The wiki\n",
    "blueprint/roadmap/README.md": "# Roadmap\n\n[A page](A/p.md)\n",
    "blueprint/roadmap/A/p.md": "# A page\n\n[Up](../README.md)\n",
    "blueprint/links/A.jsonl": '{"article_id": "af_1", "page": "A/p"}\n',
    "scripts/graph/tool.py": ('LINKS = ROOT / "blueprint" / "links"\n'
                              'PAGE = f"{base}:blueprint/roadmap/A/p.md"\n'
                              'FOLDER = "graph" if (ROOT / "graph").is_dir() else "blueprint"  # either folder\n'
                              'IGNORED = "__pycache__/\\nblueprint/roadmap/A/"\n'),
    "scripts/graph/test_tool.py": ('PAGES = ["blueprint/roadmap/A/p.md"]\n'
                                   'COMMAND = "autoform check blueprint --lean-root ."\n'),
    "scripts/mathgraph-map.jsonl": '{"page": "blueprint/roadmap/A/p.md"}\n',
    "scripts/requirements-blueprint.txt": "markdown\n",
    "docs/teaching/x.md": (f"[p](../../blueprint/roadmap/A/p.md) and [pinned]({PINNED})\n"
                           "The blueprint lists the statements; see [leanblueprint](https://github.com/PatrickMassot/"
                           "leanblueprint/tree/master/) and [main](https://github.com/facebookresearch/atlas-lean/blob/"
                           "main/blueprint/roadmap/README.md).\n"),
    "docs/rules.md": ("Run `autoform check blueprint --lean-root .`; restore with\n"
                      "`git restore --source=HEAD --staged --worktree -- blueprint`.\n"),
    ".autoform/work.toml": '[pull_request]\nblueprint = "blueprint"\n',
    ".agents/worker/work.toml": '[pull_request]\nblueprint = "blueprint"\n',
    "autoform/engine.py": 'PROJECT = ROOT / "blueprint"\nPAGES = "blueprint/roadmap/"\n',
    ".github/workflows/x.yml": "paths:\n  - blueprint/**\n",
    "website/hooks/card_pages.py": 'LINKS = "blueprint/links"\n',
    "README.md": "The pages live in [`blueprint/`](blueprint/README.md).\n",
}


class Rename(unittest.TestCase):
    def setUp(self) -> None:
        self.root = Path(tempfile.mkdtemp(prefix="rename-test-")).resolve()
        self.addCleanup(shutil.rmtree, self.root)
        files = {**FILES, "scripts/graph/rename_blueprint_to_graph.py": SCRIPT.read_text()}
        for path, text in files.items():
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text)
        self.git("init", "-q", "-b", "main")
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "base")
        self.base = self.git("rev-parse", "HEAD")

    def git(self, *args: str) -> str:
        return subprocess.run(["git", "-C", str(self.root), "-c", "user.name=t", "-c", "user.email=t@t", *args],
                              check=True, capture_output=True, text=True).stdout.strip()

    def run_script(self, *args: str) -> subprocess.CompletedProcess:
        who = {f"GIT_{role}_{part}": value for role in ("AUTHOR", "COMMITTER")
               for part, value in (("NAME", "t"), ("EMAIL", "t@t"))}
        return subprocess.run([sys.executable, "-I", "scripts/graph/rename_blueprint_to_graph.py", *args],
                              cwd=self.root, capture_output=True, text=True, env={**os.environ, **who})

    def dead_links(self, commit: str, path: str) -> list[str]:
        """The relative links of *path* at *commit* that name no file or folder of that commit's tree."""
        dead = []
        for target in re.findall(r"\]\(([^)\s#]+)", self.git("show", f"{commit}:{path}")):
            if re.match(r"[a-z]+:", target):
                continue
            found = subprocess.run(["git", "-C", str(self.root), "cat-file", "-e",
                                    f"{commit}:{os.path.normpath(os.path.join(os.path.dirname(path), target))}"],
                                   capture_output=True)
            if found.returncode:
                dead.append(target)
        return dead

    def read(self, path: str) -> str:
        return (self.root / path).read_text()

    def commit_files(self, files: dict[str, str]) -> str:
        """A new base: *files* written and committed on top of the fixture's."""
        for path, text in files.items():
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text)
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "more")
        self.base = self.git("rev-parse", "HEAD")
        return self.base

    def test_the_move_and_its_rewrites(self) -> None:
        tsv = self.root.parent / f"{self.root.name}.tsv"
        self.addCleanup(tsv.unlink, missing_ok=True)
        ran = self.run_script("--base", self.base, "--tsv", str(tsv))
        self.assertEqual(ran.returncode, 0, ran.stdout + ran.stderr)
        self.assertFalse((self.root / "blueprint").exists())
        self.assertEqual(self.read("graph/roadmap/A/p.md"), FILES["blueprint/roadmap/A/p.md"])
        # Every rename is a rename, unchanged.
        status = self.git("diff", "--cached", "-M", "--name-status", self.base).splitlines()
        renames = [line for line in status if line.startswith("R")]
        self.assertEqual(sorted(line.split("\t")[0] for line in renames), ["R100"] * 4)
        self.assertEqual(self.read("scripts/graph/tool.py"),
                         'LINKS = ROOT / "graph" / "links"\nPAGE = f"{base}:graph/roadmap/A/p.md"\n'
                         'FOLDER = "graph" if (ROOT / "graph").is_dir() else "blueprint"  # either folder\n'
                         'IGNORED = "__pycache__/\\ngraph/roadmap/A/"\n')
        self.assertEqual(self.read("scripts/graph/test_tool.py"),
                         'PAGES = ["graph/roadmap/A/p.md"]\nCOMMAND = "autoform check graph --lean-root ."\n')
        self.assertEqual(self.read("docs/teaching/x.md"),
                         f"[p](../../graph/roadmap/A/p.md) and [pinned]({PINNED})\n"
                         "The blueprint lists the statements; see [leanblueprint](https://github.com/PatrickMassot/"
                         "leanblueprint/tree/master/) and [main](https://github.com/facebookresearch/atlas-lean/blob/"
                         "main/graph/roadmap/README.md).\n")
        self.assertEqual(self.read("docs/rules.md"), "Run `autoform check graph --lean-root .`; restore with\n"
                                                     "`git restore --source=HEAD --staged --worktree -- graph`.\n")
        self.assertEqual(self.read(".autoform/work.toml"), '[pull_request]\nblueprint = "graph"\n')
        self.assertEqual(self.read(".agents/worker/work.toml"), '[pull_request]\nblueprint = "graph"\n')
        self.assertEqual(self.read("website/hooks/card_pages.py"), 'LINKS = "graph/links"\n')
        # Never touched: .github/, README.md, the frozen map, file names.
        for path in (".github/workflows/x.yml", "README.md", "scripts/mathgraph-map.jsonl", "autoform/engine.py"):
            self.assertEqual(self.read(path), FILES[path], path)
        self.assertTrue((self.root / "scripts/requirements-blueprint.txt").is_file())
        # README.md's line is printed for approval, old and new.
        self.assertIn("README.md:1\n    old: The pages live in [`blueprint/`](blueprint/README.md).\n"
                      "    new: The pages live in [`graph/`](graph/README.md).", ran.stdout)
        self.assertIn("a URL pinned to a commit: 1", ran.stdout)
        self.assertIn("autoform/: AutoformBot takes the folder as an argument; its own strings stay: 1\n"
                      '    autoform/engine.py:2: PAGES = "blueprint/roadmap/"', ran.stdout)
        self.assertIn("a URL outside the repository (Lean blueprint, other projects): 1", ran.stdout)
        self.assertIn("a line that names both folders: stage 0's code and texts, which read either: 0", ran.stdout)
        self.assertIn("  scripts/graph/tool.py: 3 (code)", ran.stdout)
        # Staged, and the tree printed is the index's.
        self.assertEqual(self.git("status", "--porcelain", "--untracked-files=all").count("\n?? "), 0)
        self.assertIn(f"\ntree {self.git('write-tree')}\n", ran.stdout)
        rows = tsv.read_text().splitlines()
        self.assertEqual(rows[:2], ["path\trewrites\tkind",
                                    "blueprint/ -> graph/\t(git mv; sub-paths unchanged)\tmove"])
        self.assertIn("docs/teaching/x.md\t2\tdocs", rows)
        self.assertIn("scripts/graph/test_tool.py\t2\ttest", rows)
        self.assertIn(".autoform/work.toml\t1\tconfig", rows)
        self.assertIn(".agents/worker/work.toml\t1\tconfig", rows)
        self.assertFalse(any(row.startswith((".github/", "README.md", "scripts/mathgraph-map")) for row in rows))

    def test_keep_covers_module_level_names_and_methods(self) -> None:
        # The tests of both folders side by side keep their blueprint/ entries: module-level lists by name, a method by
        # its qualified name. The lines around them are rewritten as usual.
        scope = ('SKIPPED = [\n    "blueprint/links/A.jsonl",\n    "graph/links/A.jsonl",\n]\n'
                 'BUILT = [\n    "blueprint",\n    "graph",\n]\nOTHER = "blueprint/links/A.jsonl"\n')
        preflight = ('class CheckCodeTests:\n    def test_code_and_data(self):\n        PATH = "blueprint/links/x.jsonl"\n'
                     '        NEW = "graph/links/x.jsonl"\n\n    def test_other(self):\n'
                     '        PATH = "blueprint/links/x.jsonl"\n')
        self.commit_files({"scripts/test_ci_scope.py": scope, "scripts/landing/test_preflight.py": preflight})
        ran = self.run_script("--base", self.base)
        self.assertEqual(ran.returncode, 0, ran.stdout + ran.stderr)
        self.assertEqual(self.read("scripts/test_ci_scope.py"),
                         scope.replace('OTHER = "blueprint/', 'OTHER = "graph/'))
        self.assertEqual(self.read("scripts/landing/test_preflight.py"),
                         preflight.replace('def test_other(self):\n        PATH = "blueprint/',
                                           'def test_other(self):\n        PATH = "graph/'))
        self.assertIn("a test of a base with blueprint/ and a head with graph/ (KEEP): 2", ran.stdout)

    def test_the_lines_written_by_hand(self) -> None:
        # Each SPECIAL line, found once as it is, becomes the line given; the table rewrites the rest of its file. A
        # Python file holds its lines in a docstring, so that it parses (KEEP reads its classes and functions).
        def text(path: str, lines, page: str) -> str:
            lines = ['def f():\n    """', *lines, '    """'] if path.endswith(".py") else list(lines)
            return "\n".join([*lines, f"PAGE = '{page}/roadmap/A/p.md'"]) + "\n"

        self.commit_files({path: text(path, (old for old, _new in pairs), "blueprint")
                           for path, pairs in RENAME.SPECIAL.items()})
        ran = self.run_script("--base", self.base)
        self.assertEqual(ran.returncode, 0, ran.stdout + ran.stderr)
        for path, pairs in RENAME.SPECIAL.items():
            with self.subTest(path=path):
                self.assertEqual(self.read(path), text(path, (new for _old, new in pairs), "graph"))
        self.assertIn("  `blueprint/links/` (now `graph/links/`) in 18%, folder pages in 16% and\n",
                      self.read("docs/contributing/graph-in-pull-requests.md"))
        self.assertIn("when *moved*, the base has blueprint/ and\n        HEAD moves it to graph/,",
                      self.read("scripts/website/test_blueprint_workflow.py"))
        self.assertIn("a line written by hand for the move (SPECIAL): 4", ran.stdout)

    def test_the_root_docs_commit_comes_only_with_its_flag_and_mends_their_links(self) -> None:
        plain = self.run_script("--base", self.base)
        self.assertEqual(plain.returncode, 0, plain.stdout + plain.stderr)
        self.assertEqual(self.git("rev-parse", "HEAD"), self.base)  # nothing committed
        moved_tree = re.search(r"\ntree (\w+)\n", plain.stdout).group(1)
        self.git("reset", "-q", "--hard", self.base)
        self.git("clean", "-fdq")
        ran = self.run_script("--base", self.base, "--with-root-docs")
        self.assertEqual(ran.returncode, 0, ran.stdout + ran.stderr)
        self.assertEqual(self.git("log", "--format=%s", f"{self.base}..HEAD").splitlines(),
                         ["README/CONTRIBUTING: follow the rename to graph/",
                          "Move the wiki's folder from blueprint/ to graph/"])
        # The move commit is the plain run's tree; the second commit changes README.md's one line and nothing else.
        self.assertEqual(self.git("rev-parse", "HEAD~1^{tree}"), moved_tree)
        self.assertEqual(self.git("diff", "--name-only", "HEAD~1", "HEAD"), "README.md")
        self.assertEqual(self.read("README.md"), "The pages live in [`graph/`](graph/README.md).\n")
        tree = self.git("rev-parse", "HEAD^{tree}")
        self.assertIn(f"tree with 'README/CONTRIBUTING: follow the rename to graph/': {tree}", ran.stdout)
        # Its link names a folder the move took away, and the commit mends it.
        self.assertEqual(self.dead_links("HEAD~1", "README.md"), ["blueprint/README.md"])
        self.assertEqual(self.dead_links("HEAD", "README.md"), [])
        self.assertEqual(self.dead_links(self.base, "README.md"), [])

    def test_a_second_run_says_already_moved_and_gives_the_same_tree(self) -> None:
        first = self.run_script("--base", self.base)
        self.assertEqual(first.returncode, 0, first.stdout + first.stderr)
        second = self.run_script("--base", self.base)
        self.assertEqual(second.returncode, 0, second.stdout + second.stderr)
        self.assertIn("already moved", second.stdout)
        tree = [line for line in first.stdout.splitlines() if line.startswith("tree ")]
        self.assertEqual(tree, [line for line in second.stdout.splitlines() if line.startswith("tree ")])
        self.assertEqual(len(tree), 1)

    def test_a_second_run_refuses_a_file_besides_the_move(self) -> None:
        self.assertEqual(self.run_script("--base", self.base).returncode, 0)
        for stray in ("scratch.txt", "docs/rules.md"):
            with self.subTest(stray=stray):
                (self.root / stray).write_text("x\n")
                ran = self.run_script("--base", self.base)
                self.assertEqual(ran.returncode, 2, ran.stdout + ran.stderr)
                self.assertIn("untracked or unstaged files besides the move", ran.stderr)
                self.assertNotIn("\ntree ", ran.stdout)
                self.git("checkout", "--", stray) if stray != "scratch.txt" else (self.root / stray).unlink()

    def test_a_second_run_refuses_a_staged_change_that_is_not_the_moves(self) -> None:
        first = self.run_script("--base", self.base)
        self.assertEqual(first.returncode, 0, first.stdout + first.stderr)
        for path, text in (("extra.txt", "x\n"), ("graph/roadmap/A/p.md", "# Changed\n"),
                           ("docs/rules.md", "Another text\n")):
            with self.subTest(path=path):
                before = (self.root / path).read_text() if (self.root / path).exists() else None
                (self.root / path).write_text(text)
                self.git("add", "--", path)
                ran = self.run_script("--base", self.base)
                self.assertEqual(ran.returncode, 2, ran.stdout + ran.stderr)
                self.assertRegex(ran.stderr, r"is not the move's|is not blueprint/ as committed")
                self.assertNotIn("\ntree ", ran.stdout)
                if before is None:
                    self.git("rm", "-q", "--cached", "--", path)
                    (self.root / path).unlink()
                else:
                    (self.root / path).write_text(before)
                    self.git("add", "--", path)
        again = self.run_script("--base", self.base)
        self.assertEqual(again.returncode, 0, again.stdout + again.stderr)
        self.assertEqual([line for line in again.stdout.splitlines() if line.startswith("tree ")],
                         [line for line in first.stdout.splitlines() if line.startswith("tree ")])

    def test_it_refuses_a_sparse_or_partly_checked_out_tree(self) -> None:
        self.git("config", "core.sparseCheckout", "true")
        ran = self.run_script("--base", self.base)
        self.assertEqual(ran.returncode, 2, ran.stdout + ran.stderr)
        self.assertIn("the checkout is sparse", ran.stderr)
        self.git("config", "--unset", "core.sparseCheckout")
        # A tracked file skipped from the worktree, its file gone: git status shows nothing, the run refuses.
        self.git("update-index", "--skip-worktree", "docs/rules.md")
        (self.root / "docs/rules.md").unlink()
        ran = self.run_script("--base", self.base)
        self.assertEqual(ran.returncode, 2, ran.stdout + ran.stderr)
        self.assertIn("1 tracked files are skipped from the worktree, first docs/rules.md", ran.stderr)
        self.assertTrue((self.root / "blueprint").is_dir())

    @unittest.skipIf(hasattr(os, "geteuid") and os.geteuid() == 0, "root reads a file whatever its mode")
    def test_a_tracked_file_it_cannot_read_refuses_the_run_before_anything_moves(self) -> None:
        # Git's status, told not to trust ctime, does not see the change of mode, so only the run's own reading can
        # refuse; it reads every file before `git mv`, and the checkout is left as it was.
        self.git("config", "core.trustctime", "false")
        self.git("config", "core.checkStat", "minimal")
        for path in ("docs/rules.md", "scripts/requirements-blueprint.txt"):
            with self.subTest(path=path):
                unreadable = self.root / path
                unreadable.chmod(0)
                self.addCleanup(unreadable.chmod, 0o644)
                ran = self.run_script("--base", self.base)
                self.assertEqual(ran.returncode, 2, ran.stdout + ran.stderr)
                self.assertIn(f"the tracked file {path} cannot be read", ran.stderr)
                self.assertNotIn("\ntree ", ran.stdout)
                self.assertTrue((self.root / "blueprint").is_dir())
                self.assertFalse((self.root / "graph").exists())
                self.assertEqual(self.git("diff", "--cached", "--name-only"), "")
                unreadable.chmod(0o644)

    def test_a_path_no_rule_or_exception_explains_fails_the_run(self) -> None:
        (self.root / "scripts/graph/odd.py").write_text('ABSOLUTE = "/blueprint/roadmap"\n')
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "odd")
        ran = self.run_script("--base", self.git("rev-parse", "HEAD"))
        self.assertEqual(ran.returncode, 1, ran.stdout + ran.stderr)
        self.assertIn('scripts/graph/odd.py:1: ABSOLUTE = "/blueprint/roadmap"', ran.stderr)
        self.assertNotIn("\ntree ", ran.stdout)

    def test_a_checkout_with_both_folders_is_refused_before_anything_moves(self) -> None:
        # As scripts/graph/graph_folder.py refuses a tree with both folders, whatever each holds: before the move, a
        # graph/ in its way, a folder or even a file of that name; after it, a links file left under blueprint/.
        self.commit_files({"graph/links/A.jsonl": "{}\n"})
        for step in ("a folder", "a file", "after the move"):
            with self.subTest(step=step):
                ran = self.run_script("--base", self.base)
                self.assertEqual(ran.returncode, 2, ran.stdout + ran.stderr)
                self.assertIn("the checkout has both graph/ and blueprint/", ran.stderr)
                self.assertEqual(self.git("status", "--porcelain"), "")
            self.git("rm", "-q", "-r", "graph")
            if step == "a folder":
                (self.root / "graph").write_text("x\n")
            else:
                self.git("mv", "blueprint", "graph")
                (self.root / "blueprint" / "links").mkdir(parents=True)
                (self.root / "blueprint" / "links" / "B.jsonl").write_text("{}\n")
            self.git("add", "-A")
            self.git("commit", "-q", "-m", "more")
            self.base = self.git("rev-parse", "HEAD")

    def test_it_refuses_a_dirty_checkout_or_another_base(self) -> None:
        for argv, message in ((["--base", "HEAD"], "is no full commit id"),
                              (["--base", "0" * 40], "check out the base first")):
            ran = self.run_script(*argv)
            self.assertEqual(ran.returncode, 2, ran.stdout + ran.stderr)
            self.assertIn(message, ran.stderr)
        (self.root / "scratch.txt").write_text("x\n")
        ran = self.run_script("--base", self.base)
        self.assertEqual(ran.returncode, 2, ran.stdout + ran.stderr)
        self.assertIn("the checkout is not clean", ran.stderr)
        self.assertTrue((self.root / "blueprint").is_dir())


if __name__ == "__main__":
    unittest.main()
