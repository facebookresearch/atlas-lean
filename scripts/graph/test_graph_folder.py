"""Tests for scripts/graph/graph_folder.py: the graph's folder, graph/ or blueprint/, of a commit or a checkout."""
from __future__ import annotations

import io
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr
from pathlib import Path
from unittest.mock import patch

# Run as scripts.graph.test_graph_folder from the repository's root (Blueprint Pages), or discovered in its folder
# (scripts/test_scripts.sh): the modules beside it, and ci_scope, which mirrors its names, by their folders.
sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(1, str(Path(__file__).resolve().parents[1]))
import ci_scope  # noqa: E402
import graph_folder  # noqa: E402
import next_task  # noqa: E402

SCRIPT = Path(graph_folder.__file__).resolve()
ENV = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1", "GIT_AUTHOR_NAME": "t",
       "GIT_AUTHOR_EMAIL": "t@example.com", "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.com"}


class Repository:
    """A Git repository in a temporary folder, whose commits each replace its files."""

    def __init__(self, case: unittest.TestCase) -> None:
        folder = tempfile.TemporaryDirectory()
        case.addCleanup(folder.cleanup)
        self.root = Path(folder.name).resolve()
        self.git("init", "-q", "-b", "main")

    def git(self, *arguments: str, data: bytes | None = None) -> str:
        return subprocess.run(["git", "-C", str(self.root), *arguments], input=data, check=True, capture_output=True,
                              env=ENV).stdout.decode()

    def commit(self, files: dict[str, str]) -> str:
        """A commit holding exactly *files*, by path from the root; its full id."""
        for path in self.git("ls-files", "-z").split("\0"):
            if path:
                (self.root / path).unlink()
        for path, text in files.items():
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            (self.root / path).write_text(text)
        self.git("add", "-A")
        self.git("commit", "-q", "--allow-empty", "-m", "commit")
        return self.git("rev-parse", "HEAD").strip()

    def run(self, *arguments: str, data: bytes | None = None) -> bytes:
        """git as graph_folder's *run* takes it."""
        return subprocess.run(["git", "-C", str(self.root), *arguments], input=data, check=True,
                              capture_output=True, env=ENV).stdout


# A small wiki in the folder given, with Lean and the move ledger beside it.
def wiki(folder: str, **changes: str | None) -> dict[str, str]:
    files = {f"{folder}/roadmap/README.md": "# Roadmap\n\n- [A](A/README.md)\n",
             f"{folder}/roadmap/A/README.md": "# A\n\n- [p](p.md)\n- [q](q.md)\n",
             f"{folder}/roadmap/A/p.md": "# p\n",
             f"{folder}/roadmap/A/q.md": "# q\n",
             # Two pages of the same name and text in two folders: Git could pair them either way in a rename.
             f"{folder}/roadmap/A/B/same.md": "# same\n",
             f"{folder}/roadmap/A/C/same.md": "# same\n",
             f"{folder}/links/_defaults.json": '{"object": {"type": "lean", "uri": "../.."}}\n',
             f"{folder}/links/A.jsonl": '{"subject": [{"type": "generic", "uri": "../roadmap/A/p.md"}]}\n',
             "MathlibExt/Basic.lean": "theorem t : True := trivial\n",
             "scripts/card-moves.jsonl": ""}
    for path, text in changes.items():
        path = f"{folder}/{path}"
        if text is None:
            files.pop(path)
        else:
            files[path] = text
    return files


class Decide(unittest.TestCase):
    def test_the_folder_is_graph_once_it_has_its_roadmap(self):
        self.assertEqual(graph_folder.decide(True, False, "x"), "graph")
        self.assertEqual(graph_folder.decide(False, True, "x"), "blueprint")
        # Neither: refused; only a module's constants take the old name (expected, strict false).
        with self.assertRaisesRegex(graph_folder.FolderError, "x has neither graph/roadmap nor blueprint/roadmap"):
            graph_folder.decide(False, False, "x")
        self.assertEqual(graph_folder.decide(False, False, "x", strict=False), "blueprint")
        # Both: refused, always.
        for strict in (False, True):
            with self.assertRaisesRegex(graph_folder.FolderError, "x has both graph/roadmap and blueprint/roadmap"):
                graph_folder.decide(True, True, "x", strict=strict)

    def test_a_checkout_s_folder_is_read_from_its_directories(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            # No wiki: refused; a module's constants name blueprint/ (expected).
            with self.assertRaisesRegex(graph_folder.FolderError, "has neither"):
                graph_folder.checkout(root)
            self.assertEqual(graph_folder.expected(root), "blueprint")
            (root / "blueprint" / "roadmap").mkdir(parents=True)
            (root / "blueprint" / "roadmap" / "README.md").write_text("# Roadmap\n")
            self.assertEqual(graph_folder.checkout(root), "blueprint")
            # Both folders, whatever each holds: a graph/ beside blueprint/, with its roadmap or without it.
            (root / "graph" / "links").mkdir(parents=True)
            for read in (graph_folder.checkout, graph_folder.expected):
                with self.assertRaisesRegex(graph_folder.FolderError, "has both graph/ and blueprint/: .* move "
                                                                      "everything under blueprint/ into graph/, or "
                                                                      "delete blueprint/ if it holds none of your "
                                                                      "work, only files such as an editor's "
                                                                      "\\.obsidian/ or a \\.DS_Store"):
                    read(root)
            (root / "graph" / "roadmap").mkdir()
            for read in (graph_folder.checkout, graph_folder.expected):
                with self.assertRaisesRegex(graph_folder.FolderError, "has both graph/ and blueprint/"):
                    read(root)
            shutil.rmtree(root / "blueprint")
            (root / "graph" / "roadmap" / "README.md").write_text("# Roadmap\n")
            self.assertEqual(graph_folder.checkout(root), "graph")
            self.assertEqual(graph_folder.expected(root), "graph")
            # After the move, a file left under blueprint/ (a links file a pull request made before the move adds),
            # or a file named blueprint, is refused too: a tool reading graph/ would never read it.
            (root / "blueprint" / "links").mkdir(parents=True)
            (root / "blueprint" / "links" / "B.jsonl").write_text("{}\n")
            for read in (graph_folder.checkout, graph_folder.expected):
                with self.assertRaisesRegex(graph_folder.FolderError, "has both graph/ and blueprint/"):
                    read(str(root))
            shutil.rmtree(root / "blueprint")
            (root / "blueprint").write_text("")
            with self.assertRaisesRegex(graph_folder.FolderError, "has both graph/ and blueprint/"):
                graph_folder.checkout(root)
            (root / "blueprint").unlink()
            self.assertEqual(graph_folder.checkout(root), "graph")


class Mirrors(unittest.TestCase):
    """The scripts that cannot import the helper write its names out: each is held to it here."""

    def test_next_task_finds_the_checkout_s_folder_as_the_helper_does(self):
        # AutoformBot loads next_task.py alone, as its taken_module, with nothing beside it importable.
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for made in (None, "blueprint/roadmap", "graph/links", "graph/roadmap"):
                if made == "graph/links":
                    shutil.rmtree(root / "blueprint")
                if made:
                    (root / made).mkdir(parents=True)
                self.assertEqual(next_task.wiki_folder(root), graph_folder.expected(root), made)
            # Both folders: the helper refuses the checkout; next_task, which reads only the priorities file, takes
            # graph/ (both aside, as its docstring says).
            (root / "blueprint" / "links").mkdir(parents=True)
            with self.assertRaises(graph_folder.FolderError):
                graph_folder.expected(root)
            self.assertEqual(next_task.wiki_folder(root), "graph")
        self.assertEqual(next_task.VAULT, graph_folder.checkout(next_task.CHECKOUT))
        self.assertEqual(next_task.PRIORITIES.parent, next_task.CHECKOUT / next_task.VAULT)

    def test_ci_scope_names_both_folders(self):
        # ci_scope.py runs alone, from a sparse checkout of its one file.
        self.assertEqual(sorted(ci_scope.WIKI_FOLDERS), sorted(f"{name}/" for name in graph_folder.NAMES))


class Strict(unittest.TestCase):
    """What the tools refuse rather than read as an empty wiki: no roadmap, an empty one, both, or a checkout whose
    files and commit are in different folders (graph_folder.checkout and consistent)."""

    def test_an_empty_or_missing_roadmap_is_refused(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            with self.assertRaisesRegex(graph_folder.FolderError, "has neither"):
                graph_folder.checkout(root)
            (root / "graph" / "roadmap").mkdir(parents=True)
            self.assertEqual(graph_folder.expected(root), "graph")
            with self.assertRaisesRegex(graph_folder.FolderError, "has an empty graph/roadmap"):
                graph_folder.checkout(root)
            (root / "graph" / "roadmap" / "README.md").write_text("# Roadmap\n")
            self.assertEqual(graph_folder.checkout(root), "graph")

    def test_a_module_constant_in_a_checkout_with_both_roadmaps_stops_with_an_error_line(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            for name in ("graph", "blueprint"):
                (root / name / "roadmap").mkdir(parents=True)
            errors = io.StringIO()
            with redirect_stderr(errors), self.assertRaises(SystemExit) as stopped:
                graph_folder.at_import(root)
            self.assertEqual(stopped.exception.code, 2)
            self.assertRegex(errors.getvalue(), r"^error: the checkout .* has both graph/ and blueprint/")
            shutil.rmtree(root / "graph")
            self.assertEqual(graph_folder.at_import(root), "blueprint")
            # A module imported there runs its own command to the same line: card_moves, through its shim.
            (root / "graph" / "roadmap").mkdir(parents=True)
            scripts = Path(graph_folder.__file__).resolve().parent
            (root / "scripts" / "graph").mkdir(parents=True)
            for name in ("card_moves.py", "graph_folder.py"):
                shutil.copyfile(scripts / name, root / "scripts" / "graph" / name)
            ran = subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check"], cwd=root,
                                 capture_output=True, text=True)
            self.assertEqual(ran.returncode, 2, ran.stdout + ran.stderr)
            self.assertTrue(ran.stderr.startswith("error: the checkout"), ran.stderr)
            self.assertNotIn("Traceback", ran.stderr)

    def test_a_checkout_and_its_commit_must_be_in_one_folder(self):
        repo = Repository(self)
        repo.commit(wiki("blueprint"))
        self.assertEqual(graph_folder.consistent(repo.root), "blueprint")
        repo.git("mv", "blueprint", "graph")
        # The move made on disk and not committed: the files and HEAD differ.
        with self.assertRaisesRegex(graph_folder.FolderError, "has its files in graph/ while its commit HEAD has "
                                                              "blueprint/"):
            graph_folder.consistent(repo.root)
        repo.git("commit", "-q", "-m", "move")
        self.assertEqual(graph_folder.consistent(repo.root, run=repo.run), "graph")
        # No repository, or no commit yet: the files alone decide.
        with tempfile.TemporaryDirectory() as folder:
            (Path(folder) / "blueprint" / "roadmap").mkdir(parents=True)
            (Path(folder) / "blueprint" / "roadmap" / "README.md").write_text("# Roadmap\n")
            self.assertFalse(graph_folder.has_commit(folder))
            self.assertEqual(graph_folder.consistent(folder), "blueprint")
            subprocess.run(["git", "-C", folder, "init", "-q", "-b", "main"], check=True, env=ENV)
            self.assertFalse(graph_folder.has_commit(folder))
            self.assertEqual(graph_folder.consistent(folder), "blueprint")
        # In a runner's own language, git says "not a git repository" in it, unless it runs in the C locale, as
        # has_commit runs it: a stand-in git that answers in French in any other locale.
        with tempfile.TemporaryDirectory() as folder, tempfile.TemporaryDirectory() as bin_folder:
            fake = Path(bin_folder) / "git"
            fake.write_text("#!/bin/sh\nif [ \"$LC_ALL\" = C ]; then exec \"$REAL_GIT\" \"$@\"; fi\n"
                            "echo \"fatal: ni ceci ni aucun de ses dossiers parents n'est un dépôt git\" >&2\n"
                            "exit 128\n")
            fake.chmod(0o755)
            real = shutil.which("git")
            with patch.dict(os.environ, {"PATH": f"{bin_folder}{os.pathsep}{os.environ['PATH']}", "REAL_GIT": real,
                                         "LC_ALL": "fr_FR.UTF-8", "LANG": "fr_FR.UTF-8"}):
                self.assertFalse(graph_folder.has_commit(folder))
                self.assertTrue(graph_folder.has_commit(repo.root))
        # Any other failure to read HEAD is raised, never taken for no commit: a detached HEAD naming no object.
        self.assertTrue(graph_folder.has_commit(repo.root))
        (repo.root / ".git" / "HEAD").write_text("f" * 40 + "\n")
        for read in (graph_folder.has_commit, graph_folder.consistent):
            with self.assertRaises(subprocess.CalledProcessError):
                read(repo.root)


class Paths(unittest.TestCase):
    def test_a_path_moves_between_the_two_folders(self):
        self.assertEqual(graph_folder.split("blueprint/roadmap/A/p.md"), ("blueprint", "roadmap/A/p.md"))
        self.assertEqual(graph_folder.split("graph"), ("graph", ""))
        self.assertEqual(graph_folder.split("graphs/x"), (None, "graphs/x"))
        self.assertEqual(graph_folder.split("scripts/graph/x.py"), (None, "scripts/graph/x.py"))
        self.assertEqual(graph_folder.rebase("blueprint/links/A.jsonl", "graph"), "graph/links/A.jsonl")
        self.assertEqual(graph_folder.rebase("graph/links/A.jsonl", "blueprint"), "blueprint/links/A.jsonl")
        self.assertEqual(graph_folder.rebase("graph/links/A.jsonl", "graph"), "graph/links/A.jsonl")
        self.assertEqual(graph_folder.rebase("blueprint", "graph"), "graph")
        self.assertEqual(graph_folder.rebase("scripts/taxonomy.json", "graph"), "scripts/taxonomy.json")
        self.assertTrue(graph_folder.under("graph/x") and graph_folder.under("blueprint"))
        self.assertFalse(graph_folder.under("blueprints/x") or graph_folder.under("website/graph/x"))
        self.assertTrue(graph_folder.is_roadmap("graph/roadmap/A/p.md"))
        self.assertTrue(graph_folder.is_roadmap("blueprint/roadmap/README.md"))
        self.assertFalse(graph_folder.is_roadmap("graph/roadmap") or graph_folder.is_roadmap("graph/links/A.jsonl"))
        links = graph_folder.either(r"{folder}/links/[^/]+\.jsonl")
        self.assertTrue(links.fullmatch("graph/links/A.jsonl") and links.fullmatch("blueprint/links/A.jsonl"))
        self.assertIsNone(links.fullmatch("other/links/A.jsonl"))


class Commits(unittest.TestCase):
    def setUp(self) -> None:
        self.repo = Repository(self)

    def test_a_commit_s_folder_is_read_from_its_tree_alone(self):
        old = self.repo.commit(wiki("blueprint"))
        new = self.repo.commit(wiki("graph"))
        none = self.repo.commit({"MathlibExt/Basic.lean": "x\n", "graph/links/A.jsonl": "{}\n"})
        both = self.repo.commit({**wiki("graph"), "blueprint/roadmap/A/new.md": "# new\n"})
        # Only a links file left under blueprint/ after the move, from a pull request made before it: both folders,
        # refused, never read as graph/ with the leftover silently unread.
        stray = self.repo.commit({**wiki("graph"), "blueprint/links/B.jsonl": "{}\n"})
        for run in (None, self.repo.run):
            at = (lambda commit, **kw: graph_folder.at(commit, self.repo.root, **kw)) if run is None else (
                lambda commit, **kw: graph_folder.at(commit, run=run, **kw))
            self.assertEqual(at(old), "blueprint")
            self.assertEqual(at(new), "graph")
            with self.assertRaisesRegex(graph_folder.FolderError, f"the commit {none} has neither"):
                at(none)
            for commit in (both, stray):
                with self.assertRaisesRegex(graph_folder.FolderError, f"the commit {commit} has both graph/ and "
                                                                      "blueprint/: .* move everything under "
                                                                      "blueprint/ into graph/"):
                    at(commit)
        with self.assertRaises(subprocess.CalledProcessError):
            graph_folder.at("f" * 40, self.repo.root)

    def test_the_move_is_a_rename_of_the_folder_alone(self):
        base = self.repo.commit(wiki("blueprint"))
        head = self.repo.commit(wiki("graph"))
        # Git itself sees every file of the folder renamed, and nothing else.
        status = self.repo.git("-c", "diff.renameLimit=0", "diff", "--name-status", "-M", base, head).splitlines()
        self.assertEqual(len(status), 8)
        self.assertTrue(all(line.startswith("R100\tblueprint/") and "\tgraph/" in line for line in status), status)
        # Read in the head's folder, the base is the head: the move changes no file.
        tree = graph_folder.laid_out(base, "graph", self.repo.root)
        self.assertNotEqual(tree, base)
        self.assertEqual(self.repo.git("diff", "--name-status", tree, head), "")
        self.assertEqual(self.repo.git("rev-parse", f"{tree}^{{tree}}"), self.repo.git("rev-parse", f"{head}^{{tree}}"))
        # And the head in the base's: the other way round.
        self.assertEqual(self.repo.git("diff", "--name-status", base,
                                       graph_folder.laid_out(head, "blueprint", run=self.repo.run)), "")
        # A commit already in the folder asked for is itself.
        self.assertEqual(graph_folder.laid_out(head, "graph", self.repo.root), head)
        self.assertEqual(graph_folder.laid_out(base, "blueprint", self.repo.root), base)

    def test_a_move_that_also_changes_pages_shows_those_changes_alone(self):
        base = self.repo.commit(wiki("blueprint"))
        head = self.repo.commit(wiki("graph", **{"roadmap/A/p.md": "# p, edited\n", "roadmap/A/q.md": None,
                                                 "roadmap/A/r.md": "# q\n", "roadmap/A/new.md": "# new\n"}))
        tree = graph_folder.laid_out(base, "graph", self.repo.root)
        status = self.repo.git("-c", "diff.renameLimit=0", "diff", "--name-status", "-M", tree, head, "--",
                               "graph/roadmap").splitlines()
        self.assertEqual(sorted(status), ["A\tgraph/roadmap/A/new.md", "M\tgraph/roadmap/A/p.md",
                                          "R100\tgraph/roadmap/A/q.md\tgraph/roadmap/A/r.md"])

    def test_a_commit_with_neither_roadmap_or_a_folder_in_the_way_is_refused(self):
        none = self.repo.commit({"MathlibExt/Basic.lean": "x\n"})
        with self.assertRaisesRegex(graph_folder.FolderError, f"the commit {none} has neither"):
            graph_folder.laid_out(none, "graph", self.repo.root)
        clash = self.repo.commit({**wiki("blueprint"), "graph/notes.md": "x\n"})
        with self.assertRaisesRegex(graph_folder.FolderError, f"the commit {clash} has both graph/ and blueprint/"):
            graph_folder.laid_out(clash, "graph", self.repo.root)

    def test_a_roadmap_that_is_no_folder_or_an_empty_one_is_refused(self):
        # A submodule named graph/roadmap, a file of that name, and an empty tree there (which `git mktree` can
        # write) hold no page: refused, never read as the wiki's folder.
        self.repo.commit(wiki("blueprint"))
        links = self.repo.git("rev-parse", "HEAD:blueprint/links").strip()
        empty = self.repo.git("mktree", data=b"").strip()

        def commit_of(entry: str) -> str:
            graph = self.repo.git("mktree", data=f"{entry}\troadmap\n040000 tree {links}\tlinks\n".encode()).strip()
            tree = self.repo.git("mktree", data=f"040000 tree {graph}\tgraph\n".encode()).strip()
            return self.repo.git("commit-tree", tree, "-m", "commit").strip()

        page = self.repo.git("hash-object", "-w", "--stdin", data=b"# Roadmap\n").strip()
        head = self.repo.git("rev-parse", "HEAD").strip()
        for entry, error in ((f"160000 commit {head}", r"has a graph/roadmap that is no folder \(mode 160000\)"),
                             (f"100644 blob {page}", r"has a graph/roadmap that is no folder \(mode 100644\)"),
                             (f"040000 tree {empty}", "has an empty graph/roadmap")):
            commit = commit_of(entry)
            for run in (None, self.repo.run):
                with self.subTest(entry=entry, run=run), self.assertRaisesRegex(graph_folder.FolderError, error):
                    if run is None:
                        graph_folder.at(commit, self.repo.root)
                    else:
                        graph_folder.at(commit, run=run)
        # The same roadmap holding a page is the wiki's folder.
        roadmap = self.repo.git("mktree", data=f"100644 blob {page}\tREADME.md\n".encode()).strip()
        self.assertEqual(graph_folder.at(commit_of(f"040000 tree {roadmap}"), self.repo.root), "graph")

    def test_the_command_prints_the_folder_or_the_tree_and_refuses_both_or_neither(self):
        base = self.repo.commit(wiki("blueprint"))
        head = self.repo.commit(wiki("graph"))
        none = self.repo.commit({"MathlibExt/Basic.lean": "x\n"})
        both = self.repo.commit({**wiki("graph"), "blueprint/roadmap/A/new.md": "# new\n"})

        def command(*arguments: str) -> subprocess.CompletedProcess:
            return subprocess.run([sys.executable, "-I", str(SCRIPT), *arguments], cwd=self.repo.root,
                                  capture_output=True, text=True, env=ENV)

        for commit, folder in ((base, "blueprint"), (head, "graph")):
            found = command(commit)
            self.assertEqual((found.returncode, found.stdout, found.stderr), (0, f"{folder}\n", ""))
        self.repo.git("checkout", "-q", head)
        self.assertEqual(command().stdout, "graph\n")
        laid = command("--as", "graph", base)
        self.assertEqual(laid.returncode, 0, laid.stderr)
        self.assertEqual(self.repo.git("diff", "--name-status", laid.stdout.strip(), head), "")
        self.assertEqual(command("--as", "graph", head).stdout, f"{head}\n")
        for arguments, error in (((none,), "neither"), ((both,), "both"), (("--as", "graph", none), "neither"),
                                 (("f" * 40,), "cannot be read")):
            found = command(*arguments)
            self.assertEqual((found.returncode, found.stdout), (1, ""), arguments)
            self.assertIn(error, found.stderr)
        for arguments in (("--as", "other", head), ("--as", "graph"), (head, base), ("--bogus",)):
            self.assertEqual(command(*arguments).returncode, 2, arguments)


if __name__ == "__main__":
    unittest.main()
