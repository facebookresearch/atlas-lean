#!/usr/bin/env python3
"""Regressions for the workflows that check the graph: every workflow's copy of autoform, and in CI's
`check the graph` the move ledger gate, the check of the graph's data files and the choice to run the slow tests.
Moved from scripts/website/test_blueprint_workflow.py when blueprint-pages.yml was retired."""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

import yaml

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import fragments  # noqa: E402

GIT_ENV = {"GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1", "GIT_AUTHOR_NAME": "t",
           "GIT_AUTHOR_EMAIL": "t@example.com", "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.com",
           # The clones these tests make fetch from a repository of their own, as the job's fetch from GitHub.
           "GIT_NO_LAZY_FETCH": "0"}
# CI runs these tests in the job whose steps they run. A step run here inherits none of that job's variables, each test
# giving it those it reads: neither the runner's (GITHUB_*, RUNNER_*) nor these, which ci.yml's steps write to
# $GITHUB_ENV or take from the event. Inherited, the job's GRAPH_BASE would be the base of a check given none.
JOB_ENV = {"AUTOFORM", "AUTOFORM_MATHJAX_DIR", "ATLAS_AUDIT_RESTORED", "GRAPH_BASE", "GRAPH_DIR", "LEAN_NUM_THREADS",
           "BASE", "BEFORE", "EVENT", "GROUP_BASE"}


def graph_steps() -> dict[str, dict]:
    """The steps of CI's `check the graph` job, by name."""
    workflow = yaml.load((ROOT / ".github" / "workflows" / "ci.yml").read_text(), Loader=yaml.BaseLoader)
    return {step.get("name"): step for step in workflow["jobs"]["graph"]["steps"]}


def git(root: Path, *arguments: str) -> str:
    return subprocess.run(["git", "-C", str(root), *arguments], check=True, capture_output=True, text=True,
                          env={**os.environ, **GIT_ENV}).stdout


def inherited_env() -> dict[str, str]:
    """This process's environment, less the CI job's variables: JOB_ENV and the runner's."""
    return {name: value for name, value in os.environ.items()
            if name not in JOB_ENV and not name.startswith(("GITHUB_", "RUNNER_"))}


def run_step(step: dict, cwd: Path, **env: str) -> subprocess.CompletedProcess:
    """A step's script as CI runs it, in bash from *cwd*, with *env* over the environment it may inherit."""
    return subprocess.run(["bash", "-c", step["run"]], cwd=cwd, capture_output=True, text=True,
                          env={**inherited_env(), **GIT_ENV, **env})


class AutoformCopiesTests(unittest.TestCase):
    def test_every_copy_of_autoform_is_the_commits_own_in_a_job_that_cannot_write(self):
        # Every job that checks autoform out takes the commit's own autoform/ in the same way, with no ref and no
        # credentials, and none of them can write: no write permission, no id-token, no pull_request_target.
        expected = {"persist-credentials": "false", "path": "autoform-engine", "sparse-checkout": "/autoform/",
                    "sparse-checkout-cone-mode": "false"}
        jobs = []
        for path in sorted((ROOT / ".github" / "workflows").glob("*.yml")):
            workflow = yaml.load(path.read_text(), Loader=yaml.BaseLoader)
            for name, job in workflow.get("jobs", {}).items():
                for step in job.get("steps", []):
                    if step.get("name") != "Check out autoform":
                        continue
                    jobs.append(f"{path.name}:{name}")
                    with self.subTest(job=jobs[-1]):
                        self.assertEqual(step["with"], expected)
                        self.assertNotIn("pull_request_target", workflow["on"])
                        permissions = job.get("permissions", workflow.get("permissions"))
                        self.assertIsInstance(permissions, dict)
                        self.assertNotIn("id-token", permissions)
                        self.assertNotIn("write", permissions.values())
        self.assertEqual(sorted(jobs), ["ci.yml:graph"])


class MoveLedgerGateTests(unittest.TestCase):
    """CI's required `check the graph` job checks the card move ledger's integrity as each pull request's merge commit and
    each merge group combines it (docs/graph/cards.md#move-ledger), with `scripts/graph/card_moves.py check` alone:
    against the commit it was made from, it fails only on a combined ledger whose rows break a rule among them, a
    changed frozen file, a changed, renamed or deleted published fragment, or new fragments that interact. What needs
    the rest of the tree, whether each move ends at a live page of its article and whether the moves since that commit
    have their rows, is the card script's, in jobs that gate no merge. The step runs here as written, on fixture
    repositories that hold no other script, with a `python3` that records its arguments."""

    CI = ROOT / ".github" / "workflows" / "ci.yml"
    G = "A"
    ROW = '{"subject": [{"type": "generic", "uri": "../roadmap/%s"}], "id": "af_%024x"}\n'

    @classmethod
    def setUpClass(cls):
        workflow = yaml.load(cls.CI.read_text(), Loader=yaml.BaseLoader)
        cls.job = workflow["jobs"]["graph"]
        cls.steps = {step.get("name"): step for step in cls.job["steps"]}
        cls.gate = cls.steps["Check the move ledger"]

    def test_the_gate_follows_the_autoform_check_and_needs_no_package(self):
        names = list(self.steps)
        self.assertEqual(names.index("Check the move ledger"),
                         names.index("Check the declarations and dependencies") + 1)
        checkout = self.job["steps"][0]
        self.assertEqual(checkout["with"], {"persist-credentials": "false", "fetch-depth": "2"})  # whole: no filter
        # Required: no condition and no tolerated failure.
        self.assertNotIn("if", self.gate)
        self.assertNotIn("continue-on-error", self.gate)
        # The standard library alone: no package, no Autoform, nothing written.
        self.assertIn('python3 scripts/graph/card_moves.py check "${base[@]}"', self.gate["run"])
        for absent in ("uv ", "AUTOFORM", "cards.py", "RUNNER_TEMP"):
            self.assertNotIn(absent, self.gate["run"])
        self.assertEqual(self.gate["env"], {"EVENT": "${{ github.event_name }}",
                                            "GROUP_BASE": "${{ github.event.merge_group.base_sha || '' }}",
                                            "PYTHONDONTWRITEBYTECODE": "1"})

    def git(self, root: Path, *arguments: str) -> str:
        env = {**os.environ, "GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1", "GIT_AUTHOR_NAME": "t",
               "GIT_AUTHOR_EMAIL": "t@example.com", "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.com"}
        return subprocess.run(["git", "-C", str(root), *arguments], check=True, capture_output=True, text=True,
                              env=env).stdout

    def repository(self) -> Path:
        """A repository with scripts/graph/card_moves.py, the helper it imports, graph_folder.py, and no other script,
        a small wiki, a frozen ledger, a published fragment and Lean, on main."""
        root = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, root)
        (root / "scripts" / "graph").mkdir(parents=True)
        for name in ("card_moves.py", "graph_folder.py"):
            shutil.copyfile(ROOT / "scripts" / "graph" / name, root / "scripts" / "graph" / name)
        files = {"graph/roadmap/README.md": "# Roadmap\n\n- [A](A/README.md)\n",
                 "graph/roadmap/A/README.md": "# A\n",
                 "graph/links/_defaults.json": '{"object": {"type": "lean", "uri": "../.."}}\n',
                 "library/MathlibExt/Basic.lean": "theorem t : True := trivial\n",
                 "scripts/card-moves.jsonl": json.dumps({"page": "A/older", "to": "A/p", "article_id": f"af_{20:024x}"})
                 + "\n",
                 "scripts/card-moves.d/20260101T000000Z-q.jsonl": json.dumps(
                     {"page": "A/old", "to": "A/q", "article_id": f"af_{21:024x}"}) + "\n"}
        rows = ""
        for number, name in ((20, "p"), (21, "q"), (22, "r")):
            files[f"graph/roadmap/A/{name}.md"] = f"# {name}\n"
            rows += self.ROW % (f"A/{name}.md", number)
        files["graph/links/A.jsonl"] = self.ROW % ("A/README.md", 10) + rows
        for path, text in files.items():
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_text(text)
        self.git(root, "init", "-q", "-b", "main")
        self.git(root, "add", "-A")
        self.git(root, "commit", "-q", "-m", "base")
        return root

    def change(self, root: Path, files: dict[str, str | None], message: str = "change") -> str:
        for path, text in files.items():
            if text is None:
                (root / path).unlink()
            else:
                (root / path).parent.mkdir(parents=True, exist_ok=True)
                (root / path).write_text(text)
        self.git(root, "add", "-A")
        self.git(root, "commit", "-q", "-m", message)
        return self.git(root, "rev-parse", "HEAD").strip()

    def pull_request(self, root: Path, files: dict[str, str | None]) -> None:
        """Main gains an unrelated commit; the pull request, from the base, changes ``files``; HEAD is GitHub's merge
        commit, main's tip its first parent."""
        base = self.git(root, "rev-parse", "HEAD").strip()
        self.change(root, {"README.md": "main moved on\n"}, "main")
        self.git(root, "checkout", "-q", "-b", "pr", base)
        self.change(root, files)
        self.git(root, "checkout", "-q", "main")
        self.git(root, "merge", "-q", "--no-ff", "--no-edit", "pr")

    def run_gate(self, root: Path, event: str, **env: str) -> tuple[int, str, list[str]]:
        """The step's script as CI runs it, the Lean unreadable throughout: its status, its errors, and the arguments
        `python3` got."""
        tools = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, tools)
        (tools / "python3").write_text("#!/bin/sh\nprintf '%s\\n' \"$@\" > \"$UV_ARGUMENTS\"\n"
                                       "exec \"$PYTHON\" \"$@\"\n")
        (tools / "python3").chmod(0o755)
        lean = root / "library" / "MathlibExt" / "Basic.lean"
        lean.chmod(0)
        try:
            result = subprocess.run(["bash", "-c", self.gate["run"]], cwd=root, capture_output=True, text=True, env={
                **inherited_env(), "PATH": f"{tools}{os.pathsep}{os.environ['PATH']}", "PYTHON": sys.executable,
                "UV_ARGUMENTS": str(tools / "arguments"), "RUNNER_TEMP": str(tools),
                "EVENT": event, "GROUP_BASE": "", "BEFORE": "",
                "PYTHONDONTWRITEBYTECODE": self.gate["env"]["PYTHONDONTWRITEBYTECODE"], **env})
        finally:
            lean.chmod(0o644)
        arguments = (tools / "arguments").read_text().splitlines() if (tools / "arguments").exists() else []
        return result.returncode, result.stderr, arguments

    def assertUntouched(self, root: Path) -> None:
        self.assertEqual(self.git(root, "status", "--porcelain", "--ignored", "--untracked-files=all"), "")

    def test_a_pull_request_is_checked_against_its_merge_commit_s_first_parent(self):
        unrelated = {
            "Lean only": {"library/MathlibExt/Basic.lean": "theorem t : True := by trivial\n",
                          "library/MathlibExt/New.lean": "theorem u : True := trivial\n"},
            "a blueprint change touching no ledger endpoint": {
                "graph/roadmap/A/s.md": "# s\n", "graph/roadmap/A/r.md": "# r, edited\n",
                "graph/links/A.jsonl": None},
            "a move in a fragment of its own": {
                "graph/roadmap/A/r.md": None, "graph/roadmap/A/r2.md": "# r\n",
                "scripts/card-moves.d/20260102T000000Z-r.jsonl": json.dumps(
                    {"page": "A/r", "to": "A/r2", "article_id": f"af_{22:024x}"}) + "\n"},
            # The moves since the base are `check the cards`'s to hold to the ledger, not this step's.
            "a move with no row": {"graph/roadmap/A/r.md": None, "graph/roadmap/A/r2.md": "# r\n"},
            "a page deleted with no row": {"graph/roadmap/A/r.md": None},
            # Whether a move ends at a live page of its article needs the pages: the card script's, in the site build.
            "a move ending at no live page": {"scripts/card-moves.d/20260102T000000Z-r.jsonl": json.dumps(
                {"page": "A/r-old", "to": "A/nowhere", "article_id": f"af_{22:024x}"}) + "\n"},
        }
        for name, files in unrelated.items():
            with self.subTest(name):
                root = self.repository()
                links = (root / "graph/links/A.jsonl").read_text()
                if name.startswith("a blueprint"):
                    files = {**files, "graph/links/A.jsonl": links + self.ROW % ("A/s.md", 23)}
                if name.startswith("a move"):
                    files = {**files, "graph/links/A.jsonl": links.replace("A/r.md", "A/r2.md")}
                if name.startswith("a page deleted"):
                    files = {**files, "graph/links/A.jsonl": links.replace(self.ROW % ("A/r.md", 22), "")}
                self.pull_request(root, files)
                status, errors, arguments = self.run_gate(root, "pull_request")
                self.assertEqual((status, errors), (0, ""))
                self.assertEqual(arguments[-2:], ["--base", self.git(root, "rev-parse", "HEAD^1").strip()])
                self.assertUntouched(root)
        published = "scripts/card-moves.d/20260101T000000Z-q.jsonl"
        for name, files, message in (
            ("a published fragment edited", {published: '{"page":"A/old","to":"A/q","article_id":"af_%024x"}\n' % 21},
             f"{published}, a fragment of the base commit, changed"),
            ("a published fragment deleted", {published: None}, f"{published}, a fragment of the base commit, is gone"),
            ("a row appended to the frozen file", {"scripts/card-moves.jsonl": json.dumps(
                {"page": "A/older", "to": "A/p", "article_id": f"af_{20:024x}"}) + "\n" + json.dumps(
                {"page": "A/r-old", "to": "A/r", "article_id": f"af_{22:024x}"}) + "\n"},
             "card-moves.jsonl is not the base commit's; it is frozen"),
            ("an invalid combined ledger", {"scripts/card-moves.d/20260102T000000Z-r.jsonl": json.dumps(
                {"page": "A/older", "to": "A/r", "article_id": f"af_{22:024x}"}) + "\n"},
             "scripts/card-moves.d/20260102T000000Z-r.jsonl:1: A/older already moved"),
        ):
            with self.subTest(name):
                root = self.repository()
                self.pull_request(root, files)
                status, errors, _ = self.run_gate(root, "pull_request")
                self.assertEqual(status, 1)
                self.assertIn(message, errors)
                self.assertUntouched(root)
        # A checkout without the merge commit's two parents names no base: the gate stops, loudly, rather than check
        # the combined ledger alone. So does a checkout that is no merge commit at all.
        stop = "HEAD is no merge commit with both of its parents here: the pull request's base cannot be read"
        root = self.repository()
        self.pull_request(root, {"library/MathlibExt/New.lean": "theorem u : True := trivial\n"})
        shallow = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, shallow)
        self.git(shallow, "clone", "-q", "--depth=1", f"file://{root}", "checkout")
        status, errors, arguments = self.run_gate(shallow / "checkout", "pull_request")
        self.assertEqual((status, errors.strip(), arguments), (1, stop, []))
        root = self.repository()
        status, errors, arguments = self.run_gate(root, "pull_request")
        self.assertEqual((status, errors.strip(), arguments), (1, stop, []))

    def test_a_merge_group_is_checked_against_its_base_and_a_push_as_combined(self):
        root = self.repository()
        base = self.git(root, "rev-parse", "HEAD").strip()
        self.git(root, "checkout", "-q", "-b", "entry")
        self.change(root, {"graph/roadmap/A/r.md": None, "graph/roadmap/A/r2.md": "# r\n",
                           "graph/links/A.jsonl": (root / "graph/links/A.jsonl").read_text().replace(
                               "A/r.md", "A/r2.md"),
                           "scripts/card-moves.d/20260102T000000Z-r.jsonl": json.dumps(
                               {"page": "A/r", "to": "A/r2", "article_id": f"af_{22:024x}"}) + "\n"})
        self.git(root, "checkout", "-q", "main")
        self.git(root, "merge", "-q", "--no-ff", "--no-edit", "entry")
        status, errors, arguments = self.run_gate(root, "merge_group", GROUP_BASE=base)
        self.assertEqual((status, errors, arguments[-2:]), (0, "", ["--base", base]))
        # A group that names no base, or a base that cannot be fetched, stops the gate, loudly, before any check.
        self.assertEqual(self.run_gate(root, "merge_group"), (1, "The merge group names no base commit\n", []))
        status, errors, arguments = self.run_gate(root, "merge_group", GROUP_BASE="f" * 40)
        self.assertEqual((status, arguments), (1, []))
        self.assertTrue(errors.endswith(f"The merge group's base commit {'f' * 40} cannot be fetched\n"), errors)
        status, errors, arguments = self.run_gate(root, "workflow_dispatch")
        self.assertEqual((status, "--base" in arguments), (0, False))
        self.assertUntouched(root)

    def test_a_push_to_main_checks_the_combined_ledger_alone(self):
        # Two queue entries, each checked in its merge group against the one before it, land in one push: the second
        # fragment builds on the first, so against the commit the push replaced the two are new fragments that
        # interact. The push checks the combined ledger alone and passes; held to that commit, they would be refused.
        root = self.repository()
        before = self.git(root, "rev-parse", "HEAD").strip()
        links = (root / "graph/links/A.jsonl").read_text()
        self.change(root, {"graph/roadmap/A/r.md": None, "graph/roadmap/A/r2.md": "# r\n",
                           "graph/links/A.jsonl": links.replace("A/r.md", "A/r2.md"),
                           "scripts/card-moves.d/20260102T000000Z-first.jsonl": json.dumps(
                               {"page": "A/r", "to": "A/r2", "article_id": f"af_{22:024x}"}) + "\n"}, "first entry")
        first = self.git(root, "rev-parse", "HEAD").strip()
        self.change(root, {"graph/roadmap/A/r2.md": None, "graph/roadmap/A/r3.md": "# r\n",
                           "graph/links/A.jsonl": links.replace("A/r.md", "A/r3.md"),
                           "scripts/card-moves.d/20260103T000000Z-second.jsonl": json.dumps(
                               {"page": "A/r2", "to": "A/r3", "article_id": f"af_{22:024x}"}) + "\n"}, "second entry")
        # Each entry passed against the entry before it, as its merge group checked it.
        self.assertEqual(self.run_gate(root, "merge_group", GROUP_BASE=first)[:2], (0, ""))
        status, errors, arguments = self.run_gate(root, "push")
        self.assertEqual((status, errors, "--base" in arguments), (0, "", False))
        held = subprocess.run([sys.executable, "scripts/graph/card_moves.py", "check", "--base", before], cwd=root,
                              capture_output=True, text=True, env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
        self.assertEqual(held.returncode, 1)
        self.assertIn("scripts/card-moves.d/20260102T000000Z-first.jsonl and "
                      "scripts/card-moves.d/20260103T000000Z-second.jsonl, both new, touch the address A/r2",
                      held.stderr)
        self.assertUntouched(root)


class GraphDataFilesCheckTests(unittest.TestCase):
    """CI's required `check the graph` job checks the graph's data files (scripts/graph/fragments.py), the change since
    the base commit `Find the base commit` finds, and each merge since that base. fragments.py reads the commits from
    Git's objects alone and never fetches a missing object. The job's checkout holds HEAD, its parents and the base
    whole, and the page check reads them there; the step reads them from a clone of its own, a partial one that borrows
    the checkout's objects and fetches the history's commits, and the older trees and files the check lists. Here the
    steps run as written, against a server repository that serves filtered fetches and any object asked for by its id,
    as GitHub does, from a checkout made as the job's is."""

    @classmethod
    def setUpClass(cls):
        cls.steps = graph_steps()
        cls.step = cls.steps["Check the graph data files"]

    @staticmethod
    def article(number: int) -> str:
        return f"af_{number:024x}"

    def row(self, page: str, number: int, **members: object) -> dict:
        return {"subject": [{"type": "generic", "uri": f"../roadmap/A/{page}.md"}], "id": self.article(number),
                **members}

    def repository(self, files: dict[str, str]) -> tuple[Path, Path]:
        """A server repository with the graph's scripts and *files*, committed on main: where GITHUB_SERVER_URL
        points, and the repository."""
        top = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, top)
        root = top / "owner" / "atlas"
        (root / "scripts" / "graph").mkdir(parents=True)
        for script in sorted((ROOT / "scripts" / "graph").glob("*.py")):
            if not script.name.startswith("test_"):
                shutil.copyfile(script, root / "scripts" / "graph" / script.name)
        shutil.copyfile(ROOT / "scripts" / "ci_scope.py", root / "scripts" / "ci_scope.py")
        files = {"graph/roadmap/README.md": "# Roadmap\n\n- [A](A/README.md)\n",
                 "graph/links/_defaults.json": '{"object": {"type": "lean", "uri": "../.."}}\n',
                 "library/MathlibExt/A/P.lean": "theorem p : True := trivial\n",
                 "autoform/README.md": "# Autoform\n",  # the folder the job checks out on its own
                 "scripts/card-moves.jsonl": "", **files}  # the move ledger's frozen file, which its fragments follow
        for path, text in files.items():
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_text(text)
        git(root, "init", "-q", "-b", "main")
        git(root, "config", "uploadpack.allowFilter", "true")
        git(root, "config", "uploadpack.allowAnySHA1InWant", "true")
        return top, root

    def commit(self, root: Path, message: str) -> str:
        git(root, "add", "-A")
        git(root, "commit", "-q", "-m", message)
        return git(root, "rev-parse", "HEAD").strip()

    def server(self) -> tuple[Path, list[str]]:
        """A server repository whose main, in the data files' layout, holds two merges: one changes a row, the next
        changes another and retires a third, a page the move ledger retires with it. Returns where GITHUB_SERVER_URL
        points and main's three commits."""
        top, root = self.repository({
            "graph/roadmap/A/README.md": "# A\n\n- [p](p.md)\n- [q](q.md)\n- [r](r.md)\n",
            "graph/taxonomy.json": '{\n "schema": "atlas-wiki-taxonomy/v1",\n "regions": {"R": ["A"]},\n'
                                   ' "subjects": {"A": {"title": "A", "fields": []}}\n}\n',
            **{f"graph/roadmap/A/{page}.md": f"# {page}\n" for page in ("p", "q", "r")}})
        for page, number in (("README", 10), ("p", 20), ("q", 21), ("r", 22)):
            fragments.write_link(self.row(page, number), root)
        fragments.write_placement("MathlibExt/A/P", {"to": "A", "title": "P"}, root)
        entry = "@article{alpha2020,\n  title = {T},\n  url = {https://example.org/a},\n}"
        fragments.write_reference("alpha2020", entry, root)
        commits = [self.commit(root, "base")]
        for branch, change in (("first", self.first_change), ("second", self.second_change)):
            git(root, "checkout", "-q", "-b", branch)
            change(root)
            self.commit(root, branch)
            git(root, "checkout", "-q", "main")
            git(root, "merge", "-q", "--no-ff", "--no-edit", branch)
            commits.append(git(root, "rev-parse", "HEAD").strip())
        return top, commits

    def first_change(self, root: Path) -> None:
        fragments.write_link(self.row("p", 20, object=[{"location": {"declaration": "A.p"}}]), root)

    def second_change(self, root: Path) -> None:
        fragments.write_link(self.row("q", 21, object=[{"location": {"declaration": "A.q"}}]), root)
        fragments.remove_link(self.article(22), root)
        (root / "graph/roadmap/A/r.md").unlink()
        (root / "graph/roadmap/A/README.md").write_text("# A\n\n- [p](p.md)\n- [q](q.md)\n")
        ledger = root / "scripts" / "card-moves.d" / "20261201T000000Z-r.jsonl"
        ledger.parent.mkdir(parents=True)
        ledger.write_text(json.dumps({"statement": self.article(22), "page": "A/r",
                                      "replaced_by": self.article(21)}) + "\n")

    def legacy_server(self) -> tuple[Path, Path, dict[str, str]]:
        """A server repository whose main starts in the legacy layout, with a branch made from it that deletes the
        whole bibliography, docs/references.bib, and then the cutover on main, which splits the data into its files.
        Returns where GITHUB_SERVER_URL points, the repository, and the base, the branch and the cutover."""
        entries = [f"@article{{{key},\n  title = {{T}},\n  url = {{https://example.org/{key}}},\n}}"
                   for key in ("alpha2020", "beta2020")]
        taxonomy = {"schema": "atlas-wiki-taxonomy/v1", "regions": {"R": ["A"]},
                    "subjects": {"A": {"title": "A", "fields": []}},
                    "placements": {"MathlibExt/A/P": {"to": "A", "title": "P"}}}
        top, root = self.repository({
            "graph/roadmap/A/README.md": "# A\n\n- [p](p.md)\n",
            "graph/roadmap/A/p.md": "# p\n",
            "graph/links/A.jsonl": "".join(json.dumps(self.row(page, number)) + "\n"
                                           for page, number in (("README", 10), ("p", 20))),
            "scripts/taxonomy.json": json.dumps(taxonomy, indent=1) + "\n",
            "docs/references.bib": "\n\n".join([fragments.BIB_HEADER, *entries]) + "\n"})
        commits = {"base": self.commit(root, "base")}
        git(root, "checkout", "-q", "-b", "old")
        git(root, "rm", "-q", "docs/references.bib")
        commits["old"] = self.commit(root, "a branch made before the cutover")
        git(root, "checkout", "-q", "main")
        fragments.split(root)
        commits["cutover"] = self.commit(root, "the cutover")
        return top, root, commits

    def checkout(self, top: Path, name: str = "work") -> Path:
        """The job's checkout of main: two commits deep and whole, with every file checked out but autoform's, which the
        step that moves the job's copy of autoform out of the workspace leaves out."""
        work, temp = top / name, top / f"{name}-temp"
        git(top, "clone", "-q", "--depth=2", f"file://{top}/owner/atlas", str(work))
        (work / "autoform-engine" / "autoform").mkdir(parents=True)
        temp.mkdir()
        moved = run_step(self.steps["Move autoform out of the workspace"], work, RUNNER_TEMP=str(temp),
                         GITHUB_ENV=str(temp / "env"))
        self.assertEqual(moved.returncode, 0, moved.stderr)
        self.assertEqual((temp / "env").read_text(), f"AUTOFORM={temp}/autoform-engine/autoform\n")
        self.assertTrue((temp / "autoform-engine" / "autoform").is_dir())
        return work

    def base_of(self, work: Path, event: str, **given: str) -> str | None:
        """GRAPH_BASE as `Find the base commit` writes it for *event* and the base it gives (GROUP_BASE, BEFORE), or
        None when the step finds none, and fails."""
        temp = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, temp)
        found = run_step(self.steps["Find the base commit"], work, **{
            "EVENT": event, "GROUP_BASE": "", "BEFORE": "", "GITHUB_ENV": str(temp / "env"), **given})
        if found.returncode != 0:
            self.assertEqual((found.returncode, found.stderr), (1, f"No base commit for this {event} run\n"))
            self.assertFalse((temp / "env").exists())
            return None
        return (temp / "env").read_text().strip().removeprefix("GRAPH_BASE=")

    def check(self, top: Path, work: Path, head: str, base: str | None, **event: str) -> tuple[int, str, Path]:
        """The step as CI runs it from *work*, its clone made in a runner's temporary folder of its own, which it
        returns, with the trace of the git commands it ran (GIT_TRACE2_EVENT) in its file `trace`."""
        temp = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, temp)
        env = {"GITHUB_SHA": head, "GITHUB_SERVER_URL": f"file://{top}", "GITHUB_REPOSITORY": "owner/atlas",
               "RUNNER_TEMP": str(temp), "PYTHONDONTWRITEBYTECODE": "1",
               "GIT_TRACE2_EVENT": str(temp / "trace"), **event}
        if base is not None:
            env["GRAPH_BASE"] = base
        result = run_step(self.step, work, **env)
        return result.returncode, result.stdout + result.stderr, temp

    @staticmethod
    def fetches_by_id(temp: Path) -> int:
        """How many fetches of objects by their ids (`--stdin`) the step whose folder is *temp* ran."""
        return sum(1 for line in (temp / "trace").read_text().splitlines()
                   if (event := json.loads(line)).get("event") == "start"
                   and "fetch" in event["argv"] and "--stdin" in event["argv"])

    @staticmethod
    def own_objects(clone: Path) -> dict[str, str]:
        """The objects *clone* holds itself, by id, each with its type, those it borrows left out."""
        env = {**os.environ, **GIT_ENV, "GIT_NO_LAZY_FETCH": "1"}
        store = clone / ".git" / "objects"
        loose = [path.parent.name + path.name for path in store.glob("[0-9a-f][0-9a-f]/*")]
        packed = [line.split(" ")[1] for index in store.glob("pack/*.idx") for line in subprocess.run(
            ["git", "show-index"], input=index.read_bytes(), capture_output=True, check=True,
            env=env).stdout.decode("ascii").splitlines()]
        found = subprocess.run(["git", "-C", str(clone), "cat-file", "--batch-check=%(objectname) %(objecttype)"],
                               input="".join(f"{oid}\n" for oid in [*loose, *packed]), capture_output=True, text=True,
                               check=True, env=env)
        return dict(line.split(" ") for line in found.stdout.splitlines())

    @staticmethod
    def store(clone: Path) -> dict[str, bytes]:
        """Every file of *clone*'s own object store, by its path there, with its bytes."""
        root = clone / ".git" / "objects"
        return {path.relative_to(root).as_posix(): path.read_bytes() for path in root.rglob("*") if path.is_file()}

    def assertWhole(self, work: Path, *commits: str) -> None:
        """The checkout holds *commits* whole, and nothing of it is partial: check_pages refuses a partial clone."""
        objects = git(work, "rev-list", "--objects", "--missing=print", *commits)
        self.assertEqual([line for line in objects.splitlines() if line.startswith("?")], [])
        settings = subprocess.run(["git", "-C", str(work), "config", "--get-regexp", r"^(extensions\.partialclone|"
                                   r"remote\..*\.promisor)$"], capture_output=True, text=True)
        self.assertEqual(settings.stdout, "")

    def test_the_step_is_required_and_reads_a_clone_of_its_own(self):
        names = list(self.steps)
        self.assertEqual(names.index("Check the graph data files"), names.index("Find the base commit") + 1)
        self.assertNotIn("if", self.step)
        self.assertNotIn("continue-on-error", self.step)
        self.assertNotIn("env", self.step)  # nothing of the event reaches the script but GRAPH_BASE, as checked
        self.assertIn("timeout-minutes", self.step)
        script = self.step["run"]
        self.assertIn('python3 -I "$history/scripts/graph/fragments.py" check --rev "$GITHUB_SHA"\n'
                      '       --base "$GRAPH_BASE")\n', script)
        self.assertIn('missing="$("${check[@]}" --missing)"', script)
        self.assertTrue(script.rstrip().endswith('"${check[@]}"'))
        # Each fetch is the clone's own, and filtered: what the checkout holds whole is never fetched again.
        fetches = [line for line in script.replace("\\\n", " ").splitlines() if " fetch " in line]
        self.assertEqual(len(fetches), 2)
        for line in fetches:
            self.assertTrue('git -C "$history" ' in line and " --filter=" in line, line)
        for absent in ("uv ", "AUTOFORM", "${{"):
            self.assertNotIn(absent, script)
        # The page check reads the event's commits in the checkout, and fetches nothing.
        pages = self.steps["Check the pages the change touches"]["run"]
        self.assertIn('python scripts/graph/check_pages.py --base "$GRAPH_BASE" --head "$GITHUB_SHA" ', pages)
        self.assertNotIn("fetch", pages)

    def test_the_job_s_checkout_is_whole_and_leaves_autoform_out(self):
        """The job's checkout, with the base each event gives fetched into it alone, holds the commits the page check
        reads whole and no other, and every file of HEAD's but autoform's, as committed."""
        top, _ = self.server()
        root = top / "owner" / "atlas"
        commits = []
        for number in range(8):
            (root / "README.md").write_text(f"# {number}\n")
            commits.append(self.commit(root, f"note {number}"))
        work = self.checkout(top)
        self.assertWhole(work, commits[-1], commits[-2])
        files = git(root, "ls-files").splitlines()
        self.assertIn("autoform/README.md", files)
        self.assertEqual(sorted(path.relative_to(work).as_posix() for path in work.rglob("*")
                                if path.is_file() and ".git" not in path.relative_to(work).parts),
                         [path for path in files if not path.startswith("autoform/")])
        self.assertEqual(git(work, "status", "--porcelain", "--untracked-files=all"), "")
        for name, given in (("Find the base commit", {"EVENT": "push", "BEFORE": commits[4], "GROUP_BASE": ""}),
                            ("Find the base commit", {"EVENT": "merge_group", "GROUP_BASE": commits[4], "BEFORE": ""}),
                            ("Decide whether to run the slow graph script tests", {"BASE": commits[4]})):
            with self.subTest(step=name, **given):
                work = self.checkout(top, f"work-{len(list(top.iterdir()))}")
                result = run_step(self.steps[name], work, GITHUB_ENV=str(top / "env"), GITHUB_OUTPUT=str(top / "out"),
                                  RUNNER_TEMP=str(top), **given)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertWhole(work, commits[4], *commits[-2:])
                held = [oid for oid, kind in self.own_objects(work).items() if kind == "commit"]
                self.assertEqual(sorted(held), sorted([commits[4], *commits[-2:]]))

    def test_the_clone_borrows_what_the_checkout_holds(self):
        """The step's clone fetches the history's commits alone when there is no merge to check, and reads HEAD's files
        and the base's from the checkout, whose objects it leaves as they are. The commits checked are the event's,
        whatever the checkout's branches name."""
        top, (base, first, head) = self.server()
        root = top / "owner" / "atlas"
        for number in range(5):  # commits of one parent after the merges, as a push of several changes has
            (root / f"notes-{number}.md").write_text(f"# {number}\n")
            tip = self.commit(root, f"note {number}")
        work = self.checkout(top)
        self.assertEqual(self.base_of(work, "push", BEFORE=head), head)
        before = self.store(work)
        self.assertTrue(before)
        status, output, temp = self.check(top, work, tip, head, EVENT="push")
        self.assertEqual(status, 0, output)
        self.assertEqual(self.fetches_by_id(temp), 0)
        self.assertEqual(self.store(work), before)
        self.assertEqual(self.own_objects(temp / "history"),
                         dict.fromkeys(git(root, "rev-list", tip).split(), "commit"))
        # The event names an older commit than the checkout's branch: that one is checked. A row it holds in no
        # canonical form is found, and main's, mended, is not.
        row = root / fragments.link_path(self.article(20))
        mended = row.read_text()
        row.write_text(mended.replace('", "', '",  "', 1))
        broken = self.commit(root, "not canonical")
        row.write_text(mended)
        main = self.commit(root, "canonical again")
        work = self.checkout(top, "newer")
        self.assertEqual(git(work, "rev-parse", "HEAD").strip(), main)
        self.assertEqual(self.base_of(work, "push", BEFORE=tip), tip)
        status, output, _ = self.check(top, work, broken, tip, EVENT="push")
        self.assertEqual(status, 1, output)
        self.assertIn(fragments.link_path(self.article(20)), output)
        status, output, _ = self.check(top, work, main, tip, EVENT="push")
        self.assertEqual(status, 0, output)

    def test_what_the_checkout_lacks_is_fetched_by_its_id(self):
        """The check depends on nothing the checkout happens to hold: from a partial one, or one the base was never
        fetched into, the step's clone fetches what the check reads and the checkout lacks, by its id. A damaged object
        there stops the step, exit 2."""
        top, (oldest, first, head) = self.server()
        root = top / "owner" / "atlas"
        partial = top / "partial"
        git(top, "clone", "-q", "--filter=blob:none", "--depth=2", "--no-checkout", f"file://{root}", str(partial))
        damaged = self.checkout(top, "damaged")
        for pack in sorted((damaged / ".git" / "objects" / "pack").glob("*.pack")):  # each object in a file of its own
            data = pack.read_bytes()
            for part in pack.parent.glob(f"{pack.stem}.*"):
                part.unlink()
            subprocess.run(["git", "-C", str(damaged), "unpack-objects", "-q"], input=data, check=True,
                           env={**os.environ, **GIT_ENV})
        row = git(root, "rev-parse", f"{head}:{fragments.link_path(self.article(20))}").strip()
        held = damaged / ".git" / "objects" / row[:2] / row[2:]
        held.chmod(0o644)
        held.write_bytes(held.read_bytes()[:-8])
        for name, work, base in (("partial", partial, first), ("without the base", self.checkout(top), oldest)):
            with self.subTest(checkout=name):
                status, output, temp = self.check(top, work, head, base, EVENT="push")
                self.assertEqual(status, 0, output)
                self.assertGreater(self.fetches_by_id(temp), 0)
        status, output, _ = self.check(top, damaged, head, first, EVENT="push")
        self.assertEqual(status, 2, output)

    def test_a_merge_group_s_changed_and_deleted_rows_are_read_from_the_base(self):
        top, (base, first, head) = self.server()
        work = self.checkout(top)
        group_base = self.base_of(work, "merge_group", GROUP_BASE=first)
        self.assertEqual(group_base, first)
        status, output, temp = self.check(top, work, head, group_base, EVENT="merge_group", GROUP_BASE=group_base)
        self.assertEqual(status, 0, output)
        self.assertWhole(work, head, f"{head}^1", f"{head}^2", group_base)
        # The check listed nothing missing, so the clone fetched nothing more.
        self.assertEqual(self.fetches_by_id(temp), 0)
        self.assertEqual(git(work, "status", "--porcelain", "--untracked-files=all"), "")
        # A push that carried both merges is checked against the commit main moved from, which the checkout lacks.
        push_base = self.base_of(work, "push", BEFORE=base)
        status, output, _ = self.check(top, work, head, push_base, EVENT="push")
        self.assertEqual((push_base, status), (base, 0), output)

    def test_no_base_or_a_problem_fails_the_step(self):
        top, (_, first, head) = self.server()
        work = self.checkout(top)
        status, output, temp = self.check(top, work, head, None, EVENT="merge_group")
        self.assertEqual(status, 1)
        self.assertIn("No base commit to check the graph's data files against", output)
        self.assertFalse((temp / "history").exists())
        # A row whose file is not in the canonical form, on top of main.
        root = top / "owner" / "atlas"
        row = root / fragments.link_path(self.article(20))
        row.write_text(row.read_text().replace('", "', '",  "', 1))
        git(root, "commit", "-q", "-am", "not canonical")
        status, output, _ = self.check(top, self.checkout(top, "bad"), git(root, "rev-parse", "HEAD").strip(), head,
                                       EVENT="merge_group")
        self.assertEqual(status, 1, output)
        self.assertIn(fragments.link_path(self.article(20)), output)

    def test_the_base_steps_together(self):
        """Only a manual run takes the first parent for its base: a push that names no commit it moved main from, a
        merge group that names no base and any other event find none, and the data files' check then stops."""
        top, (_, first, head) = self.server()
        work = self.checkout(top)
        for event, given in (("push", {}), ("push", {"BEFORE": "0" * 40}), ("merge_group", {}),
                             ("pull_request", {}), ("schedule", {})):
            with self.subTest(event=event, **given):
                self.assertIsNone(self.base_of(work, event, **given))
                status, output, _ = self.check(top, work, head, None, EVENT=event)
                self.assertEqual(status, 1)
                self.assertIn("No base commit to check the graph's data files against", output)
        base = self.base_of(work, "workflow_dispatch")
        self.assertEqual(base, first)
        status, output, _ = self.check(top, work, head, base, EVENT="workflow_dispatch")
        self.assertEqual(status, 0, output)

    def test_a_step_inherits_nothing_of_the_ci_job(self):
        """CI runs these tests in the job whose steps they run, once `Find the base commit` has written the job's base
        to $GITHUB_ENV: the data files' check, given no base here, still finds none, whatever the job and the runner
        hold. JOB_ENV holds every variable a step of ci.yml writes to $GITHUB_ENV."""
        ci = (ROOT / ".github" / "workflows" / "ci.yml").read_text()
        written = set(re.findall(r'(\w+)=[^\n]*>> "\$GITHUB_ENV"', ci))
        self.assertIn("GRAPH_BASE", written)
        self.assertLessEqual(written, JOB_ENV)
        top, (_, _, head) = self.server()
        work = self.checkout(top)
        job = dict.fromkeys(JOB_ENV | {"GITHUB_SHA", "GITHUB_EVENT_NAME", "RUNNER_TEMP"}, "f" * 40)
        with mock.patch.dict(os.environ, job):
            status, output, temp = self.check(top, work, head, None, EVENT="merge_group")
        self.assertEqual(status, 1, output)
        self.assertIn("No base commit to check the graph's data files against", output)
        self.assertFalse((temp / "history").exists())

    def test_a_merge_of_a_branch_made_before_the_cutover(self):
        """The branch deleted the whole bibliography, so git merges it into main after the cutover with no conflict,
        and keeps both entries: refused, as committed, before any repair. The merge convert makes passes."""
        top, root, commits = self.legacy_server()
        git(root, "-c", "merge.renames=false", "merge", "-q", "--no-edit", "old")
        plain = git(root, "rev-parse", "HEAD").strip()
        self.assertEqual(sorted(path.name for path in (root / "graph/references").iterdir()),
                         ["alpha2020.bib", "beta2020.bib"])
        work = self.checkout(top)
        base = self.base_of(work, "push", BEFORE=commits["cutover"])
        status, output, temp = self.check(top, work, plain, base, EVENT="push")
        self.assertEqual(status, 1, output)
        self.assertIn(f"graph: the merge {plain[:12]} of {commits['old'][:12]}, a branch in the legacy layout, is not "
                      f"what convert writes, the branch's change since {commits['base'][:12]} replayed onto "
                      f"{commits['cutover'][:12]}: 2 differ, the first the entry alpha2020, the entry beta2020. Run "
                      "convert in a checkout of the merge", output)
        # The step's clone fetched the merge base's trees, then the legacy files the check read, by their ids, in a
        # request each; the checkout is still whole.
        bibliography = git(root, "rev-parse", f"{commits['base']}:docs/references.bib").strip()
        git(temp / "history", "cat-file", "-e", bibliography)
        self.assertEqual(self.fetches_by_id(temp), 2)
        self.assertWhole(work, plain, f"{plain}^1", f"{plain}^2", base)
        # The merge as convert makes it passes.
        git(root, "reset", "-q", "--hard", commits["cutover"])
        git(root, "-c", "merge.renames=false", "merge", "-q", "--no-commit", "old")
        converted = subprocess.run([sys.executable, "-I", "scripts/graph/fragments.py", "convert"], cwd=root,
                                   capture_output=True, text=True, env={**os.environ, **GIT_ENV})
        self.assertEqual(converted.returncode, 0, converted.stderr)
        merge = self.commit(root, "merge the branch, converted")
        status, output, _ = self.check(top, self.checkout(top, "converted"), merge, base, EVENT="push")
        self.assertEqual(status, 0, output)

    def test_a_converted_merge_whose_main_wrote_a_nested_object_in_another_order(self):
        """Main wrote the members of a row's nested object in another order after the cutover, and a branch made before
        it changed one of their values: the merge convert makes passes. The check reads main's file of the row, which
        `check --missing` names only once the branch's legacy files are fetched, and those only once the merge base's
        trees are. At the merge, its parents are in the checkout, and the step fetches twice; under a commit after the
        merge, they are not, and the step fetches their trees first and main's file last. From a checkout that lacks
        the base too, it fetches the base's trees before: five rounds, the most there are."""
        red, yellow = ({"apple": colour, "pear": "green"} for colour in ("red", "yellow"))
        taxonomy = {"schema": "atlas-wiki-taxonomy/v1", "regions": {"R": ["A"]},
                    "subjects": {"A": {"title": "A", "fields": []}},
                    "placements": {"MathlibExt/A/P": {"to": "A", "title": "P"}}}
        entry = "@article{alpha2020,\n  title = {T},\n  url = {https://example.org/a},\n}"

        def rows(review: dict) -> str:
            return "".join(json.dumps(row) + "\n" for row in (self.row("README", 10),
                                                              self.row("p", 20, extensions={"review": review})))

        top, root = self.repository({
            "graph/roadmap/A/README.md": "# A\n\n- [p](p.md)\n", "graph/roadmap/A/p.md": "# p\n",
            "graph/links/A.jsonl": rows(red), "scripts/taxonomy.json": json.dumps(taxonomy, indent=1) + "\n",
            "docs/references.bib": "\n\n".join([fragments.BIB_HEADER, entry]) + "\n"})
        self.commit(root, "base")
        git(root, "checkout", "-q", "-b", "old")
        (root / "graph/links/A.jsonl").write_text(rows(yellow))
        self.commit(root, "a branch made before the cutover")
        git(root, "checkout", "-q", "main")
        fragments.split(root)
        cutover = self.commit(root, "the cutover")
        fragments.write_link(self.row("p", 20, extensions={"review": {"pear": "green", "apple": "red"}}), root)
        self.commit(root, "main writes the review's members in another order")
        merging = subprocess.run(["git", "-C", str(root), "-c", "merge.renames=false", "merge", "-q", "--no-commit",
                                  "old"], capture_output=True, text=True, env={**os.environ, **GIT_ENV})
        self.assertEqual(merging.returncode, 1, merging.stdout)  # the legacy links file main deleted
        converted = subprocess.run([sys.executable, "-I", "scripts/graph/fragments.py", "convert"], cwd=root,
                                   capture_output=True, text=True, env={**os.environ, **GIT_ENV})
        self.assertEqual(converted.returncode, 0, converted.stderr)
        merge = self.commit(root, "merge the branch, converted")
        work = self.checkout(top)
        base = self.base_of(work, "push", BEFORE=cutover)
        status, output, temp = self.check(top, work, merge, base, EVENT="push")
        self.assertEqual(status, 0, output)
        self.assertEqual(self.fetches_by_id(temp), 2)
        (root / "README.md").write_text("# Notes\n")
        tip = self.commit(root, "an unrelated Markdown commit")
        main_s = git(root, "rev-parse", f"{merge}^1:{fragments.link_path(self.article(20))}").strip()
        after = self.checkout(top, "after")
        for rounds in (5, 4):  # without the base, then with it
            status, output, temp = self.check(top, after, tip, base, EVENT="push")
            self.assertEqual(status, 0, output)
            self.assertEqual(self.fetches_by_id(temp), rounds)
            self.assertIn(main_s, self.own_objects(temp / "history"))  # main's file, fetched in the last round
            self.assertEqual(self.base_of(after, "push", BEFORE=cutover), base)

    def test_a_bad_merge_with_a_commit_after_it(self):
        """A merge in the data files' layout that carries an edit of one bibliography entry onto another's file, by
        git's rename detection, followed by a commit of Markdown alone: the push is refused, as the merge is checked on
        its own. A disjoint merge, with the same commit after it, passes."""
        top, _ = self.server()
        root = top / "owner" / "atlas"
        entry = "@article{gamma2020,\n  author = {G},\n  title = {T},\n  url = {https://example.org/g},\n}"
        fragments.write_reference("gamma2020", entry, root)
        main = self.commit(root, "an entry")
        git(root, "checkout", "-q", "-b", "edition")
        fragments.remove_reference("gamma2020", root)
        fragments.write_reference("gamma2021", entry.replace("gamma2020", "gamma2021"), root)
        self.commit(root, "the 2021 edition")
        git(root, "checkout", "-q", "main")
        fragments.write_reference("gamma2020", entry.replace("title = {", "title = {Revised: "), root)
        before = self.commit(root, "retitle the 2020 edition")
        git(root, "merge", "-q", "--no-edit", "edition")
        merge = git(root, "rev-parse", "HEAD").strip()
        self.assertIn("Revised", (root / "graph/references/gamma2021.bib").read_text())  # carried by a rename
        (root / "README.md").write_text("# Notes\n")
        tip = self.commit(root, "an unrelated Markdown commit")
        work = self.checkout(top)
        status, output, _ = self.check(top, work, tip, self.base_of(work, "push", BEFORE=before), EVENT="push")
        self.assertEqual(status, 1, output)
        self.assertIn(f"graph/references/gamma2021.bib: the merge {merge[:12]} changes it, which one of its parents "
                      "alone has", output)
        git(root, "reset", "-q", "--hard", main)
        git(root, "checkout", "-q", "-b", "other")
        fragments.write_reference("delta2020", entry.replace("gamma2020", "delta2020"), root)
        self.commit(root, "another entry")
        git(root, "checkout", "-q", "main")
        fragments.write_link(self.row("p", 20, extensions={"main": True}), root)
        before = self.commit(root, "a row")
        git(root, "merge", "-q", "--no-edit", "other")
        (root / "README.md").write_text("# Notes\n")
        tip = self.commit(root, "an unrelated Markdown commit")
        work = self.checkout(top, "disjoint")
        status, output, _ = self.check(top, work, tip, self.base_of(work, "push", BEFORE=before), EVENT="push")
        self.assertEqual(status, 0, output)


class SlowTestsDecisionTests(unittest.TestCase):
    """The slow graph suites run when what they test or read changed since the base: scripts/, autoform, this
    workflow, the rows (graph/links/) and the taxonomy (graph/taxonomy.json, graph/taxonomy/), as a change of
    scripts/taxonomy.json did before the taxonomy moved to the graph's folder; test_cards checks the real cards against
    the committed taxonomy. A page or a Lean file alone does not run them. On a push that changes no tool
    (scripts/ci_scope.py), they leave out the tests that read nothing committed but the tools, and run those of the
    committed graph; in a merge group they leave out none."""

    def test_a_change_of_what_the_slow_suites_read_runs_them(self):
        steps = graph_steps()
        step = steps["Decide whether to run the slow graph script tests"]
        self.assertEqual(steps["Test the slow graph scripts"]["if"], "steps.slow.outputs.run != 'false'")
        self.assertEqual(steps["Test the slow graph scripts"]["env"], {
            "ATLAS_TOOL_TESTS": "${{ (github.event_name == 'push' && steps.slow.outputs.tool_tests == 'false') "
                                "&& 'skip' || 'run' }}"})
        top = Path(tempfile.mkdtemp()).resolve()
        self.addCleanup(shutil.rmtree, top)
        root, output = top / "checkout", top / "output"
        row, taxonomy = "graph/links/00/af_000000000000000000000001.json", "graph/taxonomy.json"
        page, lean = "graph/roadmap/A/p.md", "library/MathlibExt/A.lean"
        tool, fragment = "scripts/graph/tool.py", "scripts/card-moves.d/20261201T000000Z-a.jsonl"
        # What a change of these paths alone runs of the slow suites: all of them, their tests of the committed graph,
        # or nothing.
        runs = {(tool,): "all", ("autoform/tool.py",): "all", (".github/workflows/ci.yml",): "all",
                ("scripts/graph-batch-resolved.txt",): "all", ("scripts/card-moves.d/README.md",): "all",
                (row,): "graph", (taxonomy,): "graph", ("graph/taxonomy/MathlibExt/A.json",): "graph",
                (fragment,): "graph", (row, page, lean, taxonomy, fragment, "docs/guide.md"): "graph",
                (row, tool): "all", (row, "lakefile.toml"): "all", (row, "docs/A.lean"): "all",
                (page,): "nothing", (lean,): "nothing", ("docs/guide.md",): "nothing", (page, lean): "nothing",
                ("lakefile.toml",): "nothing"}
        for path in {path for paths in runs for path in paths}:
            (root / path).parent.mkdir(parents=True, exist_ok=True)
            (root / path).write_text("before\n")
        shutil.copyfile(ROOT / "scripts" / "ci_scope.py", root / "scripts" / "ci_scope.py")
        git(root, "init", "-q", "-b", "main")
        git(root, "add", "-A")
        git(root, "commit", "-q", "-m", "base")
        base = git(root, "rev-parse", "HEAD").strip()

        def decided(given: str) -> str:
            output.write_text("")
            result = run_step(step, root, BASE=given, GITHUB_OUTPUT=str(output), RUNNER_TEMP=str(top))
            self.assertEqual(result.returncode, 0, result.stderr)
            found = dict(line.split("=") for line in output.read_text().splitlines())
            if found["run"] == "false":
                return "nothing"
            self.assertEqual(found["run"], "true")
            return "graph" if found.get("tool_tests") == "false" else "all"

        for paths, expected in runs.items():
            with self.subTest(changed=paths):
                git(root, "checkout", "-q", "-B", "change", base)
                for path in paths:
                    (root / path).write_text("after\n")
                git(root, "commit", "-q", "-am", "change")
                self.assertEqual(decided(base), expected)
        # With no base, or one that cannot be read, they all run.
        for given in ("", "f" * 40):
            self.assertEqual(decided(given), "all")

    def test_a_merge_group_runs_every_test_whatever_the_scope_script_answers(self):
        # The condition to skip, read by bash's `[[ ]]`, whose strings, `==`, `&&` and brackets are the workflow's.
        given = graph_steps()["Test the slow graph scripts"]["env"]["ATLAS_TOOL_TESTS"]
        condition = given.removeprefix("${{ ").removesuffix(" && 'skip' || 'run' }}")
        for name, variable in (("github.event_name", "$EVENT"), ("steps.slow.outputs.tool_tests", "$ANSWER")):
            condition = condition.replace(name, variable)
        for event in ("merge_group", "push", "workflow_dispatch"):
            for answer in ("false", "true", ""):
                with self.subTest(event=event, answer=answer):
                    result = subprocess.run(["bash", "-c", f"[[ {condition} ]]"], capture_output=True, text=True,
                                            env={**inherited_env(), "EVENT": event, "ANSWER": answer})
                    skips = (event, answer) == ("push", "false")
                    self.assertEqual((result.returncode, result.stderr), (0 if skips else 1, ""))

    def test_the_tests_of_the_committed_graph_run_whatever_changed(self):
        """The classes the slow suites leave out when no tool changed are those of a wiki or a repository they make, and
        none that reads the committed graph."""
        listing = subprocess.run([sys.executable, "-c", (
            "import unittest\n"
            "def classes(suite):\n"
            "    for one in suite:\n"
            "        yield from classes(one) if isinstance(one, unittest.TestSuite) else [type(one)]\n"
            "for name in ('cards', 'sync_wiki', 'graph_batch'):\n"
            "    for one in set(classes(unittest.defaultTestLoader.loadTestsFromName(f'scripts.graph.test_{name}'))):\n"
            "        print(name, one.__name__, getattr(one, '__unittest_skip__', False))\n")],
            cwd=ROOT, capture_output=True, text=True, env={**inherited_env(), "ATLAS_TOOL_TESTS": "skip"})
        self.assertEqual(listing.returncode, 0, listing.stderr)
        left_out = {tuple(line.split()[:2]): line.split()[2] == "True" for line in listing.stdout.splitlines()}
        for one in (("cards", "RealCards"), ("cards", "RealLinks"), ("cards", "RequiredCheckClosure"),
                    ("sync_wiki", "CommittedAnnotations"), ("graph_batch", "EditPlacements"),
                    ("graph_batch", "ResolvedList")):
            with self.subTest(one):
                self.assertIs(left_out[one], False)
        for one in (("cards", "Check"), ("cards", "FragmentOrder"), ("sync_wiki", "LeanFacts"),
                    ("sync_wiki", "ScopedRun"), ("graph_batch", "Batches")):
            with self.subTest(one):
                self.assertIs(left_out[one], True)


if __name__ == "__main__":
    unittest.main()
