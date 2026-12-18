#!/usr/bin/env python3
"""Regressions for the workflows that check the graph: every workflow's copy of AutoformBot and the move ledger gate
of CI's `check the graph`. Moved from scripts/website/test_blueprint_workflow.py when blueprint-pages.yml was retired."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]


class AutoformBotCopiesTests(unittest.TestCase):
    def test_every_copy_of_autoformbot_is_the_commits_own_in_a_job_that_cannot_write(self):
        # Every job that checks AutoformBot out takes the commit's own autoform/ in the same way, with no ref and no
        # credentials, and none of them can write: no write permission, no id-token, no pull_request_target.
        expected = {"persist-credentials": "false", "path": "autoform-engine", "sparse-checkout": "/autoform/",
                    "sparse-checkout-cone-mode": "false"}
        jobs = []
        for path in sorted((ROOT / ".github" / "workflows").glob("*.yml")):
            workflow = yaml.load(path.read_text(), Loader=yaml.BaseLoader)
            for name, job in workflow.get("jobs", {}).items():
                for step in job.get("steps", []):
                    if step.get("name") != "Check out AutoformBot":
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
        self.assertEqual(checkout["with"]["fetch-depth"], "2")
        self.assertEqual(checkout["with"]["sparse-checkout"].split(), ["/*", "!/autoform/"])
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
                **os.environ, "PATH": f"{tools}{os.pathsep}{os.environ['PATH']}", "PYTHON": sys.executable,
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


if __name__ == "__main__":
    unittest.main()
