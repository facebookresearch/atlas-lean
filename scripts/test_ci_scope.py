#!/usr/bin/env python3
"""Tests for scripts/ci_scope.py, the steps of .github/workflows/ci.yml that run it, ci.yml's notice of
the merge commit a job tests, and the tool tests that scripts/test_scripts.sh
skips on its word.

    python3 -m unittest discover -s scripts -p test_ci_scope.py -v

The paths below are examples. These tests read only ci.yml, ci_scope.py and test_scripts.sh, the names
of the test files in scripts/landing/, and test_blueprint_taxonomy.py only to compare it with
ci_scope.py.
"""

from __future__ import annotations

import os
import re
import subprocess
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import ci_scope  # noqa: E402

SKIPPED = [
    "blueprint/roadmap/Algebra/README.md",
    "blueprint/links/Algebra.jsonl",
    # The wiki's folder after its move.
    "graph/roadmap/Algebra/README.md",
    "graph/links/a1/af_a1a1a1a1a1a1a1a1a1a1a1a1.json",
    "graph/taxonomy.json",
    "graph/taxonomy/MathlibExt/Algebra/Group.json",
    "graph/references/toth2021menon.bib",
    "graph/README.md",
    "scripts/card-moves.jsonl",
    "scripts/card-moves.d/20261126T000000Z-moved-pages.jsonl",
    "scripts/mathgraph-map.jsonl",
    "README.md",
    "docs/contributing/reviewing.md",
    "CONTRIBUTING.md",
    "docs/graph/rules.md",
    "docs/README.md",
    ".agents/skills/atlas-merge-queue/SKILL.md",
    ".claude/skills/atlas-merge-queue",
]
BUILT = [
    "library/MathlibExt/Algebra/Group.lean",
    "library/WantedExt/Foo.lean",
    "docs/Example.lean",
    "scripts/checks/check_axioms.sh",
    "scripts/ci_scope.py",
    "scripts/README.md",
    "scripts/taxonomy.jsonl",
    "scripts/taxonomy.json",
    "docs/references.bib",
    "scripts/card-moves.d/nested/20261126T000000Z-moved-pages.jsonl",
    "scripts/card-moves.d/20261126T000000Z-moved-pages.json",
    "scripts/card-moves.d/README.md",
    "scripts/card-moves.d",
    "scripts/card-moves.jsonl.d/20261126T000000Z-moved-pages.jsonl",
    ".github/workflows/ci.yml",
    ".github/pull_request_template.md",
    ".gitattributes",
    "lakefile.toml",
    "lake-manifest.json",
    "lean-toolchain",
    "NOTICE",
    "README.MD",
    "blueprint",
    "Blueprint/links/Algebra.jsonl",
    "graph",
    "Graph/links/Algebra.jsonl",
    "scripts/graph/graph_folder.py",
    "v1/Atlas.lean",
    "autoformx/x.py",
    "Autoform/x.py",
]
# autoform's tree: the build and the tool tests never read it; the site-script tests and its own tests do.
ENGINE = [
    "autoform/autoform_cli/graph.py",
    "autoform/README.md",
    "autoform/skills/formalize/SKILL.md",
    "autoform/tests/fixtures/cabannes-thesis-project/src/CabannesThesis.lean",
    "autoform/uv.lock",
    "autoform",
]


# Lean sources of the libraries: the build reads them, the tool tests do not.
LEAN = [
    "library/MathlibExt/Algebra/Group.lean",
    "library/WantedExt/Foo.lean",
    "library/tests/DomainsTest/Biology/X.lean",
    # Outside the libraries' folders, or where they were before library/: Lake builds none of them, and the
    # build's checks refuse each.
    "library/MathlibExtTest/Misplaced.lean",
    "library/Other/Stray.lean",
    "MathlibExt/Algebra/Group.lean",
    "DomainsTest/Biology/X.lean",
]
# The suites of scripts/test_scripts.sh that ATLAS_TOOL_TESTS=skip leaves out, and those that always run.
TOOL_TESTS = [
    "scripts/checks test_audit_parallel.py",
    "scripts/checks test_public_references.py",
    "scripts/checks test_public_reference_workflow.py",
    "scripts/checks test_bump_cache_workflow.py",
    "scripts/checks test_heavy_modules.py",
    "scripts/landing test_close_landed.py",
    "scripts/graph test_graph_folder.py",
    "scripts/graph test_fragments.py",
    "scripts/graph test_control_board.py",
    "scripts/graph test_graph_sync_lag.py",
    "scripts/checks test_check_quoted_passages.py",
    "scripts/checks test_website_workflow.py",
    "scripts/bump/test_pinned_bump.py",
    "scripts/bump/test_bump_branch.py",
]
ALWAYS = [
    "scripts/landing test_merge_queue_checks.py",
    "scripts test_ci_scope.py",
    "scripts/checks test_ci_build_trims.py",
    "scripts/graph test_picker.py",
    "scripts/landing test_preflight.py",
    "scripts/landing test_merge_areas.py",
    "scripts/landing test_merge_tasks.py",
    "scripts/checks test_docs.py",
]
# A suite's line in test_scripts.sh: a unittest discovery in a folder, or a script it runs.
SUITE = re.compile(r'\s*(?:PYTHONPATH=\S+\s+)?python3 (?:-m unittest discover\s+-s "\$REPO_ROOT/([\w/]+)" '
                   r'-p \'?([\w*.]+)\'?( -v)?|"\$REPO_ROOT/([\w/.]+)")')
TOOL_TESTS_ENV = ("${{ (github.event_name == 'pull_request' && steps.scope.outputs.tool_tests == 'false') "
                  "&& 'skip' || 'run' }}")


class NeedsBuildTests(unittest.TestCase):
    def test_graph_data_and_documentation_need_no_build(self):
        for path in SKIPPED:
            with self.subTest(path=path):
                self.assertFalse(ci_scope.needs_build([path]))
        self.assertFalse(ci_scope.needs_build(SKIPPED))

    def test_any_other_path_needs_the_build(self):
        for path in BUILT:
            with self.subTest(path=path):
                self.assertTrue(ci_scope.needs_build([path]))
                self.assertTrue(ci_scope.needs_build(SKIPPED + [path]))

    def test_no_path_needs_the_build(self):
        self.assertTrue(ci_scope.needs_build([]))
        self.assertTrue(ci_scope.needs_tool_tests([]))

    def test_the_tool_tests_skip_lean_graph_data_and_documentation(self):
        for path in SKIPPED + LEAN:
            with self.subTest(path=path):
                self.assertFalse(ci_scope.needs_tool_tests([path]))
        self.assertFalse(ci_scope.needs_tool_tests(SKIPPED + LEAN))
        self.assertTrue(ci_scope.needs_build(LEAN[:1]))
        for path in [p for p in BUILT if p not in LEAN]:
            with self.subTest(path=path):
                self.assertTrue(ci_scope.needs_tool_tests(SKIPPED + LEAN + [path]))
        # Lean files outside the libraries: one in docs/, v1, the scripts' own Lean.
        for path in ("docs/Example.lean", "v1/Atlas.lean", "scripts/checks/check_axioms.lean",
                     "MathlibExt.lean"):
            with self.subTest(path=path):
                self.assertTrue(ci_scope.needs_tool_tests([path]))

    def test_autoform_needs_no_build_but_the_tool_tests_and_the_site_tests(self):
        # scripts/graph imports autoform (cards.site_hook asks autoform_cli.moved), so a change to its tree runs the
        # tool tests that import it.
        for path in ENGINE:
            with self.subTest(path=path):
                self.assertFalse(ci_scope.needs_build([path]))
                self.assertTrue(ci_scope.needs_tool_tests([path]))
                self.assertTrue(ci_scope.needs_site_tests([path]))
                self.assertFalse(ci_scope.documentation(path))
        self.assertFalse(ci_scope.needs_build(SKIPPED + ENGINE))
        self.assertTrue(ci_scope.needs_tool_tests(SKIPPED + LEAN + ENGINE))
        # A change of documentation alone still skips them.
        self.assertFalse(ci_scope.needs_tool_tests(["docs/a.md", "README.md"]))

    def test_autoform_tests_run_on_its_tree_and_workflow_only(self):
        self.assertTrue(ci_scope.needs_autoform_tests([]))
        for path in ENGINE + list(ci_scope.ENGINE_TEST_INPUTS):
            with self.subTest(path=path):
                self.assertTrue(ci_scope.needs_autoform_tests([path]))
                self.assertTrue(ci_scope.needs_autoform_tests(SKIPPED + BUILT + [path]))
        for path in SKIPPED + BUILT + LEAN:
            if path in ci_scope.ENGINE_TEST_INPUTS:
                continue  # ci.yml, whose `repository integrity` runs them, and the docs pages autoform's help names
            with self.subTest(path=path):
                self.assertFalse(ci_scope.needs_autoform_tests([path]))

    def test_paths_are_read_whole_between_nul_bytes(self):
        with tempfile.TemporaryDirectory() as temp:
            listing = Path(temp) / "paths"

            def decide(*paths: bytes) -> str:
                listing.write_bytes(b"".join(path + b"\0" for path in paths))
                result = subprocess.run([sys.executable, "-I", str(ROOT / "scripts/ci_scope.py"), str(listing)],
                                        capture_output=True, text=True, check=True)
                return result.stdout

            self.assertEqual(decide(b"docs/a\nMathlibExt/B.lean.md", b"graph/\xff.md"),
                             "build=false\ntool_tests=false\nsite_tests=true\nautoform_tests=false\n")
            self.assertEqual(decide(b"docs/a.md", b"MathlibExt/B.lean"),
                             "build=true\ntool_tests=false\nsite_tests=false\nautoform_tests=false\n")
            self.assertEqual(decide(b"docs/a.md", b"scripts/x.py"),
                             "build=true\ntool_tests=true\nsite_tests=true\nautoform_tests=false\n")
            self.assertEqual(decide(), "build=true\ntool_tests=true\nsite_tests=true\nautoform_tests=true\n")
            # A pull request that only moves pages: its roadmap files, its annotations and its fragment of the move
            # ledger are graph data, which the site-script tests read and the build and the tool tests do not.
            self.assertEqual(decide(b"graph/roadmap/Algebra/old.md", b"graph/roadmap/Algebra/groups/old.md",
                                    b"graph/links/a1/af_a1a1a1a1a1a1a1a1a1a1a1a1.json",
                                    b"scripts/card-moves.d/20261126T000000Z-moved-pages.jsonl"),
                             "build=false\ntool_tests=false\nsite_tests=true\nautoform_tests=false\n")
            # Anything else below the folder of fragments is no fragment: nested, or not a .jsonl file.
            for other in (b"scripts/card-moves.d/nested/20261126T000000Z-moved-pages.jsonl",
                          b"scripts/card-moves.d/20261126T000000Z-moved-pages.json"):
                self.assertEqual(decide(b"graph/roadmap/Algebra/old.md", other),
                                 "build=true\ntool_tests=true\nsite_tests=true\nautoform_tests=false\n")
            self.assertEqual(decide(b"autoform/autoform_cli/graph.py", b"docs/a.md"),
                             "build=false\ntool_tests=true\nsite_tests=true\nautoform_tests=true\n")
            result = subprocess.run([sys.executable, "-I", str(ROOT / "scripts/ci_scope.py")],
                                    capture_output=True, text=True)
            self.assertEqual((result.returncode, result.stdout), (2, ""))


def job_lines(name: str, workflow: str = "ci.yml") -> list[str]:
    """The lines of job `name` in `workflow`."""
    lines = (ROOT / ".github/workflows" / workflow).read_text(encoding="utf-8").splitlines()
    start = lines.index(f"  {name}:")
    end = next((i for i in range(start + 1, len(lines)) if re.match(r"  \S", lines[i])), len(lines))
    job = lines[start:end]  # up to the next job, or the comment above it
    while job and not job[-1].strip():
        job.pop()
    return job


def decide_step(name: str = "changes", step_name: str = "Decide", workflow: str = "ci.yml") -> str:
    """The shell of the step that runs scripts/ci_scope.py in job `name` of `workflow`."""
    job = job_lines(name, workflow)
    step = job.index(f"      - name: {step_name}")
    run = next(i for i in range(step, len(job)) if job[i] == "        run: |")
    body = []
    for line in job[run + 1:]:
        if line.strip() and not line.startswith(" " * 10):
            break
        body.append(line)
    while body and not body[-1].strip():
        body.pop()
    return textwrap.dedent("\n".join(body))


def suites_of_test_scripts() -> tuple[str, str, list[str], list[str]]:
    """scripts/test_scripts.sh's text, its block that ATLAS_TOOL_TESTS=skip leaves out, and the suites outside that
    block and in it."""
    text = (ROOT / "scripts/test_scripts.sh").read_text(encoding="utf-8")
    gated = text.split('\nif [[ "$tool_tests" == run ]]; then\n', 1)[1].split("\nelse\n", 1)[0]

    def suites(block: str) -> list[str]:
        joined = block.replace("\\\n", " ")
        return [f"{m[1]} {m[2]}" if m[1] else m[4] for m in re.finditer(r"(?m)^" + SUITE.pattern, joined)]
    return text, gated, suites(text.replace(gated, "")), suites(gated)


class NeedsSiteTestsTests(unittest.TestCase):
    def test_lean_and_documentation_skip_the_site_tests(self):
        for path in LEAN + ["README.md", "docs/graph/rules.md", ".agents/skills/atlas-graph-pr/SKILL.md"]:
            with self.subTest(path=path):
                self.assertFalse(ci_scope.needs_site_tests([path]))
        self.assertTrue(ci_scope.needs_site_tests([]))

    def test_what_the_site_tests_read_runs_them(self):
        for path in sorted(ci_scope.SITE_TEST_READS) + [p for p in SKIPPED if ci_scope.graph(p)] + [
                p for p in BUILT if p not in LEAN]:
            with self.subTest(path=path):
                self.assertTrue(ci_scope.needs_site_tests(LEAN + [path]))

    def test_the_lean_modules_read_are_those_the_taxonomy_test_indexes(self):
        text = (ROOT / "scripts/graph/test_blueprint_taxonomy.py").read_text(encoding="utf-8")
        test = text.split("def test_extracted_declarations_are_published_in_their_source_field", 1)[1]
        cases = test.split("cases = {", 1)[1].split("}", 1)[0]
        modules = set(re.findall(r'"([A-Za-z]+/[\w/]+)": "', cases))
        # A module's file is under its library's folder: library/<name>, or library/tests/<name> for a test library.
        files = {("library/tests/" if module.split("/")[0].endswith("Test") else "library/") + module + ".lean"
                 for module in modules}
        self.assertEqual(len(files), 4)
        self.assertEqual(files, {p for p in ci_scope.SITE_TEST_READS if p.endswith(".lean")})
        self.assertTrue(all(ci_scope.library_source(p) for p in files))


class WorkflowTests(unittest.TestCase):
    def test_the_job_checks_out_the_merge_and_runs_the_script_on_pull_requests_only(self):
        text = (ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8")
        job = text.split("\n  changes:\n", 1)[1].split("\n\n  # ", 1)[0]
        self.assertIn("      build: ${{ steps.decide.outputs.build }}\n", job)
        self.assertIn("          fetch-depth: 2\n          sparse-checkout: /scripts/ci_scope.py\n", job)
        # The checkout, the notice of the merge commit tested and the decision.
        self.assertEqual(job.count("        if: github.event_name == 'pull_request'\n"), 3)

    def test_build_needs_changes_which_only_pull_requests_run(self):
        text = (ROOT / ".github/workflows/ci.yml").read_text(encoding="utf-8")
        build = text.split("\n  build:\n", 1)[1].split("\n    steps:\n", 1)[0] + "\n"
        changes = text.split("\n  changes:\n", 1)[1].split("\n    steps:\n", 1)[0] + "\n"
        self.assertIn("    needs: changes\n    if: ${{ !cancelled() && github.event_name != 'pull_request' && "
                      "(github.event_name != 'pull_request' || needs.changes.outputs.build != 'false') }}\n", build)
        self.assertIn("    if: github.event_name == 'pull_request' && github.event_name != 'pull_request'\n", changes)

    def test_repository_integrity_skips_the_tool_tests_on_pull_requests_only(self):
        job = "\n".join(job_lines("preflight")) + "\n"
        self.assertIn("          fetch-depth: ${{ github.event_name == 'pull_request' && 2 || 1 }}\n", job)
        self.assertIn("      - name: Decide which tests to run\n        id: scope\n"
                      "        if: github.event_name == 'pull_request'\n        continue-on-error: true\n", job)
        self.assertIn("      - name: Run deterministic repository checks\n        env:\n"
                      f"          ATLAS_TOOL_TESTS: {TOOL_TESTS_ENV}\n        run: scripts/check.sh preflight\n", job)
        self.assertEqual(job.count("ATLAS_TOOL_TESTS"), 1)
        self.assertEqual(decide_step("preflight", "Decide which tests to run"), decide_step())

    def test_repository_integrity_runs_the_autoform_tests_unless_a_pull_request_leaves_them_out(self):
        # A required check runs them, so that a change that breaks them cannot land green: every step after the
        # repository checks is autoform's, only a pull request's `autoform_tests=false` skips it, and none goes on
        # past its own failure.
        job = "\n".join(job_lines("preflight")) + "\n"
        after = job.split("        run: scripts/check.sh preflight\n", 1)[1]
        steps = after.split("      - ")[1:]
        self.assertGreaterEqual(len(steps), 4)
        for step in steps:
            with self.subTest(step=step.splitlines()[0]):
                self.assertIn("        if: steps.scope.outputs.autoform_tests != 'false'\n", step)
                self.assertNotIn("continue-on-error", step)
        for command in ("uv sync --locked --extra dev", "uv run --frozen ruff check autoform_cli tests",
                        "uv run --frozen pytest -q -n auto"):
            self.assertIn(f"        run: {command}\n", after)
        self.assertFalse((ROOT / ".github/workflows/autoform.yml").exists())  # no second, optional job runs them

    def test_the_tool_tests_are_exactly_these_suites(self):
        text, gated, always, tool_tests = suites_of_test_scripts()
        self.assertEqual(tool_tests, TOOL_TESTS)
        # These must run outside the block; a suite in neither list runs too, until it is shown to read only
        # scripts, workflows and the pins and is moved into the block.
        self.assertEqual([name for name in ALWAYS if name not in always], [])
        # And nothing outside the block depends on the variable: no `else` branch or second gate holds a suite.
        self.assertEqual((text.count("tool_tests"), text.count("ATLAS_TOOL_TESTS")), (4, 4))
        self.assertTrue(text.endswith('\nelse\n  echo "skipped [scripts]: the tool tests (ATLAS_TOOL_TESTS=skip)."\nfi\n\n'
                                      'echo "ok [scripts]: repository policy regression tests passed."\n'))
        # The skipped block holds those suites and nothing else: another command there would be skipped unseen.
        lines = [line for line in gated.replace("\\\n", " ").splitlines() if line.strip()]
        self.assertEqual([line for line in lines if not SUITE.fullmatch(line)], [])
        self.assertIn('tool_tests="${ATLAS_TOOL_TESTS-run}"\ncase "$tool_tests" in\n  run|skip) ;;\n', text)
        for value in ("", "yes", "Skip"):
            with self.subTest(value=value):
                result = subprocess.run(["bash", str(ROOT / "scripts/test_scripts.sh")], capture_output=True, text=True,
                                        env=dict(os.environ, ATLAS_TOOL_TESTS=value))
                self.assertEqual(result.returncode, 2)
                self.assertIn("ATLAS_TOOL_TESTS must be run or skip", result.stderr)

    def test_a_change_to_the_docs_alone_runs_the_docs_checks(self):
        # Such a pull request skips the tool tests, so the docs' own checks (scripts/checks/test_docs.py) run outside
        # them: a doc naming a data file the cutover retired fails that pull request's preflight.
        self.assertFalse(ci_scope.needs_tool_tests(["docs/contributing/sources.md"]))
        _, _, always, tool_tests = suites_of_test_scripts()
        self.assertIn("scripts/checks test_docs.py", always)
        self.assertNotIn("scripts/checks test_docs.py", tool_tests)

    def test_every_landing_test_is_one_of_these_suites(self):
        # test_scripts.sh names each suite, and its suites are exactly these (above): a test file added to
        # scripts/landing/, beside the merge queue's tools, without its line there would never run.
        landing = sorted(f"scripts/landing {path.name}" for path in (ROOT / "scripts/landing").glob("test_*.py"))
        self.assertTrue(landing)  # the folder still holds them
        self.assertEqual([name for name in landing if name not in TOOL_TESTS + ALWAYS], [])

    def test_the_decide_step_on_a_merge_commit(self):
        script = decide_step()
        self.assertIn("git show HEAD^1:scripts/ci_scope.py -- ", script)
        with tempfile.TemporaryDirectory() as temp:
            repo = Path(temp) / "repo"
            env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
            env.update(GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
                       GIT_COMMITTER_EMAIL="t@t", GIT_CONFIG_NOSYSTEM="1", HOME=temp)

            def git(*args: str) -> str:
                return subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True,
                                      check=True, env=env).stdout.strip()

            def write(path: str, text: str) -> None:
                (repo / path).parent.mkdir(parents=True, exist_ok=True)
                (repo / path).write_text(text, encoding="utf-8")

            repo.mkdir()
            git("init", "-q", "-b", "main")
            write("scripts/ci_scope.py", (ROOT / "scripts/ci_scope.py").read_text(encoding="utf-8"))
            write("graph/roadmap/A.md", "a\n")
            write("MathlibExt/A.lean", "def a : Nat := 1\n")
            git("add", "-A")
            git("commit", "-qm", "base")

            def decide(changes: dict[str, str]) -> str:
                git("checkout", "-q", "-B", "topic", "main")
                for path, text in changes.items():
                    write(path, text)
                git("add", "-A")
                git("commit", "-qm", "change")
                # GitHub's merge commit for a pull request: the base first, then the head.
                git("checkout", "-q", "--detach", "main")
                git("merge", "-q", "--no-ff", "--no-edit", "topic")
                runner = Path(temp) / "runner"
                runner.mkdir(exist_ok=True)
                output = runner / "output"
                output.write_text("", encoding="utf-8")
                subprocess.run(["bash", "-c", script], cwd=repo, check=True, capture_output=True,
                               env=dict(env, RUNNER_TEMP=str(runner), GITHUB_OUTPUT=str(output)))
                git("checkout", "-q", "main")
                return output.read_text(encoding="utf-8")

            self.assertEqual(decide({"graph/roadmap/A.md": "b\n", "HEAD": "x\n", "docs/B.md": "c\n"}),
                             # A file named HEAD is a path like any other.
                             "build=true\ntool_tests=true\nsite_tests=true\nautoform_tests=false\n")
            self.assertEqual(decide({"graph/roadmap/A.md": "c\n", "docs/C.md": "d\n"}),
                             "build=false\ntool_tests=false\nsite_tests=true\nautoform_tests=false\n")
            self.assertEqual(decide({"graph/roadmap/A.md": "d\n", "MathlibExt/A.lean": "def a : Nat := 2\n"}),
                             "build=true\ntool_tests=false\nsite_tests=true\nautoform_tests=false\n")
            self.assertEqual(decide({"MathlibExt/A.lean": "def a : Nat := 3\n", "docs/D.md": "e\n"}),
                             "build=true\ntool_tests=false\nsite_tests=false\nautoform_tests=false\n")

    def test_a_change_cannot_skip_its_own_tests_by_rewriting_the_script(self):
        # In the three steps that run it, the base's copy decides: a change that makes it, or a module it imports,
        # answer `false` to everything gets every test. On a base with no copy, or one that fails, even once it has
        # answered, so does any change.
        steps = [(decide_step(), ""), (decide_step("preflight", "Decide which tests to run"), ""),
                 (decide_step("graph", "Decide whether to run the slow graph script tests"), "run=true\n")]
        real = (ROOT / "scripts/ci_scope.py").read_text(encoding="utf-8")
        nothing = "print('build=false\\ntool_tests=false\\nsite_tests=false\\nautoform_tests=false')\n"
        rewrite = {"scripts/ci_scope.py": nothing, "__future__.py": nothing + "raise SystemExit\n", "autoform/a.py": ""}
        for name, base, change, answer in (
                ("the script", real, rewrite, "build=true\ntool_tests=true\nsite_tests=true\nautoform_tests=true\n"),
                ("no script", None, rewrite, ""), ("no script", None, {"docs/A.md": "a\n"}, ""),
                ("one that fails", nothing + "raise SystemExit(1)\n", {"docs/A.md": "a\n"}, "")):
            with self.subTest(base=name, change=list(change)), tempfile.TemporaryDirectory() as temp:
                repo, output = Path(temp) / "repo", Path(temp) / "output"
                env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
                env.update(GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
                           GIT_COMMITTER_EMAIL="t@t", GIT_CONFIG_NOSYSTEM="1", HOME=temp, RUNNER_TEMP=temp,
                           GITHUB_OUTPUT=str(output))

                def git(*args: str) -> str:
                    return subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True,
                                          check=True, env=env).stdout.strip()

                def commit(files: dict[str, str]) -> None:
                    for path, text in files.items():
                        (repo / path).parent.mkdir(parents=True, exist_ok=True)
                        (repo / path).write_text(text, encoding="utf-8")
                    git("add", "-A")
                    git("commit", "-q", "--allow-empty", "-m", "files")

                repo.mkdir()
                git("init", "-q", "-b", "main")
                commit({"scripts/ci_scope.py": base} if base else {})
                env["BASE"] = git("rev-parse", "HEAD")
                git("checkout", "-q", "-b", "topic")
                commit(change)
                git("checkout", "-q", "main")
                git("merge", "-q", "--no-ff", "--no-edit", "topic")
                for script, run in steps:
                    if run:  # the graph job asks about a whole push, whose base is not its last commit's parent
                        commit({})
                    output.write_text("", encoding="utf-8")
                    subprocess.run(["bash", "-c", script], cwd=repo, check=True, capture_output=True, env=env)
                    self.assertEqual(output.read_text(encoding="utf-8"), answer + run)

    def test_the_jobs_that_test_the_merge_commit_name_it_in_a_notice(self):
        # `changes` and `build`, whose logs say which merge each tested, both say it in a notice too, with one step
        # right after their checkout, on a pull request only, which can neither fail the job nor hold it.
        name = "Annotate the merge commit tested"
        texts = []
        for job in ("changes", "build"):
            lines = job_lines(job)
            starts = [i for i, line in enumerate(lines) if line.startswith("      - ")]
            self.assertEqual(lines[starts[1]], f"      - name: {name}", job)
            self.assertEqual(lines[starts[1]:starts[1] + 5], [
                f"      - name: {name}", "        if: github.event_name == 'pull_request'",
                "        continue-on-error: true", "        timeout-minutes: 1", "        run: |"], job)
            # The step, with the comment above it, up to the next step's comment or the next step.
            end = next(i for i in range(starts[1], len(lines)) if not lines[i].strip())
            begin = max(i for i in range(starts[0], starts[1]) if not lines[i].strip()) + 1
            texts.append(lines[begin:end])
        self.assertEqual(texts[0], texts[1])
        script = decide_step("build", name)
        self.assertEqual(decide_step("changes", name), script)
        self.assertNotIn("${{", script)
        with tempfile.TemporaryDirectory() as temp:
            env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
            env.update(GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
                       GIT_COMMITTER_EMAIL="t@t", GIT_CONFIG_NOSYSTEM="1", HOME=temp,
                       GIT_CEILING_DIRECTORIES=temp)
            repo = Path(temp) / "repo"

            def git(*args: str, cwd: Path = repo) -> str:
                return subprocess.run(["git", "-C", str(cwd), *args], capture_output=True, text=True,
                                      check=True, env=env).stdout.strip()

            def note(cwd: Path) -> str:
                # As GitHub runs a step with no `shell` of its own.
                result = subprocess.run(["bash", "-e", "-c", script], cwd=cwd, capture_output=True, text=True, env=env)
                self.assertEqual(result.returncode, 0, result.stderr)
                return result.stdout

            repo.mkdir()
            git("init", "-q", "-b", "main")
            git("commit", "-q", "--allow-empty", "-m", "start")
            git("checkout", "-q", "-b", "topic")
            (repo / "HEAD").write_text("a file named like the revision\n", encoding="utf-8")
            git("add", "-A")
            git("commit", "-q", "-m", "head")
            head = git("rev-parse", "HEAD")
            git("checkout", "-q", "main")
            git("commit", "-q", "--allow-empty", "-m", "main moves on")
            base = git("rev-parse", "HEAD")
            # GitHub's merge commit for a pull request: the base first, then the head.
            git("merge", "-q", "--no-ff", "-m", f"Merge {head} into {base}", "topic")
            merge = git("rev-parse", "HEAD")
            named = f"::notice title=atlas-tested-merge::merge={merge} head={head} base={base}\n"
            self.assertEqual(note(repo), named)
            # A checkout one commit deep, as `build`'s, or two, as `changes`'s: Git hides a shallow commit's parents
            # from `git rev-list --parents`, not from its commit object.
            for depth in ("1", "2"):
                clone = Path(temp) / f"depth-{depth}"
                git("clone", "-q", "--depth", depth, f"file://{repo}", str(clone), cwd=Path(temp))
                self.assertEqual(note(clone), named, depth)
            # The parents are the header's: `parent` lines of the message are not.
            tree = git("rev-parse", "HEAD^{tree}")
            forged = git("commit-tree", tree, "-p", base, "-p", head, "-m", f"parent {merge}\nparent {base}")
            git("checkout", "-q", "--detach", forged)
            self.assertEqual(note(repo), f"::notice title=atlas-tested-merge::merge={forged} head={head} base={base}\n")
            # Another HEAD is left unsaid: one parent, three, none, or no repository.
            for commit in (head, git("commit-tree", tree, "-p", base, "-p", head, "-p", merge, "-m", "octopus"),
                           git("commit-tree", tree, "-m", "root")):
                git("checkout", "-q", "--detach", commit)
                self.assertEqual(note(repo), "", commit)
            self.assertEqual(note(Path(temp)), "")


if __name__ == "__main__":
    unittest.main()
