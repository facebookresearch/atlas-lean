#!/usr/bin/env python3
"""Offline tests for scripts/remerge_bookkeeping.py.

    python3 -m unittest discover -s scripts -p test_remerge_bookkeeping.py -v

Each test builds a throwaway repository with a merge base, a pull request's branch and a main branch, holding this
script's own code as main has it, runs the script on it as a user would, and checks the merge it makes, its refusals
and its proof. They need git but no network and no Autoform: the docstring baseline and folder page tests give main a
stand-in scripts/sync_wiki.py, which reads a folder page as the real one does; the script runs main's pinned copy of it
on the merge, so that these tests check how the script drives main's sync, not the sync itself. Some tests run a folder
page through this repository's own sync when Autoform is installed.
"""
from __future__ import annotations

import hashlib
import importlib.util
import io
import json
import os
import py_compile
import shutil
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

sys.dont_write_bytecode = True  # a checkout may track scripts/__pycache__ files, which these imports would rewrite
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_formal_math_sync as fms  # noqa: E402
import remerge_bookkeeping as rb  # noqa: E402

rb.load_scripts()  # as main() does once its own-code check passes

SCRIPTS = Path(__file__).resolve().parent
HEADER = {"schema_version": 2, "upstream": {"repository": fms.UPSTREAM_REPOSITORY, "commit": "0" * 40},
          "lean_toolchain": "leanprover/lean4:v4.0.0", "roots": list(fms.ROOTS)}
UPSTREAM = "a" * 64

# A stand-in for the repository's sync: `declarations --base REV` writes the digest of each docstring of the Lean files
# changed since REV into scripts/wiki-sync.json, and its folder-page helpers list an item after its neighbours.
FAKE_SYNC = '''
import hashlib, json, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
ITEM = re.compile(r"- \\[([^\\]]*)\\]\\(([^()\\s]+)\\)(.*)")
CHILD = re.compile(r"[^./#?%&$\\s]+(?:/README)?\\.md")
PART_HEADING = re.compile(r"^ {0,3}#{2,6}[ \\t]+\\[(.*)\\]\\((part-\\d+/README\\.md)\\)$")
HEADING = re.compile(r" {0,3}#{2,6}(?:[ \\t]|$)")


def destination(page):
    if CHILD.fullmatch(page):
        return "child"
    return "part" if re.fullmatch(r"part-\\d+/" + CHILD.pattern, page) else "elsewhere"


def simple_item(block, code=False):
    return ITEM.fullmatch(block)


def own_page(block):  # as the real one: only a page of the folder itself, never one of a part's
    match = ITEM.fullmatch(block)
    return match.group(2) if match and destination(match.group(2)) == "child" else None


def read_page(path):
    return path.read_text(), "\\n"


def write_page(path, text, newline):
    path.write_text(text)


def listed_links(readme):
    return [page for line in readme.read_text().split("\\n") if (page := own_page(line))]


def add_to_listing(readme, line, before=(), after=(), section=()):
    if "<!-- not simple -->" in readme.read_text():
        readme.write_text(readme.read_text() + "\\n" + line + "\\n")
        return "appended"
    lines = readme.read_text().split("\\n")
    items = {own_page(row): number for number, row in enumerate(lines) if own_page(row)}
    if "<!-- misplace -->" in lines:  # puts the item first, whatever its neighbours
        at = min(items.values())
        readme.write_text("\\n".join(lines[:at] + [line] + lines[at:]))
        return ""
    # As the real one: after the last listed item of before, else ahead of the first of after, else, where the own
    # list runs over sections, in a section of its own at the end, else at the end of the own list.
    at = next((items[link] + 1 for link in reversed(before) if link in items), None)
    if at is None:
        at = next((items[link] for link in after if link in items), None)
    if at is None:
        sections = {next((n for n in range(number - 1, -1, -1) if HEADING.match(lines[n])), -1)
                    for number in items.values()}
        if section and len(sections) > 1:
            readme.write_text("\\n".join(lines).rstrip("\\n") + f"\\n\\n## {section[0]}\\n\\n{line}\\n")
            return ""
        at = max(items.values(), default=len(lines) - 1) + 1
    readme.write_text("\\n".join(lines[:at] + [line] + lines[at:]))
    return ""


def with_part_lists(readme, text, only=None):
    if only is None:  # the regeneration refreshes only the parts the head adds items to
        return text, ["every part"], []
    if "<!-- unrefreshed -->" in text:
        return text, sorted(only), []
    if "<!-- replaced -->" in text:
        return text.replace("- [Old](part-2/old.md)\\n", ""), [], ["- [Old](part-2/old.md)"]
    lines, out, current = text.split("\\n"), [], None
    for row in lines:  # each named part's copy becomes the part's own items, the others stay
        heading = PART_HEADING.match(row)
        if heading or HEADING.match(row):
            current = heading.group(2) if heading else None
            out.append(row)
            if current in only:
                folder = current.split("/")[0]
                entries = [ITEM.fullmatch(line) for line in (readme.parent / current).read_text().split("\\n")]
                out += [""] + [f"- [{m.group(1)}]({folder}/{m.group(2)}){m.group(3)}" for m in entries if m] + [""]
            continue
        if current in only and (ITEM.fullmatch(row) or not row.strip()):
            continue
        out.append(row)
    copied = "\\n".join(out)
    if not copied.endswith("\\n"):
        copied += "\\n"
    return copied, [], []


def main():
    assert sys.argv[1:3] == ["declarations", "--base"], sys.argv
    changed = subprocess.run(["git", "-C", str(ROOT), "diff", "--name-only", sys.argv[3], "--", "*.lean"],
                             capture_output=True, text=True, check=True).stdout.split()
    state_path = ROOT / "scripts" / "wiki-sync.json"
    state = json.loads(state_path.read_text())["docstrings"]
    for path in changed:
        for doc, name in re.findall(r"/-- (.*?) -/\\ntheorem (\\w+)", (ROOT / path).read_text()):
            state[name] = hashlib.sha256(doc.encode()).hexdigest()[:16]
    if (ROOT / "probe-the-child").exists():  # what this child sees, for the environment test
        import os
        sys.path.insert(0, str(Path(__file__).resolve().parent))  # as the checker does for its own imports
        try:
            import remerge_probe  # only the merge has it
            imported = "imported"
        except ImportError:
            imported = "refused"
        helper = subprocess.run(["git", "-C", str(ROOT), "config", "--get", "credential.helper"], capture_output=True,
                                text=True).stdout.strip()
        state["~probe"] = json.dumps({"variables": sorted(os.environ), "home": os.environ.get("HOME"),
                                      "import": imported, "helper": helper})
    state_path.write_text(json.dumps({"docstrings": dict(sorted(state.items()))}, indent=0) + "\\n")


if __name__ == "__main__":
    main()
'''


def lean(name: str, lines: int = 24, change: dict[int, str] | None = None) -> str:
    """A Lean file of numbered lines, some of them changed, so that two sides can edit it apart."""
    body = [f"theorem {name}_{i} : {i} = {i} := rfl" for i in range(lines)]
    for number, text in (change or {}).items():
        body[number] = text
    return fms.META + "\n" + "\n".join(body) + "\n"


def digest(doc: str) -> str:
    return hashlib.sha256(doc.encode()).hexdigest()[:16]


class Fixture:
    """A throwaway repository: commits on `main`, a pull request's branch `pr` from the same base."""

    def __init__(self, root: Path) -> None:
        self.root = root
        root.mkdir()
        self.git("init", "-q", "-b", "main")
        (root / "scripts").mkdir()
        # main's copy of the code the script itself runs (rb.own_code), as it must be where it runs from.
        for name in ("check_formal_math_sync.py", "check_copyright.py", "graph_files.py", "remerge_bookkeeping.py",
                     "bump/bump_branch.py"):
            (root / "scripts" / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(SCRIPTS / name, root / "scripts" / name)

    def git(self, *args: str) -> str:
        return subprocess.run(["git", "-C", str(self.root), *args], capture_output=True, text=True,
                              check=True).stdout.strip()

    def write(self, path: str, text: str) -> None:
        (self.root / path).parent.mkdir(parents=True, exist_ok=True)
        (self.root / path).write_text(text)

    def commit(self, message: str) -> str:
        self.git("add", "-A")
        self.git("commit", "-q", "-m", message)
        return self.git("rev-parse", "HEAD")

    def checkout(self, branch: str, new: bool = False) -> None:
        self.git("checkout", "-q", *(["-b"] if new else []), branch)

    def ledger(self, rows: list[dict], modules: set[str] = frozenset()) -> None:
        """Write the whole ledger: these rows, those in *modules* in their module files, the others in shards."""
        directory = self.root / fms.shard_directory(Path(fms.MANIFEST))
        if directory.exists():
            shutil.rmtree(directory)
        manifest = {**HEADER, "rows": sorted(rows, key=lambda row: row["path"])}
        for path, text in fms.manifest_documents(Path(fms.MANIFEST), manifest, set(modules)).items():
            self.write(path.as_posix(), text)

    def lean(self, path: str, text: str) -> dict:
        """Write a Lean file and return its diverged row."""
        self.write(path, text)
        return self.row(path, "base change.")

    def row(self, path: str, rationale: str) -> dict:
        return {"path": path, "disposition": "diverged", "rationale": rationale, "backport": "pending",
                "upstream_sha256": UPSTREAM,
                "published_sha256": hashlib.sha256((self.root / path).read_bytes()).hexdigest()}

    def record(self, path: str, rationale: str, backport: str = "pending") -> None:
        """Record a divergence with the checker's own command, as a pull request does."""
        subprocess.run([sys.executable, "scripts/check_formal_math_sync.py", "--record-divergence", path,
                        "--rationale", rationale, "--backport", backport], cwd=self.root, check=True,
                       capture_output=True, env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})

    def merge_resolving_ours(self, other: str, message: str) -> None:
        """Merge *other* into the current branch, taking the current branch's side of every conflict."""
        done = subprocess.run(["git", "-C", str(self.root), "merge", "-q", "--no-ff", "-m", message, other],
                              capture_output=True, text=True, check=False)
        if done.returncode:
            self.git("checkout", "--ours", "--", ".")
            self.git("add", "-A")
            self.git("commit", "-q", "--no-edit")

    def blob(self, revision: str, path: str) -> str:
        return self.git("show", f"{revision}:{path}")


class RemergeTests(unittest.TestCase):
    def setUp(self) -> None:
        self.temp = Path(tempfile.mkdtemp(prefix="remerge-test-"))
        self.addCleanup(shutil.rmtree, self.temp, True)
        home = self.temp / "home"
        home.mkdir()
        environment = mock.patch.dict(os.environ, {
            "HOME": str(home), "GIT_CONFIG_NOSYSTEM": "1", "GIT_AUTHOR_NAME": "Test Author",
            "GIT_AUTHOR_EMAIL": "author@example.com", "GIT_COMMITTER_NAME": "Test Author",
            "GIT_COMMITTER_EMAIL": "author@example.com", "PYTHONDONTWRITEBYTECODE": "1"})
        environment.start()
        self.addCleanup(environment.stop)
        for name in [key for key in os.environ if key.startswith("GITHUB_")]:
            del os.environ[name]  # a local run, even under CI: patch.dict restores them
        # Autoform's own checks are not part of these tests, installed or not.
        patcher = mock.patch.object(rb, "autoform_command", return_value=None)
        patcher.start()
        self.addCleanup(patcher.stop)
        self.repo = Fixture(self.temp / "repo")

    def run_script(self, *extra: str, repo: Fixture | None = None) -> tuple[int, dict]:
        """Run the script's command line on the fixture, as a user would, and read its proof."""
        proof = self.temp / "proof.json"
        root = (repo or self.repo).root
        # Run as from the fixture's own checkout, whose scripts/ holds main's copy of this script's code.
        with redirect_stdout(io.StringIO()), mock.patch.object(rb, "HERE", root / "scripts"):
            status = rb.main(["--root", str(root), "--head", "pr", "--main", "main", "--proof", str(proof),
                              "--workdir", str(self.temp), *extra])
        return status, json.loads(proof.read_text())

    def assert_untouched(self) -> None:
        """The user's checkout is as it was: no change, no worktree left behind."""
        self.assertEqual(self.repo.git("status", "--porcelain"), "")
        self.assertEqual(len(self.repo.git("worktree", "list").splitlines()), 1)

    def base_ledger(self, names: list[str], modules: set[str] = frozenset()) -> list[dict]:
        rows = [self.repo.lean(f"MathlibExt/Algebra/{name}.lean", lean(name)) for name in names]
        self.repo.ledger(rows, {f"MathlibExt/Algebra/{name}.lean" for name in modules})
        return rows

    def assert_proof(self, report: dict) -> None:
        proof = report["proof"]
        self.assertTrue(proof["ok"], proof)
        self.assertTrue(proof["identical_outside_resolved_files"])
        self.assertLessEqual({entry["path"] for entry in proof["differences_from_merge_tree"]},
                             set(report["resolved_files"]))
        self.assertEqual(proof["conflict_markers_left"], [])
        checker = next(entry for entry in report["checks"] if entry["name"] == "formal-math sync manifest")
        self.assertEqual(checker["status"], "passed", checker.get("output"))

    def test_a_clean_merge_is_left_alone(self) -> None:
        self.base_ledger(["A1", "A2"])
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write("MathlibExt/Algebra/New.lean", lean("New"))
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write("MathlibExt/Algebra/Other.lean", lean("Other"))
        self.repo.commit("main")
        status, report = self.run_script("--commit")
        self.assertEqual(status, rb.EXIT_CLEAN)
        self.assertEqual(report["status"], "no-conflict")
        self.assertNotIn("conflicts", report)
        self.assertEqual(self.repo.git("branch", "--list", "remerge/*"), "")
        self.assert_untouched()

    def test_a_shard_conflict_merges_rows_and_moves_the_heads_row_to_its_module_file(self) -> None:
        rows = self.base_ledger(["A1", "A2", "A3", "A4"])
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        # An older pull request edits its row in place, in the legacy shard.
        self.repo.write("MathlibExt/Algebra/A2.lean", lean("A2", change={3: "theorem pr : 1 = 1 := rfl"}))
        rows[1] = self.repo.row("MathlibExt/Algebra/A2.lean", "base change. Also: the head's change")
        self.repo.ledger(rows)
        head = self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write("MathlibExt/Algebra/A3.lean", lean("A3", change={3: "theorem main : 2 = 2 := rfl"}))
        self.repo.record("MathlibExt/Algebra/A3.lean", "base change. Also: main's change")
        main = self.repo.commit("main")
        status, report = self.run_script("--commit", "--branch", "remerge/pr")
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assertEqual([entry["path"] for entry in report["conflicts"]],
                         ["provenance/formal-math-sync.d/MathlibExt/Algebra.json"])
        provenance = report["resolutions"]["provenance"]
        self.assertEqual(provenance["moved_to_module_files"], ["MathlibExt/Algebra/A2.lean"])
        self.assertEqual(provenance["rows_from_head"], ["MathlibExt/Algebra/A2.lean"])
        self.assertEqual(provenance["rerecorded"], [])
        self.assert_proof(report)
        self.assertEqual(report["proof"]["ledger"]["rows"], {"head": 4, "main": 4, "result": 4})
        self.assertEqual(report["proof"]["ledger"]["dropped"], [])
        # The merge commit: on the branch, with the head and main as parents, by the environment's identity.
        commit = report["commit"]
        self.assertEqual(self.repo.git("rev-parse", "remerge/pr"), commit)
        self.assertEqual(self.repo.git("log", "-1", "--format=%P", commit).split(), [head, main])
        self.assertEqual(self.repo.git("log", "-1", "--format=%an <%ae>|%cn", commit),
                         "Test Author <author@example.com>|Test Author")
        self.assertEqual(self.repo.git("rev-parse", f"{commit}^{{tree}}"), report["result_tree"])
        shard = json.loads(self.repo.blob(commit, "provenance/formal-math-sync.d/MathlibExt/Algebra.json"))
        self.assertEqual([row["path"] for row in shard["rows"]], ["MathlibExt/Algebra/A1.lean",
                                                                  "MathlibExt/Algebra/A4.lean"])
        moved = json.loads(self.repo.blob(commit, "provenance/formal-math-sync.d/MathlibExt/Algebra/A2.lean.json"))
        self.assertEqual(moved["rows"], [rows[1]])
        kept = json.loads(self.repo.blob(commit, "provenance/formal-math-sync.d/MathlibExt/Algebra/A3.lean.json"))
        self.assertEqual(kept["rows"][0]["rationale"], "base change. Also: main's change")
        self.assertTrue(report["commit_message"].startswith("Merge main into pr: resolve bookkeeping conflicts"))
        self.assert_untouched()

    def test_a_row_both_sides_diverged_is_recorded_again_from_the_merged_file(self) -> None:
        self.base_ledger(["X", "Y"], modules={"X"})
        self.repo.commit("base")
        path = "MathlibExt/Algebra/X.lean"
        self.repo.checkout("pr", new=True)
        self.repo.write(path, lean("X", change={2: "theorem head_edit : 1 = 1 := rfl"}))
        self.repo.record(path, "base change. Also: the head's change.")
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write(path, lean("X", change={20: "theorem main_edit : 2 = 2 := rfl"}))
        self.repo.record(path, "base change. Also: main's change.")
        self.repo.commit("main")
        status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assert_proof(report)
        merged = lean("X", change={2: "theorem head_edit : 1 = 1 := rfl", 20: "theorem main_edit : 2 = 2 := rfl"})
        rerecorded = report["proof"]["ledger"]["rerecorded"]
        self.assertEqual(rerecorded, [{"path": path, "published_sha256": hashlib.sha256(merged.encode()).hexdigest(),
                                       "matches_file": True}])
        row = json.loads(rb.Repo(self.repo.root).run("cat-file", "blob", f"{report['result_tree']}:"
                                                     f"provenance/formal-math-sync.d/{path}.json")[1])["rows"][0]
        self.assertEqual(row["rationale"], "base change. Also: main's change. Also: the head's change.")
        self.assertEqual(row["upstream_sha256"], UPSTREAM)
        self.assertNotIn("commit", report)  # a dry run
        self.assert_untouched()

    def both_changed(self, name: str, head: tuple[dict[int, str], str, str], main: tuple[dict[int, str], str, str],
                     extra: dict[str, tuple[str, str, str]] | None = None) -> tuple[int, dict, Fixture]:
        """A repository where both sides record a divergence of X, each with its edit of the file, rationale and
        backport, and each side's version of any *extra* files (by path: base, head, main)."""
        repo = Fixture(self.temp / name)
        if extra:
            repo.write("scripts/sync_wiki.py", FAKE_SYNC)
        path = "MathlibExt/Algebra/X.lean"
        rows = [repo.lean(f"MathlibExt/Algebra/{n}.lean", lean(n)) for n in ("X", "Y")]
        repo.ledger(rows, {path})
        for number, (branch, side) in enumerate((("base", None), ("pr", head), ("main", main))):
            if branch == "pr":
                repo.checkout("pr", new=True)
            elif branch == "main":
                repo.checkout("main")
            if side is not None:
                repo.write(path, lean("X", change=side[0]))
                repo.record(path, side[1], side[2])
            for extra_path, texts in (extra or {}).items():
                repo.write(extra_path, texts[number])
            repo.commit(branch)
        with mock.patch.object(rb, "autoform_available", return_value=True):
            status, report = self.run_script(repo=repo)
        return status, report, repo

    def test_a_row_both_sides_changed_follows_the_bump_branch_rule(self) -> None:
        url, other = "https://example.invalid/backport/1", "https://example.invalid/backport/2"
        head_edit, main_edit = {2: "theorem head_edit : 1 = 1 := rfl"}, {20: "theorem main_edit : 2 = 2 := rfl"}
        # main's backport URL is kept, as a three-way merge of the field keeps it.
        status, report, repo = self.both_changed("url", (head_edit, "base change. Also: h.", "pending"),
                                                 (main_edit, "base change. Also: m.", url))
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assert_proof(report)
        row = json.loads(repo.blob(report["result_tree"],
                                   "provenance/formal-math-sync.d/MathlibExt/Algebra/X.lean.json"))["rows"][0]
        self.assertEqual((row["backport"], row["rationale"]), (url, "base change. Also: m. Also: h."))
        self.assertEqual(report["resolutions"]["provenance"]["merged_by_the_bump_rule"][0]["row"], row)
        refused = {
            "two URLs": ((head_edit, "base change. Also: h.", other), (main_edit, "base change. Also: m.", url),
                         "both sides changed its 'backport'"),
            "both rewrote": ((head_edit, "The head's account.", "pending"),
                             (main_edit, "Main's account.", "pending"), "write one rationale"),
            "same change": ((head_edit, "base change. Also: h.", "pending"),
                            (head_edit, "base change. Also: m.", "pending"), "describe the same change differently"),
        }
        for name, (head, main, why) in refused.items():
            with self.subTest(case=name):
                status, report, repo = self.both_changed(name.replace(" ", "-"), head, main)
                self.assertEqual(status, rb.EXIT_REFUSED, report.get("reason"))
                self.assertIn(why, report["reason"])
                self.assertNotIn("bump", report["reason"])
                self.assertEqual(repo.git("status", "--porcelain"), "")

    def test_the_proof_rejects_a_recorded_row_that_is_not_the_rules(self) -> None:
        rules = rb.bump_rules()
        real = rules.merge_both_changed

        def different(*args):  # the rule's row with a field the checker does not record
            row, whose, problem = real(*args)
            return ({**row, "upstream_commit": "f" * 40} if row else row), whose, problem
        head = ({2: "theorem head_edit : 1 = 1 := rfl"}, "base change. Also: h.", "pending")
        main = ({20: "theorem main_edit : 2 = 2 := rfl"}, "base change. Also: m.", "pending")
        with mock.patch.object(rules, "merge_both_changed", different):
            status, report, _ = self.both_changed("not-the-rule", head, main)
        self.assertEqual(status, rb.EXIT_REFUSED, report.get("reason"))
        self.assertIn("mechanical proof failed", report["reason"])
        self.assertEqual(report["proof"]["ledger"]["unexplained"], ["MathlibExt/Algebra/X.lean"])

    def test_a_row_recorded_again_alongside_a_folder_page_or_the_baseline(self) -> None:
        def baseline(entries: dict[str, str]) -> str:
            return json.dumps({"docstrings": dict(sorted(entries.items()))}, indent=0) + "\n"
        head = ({2: "theorem head_edit : 1 = 1 := rfl"}, "base change. Also: h.", "pending")
        main = ({20: "theorem main_edit : 2 = 2 := rfl"}, "base change. Also: m.", "pending")
        page = "blueprint/roadmap/Algebra/README.md"
        start = "# Algebra\n\n- [A](a.md)\n"
        cases = {
            "folder-page": {page: (start, start + "- [B](b.md)\n", start + "- [C](c.md)\n")},
            "baseline": {rb.WIKI_SYNC: (baseline({"a": "0" * 16}), baseline({"a": "0" * 16, "h": "1" * 16}),
                                        baseline({"a": "0" * 16, "m": "2" * 16}))},
        }
        for name, extra in cases.items():
            with self.subTest(case=name):
                status, report, repo = self.both_changed(name, head, main, extra)
                self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
                self.assert_proof(report)
                self.assertEqual(len(report["proof"]["ledger"]["rerecorded"]), 1)
                self.assertIn("provenance/formal-math-sync.d/MathlibExt/Algebra/X.lean.json", report["resolved_files"])
                self.assertIn(next(iter(extra)), report["resolved_files"])

    def test_several_merge_bases_after_criss_cross_merges(self) -> None:
        rows = self.base_ledger(["A1", "A2", "A3", "A4"])
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write("MathlibExt/Head.lean", lean("Head"))
        self.repo.commit("pr 1")
        self.repo.checkout("main")
        self.repo.write("MathlibExt/Main.lean", lean("Main"))
        self.repo.commit("main 1")
        self.repo.git("merge", "-q", "--no-ff", "-m", "main merges an early head", "pr~0")
        self.repo.checkout("pr")
        self.repo.git("merge", "-q", "--no-ff", "-m", "the head merges main", "main~1")
        self.repo.write("MathlibExt/Algebra/A2.lean", lean("A2", change={3: "theorem pr : 1 = 1 := rfl"}))
        rows[1] = self.repo.row("MathlibExt/Algebra/A2.lean", "base change. Also: the head's change")
        self.repo.ledger(rows)
        self.repo.commit("pr 2")
        self.repo.checkout("main")
        self.repo.write("MathlibExt/Algebra/A3.lean", lean("A3", change={3: "theorem main : 2 = 2 := rfl"}))
        self.repo.record("MathlibExt/Algebra/A3.lean", "base change. Also: main's change")
        self.repo.commit("main 2")
        status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assertEqual(len(report["merge_bases"]), 2)
        self.assert_proof(report)
        self.assertEqual(report["resolutions"]["provenance"]["rows_from_head"], ["MathlibExt/Algebra/A2.lean"])
        self.assertEqual(report["proof"]["ledger"]["rows"], {"head": 4, "main": 4, "result": 4})

    def test_a_row_the_merge_bases_disagree_on_is_refused(self) -> None:
        # Each side changes X's rationale, then each merges the other keeping its own row: the two merge bases hold
        # different rows, the head holds one and main the other. Git would conflict; the script must not pick one.
        rows = self.base_ledger(["A1", "X"], modules={"X"})
        self.repo.commit("base")
        x = "MathlibExt/Algebra/X.lean"
        self.repo.checkout("pr", new=True)
        self.repo.ledger([rows[0], {**rows[1], "rationale": "base change. Also: the head's note"}], {x})
        self.repo.commit("pr 1")
        self.repo.checkout("main")
        self.repo.ledger([rows[0], {**rows[1], "rationale": "base change. Also: main's note"}], {x})
        self.repo.commit("main 1")
        self.repo.merge_resolving_ours("pr", "main merges an early head")
        self.repo.checkout("pr")
        self.repo.merge_resolving_ours("main~1", "the head merges main")
        status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_REFUSED, report.get("reason"))
        self.assertEqual(len(report["merge_bases"]), 2)
        self.assertIn("merge bases disagree", report["reason"])
        self.assert_untouched()

    def test_no_bytecode_is_written_even_where_a_checkout_tracks_it(self) -> None:
        # The repository tracks a compiled check_copyright under scripts/__pycache__ (main did): recording a row again
        # imports it in the worktree, and must not rewrite it, which would be a change outside the resolved files.
        os.environ.pop("PYTHONDONTWRITEBYTECODE", None)
        self.repo.write(f"scripts/__pycache__/check_copyright.{sys.implementation.cache_tag}.pyc", "stale")
        self.base_ledger(["X", "Y"], modules={"X"})
        self.repo.commit("base")
        path = "MathlibExt/Algebra/X.lean"
        self.repo.checkout("pr", new=True)
        self.repo.write(path, lean("X", change={2: "theorem head_edit : 1 = 1 := rfl"}))
        self.repo.record(path, "base change. Also: the head's change.")
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write(path, lean("X", change={20: "theorem main_edit : 2 = 2 := rfl"}))
        self.repo.record(path, "base change. Also: main's change.")
        self.repo.commit("main")
        status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assert_proof(report)
        self.assertEqual(len(report["proof"]["ledger"]["rerecorded"]), 1)
        self.assert_untouched()
        # Nor does running the script write any in the checkout it runs from.
        copy = self.temp / "copy" / "scripts"
        copy.mkdir(parents=True)
        for name in ("remerge_bookkeeping.py", "check_formal_math_sync.py", "check_copyright.py"):
            shutil.copy(SCRIPTS / name, copy / name)
        done = subprocess.run([sys.executable, str(copy / "remerge_bookkeeping.py"), "--help"], capture_output=True,
                              text=True, check=False)
        self.assertEqual(done.returncode, 0, done.stderr)
        self.assertFalse((copy / "__pycache__").exists())

    def test_a_shard_main_emptied_takes_the_heads_edit_in_its_module_file(self) -> None:
        # Four rows, so that Git sees no module file as a rename of the shard (a one-row shard may be).
        rows = self.base_ledger(["A1", "A2", "A3", "A4"])
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write("MathlibExt/Algebra/A1.lean", lean("A1", change={5: "theorem pr : 1 = 1 := rfl"}))
        head_row = self.repo.row("MathlibExt/Algebra/A1.lean", "base change. Also: the head's change")
        self.repo.ledger([head_row, *rows[1:]])
        self.repo.commit("pr")
        self.repo.checkout("main")
        # A conversion on main moves every row of the shard, unchanged, to its module file: the shard goes.
        self.repo.ledger(rows, {row["path"] for row in rows})
        self.repo.commit("main")
        shard = "provenance/formal-math-sync.d/MathlibExt/Algebra.json"
        status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assertEqual([(entry["path"], sorted(entry["stages"])) for entry in report["conflicts"]],
                         [(shard, ["1", "2"])])
        self.assert_proof(report)
        tree = report["result_tree"]
        self.assertEqual(self.repo.git("ls-tree", "--name-only", tree, shard), "")
        module = json.loads(self.repo.blob(tree, "provenance/formal-math-sync.d/MathlibExt/Algebra/A1.lean.json"))
        self.assertEqual(module["rows"], [head_row])
        self.assertIn("provenance/formal-math-sync.d/MathlibExt/Algebra/A1.lean.json", report["resolved_files"])
        self.assertEqual(report["proof"]["ledger"]["rows"]["result"], 4)

    def test_a_small_shard_main_emptied_is_merged_by_rows_whatever_git_calls_a_rename(self) -> None:
        # With two rows, Git reads the shard's deletion and a module file's creation as a rename, and moves the head's
        # edit of the shard into that module file: the merge by rows does not depend on what Git calls a rename.
        rows = self.base_ledger(["A1", "A2"])
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write("MathlibExt/Algebra/A2.lean", lean("A2", change={5: "theorem pr : 1 = 1 := rfl"}))
        head_row = self.repo.row("MathlibExt/Algebra/A2.lean", "base change. Also: the head's change")
        self.repo.ledger([rows[0], head_row])
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.ledger(rows, {row["path"] for row in rows})
        self.repo.commit("main")
        status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assert_proof(report)
        tree = report["result_tree"]
        files = self.repo.git("ls-tree", "-r", "--name-only", tree, "provenance/formal-math-sync.d").split("\n")
        self.assertEqual(files, ["provenance/formal-math-sync.d/MathlibExt/Algebra/A1.lean.json",
                                 "provenance/formal-math-sync.d/MathlibExt/Algebra/A2.lean.json"])
        for row in (rows[0], head_row):
            module = json.loads(self.repo.blob(tree, f"provenance/formal-math-sync.d/{row['path']}.json"))
            self.assertEqual(module["rows"], [row])

    def test_a_row_only_the_head_keeps_is_recorded_again_or_retired_to_match_the_merged_file(self) -> None:
        # Main lost the rows of X and Y (as a merge of a stacked branch can lose them), changed X and deleted Y. The
        # head keeps both rows unchanged: the merge keeps them too, recorded again from the merged X, and Y retired.
        rows = self.base_ledger(["A1", "A2", "A3", "A4", "X", "Y"])
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write("MathlibExt/Algebra/A4.lean", lean("A4", change={3: "theorem pr : 1 = 1 := rfl"}))
        rows[3] = self.repo.row("MathlibExt/Algebra/A4.lean", "base change. Also: the head's change")
        self.repo.ledger(rows)
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write("MathlibExt/Algebra/X.lean", lean("X", change={7: "theorem main : 2 = 2 := rfl"}))
        (self.repo.root / "MathlibExt/Algebra/Y.lean").unlink()
        self.repo.ledger(rows[:4])
        self.repo.commit("main")
        status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assert_proof(report)
        provenance = report["resolutions"]["provenance"]
        self.assertEqual(provenance["recorded_again_from_the_merged_file"], ["MathlibExt/Algebra/X.lean"])
        self.assertEqual(provenance["retired_as_the_merge_removed_the_file"], ["MathlibExt/Algebra/Y.lean"])
        tree = report["result_tree"]
        x = json.loads(self.repo.blob(tree, "provenance/formal-math-sync.d/MathlibExt/Algebra/X.lean.json"))["rows"][0]
        merged = lean("X", change={7: "theorem main : 2 = 2 := rfl"})
        self.assertEqual(x["published_sha256"], hashlib.sha256(merged.encode()).hexdigest())
        self.assertEqual(x["rationale"], "base change. Also: recorded again from the merged file after merging main.")
        y = json.loads(self.repo.blob(tree, "provenance/formal-math-sync.d/MathlibExt/Algebra/Y.lean.json"))["rows"][0]
        self.assertEqual((y["disposition"], y["published_sha256"]), ("retired", rows[5]["published_sha256"]))
        self.assertEqual(y["line_fingerprint"], fms.line_fingerprint(lean("Y")))
        self.assertEqual(report["proof"]["ledger"]["rows"], {"head": 6, "main": 4, "result": 6})

    def test_links_rows_merge_by_article_id_in_page_order(self) -> None:
        def row(page: str, number: int) -> str:
            return json.dumps({"subject": [{"type": "generic", "uri": f"../roadmap/Algebra/{page}"}],
                               "id": f"af_{number:024x}"})
        path = "blueprint/links/Algebra.jsonl"
        self.base_ledger(["A1"])
        self.repo.write(path, row("README.md", 1) + "\n" + row("a.md", 2) + "\n" + row("d.md", 5) + "\n")
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write(path, "\n".join([row("README.md", 1), row("a.md", 2), row("b.md", 3), row("d.md", 5)]) + "\n")
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write(path, "\n".join([row("README.md", 1), row("a.md", 2), row("c.md", 4), row("d.md", 5)]) + "\n")
        self.repo.commit("main")
        status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assert_proof(report)
        merged = self.repo.blob(report["result_tree"], path).split("\n")
        self.assertEqual(merged, [row("README.md", 1), row("a.md", 2), row("b.md", 3), row("c.md", 4),
                                  row("d.md", 5)])
        stats = report["resolutions"]["links"][0]
        self.assertEqual((stats["rows"], stats["head_added"], stats["main_added"]),
                         ({"base": 3, "head": 4, "main": 4, "result": 5}, 1, 1))

    def test_a_per_record_links_file_merges_as_todays_files_do(self) -> None:
        # A folder's file of the per-record layout (graph_files) merges row by row as a subject's file, its rows read
        # in today's frame for their order and written as each side holds them; a row out of its file's frame is left
        # to a person.
        path = "blueprint/links/roadmap/Algebra/README.jsonl"

        def row(page: str, number: int, uri: str = "../../../roadmap/Algebra/") -> str:
            return json.dumps({"subject": [{"type": "generic", "uri": f"{uri}{page}"}], "id": f"af_{number:024x}"})

        self.base_ledger(["A1"])
        self.repo.write(path, row("README.md", 1) + "\n" + row("a.md", 2) + "\n" + row("d.md", 5) + "\n")
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write(path, "\n".join([row("README.md", 1), row("a.md", 2), row("b.md", 3), row("d.md", 5)]) + "\n")
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write(path, "\n".join([row("README.md", 1), row("a.md", 2), row("c.md", 4), row("d.md", 5)]) + "\n")
        self.repo.commit("main")
        status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assertEqual(self.repo.blob(report["result_tree"], path).split("\n"),
                         [row("README.md", 1), row("a.md", 2), row("b.md", 3), row("c.md", 4), row("d.md", 5)])
        self.assertEqual(report["resolutions"]["links"][0]["path"], path)
        with self.assertRaisesRegex(rb.Refusal, "its uri '../roadmap/Algebra/b.md' does not start with the 2 `../`"):
            rb.merge_links(path, row("a.md", 2), row("a.md", 2) + "\n" + row("b.md", 3, "../roadmap/Algebra/"),
                           row("a.md", 2))

    def test_a_row_the_head_adds_is_placed_by_the_heads_rows(self) -> None:
        def row(page: str, number: int) -> str:
            return json.dumps({"subject": [{"type": "generic", "uri": f"../roadmap/Algebra/{page}"}],
                               "id": f"af_{number:024x}"})
        path = "blueprint/links/Algebra.jsonl"
        self.base_ledger(["A1"])
        self.repo.write(path, "\n".join([row("a.md", 1), row("c.md", 3), row("e.md", 5)]) + "\n")
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        # The head moves C's page to f.md, in place, and adds G (g.md), which its sync puts right after C.
        self.repo.write(path, "\n".join([row("a.md", 1), row("f.md", 3), row("g.md", 7), row("e.md", 5)]) + "\n")
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write(path, "\n".join([row("a.md", 1), row("b.md", 2), row("c.md", 3), row("e.md", 5)]) + "\n")
        self.repo.commit("main")
        status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assert_proof(report)
        self.assertEqual(self.repo.blob(report["result_tree"], path).split("\n"),
                         [row("a.md", 1), row("b.md", 2), row("f.md", 3), row("g.md", 7), row("e.md", 5)])

    def test_links_rows_both_sides_changed_are_refused(self) -> None:
        path = "blueprint/links/Algebra.jsonl"
        self.base_ledger(["A1"])
        self.repo.write(path, '{"id": "af_1", "subject": [{"uri": "../roadmap/Algebra/a.md"}]}\n')
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write(path, '{"id": "af_1", "subject": [{"uri": "../roadmap/Algebra/b.md"}]}\n')
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write(path, '{"id": "af_1", "subject": [{"uri": "../roadmap/Algebra/c.md"}]}\n')
        self.repo.commit("main")
        status, report = self.run_script("--commit")
        self.assertEqual(status, rb.EXIT_REFUSED)
        self.assertIn("af_1", report["reason"])
        self.assert_untouched()

    def test_taxonomy_placements_merge_by_module(self) -> None:
        def taxonomy(placements: list[str], exclusions: list[str]) -> str:
            entries = [f'  "MathlibExt/{key}": {{"to": "Algebra/x", "title": "{key}"}}' for key in placements]
            excluded = [f'  "Mathlib/{key}": "no statements"' for key in exclusions]
            return ("{\n" + ' "schema": "atlas-wiki-taxonomy/v1",\n "regions": {"R": ["Algebra"]},\n'
                    ' "placements": {\n' + ",\n".join(entries) + "\n },\n"
                    ' "mathlib_exclusions": {\n' + ",\n".join(excluded) + "\n }\n}\n")
        self.base_ledger(["A1"])
        self.repo.write(rb.TAXONOMY, taxonomy(["A", "D"], ["X"]))
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write(rb.TAXONOMY, taxonomy(["A", "B", "D"], ["X", "Y"]))
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write(rb.TAXONOMY, taxonomy(["A", "C", "D"], ["W", "X"]))
        self.repo.commit("main")
        status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assert_proof(report)
        self.assertEqual(self.repo.blob(report["result_tree"], rb.TAXONOMY) + "\n",
                         taxonomy(["A", "B", "C", "D"], ["W", "X", "Y"]))
        stats = report["resolutions"]["taxonomy"]["placements"]
        self.assertEqual((stats["entries"]["result"], stats["head_added"]), (4, 1))

    def test_the_docstring_baseline_is_regenerated_by_the_merged_trees_sync(self) -> None:
        def baseline(entries: dict[str, str]) -> str:
            return json.dumps({"docstrings": dict(sorted(entries.items()))}, indent=0) + "\n"
        self.base_ledger(["A1"])
        self.repo.write("scripts/sync_wiki.py", FAKE_SYNC)
        self.repo.write(rb.WIKI_SYNC, baseline({"a": "0" * 16, "z": "1" * 16}))
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write("MathlibExt/Foo.lean", fms.META + "\n/-- Foo holds. -/\ntheorem foo : True := trivial\n")
        # A stale digest, as an older head may carry: the regeneration, not the head, decides the entry.
        self.repo.write(rb.WIKI_SYNC, baseline({"a": "0" * 16, "foo": "f" * 16, "z": "1" * 16}))
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write("MathlibExt/Bar.lean", fms.META + "\n/-- Bar holds. -/\ntheorem bar : True := trivial\n")
        self.repo.write(rb.WIKI_SYNC, baseline({"a": "0" * 16, "bar": digest("Bar holds."), "z": "1" * 16}))
        self.repo.commit("main")
        with mock.patch.object(rb, "autoform_available", return_value=False):
            status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_REFUSED)  # without Autoform it cannot regenerate
        self.assertIn("Autoform", report["reason"])
        with mock.patch.object(rb, "autoform_available", return_value=True):
            status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assert_proof(report)
        self.assertEqual(json.loads(self.repo.blob(report["result_tree"], rb.WIKI_SYNC))["docstrings"],
                         {"a": "0" * 16, "bar": digest("Bar holds."), "foo": digest("Foo holds."), "z": "1" * 16})
        self.assertEqual(report["resolutions"]["wiki_sync"]["written"], ["foo"])
        # The head's stale digest is not what the regeneration writes: the report names it.
        self.assertEqual(report["resolutions"]["wiki_sync"]["head_changes_not_kept"], ["foo"])
        self.assert_untouched()

    def test_children_get_a_scrubbed_environment_and_none_of_the_merges_code(self) -> None:
        def baseline(entries: dict[str, str]) -> str:
            return json.dumps({"docstrings": dict(sorted(entries.items()))}, indent=0) + "\n"
        self.base_ledger(["A1"])
        self.repo.git("config", "credential.helper", "store")
        self.repo.write("scripts/sync_wiki.py", FAKE_SYNC)
        self.repo.write("probe-the-child", "")
        self.repo.write(rb.WIKI_SYNC, baseline({"a": "0" * 16}))
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write("scripts/remerge_probe.py", "raise SystemExit('the merge ran its own code')\n")
        marker = self.temp / "the-heads-git-ran"
        self.repo.write("git", f"#!/bin/sh\ntouch {marker}\nexec /usr/bin/git \"$@\"\n")
        (self.repo.root / "git").chmod(0o755)
        self.repo.write(rb.WIKI_SYNC, baseline({"a": "0" * 16, "h": "1" * 16}))
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write(rb.WIKI_SYNC, baseline({"a": "0" * 16, "m": "2" * 16}))
        self.repo.commit("main")
        secrets = {"GH_TOKEN": "gho_fake", "GITHUB_TOKEN": "ghs_fake", "GITHUB_ACTIONS": "true", "SSH_AUTH_SOCK": "/x",
                   "GIT_ASKPASS": "/bin/echo", "HTTPS_PROXY": "http://user:secret@proxy:8080", "PYTHONPATH": "/x",
                   "GIT_CONFIG_PARAMETERS": "'credential.helper'='store'",
                   "PATH": os.pathsep + "." + os.pathsep + os.environ["PATH"]}  # the current folder, the worktree
        with mock.patch.dict(os.environ, secrets), mock.patch.object(rb, "autoform_available", return_value=True):
            status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        probe = json.loads(json.loads(self.repo.blob(report["result_tree"], rb.WIKI_SYNC))["docstrings"]["~probe"])
        self.assertEqual([name for name in probe["variables"] if name in secrets and name != "PATH"], [])
        self.assertEqual(sorted(probe["variables"]), sorted(report["child_environment"]["variables"]))
        self.assertNotEqual(probe["home"], os.environ["HOME"])
        self.assertEqual(probe["import"], "refused")
        self.assertEqual(probe["helper"], "")
        self.assertFalse(marker.exists())  # the children's git is never the head's ./git
        self.assertEqual(report["pinned"]["files"], {
            path: self.repo.git("rev-parse", f"main:{path}")
            for path in ("scripts/check_copyright.py", "scripts/check_formal_math_sync.py", "scripts/sync_wiki.py")})

    def test_no_filter_lfs_or_hook_of_the_system_or_the_repository_runs(self) -> None:
        # main's own attributes name filters that the system's and the repository's configuration define, and the
        # repository has a post-checkout hook, as Git LFS installs them: none of them may run on the merge.
        ran = self.temp / "ran"
        ran.mkdir()
        spy = self.temp / "spy.sh"
        spy.write_text(f'#!/bin/sh\ntouch "{ran}/$1"\ncat\n')
        spy.chmod(0o755)
        system = self.temp / "system.gitconfig"
        system.write_text(f'[filter "spysystem"]\n\tsmudge = {spy} system-smudge\n\tclean = {spy} system-clean\n'
                          '\trequired = true\n[filter "lfs"]\n'
                          f'\tsmudge = {spy} lfs-smudge\n\tclean = {spy} lfs-clean\n\trequired = true\n')
        path = "blueprint/links/Algebra.jsonl"
        self.base_ledger(["A1"])
        self.repo.write(".gitattributes", "blueprint/links/*.jsonl filter=spylocal\n*.txt filter=spysystem\n"
                                          "*.bin filter=lfs\n*.md filter=spyglobal\n*.cfg filter=spyworktree\n")
        self.repo.write("settings.cfg", "settings\n")
        self.repo.write("notes.md", "notes\n")
        self.repo.write("notes.txt", "notes\n")
        self.repo.write("data.bin", "data\n")
        self.repo.write(path, '{"id": "af_1", "subject": [{"uri": "../roadmap/Algebra/a.md"}]}\n')
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write(path, '{"id": "af_1", "subject": [{"uri": "../roadmap/Algebra/a.md"}]}\n'
                              '{"id": "af_2", "subject": [{"uri": "../roadmap/Algebra/b.md"}]}\n')
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write(path, '{"id": "af_1", "subject": [{"uri": "../roadmap/Algebra/a.md"}]}\n'
                              '{"id": "af_3", "subject": [{"uri": "../roadmap/Algebra/c.md"}]}\n')
        self.repo.commit("main")
        (Path(os.environ["HOME"]) / ".gitconfig").write_text(
            f'[filter "spyglobal"]\n\tsmudge = {spy} global-smudge\n\tclean = {spy} global-clean\n\trequired = true\n')
        self.repo.git("config", "filter.spylocal.smudge", f"{spy} local-smudge")
        self.repo.git("config", "filter.spylocal.clean", f"{spy} local-clean")
        self.repo.git("config", "filter.spylocal.required", "true")
        # A filter that only a linked worktree's configuration defines, through an includeIf on its gitdir: the
        # repository's root does not list it, the worktree does.
        included = self.temp / "worktree.gitconfig"
        included.write_text(f'[filter "spyworktree"]\n\tsmudge = {spy} worktree-smudge\n'
                            f'\tclean = {spy} worktree-clean\n\trequired = true\n')
        gitdir = Path(os.path.realpath(self.repo.root / ".git"))
        self.repo.git("config", f"includeIf.gitdir:{gitdir}/worktrees/**.path", str(included))
        self.assertNotIn("spyworktree", rb.repository_filters(self.repo.root))
        monitor = self.temp / "monitor.sh"  # a file-system monitor runs even on plumbing with a temporary index
        monitor.write_text(f'#!/bin/sh\ntouch "{ran}/fsmonitor"\n')
        monitor.chmod(0o755)
        self.repo.git("config", "core.fsmonitor", str(monitor))
        hook = self.repo.root / ".git" / "hooks" / "post-checkout"
        hook.parent.mkdir(exist_ok=True)
        hook.write_text(f'#!/bin/sh\ntouch "{ran}/post-checkout"\n')
        hook.chmod(0o755)
        with mock.patch.dict(os.environ, {"GIT_CONFIG_SYSTEM": str(system)}):
            del os.environ["GIT_CONFIG_NOSYSTEM"]  # the operator's Git reads this system configuration
            self.assertEqual(self.repo.git("config", "--get", "filter.spysystem.smudge"), f"{spy} system-smudge")
            status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assert_proof(report)
        self.assertEqual(sorted(entry.name for entry in ran.iterdir()), [])
        self.assertEqual(report["child_environment"]["git_config"]["filter.spylocal.smudge"], "")
        self.assertEqual(report["child_environment"]["git_config"]["filter.spyworktree.smudge"], "")
        self.assertEqual(self.repo.blob(report["result_tree"], "settings.cfg"), "settings")
        self.assertEqual(self.repo.blob(report["result_tree"], path).count("af_"), 3)
        self.assertEqual(self.repo.blob(report["result_tree"], "notes.txt"), "notes")

    def links_conflict(self) -> None:
        """A conflict in a links file only: each side adds a row."""
        path = "blueprint/links/Algebra.jsonl"
        first = '{"id": "af_1", "subject": [{"uri": "a.md"}]}\n'
        self.base_ledger(["A1"])
        self.repo.write(path, first)
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write(path, first + '{"id": "af_2", "subject": [{"uri": "b.md"}]}\n')
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write(path, first + '{"id": "af_3", "subject": [{"uri": "c.md"}]}\n')
        self.repo.commit("main")

    def test_a_run_from_a_checkout_whose_scripts_are_not_mains_is_refused(self) -> None:
        self.links_conflict()
        status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        own = report["own_code"]
        self.assertEqual(own["tree"], self.repo.git("rev-parse", "main:scripts"))
        self.assertEqual(own["files"], len(self.repo.git("ls-files", "scripts").splitlines()))
        self.assertEqual((own["differing"], own["extra"], own["ignored_bytecode"]), ([], [], []))
        scripts = self.repo.root / "scripts"
        cases = {
            "a changed file": (lambda: (scripts / "bump" / "bump_branch.py").write_text("raise SystemExit\n"),
                               "scripts/bump/bump_branch.py"),
            "a missing file": (lambda: (scripts / "check_copyright.py").unlink(), "scripts/check_copyright.py"),
            "an extra module": (lambda: (scripts / "random.py").write_text("x = 1\n"), "scripts/random.py"),
            "an extra file in a folder": (lambda: (scripts / "bump" / "x.so").write_bytes(b"\0"), "scripts/bump/x.so"),
            "a tracked file of a __pycache__ folder": (lambda: self.track(scripts / "__pycache__" / "x.pyc"),
                                                        "scripts/__pycache__/x.pyc"),
        }
        for name, (change, path) in cases.items():
            with self.subTest(case=name):
                change()
                # Refused before anything of that checkout is imported, and before Git merges anything.
                with mock.patch.object(rb, "load_scripts", side_effect=AssertionError("imported")):
                    status, report = self.run_script()
                self.assertEqual(status, rb.EXIT_REFUSED, report.get("reason"))
                self.assertEqual(report["refused_paths"], [path])
                self.assertIn("run it from a clean, up-to-date checkout of main", report["reason"])
                self.assertNotIn("merge_tree", report)
                self.repo.git("reset", "-q", "--hard", "main")
                self.repo.git("clean", "-fdqx", "--", "scripts")
        # A file of a __pycache__ folder that main does not track is never read, so it is left out.
        (scripts / "__pycache__").mkdir(exist_ok=True)
        (scripts / "__pycache__" / "x.pyc").write_bytes(b"\0")
        status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assertEqual(report["own_code"]["ignored_bytecode"], ["scripts/__pycache__/x.pyc"])
        self.repo.git("clean", "-fdqx", "--", "scripts")
        self.assert_untouched()

    def track(self, path: Path) -> None:
        """Commit *path* (a byte) on a branch of its own, checked out, as a pull request's branch could hold it."""
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(b"\0")
        self.repo.git("checkout", "-q", "-B", "tracked", "main")
        self.repo.git("add", "-f", str(path))
        self.repo.git("commit", "-q", "-m", "track")

    def test_the_heads_code_never_runs_in_this_process(self) -> None:
        # Run as an operator would, from the fixture's own checkout, which a pull request's branch (or a stale
        # checkout) could make hold: a module named like a standard one, which a standard module would import in its
        # place (scripts/ is first on the import path of `python3 scripts/...`); a module named like one this script
        # imports when it is loaded; and cached bytecode that Python would load in place of a module's source,
        # tracked or not.
        self.links_conflict()
        marker = self.temp / "ran"
        attack = f"import pathlib\npathlib.Path({str(marker)!r}).write_text(__name__)\nMETA = ''\n"
        scripts = self.repo.root / "scripts"
        source = self.temp / "check_copyright.py"
        source.write_text(attack)
        bytecode = self.temp / "check_copyright.pyc"
        py_compile.compile(str(source), cfile=str(bytecode),
                           invalidation_mode=py_compile.PycInvalidationMode.UNCHECKED_HASH)
        cached = f"scripts/__pycache__/check_copyright.{sys.implementation.cache_tag}.pyc"

        def run() -> tuple[int, dict]:
            proof = self.temp / "operator-proof.json"
            proof.unlink(missing_ok=True)
            subprocess.run([sys.executable, str(scripts / "remerge_bookkeeping.py"), "--head", "pr", "--main", "main",
                            "--skip-checks", "--proof", str(proof), "--workdir", str(self.temp)], cwd=self.repo.root,
                           capture_output=True, check=False)
            return (json.loads(proof.read_text())["status"], json.loads(proof.read_text())) if proof.exists() \
                else ("no proof", {})

        self.assertEqual(run()[0], "resolved")
        for name, files in {"random.py": {"scripts/random.py": attack.encode()},
                            "hashlib.py": {"scripts/hashlib.py": attack.encode()},
                            "tracked bytecode": {cached: bytecode.read_bytes()}}.items():
            with self.subTest(case=name):
                self.repo.git("checkout", "-q", "-B", "branch", "main")
                for path, data in files.items():
                    (self.repo.root / path).parent.mkdir(parents=True, exist_ok=True)
                    (self.repo.root / path).write_bytes(data)
                    self.repo.git("add", "-f", path)
                self.repo.git("commit", "-q", "-m", name)
                status, report = run()
                self.assertFalse(marker.exists(), name)
                self.assertEqual(status, "refused", report.get("reason"))
                self.assertEqual(report["refused_paths"], sorted(files))
                self.repo.git("checkout", "-q", "main")
                self.repo.git("clean", "-fdqx", "--", "scripts")
        # Untracked cached bytecode, which the check leaves out, is never loaded either.
        (scripts / "__pycache__").mkdir(exist_ok=True)
        (self.repo.root / cached).write_bytes(bytecode.read_bytes())
        status, report = run()
        self.assertFalse(marker.exists())
        self.assertEqual(status, "resolved", report.get("reason"))
        self.assertEqual(report["own_code"]["ignored_bytecode"], [cached])

    def test_loading_this_scripts_code_leaves_its_folder_off_the_import_path(self) -> None:
        saved = {name: sys.modules.pop(name) for name in ("check_formal_math_sync", "remerge_bump_rules")
                 if name in sys.modules}
        def on_the_path() -> bool:
            return os.path.realpath(SCRIPTS) in [os.path.realpath(entry or os.curdir) for entry in sys.path]
        try:
            rb.load_scripts()
            self.assertFalse(on_the_path())  # the checker puts it there
            rb.bump_rules()
            self.assertFalse(on_the_path())  # and so does bump_branch.py
        finally:
            sys.modules.update(saved)
            rb.load_scripts()

    def test_a_head_that_changes_what_the_script_runs_is_refused(self) -> None:
        for path, text in (("scripts/check_copyright.py", "\nprint('the head runs')\n"),
                           ("scripts/check_formal_math_sync.py", "\nraise SystemExit(0)\n"),
                           ("mkdocs.yml", "markdown_extensions:\n  - toc\n"),
                           (".gitattributes", "*.lean filter=lfs diff=lfs merge=lfs -text\n"),
                           ("MathlibExt/.gitattributes", "*.lean filter=lfs\n"),
                           (".lfsconfig", "[lfs]\n\turl = https://lfs.example.invalid/\n"),
                           (".gitmodules", "[submodule \"x\"]\n\tpath = x\n\turl = https://example.invalid/x\n")):
            with self.subTest(path=path):
                repo = Fixture(self.temp / path.replace("/", "-"))
                repo.write("mkdocs.yml", "site_name: test\n")
                rows = [repo.lean(f"MathlibExt/Algebra/{name}.lean", lean(name)) for name in ("A1", "A2", "A3")]
                repo.ledger(rows)
                repo.commit("base")
                repo.checkout("pr", new=True)
                repo.write("MathlibExt/Algebra/A1.lean", lean("A1", change={5: "theorem pr : 1 = 1 := rfl"}))
                repo.ledger([repo.row("MathlibExt/Algebra/A1.lean", "head"), *rows[1:]])
                repo.write(path, ((repo.root / path).read_text() if (repo.root / path).exists() else "") + text)
                repo.commit("pr")
                repo.checkout("main")
                repo.write("MathlibExt/Algebra/A2.lean", lean("A2", change={5: "theorem main : 2 = 2 := rfl"}))
                repo.ledger([rows[0], repo.row("MathlibExt/Algebra/A2.lean", "main"), rows[2]])
                repo.commit("main")
                status, report = self.run_script(repo=repo)
                self.assertEqual(status, rb.EXIT_REFUSED, report.get("reason"))
                self.assertEqual(report["refused_paths"], [path])
                self.assertIn("which it takes only as main has them", report["reason"])
                self.assertNotIn("resolutions", report)
                self.assertEqual(repo.git("status", "--porcelain"), "")

    def test_a_folder_page_lists_the_heads_items_again_with_the_merged_trees_sync(self) -> None:
        page = "blueprint/roadmap/Algebra/README.md"
        self.base_ledger(["A1"])
        self.repo.write("scripts/sync_wiki.py", FAKE_SYNC)
        self.repo.write(page, "# Algebra\n\nIntro.\n\n- [A](a.md)\n- [D](d.md)\n")
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write(page, "# Algebra\n\nIntro, longer.\n\n- [A](a.md)\n- [B](b.md)\n- [D](d.md)\n")
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write(page, "# Algebra\n\nIntro.\n\n- [A](a.md)\n- [C](c.md)\n- [D](d.md)\n")
        self.repo.commit("main")
        with mock.patch.object(rb, "autoform_available", return_value=True):
            status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assert_proof(report)
        self.assertEqual(self.repo.blob(report["result_tree"], page) + "\n",
                         "# Algebra\n\nIntro, longer.\n\n- [A](a.md)\n- [B](b.md)\n- [C](c.md)\n- [D](d.md)\n")
        self.assertEqual(report["resolutions"]["folder_pages"][0]["items"], [{"line": "- [B](b.md)",
                                                                             "result": "listed"}])

    def folder_page_case(self, name: str, base: str = "", head: str = "", main: str = "", *,
                         pages: dict[str, tuple[str, str, str]] | None = None,
                         real: bool = False) -> tuple[int, dict, Fixture]:
        """A throwaway repository whose folder pages conflict: blueprint/roadmap/Algebra/README.md as *base*, *head* and
        *main* have it, or each of *pages* (by its path under blueprint/roadmap/Algebra/) as its three versions have
        it. They are resolved through the stand-in sync, or, with *real*, through this repository's own sync."""
        repo = Fixture(self.temp / name)
        if real:
            for script in ("sync_wiki.py", "generate_wiki.py", "graph_files.py", "card_moves.py",
                           "extract_v2_lean_dependencies.py"):
                shutil.copy(SCRIPTS / script, repo.root / "scripts" / script)
            shutil.copy(SCRIPTS.parent / "mkdocs.yml", repo.root / "mkdocs.yml")
        else:
            repo.write("scripts/sync_wiki.py", FAKE_SYNC)
        repo.ledger([repo.lean("MathlibExt/Algebra/A1.lean", lean("A1"))])
        versions = pages or {"README.md": (base, head, main)}
        for number, branch in enumerate(("base", "pr", "main")):
            if branch == "pr":
                repo.checkout("pr", new=True)
            elif branch == "main":
                repo.checkout("main")
            for path, texts in versions.items():
                repo.write(f"blueprint/roadmap/Algebra/{path}", texts[number])
            repo.commit(branch)
        with mock.patch.object(rb, "autoform_available", return_value=True):
            status, report = self.run_script(*(("--skip-checks",) if real else ()), repo=repo)
        return status, report, repo

    def test_a_folder_page_the_sync_leaves_for_an_editor_is_refused(self) -> None:
        cases = {
            "appended": ("<!-- not simple -->\n", "- [A](a.md)\n", "appended"),
            "unrefreshed": ("<!-- unrefreshed -->\n", "- [P](part-2/p.md)\n", "not refreshed"),
            "replaced": ("<!-- replaced -->\n", "- [Old](part-2/old.md)\n- [P](part-2/p.md)\n",
                         "part-list line replaced"),
        }
        for name, (marker, start, why) in cases.items():
            with self.subTest(case=name):
                base = f"# Algebra\n\n{marker}\n{start}"
                head, main = base + "- [B](b.md)\n", base + "- [C](c.md)\n"
                if name != "appended":
                    head = base + "- [Q](part-2/q.md)\n"
                status, report, repo = self.folder_page_case(name, base, head, main)
                self.assertEqual(status, rb.EXIT_REFUSED, report.get("reason"))
                self.assertIn("leaves this for an editor", report["reason"])
                self.assertIn(why, report["reason"])
                self.assertEqual(repo.git("status", "--porcelain"), "")

    @staticmethod
    def split_pages(head_part: bool = True) -> dict[str, tuple[str, str, str]]:
        """A folder page split into two parts, to which the head and main each add a page in part 2: the part's own
        page and its copy on the folder page both conflict. Without *head_part* the head adds its page to the copy
        alone, so that the part does not list it."""
        def parent(*part2: str) -> str:
            return ("# Algebra\n\n## [Part 1 of 2](part-1/README.md)\n\n- [A](part-1/a.md)\n\n"
                    "## [Part 2 of 2](part-2/README.md)\n\n"
                    + "".join(f"- [{t}](part-2/{t.lower()}.md)\n" for t in part2))

        def part(*items: str) -> str:
            return "# Part 2 of 2\n\n" + "".join(f"- [{t}]({t.lower()}.md)\n" for t in items)

        return {"README.md": (parent("P"), parent("P", "Q"), parent("P", "R")),
                "part-1/README.md": ("# Part 1 of 2\n\n- [A](a.md)\n",) * 3,
                "part-2/README.md": (part("P"), part("P", "Q") if head_part else part("P"), part("P", "R"))}

    def test_a_part_item_the_head_adds_is_regenerated_from_its_part(self) -> None:
        status, report, repo = self.folder_page_case("parts", pages=self.split_pages())
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        pages = {page["path"].split("Algebra/")[1]: page for page in report["resolutions"]["folder_pages"]}
        self.assertEqual((pages["README.md"]["parts"], pages["README.md"]["items"]), (["part-2/README.md"], [
            {"line": "- [Q](part-2/q.md)", "result": "regenerated as a part list"}]))
        self.assertEqual(pages["part-2/README.md"]["items"], [{"line": "- [Q](q.md)", "result": "listed"}])
        parent = repo.blob(report["result_tree"], "blueprint/roadmap/Algebra/README.md")
        self.assertTrue(parent.endswith("## [Part 2 of 2](part-2/README.md)\n\n- [P](part-2/p.md)\n"
                                        "- [Q](part-2/q.md)\n- [R](part-2/r.md)"), parent)
        self.assertIn("## [Part 1 of 2](part-1/README.md)\n\n- [A](part-1/a.md)\n\n## [Part 2", parent)

    def test_a_part_item_its_part_does_not_list_is_refused(self) -> None:
        status, report, repo = self.folder_page_case("orphan", pages=self.split_pages(head_part=False))
        self.assertEqual(status, rb.EXIT_REFUSED, report.get("reason"))
        self.assertIn("- [Q](part-2/q.md) (not in the copy of part-2/README.md after its refresh)", report["reason"])
        self.assertEqual(repo.git("status", "--porcelain"), "")

    @unittest.skipUnless(importlib.util.find_spec("autoform_cli"), "needs Autoform, as docs/BLUEPRINT.md installs it")
    def test_a_part_item_with_the_repositorys_own_sync(self) -> None:
        status, report, repo = self.folder_page_case("real-parts", pages=self.split_pages(), real=True)
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        parent = repo.blob(report["result_tree"], "blueprint/roadmap/Algebra/README.md")
        part2 = parent.split("## [Part 2 of 2](part-2/README.md)", 1)[1]
        self.assertIn("- [Q](part-2/q.md)", part2)
        self.assertIn("- [R](part-2/r.md)", part2)
        self.assertNotIn("part-2/", parent.split("## [Part 1 of 2]", 1)[0])
        status, report, _ = self.folder_page_case("real-orphan", pages=self.split_pages(head_part=False), real=True)
        self.assertEqual(status, rb.EXIT_REFUSED, report.get("reason"))

    def test_a_folder_page_refreshes_no_part_when_the_head_adds_to_none(self) -> None:
        base = "# Algebra\n\n- [A](a.md)\n"
        status, report, _ = self.folder_page_case("no-parts", base, base + "- [B](b.md)\n", base + "- [C](c.md)\n")
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assertEqual(report["resolutions"]["folder_pages"][0]["parts"], [])

    SECTIONED = ("# Scalars\n\n## Ring Hom Induction\n\n- [Descent](descent.md)\n- [Extend Hom](extend-hom.md)\n\n"
                 "## Module Cat\n\n- [Induce Scalars](induce-scalars.md)\n")

    def sectioned_cases(self) -> dict[str, tuple[str, str, str]]:
        """A folder page whose own list runs over one section per module, as many do: the head and main each add an
        item at the top of the second section, or each open a section of their own at the end."""
        top = self.SECTIONED.replace("## Module Cat\n\n", "## Module Cat\n\n- [{0}]({1}.md)\n")
        return {"top": (self.SECTIONED, top.format("Alpha", "alpha"), top.format("Beta", "beta")),
                "new section": (self.SECTIONED, self.SECTIONED + "\n## Pullback\n\n- [Pull Back](pull-back.md)\n",
                                self.SECTIONED + "\n## Restrict\n\n- [Restrict Scalars](restrict-scalars.md)\n")}

    def assert_sections(self, name: str, report: dict, repo: Fixture) -> None:
        page = repo.blob(report["result_tree"], "blueprint/roadmap/Algebra/README.md")
        sections = {chunk.split("\n", 1)[0]: chunk for chunk in page.split("\n## ")[1:]}
        if name == "top":
            self.assertIn("- [Alpha](alpha.md)", sections["Module Cat"])
            self.assertIn("- [Beta](beta.md)", sections["Module Cat"])
            self.assertNotIn("alpha", sections["Ring Hom Induction"])
        else:
            self.assertEqual(sections["Pullback"].strip(), "Pullback\n\n- [Pull Back](pull-back.md)")
            self.assertNotIn("pull-back", sections["Module Cat"] + sections["Restrict"])

    def test_a_sectioned_folder_page_keeps_each_item_in_its_section(self) -> None:
        for name, (base, head, main) in self.sectioned_cases().items():
            with self.subTest(case=name):
                status, report, repo = self.folder_page_case(name.replace(" ", "-"), base, head, main)
                self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
                self.assert_sections(name, report, repo)

    @unittest.skipUnless(importlib.util.find_spec("autoform_cli"), "needs Autoform, as docs/BLUEPRINT.md installs it")
    def test_a_sectioned_folder_page_with_the_repositorys_own_sync(self) -> None:
        for name, (base, head, main) in self.sectioned_cases().items():
            with self.subTest(case=name):
                status, report, repo = self.folder_page_case(f"real-{name.replace(' ', '-')}", base, head, main,
                                                             real=True)
                self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
                self.assert_sections(name, report, repo)

    def test_an_item_listed_under_another_heading_or_a_dropped_heading_is_refused(self) -> None:
        base, head, main = self.sectioned_cases()["top"]
        marked = [text.replace("# Scalars\n", "# Scalars\n\n<!-- misplace -->\n") for text in (base, head, main)]
        status, report, repo = self.folder_page_case("misplaced", *marked)
        self.assertEqual(status, rb.EXIT_REFUSED, report.get("reason"))
        self.assertIn("not under '## Module Cat' as on the head's page", report["reason"])
        self.assertEqual(repo.git("status", "--porcelain"), "")
        # A heading the head adds in a conflicting hunk with no item of its own under it, which no listing brings
        # back: refused.
        base, _, main = self.sectioned_cases()["new section"]
        status, report, repo = self.folder_page_case("bare-heading", base, base + "\n## Lonely\n", main)
        self.assertEqual(status, rb.EXIT_REFUSED, report.get("reason"))
        self.assertIn("the head's heading dropped: ## Lonely", report["reason"])
        self.assertEqual(repo.git("status", "--porcelain"), "")

    def test_a_folder_page_hunk_with_prose_is_refused(self) -> None:
        page = "blueprint/roadmap/Algebra/README.md"
        self.base_ledger(["A1"])
        self.repo.write(page, "# Algebra\n\n- [A](a.md)\n")
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write(page, "# Algebra\n\n- [A](a.md)\n- [B](b.md)\n\nSome new prose.\n")
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write(page, "# Algebra\n\n- [A](a.md)\n- [C](c.md)\n")
        self.repo.commit("main")
        with mock.patch.object(rb, "autoform_available", return_value=True):
            status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_REFUSED)
        self.assertIn("more than list items", report["reason"])
        self.assert_untouched()

    def test_a_lean_conflict_is_refused_and_leaves_everything_as_it_was(self) -> None:
        rows = self.base_ledger(["A1", "A2"])
        self.repo.write("MathlibExt/Plain.lean", lean("Plain"))
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write("MathlibExt/Plain.lean", lean("Plain", change={4: "theorem pr : 1 = 1 := rfl"}))
        self.repo.write("MathlibExt/Algebra/A1.lean", lean("A1", change={5: "theorem pr : 1 = 1 := rfl"}))
        self.repo.ledger([self.repo.row("MathlibExt/Algebra/A1.lean", "head"), rows[1]])
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write("MathlibExt/Plain.lean", lean("Plain", change={4: "theorem main : 2 = 2 := rfl"}))
        self.repo.write("MathlibExt/Algebra/A2.lean", lean("A2", change={5: "theorem main : 2 = 2 := rfl"}))
        self.repo.ledger([rows[0], self.repo.row("MathlibExt/Algebra/A2.lean", "main")])
        self.repo.commit("main")
        before = self.repo.git("for-each-ref")
        status, report = self.run_script("--commit")
        self.assertEqual(status, rb.EXIT_REFUSED)
        self.assertEqual(report["status"], "refused")
        self.assertEqual(report["refused_paths"], ["MathlibExt/Plain.lean"])
        self.assertEqual({entry["path"]: entry["kind"] for entry in report["conflicts"]},
                         {"MathlibExt/Plain.lean": "not bookkeeping",
                          "provenance/formal-math-sync.d/MathlibExt/Algebra.json": "provenance"})
        self.assertEqual(self.repo.git("for-each-ref"), before)
        self.assert_untouched()

    def test_the_proof_names_every_difference_from_gits_merge(self) -> None:
        rows = self.base_ledger(["A1", "A2", "A3"])
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write("MathlibExt/Algebra/A1.lean", lean("A1", change={5: "theorem pr : 1 = 1 := rfl"}))
        self.repo.ledger([self.repo.row("MathlibExt/Algebra/A1.lean", "head"), *rows[1:]])
        self.repo.write("MathlibExt/Algebra/Fresh.lean", lean("Fresh"))  # merges cleanly; must stay as merged
        self.repo.record("MathlibExt/Algebra/Fresh.lean", "a row only the head has")
        head = self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write("MathlibExt/Algebra/A2.lean", lean("A2", change={5: "theorem main : 2 = 2 := rfl"}))
        self.repo.ledger([rows[0], self.repo.row("MathlibExt/Algebra/A2.lean", "main"), rows[2]])
        self.repo.write("MathlibExt/Algebra/Later.lean", lean("Later"))
        self.repo.record("MathlibExt/Algebra/Later.lean", "a row only main has")
        main = self.repo.commit("main")
        status, report = self.run_script("--json")
        self.assertEqual(status, rb.EXIT_RESOLVED, report.get("reason"))
        self.assert_proof(report)
        proof = report["proof"]
        self.assertEqual((report["head"], report["main"]), (head, main))
        self.assertEqual(report["merge_base"], self.repo.git("merge-base", head, main))
        merged = subprocess.run(["git", "-C", str(self.repo.root), "merge-tree", "--write-tree", head, main],
                                capture_output=True, text=True, check=False).stdout.split("\n")[0]
        self.assertEqual(proof["merge_tree"], merged)
        self.assertEqual(self.repo.git("diff-tree", "-r", "--name-only", merged, proof["result_tree"]).split("\n"),
                         [entry["path"] for entry in proof["differences_from_merge_tree"]])
        self.assertEqual(sorted(report["resolved_files"]), [
            "provenance/formal-math-sync.d/MathlibExt/Algebra.json",
            "provenance/formal-math-sync.d/MathlibExt/Algebra/A1.lean.json"])
        self.assertEqual(self.repo.git("rev-parse", f"{proof['result_tree']}:MathlibExt/Algebra/Fresh.lean"),
                         self.repo.git("rev-parse", f"{head}:MathlibExt/Algebra/Fresh.lean"))
        self.assertEqual(proof["ledger"]["rows"], {"head": 4, "main": 4, "result": 5})
        self.assertEqual(proof["ledger"]["dropped"], [])
        build = next(entry for entry in report["checks"] if entry["name"] == "build")
        self.assertEqual(build["status"], "skipped")

    def test_the_proof_catches_a_change_outside_the_resolved_files(self) -> None:
        links = "blueprint/links/Algebra.jsonl"
        merge = rb.Merge("t0", {links: {}})
        repo = mock.Mock()
        repo.entries.return_value = {}
        repo.run.return_value = (0, f"M\0{links}\0".encode())
        found = rb.proof(repo, {"resolved_files": [links], "resolutions": {}}, merge, "t1", "h", "m", {}, set(),
                         {"links": [links]})
        self.assertTrue(found["ok"], found)
        repo.run.return_value = (0, f"M\0{links}\0M\0b.lean\0".encode())
        found = rb.proof(repo, {"resolved_files": [links], "resolutions": {}}, merge, "t1", "h", "m", {}, set(),
                         {"links": [links]})
        self.assertFalse(found["ok"])
        self.assertEqual(found["outside_resolved_files"], ["b.lean"])
        # A resolved file must be a bookkeeping file, whatever the list of resolved files says.
        found = rb.proof(repo, {"resolved_files": [links, "b.lean"], "resolutions": {}}, merge, "t1", "h", "m", {},
                         set(), {"links": [links]})
        self.assertFalse(found["ok"])
        self.assertEqual(found["resolved_files_not_bookkeeping"], ["b.lean"])

    def test_a_refusal_while_proving_is_reported_as_a_refusal(self) -> None:
        rows = self.base_ledger(["A1", "A2", "A3", "A4"])
        self.repo.commit("base")
        self.repo.checkout("pr", new=True)
        self.repo.write("MathlibExt/Algebra/A2.lean", lean("A2", change={3: "theorem pr : 1 = 1 := rfl"}))
        rows[1] = self.repo.row("MathlibExt/Algebra/A2.lean", "base change. Also: the head's change")
        self.repo.ledger(rows)
        self.repo.commit("pr")
        self.repo.checkout("main")
        self.repo.write("MathlibExt/Algebra/A3.lean", lean("A3", change={3: "theorem main : 2 = 2 := rfl"}))
        self.repo.record("MathlibExt/Algebra/A3.lean", "base change. Also: main's change")
        self.repo.commit("main")
        with mock.patch.object(rb, "ledger_proof", side_effect=rb.Refusal("cannot read the ledger")):
            status, report = self.run_script()
        self.assertEqual(status, rb.EXIT_REFUSED)
        self.assertEqual((report["status"], report["reason"]), ("refused", "cannot read the ledger"))
        self.assert_untouched()


class UnitTests(unittest.TestCase):
    def test_the_child_environment_keeps_no_credential(self) -> None:
        parent = {"PATH": "/usr/bin", "HOME": "/nonexistent/home", "LANG": "C.UTF-8", "LC_ALL": "C", "GH_TOKEN": "x",
                  "GITHUB_TOKEN": "x", "GH_HOST": "x", "GITHUB_ACTIONS": "true", "SSH_AUTH_SOCK": "x",
                  "GIT_ASKPASS": "x", "SSH_ASKPASS": "x", "HTTPS_PROXY": "x", "https_proxy": "x", "GIT_DIR": "x",
                  "PYTHONPATH": "x", "AWS_SECRET_ACCESS_KEY": "x", "GIT_CONFIG_PARAMETERS": "x"}
        with mock.patch.dict(os.environ, parent, clear=True):
            env = rb.child_env(Path("/tmp/home"), Path("/tmp/worktree"), ["lfs", "spy"])
        self.assertEqual({key for key in env if key in parent}, {"PATH", "HOME", "LANG", "LC_ALL"})
        self.assertEqual((env["GIT_LFS_SKIP_SMUDGE"], env["GIT_NO_LAZY_FETCH"]), ("1", "1"))
        self.assertEqual((env["HOME"], env["GIT_CONFIG_GLOBAL"], env["GIT_CONFIG_NOSYSTEM"], env["GIT_ALLOW_PROTOCOL"],
                          env["GIT_TERMINAL_PROMPT"]), ("/tmp/home", os.devnull, "1", "file", "0"))
        overrides = {env[f"GIT_CONFIG_KEY_{n}"]: env[f"GIT_CONFIG_VALUE_{n}"]
                     for n in range(int(env["GIT_CONFIG_COUNT"]))}
        self.assertEqual(overrides["credential.helper"], "")
        self.assertEqual((overrides["core.hooksPath"], overrides["filter.spy.smudge"], overrides["filter.lfs.process"],
                          overrides["filter.spy.required"]), (os.devnull, "", "", "false"))

    def test_the_worktree_git_reads_no_system_or_user_configuration_and_runs_no_filter_or_hook(self) -> None:
        parent = {"PATH": "/usr/bin", "HOME": "/nonexistent/home", "GIT_CONFIG_SYSTEM": "/x",
                  "GIT_CONFIG_PARAMETERS": "x", "GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "filter.x.smudge",
                  "GIT_CONFIG_VALUE_0": "x", "GIT_DIR": "/x", "GIT_ASKPASS": "x", "GH_TOKEN": "x"}
        with mock.patch.dict(os.environ, parent, clear=True):
            git = rb.guarded(Path("/tmp/repo"), ["lfs", "spy"])
        self.assertEqual({key: value for key, value in git.env.items() if key.startswith("GIT_")}, {
            "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull, "GIT_LFS_SKIP_SMUDGE": "1",
            "GIT_NO_LAZY_FETCH": "1", "GIT_TERMINAL_PROMPT": "0"})
        settings = dict(option.split("=", 1) for option in git.options[1::2])
        self.assertEqual(git.options[0::2], ["-c"] * len(settings))
        self.assertEqual((settings["core.hooksPath"], settings["core.fsmonitor"], settings["submodule.recurse"],
                          settings["filter.lfs.process"], settings["filter.lfs.smudge"], settings["filter.spy.clean"],
                          settings["filter.spy.required"]), (os.devnull, "false", "false", "", "", "", "false"))

    def test_filters_are_listed_from_the_repository_itself(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            ours, other = Path(temp) / "ours", Path(temp) / "other"
            for repo, name in ((ours, "ours"), (other, "other")):
                subprocess.run(["git", "init", "-q", str(repo)], check=True)
                subprocess.run(["git", "-C", str(repo), "config", f"filter.{name}.smudge", "cat"], check=True)
            # The operator's environment may point Git at another repository: the listing does not follow it.
            with mock.patch.dict(os.environ, {"GIT_DIR": str(other / ".git")}):
                self.assertEqual(rb.repository_filters(ours), ["lfs", "ours"])

    def test_a_child_path_finds_nothing_in_the_worktree(self) -> None:
        worktree = Path("/tmp/work/tree")
        self.assertEqual(rb.safe_path(f":bin:./x:/usr/bin:{worktree}:{worktree}/bin:/tmp/work/other:/usr/bin:",
                                      worktree), "/usr/bin:/tmp/work/other")
        with tempfile.TemporaryDirectory() as temp:
            tree = Path(temp) / "tree"
            (tree / "bin").mkdir(parents=True)
            (Path(temp) / "link").symlink_to(tree / "bin")  # outside as written, inside once resolved
            self.assertEqual(rb.safe_path(f"{temp}/link:/usr/bin", tree), "/usr/bin")

    def test_a_child_runs_the_pinned_copy_and_imports_nothing_from_the_merge(self) -> None:
        with tempfile.TemporaryDirectory() as temp:
            pinned, worktree = Path(temp) / "pinned", Path(temp) / "worktree"
            (pinned / "scripts").mkdir(parents=True)
            (worktree / "scripts").mkdir(parents=True)
            (pinned / "scripts" / "probe.py").write_text(
                "import sys\nfrom pathlib import Path\nimport helper\n"
                "print('pinned', helper.WHO, Path(__file__).resolve().parent.parent.name, sys.argv[1:])\n"
                "here = str(Path(__file__).resolve().parent)\n"
                "print('worktree on sys.path after helper:', here in sys.path)\n"
                "sys.path.insert(0, here)\n"
                "try:\n    import shadow\n    print('shadow imported')\n"
                "except ImportError as error:\n    print('shadow refused')\n")
            # helper puts its own folder, the worktree's scripts/, on sys.path, as the checker does
            (pinned / "scripts" / "helper.py").write_text(
                "import sys\nfrom pathlib import Path\nsys.path.insert(0, str(Path(__file__).resolve().parent))\n"
                "WHO = 'pinned helper'\n")
            (worktree / "scripts" / "probe.py").write_text("print('the merge ran')\n")
            (worktree / "scripts" / "helper.py").write_text("WHO = 'the merge'\n")
            (worktree / "scripts" / "shadow.py").write_text("print('the merge ran')\n")
            done = subprocess.run([sys.executable, "-I", str(SCRIPTS / "remerge_bookkeeping.py"), "_pinned",
                                   str(pinned), str(worktree), "run", "probe", "--flag"], capture_output=True,
                                  text=True, check=False, cwd=worktree)
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertEqual(done.stdout, "pinned pinned helper worktree ['--flag']\n"
                                          "worktree on sys.path after helper: False\nshadow refused\n")
            # A module of the worktree that links outside it is the worktree's all the same.
            (Path(temp) / "outside.py").write_text("print('the merge ran')\n")
            (worktree / "scripts" / "linked.py").symlink_to(Path(temp) / "outside.py")
            finder = rb.PinnedFinder(pinned / "scripts", worktree)
            with self.assertRaises(ImportError):
                finder.find_spec("linked", [str(worktree / "scripts")])
            self.assertIsNone(finder.find_spec("json"))

    def test_kinds(self) -> None:
        self.assertEqual(rb.kind_of("provenance/formal-math-sync.d/MathlibExt/Algebra.json"), "provenance")
        self.assertEqual(rb.kind_of("provenance/formal-math-sync.d/MathlibExt/Algebra/X.lean.json"), "provenance")
        self.assertEqual(rb.kind_of("blueprint/links/Algebra.jsonl"), "links")
        self.assertEqual(rb.kind_of("blueprint/links/roadmap/Algebra/README.jsonl"), "links")
        self.assertIsNone(rb.kind_of("blueprint/links/roadmap/Algebra/x.jsonl"))
        self.assertEqual(rb.kind_of("blueprint/roadmap/Algebra/rings/README.md"), "folder-page")
        for path in ("MathlibExt/Algebra/X.lean", "blueprint/roadmap/Algebra/page.md", "blueprint/coverage/README.md",
                     "provenance/functional-analysis/source-revisions.json", "scripts/check.sh"):
            with self.subTest(path=path):
                self.assertIsNone(rb.kind_of(path))


if __name__ == "__main__":
    unittest.main()
