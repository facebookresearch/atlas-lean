"""The Website workflow's check of the published site, run against local repositories.

.github/workflows/website.yml publishes a commit's site only over one built from that commit or an ancestor of it; any
other published site stays. The step that decides runs here as GitHub runs it, under bash -e, with a stand-in for curl
that serves the published tasks.json, and git reading a local origin in place of GitHub.

Run with: python3 -m unittest discover -s scripts/checks -p test_website_workflow.py
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
WORKFLOW = ROOT / ".github" / "workflows" / "website.yml"
REPOSITORY = "example/site"
CURL = """#!/bin/bash
while (( $# )); do [[ $1 == --output ]] && out=$2; shift; done
if [[ -n "${FAKE_TASKS:-}" ]]; then cp "$FAKE_TASKS" "$out"; echo 200; else echo 404; fi
"""
# What a refusal asks for.
FIX = ("Publish a descendant of the site's commit; or, if the site names an id from before the rewrite, set OLD_ID to "
       "it and NEW_ID to the commit's new id in website.yml.")


def published_site_check() -> str:
    """The script of the step that checks the commit of the published site."""
    step = WORKFLOW.read_text().split("      - name: Check the commit of the published site\n", 1)[1]
    lines = []
    for line in step.split("        run: |\n", 1)[1].splitlines():
        if line.strip() and not line.startswith(" " * 10):
            break
        lines.append(line[10:])
    return "\n".join(lines) + "\n"


def replaced(live: str, commit: str) -> str:
    return f"The published site is of {live}, an ancestor of {commit}."


def stays(live: str, commit: str) -> str:
    return f"::error::The published site is of {live}, which is not an ancestor of {commit}: it stays. {FIX}"


def not_held(live: str, commit: str) -> str:
    return (f"::error::The published site names {live}, which this repository does not hold, so {commit} can't replace "
            f"it: it stays. {FIX}")


@unittest.skipUnless(all(shutil.which(tool) for tool in ("bash", "git", "jq")), "needs bash, git and jq")
class PublishedSite(unittest.TestCase):
    """The rewrite of main's history made OLD_ONE, OLD_TWO and OLD_THREE again as ONE, TWO and THREE, without a file it
    dropped; main went on to LATER, and SIDE branches off ONE. The origin holds both histories, all but OLD_GONE, the
    old history's last commit."""

    OLD_IDS_THAT_STAY = ("OLD_ONE", "OLD_TWO", "OLD_THREE")

    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.root = root = Path(temp.name)
        origin = root / "origin.git"
        github = f"https://github.com/{REPOSITORY}.git"
        (root / "gitconfig").write_text(f'[url "{origin.as_uri()}"]\n\tinsteadOf = {github}\n')
        (root / "bin").mkdir()
        (root / "bin" / "curl").write_text(CURL)
        (root / "bin" / "curl").chmod(0o755)
        # git reads the local origin alone (GIT_ALLOW_PROTOCOL), and only what the step asks for (GIT_NO_LAZY_FETCH).
        cls.env = {"PATH": f"{root / 'bin'}:{os.environ['PATH']}", "HOME": str(root), "GIT_CONFIG_NOSYSTEM": "1",
                   "GIT_CONFIG_GLOBAL": str(root / "gitconfig"), "GIT_ALLOW_PROTOCOL": "file", "GIT_NO_LAZY_FETCH": "1",
                   "GITHUB_REPOSITORY": REPOSITORY, "SITE_URL": "https://example.invalid/site/"}

        def git(*args: str, data: str = "") -> str:
            command = ["git", "-c", "user.name=t", "-c", "user.email=t", "-C", str(origin), *args]
            return subprocess.run(command, env=cls.env, input=data, check=True, capture_output=True,
                                  text=True).stdout.strip()

        def commit(tree: str, message: str, *parents: str) -> str:
            return git("commit-tree", tree, "-m", message, *(arg for parent in parents for arg in ("-p", parent)))

        subprocess.run(["git", "init", "-q", "--bare", str(origin)], env=cls.env, check=True)
        git("config", "uploadpack.allowFilter", "true")
        dropped = git("hash-object", "-w", "--stdin", data="a file the rewrite dropped\n")
        before, since = git("mktree", data=f"100644 blob {dropped}\tdropped.txt\n"), git("mktree")
        first = commit(since, "first")
        cls.OLD_ONE = commit(before, "one", first)
        cls.OLD_TWO = commit(before, "two", cls.OLD_ONE)
        cls.OLD_THREE = commit(before, "three", cls.OLD_TWO)
        # Without -w, hash-object gives the commit's id and stores nothing; with it, a commit whose parent is not there.
        text = "tree {}\nparent {}\nauthor t <t> 0 +0000\ncommitter t <t> 0 +0000\n\ngone\n"
        cls.OLD_GONE = git("hash-object", "-t", "commit", "--stdin", data=text.format(before, cls.OLD_THREE))
        cls.BROKEN = git("hash-object", "-t", "commit", "--stdin", "-w", data=text.format(before, cls.OLD_GONE))
        cls.ONE = commit(since, "one", first)
        cls.TWO = commit(since, "two", cls.ONE)
        cls.THREE = commit(since, "three", cls.TWO)
        cls.LATER = commit(since, "later", cls.THREE)
        cls.SIDE = commit(since, "side", cls.ONE)
        for ref, target in (("heads/main", cls.LATER), ("heads/side", cls.SIDE), ("tags/old-main", cls.OLD_THREE)):
            git("update-ref", f"refs/{ref}", target)

    def script(self) -> str:
        return published_site_check()

    def assert_check(self, live: str | None, commit: str, status: int, *lines: str) -> None:
        """The step ends with `status` and says `lines` when the published tasks.json names `live` (None: there is no
        such file) and the site of `commit` is to be published."""
        runner = Path(tempfile.mkdtemp(dir=self.root))
        env = dict(self.env, RUNNER_TEMP=str(runner), COMMIT=commit)
        if live is not None:
            (runner / "published.json").write_text(json.dumps({"commit": live}))
            env["FAKE_TASKS"] = str(runner / "published.json")
        done = subprocess.run(["bash", "-e", "-c", self.script()], env=env, capture_output=True, text=True)
        self.assertEqual((done.returncode, done.stdout.splitlines()), (status, list(lines)), done.stderr)

    def test_a_site_of_an_ancestor_is_replaced(self):
        for live in (self.ONE, self.TWO, self.THREE, self.LATER):
            with self.subTest(live=live):
                self.assert_check(live, self.LATER, 0, replaced(live, self.LATER))

    def test_a_later_or_diverged_site_stays(self):
        for live, commit in ((self.LATER, self.THREE), (self.TWO, self.ONE), (self.SIDE, self.LATER)):
            with self.subTest(live=live):
                self.assert_check(live, commit, 1, stays(live, commit))

    def test_a_site_named_by_an_id_from_before_the_rewrite_stays(self):
        for name in self.OLD_IDS_THAT_STAY:
            with self.subTest(name):
                live = getattr(self, name)
                self.assert_check(live, self.LATER, 1, stays(live, self.LATER))

    def test_a_site_whose_commit_the_repository_no_longer_holds_stays(self):
        self.assert_check(self.OLD_GONE, self.LATER, 1, not_held(self.OLD_GONE, self.LATER))

    def test_a_site_stays_when_a_fetch_fails(self):
        self.assert_check(self.BROKEN, self.LATER, 1, f"::error::Fetching the published site's commit {self.BROKEN} "
                                                      f"(to compare with {self.LATER}) failed.")
        self.assert_check(self.LATER, self.BROKEN, 1, f"::error::Fetching the history of {self.BROKEN} failed.")

    def test_with_no_published_site_there_is_nothing_to_compare(self):
        self.assert_check(None, self.LATER, 0, "No published tasks.json: nothing to compare with.")


class PublishedBeforeTheRewrite(PublishedSite):
    """All of the above again, and the one site named by an old id that is replaced: with the step's OLD_ID and NEW_ID
    set to OLD_TWO and TWO. This class goes when those two ids do."""

    OLD_IDS_THAT_STAY = ("OLD_ONE", "OLD_THREE")
    IDS = re.compile(r'(?m)^( *)OLD_ID="([0-9a-f]*)" NEW_ID="([0-9a-f]*)"$')

    def setUp(self):
        self.ids = self.OLD_TWO, self.TWO

    def script(self) -> str:
        script, count = self.IDS.subn(r'\g<1>OLD_ID="{}" NEW_ID="{}"'.format(*self.ids), published_site_check())
        self.assertEqual(count, 1)
        return script

    def read_as_new(self, old: str) -> str:
        return f"::notice::The published site names {old}, which is {self.TWO} since main's history was rewritten."

    def test_the_workflow_s_ids_are_both_empty_or_two_full_commit_ids(self):
        (_, old, new), = self.IDS.findall(published_site_check())
        if old or new:
            self.assertRegex(old, r"\A[0-9a-f]{40}\Z")
            self.assertRegex(new, r"\A[0-9a-f]{40}\Z")
            self.assertNotEqual(old, new)

    def test_the_old_id_is_read_as_the_new_one(self):
        # Whether the repository still holds the commit by its old id does not matter: the step never asks for it.
        for old in (self.OLD_TWO, self.OLD_GONE):
            self.ids = old, self.TWO
            for commit in (self.TWO, self.LATER):
                with self.subTest(old=old, commit=commit):
                    self.assert_check(old, commit, 0, self.read_as_new(old), replaced(self.TWO, commit))

    def test_the_old_id_s_site_stays_unless_the_new_id_is_an_ancestor(self):
        for commit in (self.ONE, self.SIDE):
            with self.subTest(commit=commit):
                self.assert_check(self.OLD_TWO, commit, 1, self.read_as_new(self.OLD_TWO), stays(self.TWO, commit))

    def test_an_id_one_digit_off_the_old_one_stays(self):
        other = {digit: "1" if digit == "0" else "0" for digit in "0123456789abcdef"}
        for live in (other[self.OLD_TWO[0]] + self.OLD_TWO[1:], self.OLD_TWO[:-1] + other[self.OLD_TWO[-1]]):
            with self.subTest(live=live):
                self.assert_check(live, self.LATER, 1, not_held(live, self.LATER))


if __name__ == "__main__":
    unittest.main()
