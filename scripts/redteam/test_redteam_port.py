"""Offline integration checks for the Tau Ceti red-team port (no Lean, gh or judge)."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


RUNNER = Path(__file__).resolve().parent / "upstream/scripts/redteam.py"
CATEGORIES = ("correctness", "generality", "reuse", "proof", "naming", "api", "docs", "hygiene")


class RedteamPortTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        root = Path(self.tmp.name)
        self.repo = root / "checkout"
        self.repo.mkdir()
        self.ledger = root / "ledger"
        self.env = dict(os.environ, REDTEAM_LEDGER=str(self.ledger), REDTEAM_OWNER="test-owner",
                        GIT_AUTHOR_NAME="Fixture", GIT_AUTHOR_EMAIL="test@example.invalid",
                        GIT_COMMITTER_NAME="Fixture", GIT_COMMITTER_EMAIL="test@example.invalid")
        self.git("init", "-q", "-b", "main")
        for source, contents in {
            "MathlibExt/A.lean": "def sample : Nat := 0\n",
            "CSLibExt/B.lean": "public import MathlibExt.A\n",
            "PhyslibExt/Sub/C.lean": "def other : Nat := 0\n",
            "Domains/D.lean": "theorem another : True := trivial\n",
            "WantedExt/E.lean": "def wanted : Nat := 0\n",
            "MathlibExtTest/F.lean": "def test : Nat := 0\n",
            "TauCeti/G.lean": "def wrongRepo : Nat := 0\n",
        }.items():
            path = self.repo / source
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_text(contents)
        self.git("add", ".")
        self.git("commit", "-qm", "fixture")
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.repo, env=self.env, text=True).strip()

    def run_command(self, *args, owner=None, code=0):
        env = self.env if owner is None else dict(self.env, REDTEAM_OWNER=owner)
        result = subprocess.run([sys.executable, str(RUNNER), *args], cwd=self.repo, env=env,
                                text=True, capture_output=True, check=False)
        self.assertEqual(result.returncode, code, result.stdout + result.stderr)
        return result

    def queue(self, *args):
        return json.loads(self.run_command("next", "--offline", "--json", *args).stdout)

    def test_scope_score_and_suspected_priority(self):
        rows = self.queue()
        self.assertEqual([row["file"] for row in rows], ["MathlibExt/A.lean", "PhyslibExt/Sub/C.lean",
                                                        "CSLibExt/B.lean", "Domains/D.lean"])
        self.assertEqual((rows[0]["defs"], rows[0]["importers"], rows[0]["score"]), (1, 1, 4))
        self.assertEqual([row["file"] for row in self.queue("--under", "Domains/")], ["Domains/D.lean"])
        row = {"id": "RT-test", "file": "Domains/D.lean", "decl": "another", "category": "generality",
               "severity": "MAJOR", "status": "suspected", "claim": "test claim", "pattern": "test",
               "rubric": "generality"}
        self.run_command("finding", json.dumps(row))
        self.assertEqual((self.queue()[0]["file"], self.queue()[0]["tier"]), ("Domains/D.lean", 0))
        self.run_command("finding", json.dumps({"id": "RT-test", "status": "confirmed"}), code=1)
        receipt = {"id": "RT-test", "status": "confirmed", "evidence": {"lean": "fixture", "result": "compiles"},
                   "astra": {"model": "gpt-6.2-sol", "verdict": "disagrees", "summary": "fixture"},
                   "resolution": "fixture"}
        self.run_command("finding", json.dumps(receipt))
        tally = json.loads(self.run_command("tally", "--json").stdout)
        self.assertEqual((tally["wins"], tally["queued_topics"]), (1, 1))

    def test_full_matrix_and_no_tau_ceti_publication(self):
        cells = dict.fromkeys(CATEGORIES, "ok")
        row = {"file": "MathlibExt/A.lean", "matrix": {"(file)": cells, "sample": {"generality": "ok"}}}
        self.assertIn("category", self.run_command("audit", json.dumps(row), code=1).stderr)
        row["matrix"]["sample"] = cells
        row["yes"] = {"sample": {}}
        self.assertIn("does not publish", self.run_command("audit", json.dumps(row), code=1).stderr)
        del row["yes"]
        self.run_command("audit", json.dumps(row))
        self.assertNotIn("MathlibExt/A.lean", {item["file"] for item in self.queue()})
        self.run_command("reviews", code=2)
        self.run_command("yes", code=2)

    def test_claims_use_local_git_and_exclude_second_owner(self):
        path = "MathlibExt/A.lean"
        self.run_command("claim", "acquire", path)
        ref = "refs/atlas-redteam-claims/redteam/" + path
        self.assertTrue(self.git("rev-parse", "--verify", ref))
        self.run_command("claim", "acquire", path, owner="test-other", code=1)
        self.run_command("claim", "renew", path)
        self.run_command("claim", "release", path)
        self.assertEqual(self.git("for-each-ref", "--format=%(refname)", "refs/atlas-redteam-claims/"), "")

    def gh_fixture(self, data):
        bin_dir = Path(self.tmp.name) / "bin"
        bin_dir.mkdir(exist_ok=True)
        script = bin_dir / "gh"
        self.env["PATH"] = str(bin_dir) + os.pathsep + os.environ["PATH"]
        self.env["GH_FIXTURE"] = json.dumps(data)
        script.write_text('#!/bin/sh\ncase "$1 $2" in\n'
                          '  "pr list") exit 0;;\n'
                          '  "pr view") printf "%s\\n" "$GH_FIXTURE";;\n'
                          '  "api user") printf "fixture-user\\n";;\n'
                          '  *) exit 1;;\nesac\n')
        script.chmod(0o755)

    def test_expired_claim_is_visible_and_can_be_recovered(self):
        self.gh_fixture(None)
        path = "MathlibExt/A.lean"

        def ranked():
            return json.loads(self.run_command("next", "--under", path, "--json", owner="successor").stdout)

        self.assertEqual([x["file"] for x in ranked()], [path])
        self.run_command("claim", "acquire", path, "--ttl", "-120")
        self.assertEqual([x["file"] for x in ranked()], [path])
        self.run_command("claim", "acquire", path, owner="successor")
        self.assertEqual(ranked(), [])
        self.run_command("claim", "acquire", path, code=1)

    def test_checkpoint_is_recovered_by_successor_at_same_commit_only(self):
        root = Path(self.tmp.name)
        bare = root / "ledger.git"
        self.git("init", "--bare", "-q", "-b", "main", str(bare))
        self.git("clone", "-q", str(bare), str(self.ledger))
        subprocess.run(["git", "commit", "--allow-empty", "-qm", "seed"], cwd=self.ledger,
                       env=self.env, check=True)
        subprocess.run(["git", "push", "-q", "origin", "main"], cwd=self.ledger,
                       env=self.env, check=True)
        path = "MathlibExt/A.lean"
        partial = {"file": path, "matrix": {"sample": {"generality": "ok"}}}
        (self.ledger / "private-scratch.txt").write_text("not a ledger entry")
        self.env["REDTEAM_LEDGER_ENDPOINT"] = str(bare)
        self.run_command("checkpoint", "save", json.dumps(partial), code=1)
        self.run_command("claim", "acquire", path)
        self.run_command("checkpoint", "save", json.dumps(partial))
        self.run_command("claim", "release", path)
        successor = root / "successor"
        self.git("clone", "-q", str(bare), str(successor))
        self.assertFalse((successor / "private-scratch.txt").exists())
        self.assertFalse((successor / "claims.git").exists())
        self.env["REDTEAM_LEDGER"] = str(successor)
        result = json.loads(self.run_command("checkpoint", "load", path, owner="successor").stdout)
        self.assertEqual(result["matrix"], partial["matrix"])
        self.assertEqual(result["main"], self.git("rev-parse", "HEAD"))
        self.assertEqual(json.loads(self.run_command("tally", "--json").stdout)["files_audited"], 0)
        self.run_command("audit", json.dumps(partial), code=1)
        cells = dict.fromkeys(CATEGORIES, "ok")
        self.run_command("audit", json.dumps({"file": path, "matrix": {"(file)": cells, "sample": cells}}),
                         owner="successor")
        self.assertNotIn(path, {x["file"] for x in self.queue()})
        self.git("commit", "--allow-empty", "-qm", "new revision with the same blob")
        self.assertIsNone(json.loads(self.run_command("checkpoint", "load", path, "--ref", "HEAD").stdout))
        # Refuse split destinations and pre-existing unpublished work.
        self.git("-C", str(successor), "remote", "set-url", "--push", "origin", str(root / "not-authorised.git"))
        self.assertIn("identical fetch/push", self.run_command("tally", "--json", code=2).stderr)
        self.git("-C", str(successor), "remote", "set-url", "--push", "origin", str(bare))
        self.git("-C", str(successor), "commit", "--allow-empty", "-qm", "Unrelated local commit")
        self.assertIn("unpublished or divergent", self.run_command("tally", "--json", code=2).stderr)

    def test_malformed_lease_blocks_ranking_and_acquisition(self):
        self.gh_fixture(None)
        path = "MathlibExt/A.lean"
        ref = "refs/atlas-redteam-claims/redteam/" + path
        commit = self.git("commit-tree", "HEAD^{tree}", "-m", '{"owner":"test-owner","expires_at":1}',
                          "-m", "unexpected extra paragraph")
        self.git("update-ref", ref, commit)
        result = self.run_command("next", "--under", path, "--json", owner="successor")
        self.assertEqual(json.loads(result.stdout), [])
        self.run_command("claim", "acquire", path, owner="successor", code=1)

    def test_repair_pr_lifecycle_never_infers_landing_from_closure(self):
        path = "MathlibExt/A.lean"
        finding = {"id": "RT-test", "file": path, "decl": "sample", "category": "generality",
                   "severity": "MINOR", "status": "confirmed", "claim": "fixture", "pattern": "test",
                   "rubric": "generality"}
        self.run_command("finding", json.dumps(finding))
        head = self.git("rev-parse", "HEAD")
        marker = '<!--redteam:v1 {"owner":"test-owner","findings":["RT-test"]}-->'
        pr = {"state": "OPEN", "baseRefName": "main", "headRefOid": "0" * 40, "body": marker,
              "url": "https://github.com/facebookresearch/atlas-lean/pull/123", "author": {"login": "fixture-user"}}
        self.gh_fixture(pr)
        self.run_command("track-pr", "123", "RT-test", code=1)
        self.gh_fixture(dict(pr, headRefOid=head, body="invalid marker"))
        self.run_command("track-pr", "123", "RT-test", code=1)
        self.gh_fixture(dict(pr, headRefOid=head, author={"login": "someone-else"}))
        self.run_command("track-pr", "123", "RT-test", code=1)
        self.gh_fixture(dict(pr, headRefOid=head))
        self.run_command("track-pr", "123", "RT-test")
        self.run_command("track-pr", "123", "RT-test")
        self.assertEqual(json.loads(self.run_command("tally", "--json").stdout)["open"], 1)
        self.gh_fixture(dict(pr, headRefOid="a" * 40, state="MERGED"))
        self.assertIn("does not match", self.run_command("sync").stderr)
        self.gh_fixture(dict(pr, headRefOid=head, state="MERGED"))
        self.assertIn("0 changed", self.run_command("sync", owner="different-owner").stdout)
        self.gh_fixture(dict(pr, headRefOid=head, state="CLOSED"))
        self.run_command("sync")
        self.assertEqual(json.loads(self.run_command("tally", "--json").stdout)["landed"], 0)
        self.git("commit", "--allow-empty", "-qm", "Squashes #123 at " + "a" * 40)
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.run_command("sync")
        self.assertEqual(json.loads(self.run_command("tally", "--json").stdout)["landed"], 0)
        self.git("commit", "--allow-empty", "-qm", "Squashes #123 at " + head)
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.run_command("sync")
        tally = json.loads(self.run_command("tally", "--json").stdout)
        self.assertEqual((tally["open"], tally["landed"], tally["losses"]), (0, 1, 0))


if __name__ == "__main__":
    unittest.main()
