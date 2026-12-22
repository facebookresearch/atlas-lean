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
            ".gitignore": ".lake/\n",
            "lean-toolchain": "leanprover/lean4:v4.36.0\n",
            "lake-manifest.json": json.dumps({"version": "1.3.0", "packagesDir": ".lake/packages",
                                               "packages": [], "name": "fixture", "lakeDir": ".lake",
                                               "fixedToolchain": False}),
            "lakefile.toml": ('name = "fixture"\n[leanOptions]\nautoImplicit = false\n'
                              'relaxedAutoImplicit = false\n[[lean_lib]]\nname = "MathlibExt"\nsrcDir = "library"\n'
                              'globs = ["MathlibExt.+"]\n'),
            "library/MathlibExt/A.lean": "def sample : Nat := 0\n",
            "library/CSLibExt/B.lean": "public import MathlibExt.A\n",
            "library/PhyslibExt/Sub/C.lean": "def other : Nat := 0\n",
            "library/Domains/D.lean": "theorem another : True := trivial\n",
            "library/WantedExt/E.lean": "def wanted : Nat := 0\n",
            "library/tests/MathlibExtTest/F.lean": "def test : Nat := 0\n",
            "TauCeti/G.lean": "def wrongRepo : Nat := 0\n",
        }.items():
            path = self.repo / source
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_text(contents)
        self.git("add", ".")
        self.git("commit", "-qm", "fixture")
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.bin = root / "bin"
        self.bin.mkdir()
        self.env["PATH"] = str(self.bin) + os.pathsep + os.environ["PATH"]
        lake = self.bin / "lake"
        lake.write_text(f'#!{sys.executable}\n'
                        'import json, os, pathlib, sys\n'
                        'args = sys.argv[1:]\n'
                        'if lean := os.environ.get("ATLAS_REDTEAM_TEST_LEAN"):\n'
                        '    lake = str(pathlib.Path(lean).with_name("lake"))\n'
                        '    os.execv(lake, [lake, *args])\n'
                        'if args == ["env", "lean", "--short-version"]:\n'
                        '    print("4.36.0")\n'
                        'elif args[:4] == ["--no-cache", "--rehash", "--json", "query"]:\n'
                        '    mod = args[-1].removeprefix("+").removesuffix(":olean")\n'
                        '    source = pathlib.Path("library/" + mod.replace(".", "/") + ".lean").read_text()\n'
                        '    rows = json.loads(os.environ["LEAN_FIXTURES"])[source]\n'
                        '    print(json.dumps(json.dumps(rows)))\n'
                        'else:\n'
                        '    assert args[:3] == ["env", "lean", "--run"]\n'
                        '    pathlib.Path(args[-1]).write_text(args[-2])\n')
        lake.chmod(0o755)
        self.env["LEAN_FIXTURES"] = json.dumps({"def sample : Nat := 0\n": ["sample@L1"]})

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
        self.assertEqual([row["file"] for row in rows], ["library/MathlibExt/A.lean", "library/PhyslibExt/Sub/C.lean",
                                                        "library/CSLibExt/B.lean", "library/Domains/D.lean"])
        self.assertEqual((rows[0]["defs"], rows[0]["importers"], rows[0]["score"]), (1, 1, 4))
        self.assertEqual([row["file"] for row in self.queue("--under", "library/Domains/")], ["library/Domains/D.lean"])
        row = {"id": "RT-test", "file": "library/Domains/D.lean", "decl": "another", "category": "generality",
               "severity": "MAJOR", "status": "suspected", "claim": "test claim", "pattern": "test",
               "rubric": "generality"}
        self.run_command("finding", json.dumps(row))
        self.assertEqual((self.queue()[0]["file"], self.queue()[0]["tier"]), ("library/Domains/D.lean", 0))
        self.run_command("finding", json.dumps({"id": "RT-test", "status": "confirmed"}), code=1)
        receipt = {"id": "RT-test", "status": "confirmed", "evidence": {"lean": "fixture", "result": "compiles"},
                   "astra": {"model": "gpt-6.2-sol", "verdict": "disagrees", "summary": "fixture"},
                   "resolution": "fixture"}
        self.run_command("finding", json.dumps(receipt))
        tally = json.loads(self.run_command("tally", "--json").stdout)
        self.assertEqual((tally["wins"], tally["queued_topics"]), (1, 1))

    def inventory(self, path="library/MathlibExt/A.lean", *args):
        return json.loads(self.run_command("inventory", path, *args).stdout)

    def complete_audit(self, path="library/MathlibExt/A.lean", *args):
        row = self.inventory(path, *args)
        row["matrix"] = {key: dict.fromkeys(CATEGORIES, "ok") for key in row["matrix"]}
        return row

    def test_full_matrix_and_no_tau_ceti_publication(self):
        self.assertFalse(RUNNER.with_name("review_site.py").exists())
        row = self.complete_audit()
        cells = row["matrix"]["sample@L1"]
        row["matrix"]["sample@L1"] = {"generality": "ok"}
        self.assertIn("category", self.run_command("audit", json.dumps(row), code=1).stderr)
        row["matrix"]["sample@L1"] = cells
        row["yes"] = {"sample": {}}
        self.assertIn("does not publish", self.run_command("audit", json.dumps(row), code=1).stderr)
        del row["yes"]
        self.run_command("claim", "acquire", row["file"])
        self.run_command("audit", json.dumps(row))
        self.assertNotIn("library/MathlibExt/A.lean", {item["file"] for item in self.queue()})
        self.run_command("reviews", code=2)
        self.run_command("yes", code=2)

    def test_audit_needs_both_namespaced_declarations(self):
        path = "library/MathlibExt/A.lean"
        source = ("namespace A\n/- outer /- nested -/\ntheorem ghost : True := trivial\n-/\n"
                  "/- before -/ theorem foo : True := trivial\nend A\n"
                  "namespace B\ntheorem foo : True := trivial\nend B\n")
        (self.repo / path).write_text(source)
        keys = ("A.foo@L5", "B.foo@L8")
        self.env["LEAN_FIXTURES"] = json.dumps({source: keys})
        self.git("commit", "-qam", "duplicate short names and comments")
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.run_command("claim", "acquire", path)
        full = self.complete_audit(path)
        self.assertEqual(set(full["matrix"]), {"(file)", *keys})
        for key in keys:
            partial = dict(full, matrix={k: v for k, v in full["matrix"].items() if k != key})
            self.assertIn("no verdicts for " + key, self.run_command("audit", json.dumps(partial), code=1).stderr)
        self.run_command("audit", json.dumps(full))
        (self.repo / path).write_text("theorem malformed : True :=\n")
        self.git("commit", "-qam", "malformed source")
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.assertIn("could not verify the inventory", self.run_command("inventory", path, "--ref", "HEAD",
                                                                       code=1).stderr)

    def test_audit_needs_current_claim_for_the_pinned_revision(self):
        original = self.complete_audit()
        path = original["file"]
        self.assertIn("claim the file", self.run_command("audit", json.dumps(original), code=1).stderr)
        self.run_command("claim", "acquire", path, "--ttl", "-120")
        self.assertIn("unexpired claimant", self.run_command("audit", json.dumps(original), code=1).stderr)
        self.run_command("claim", "acquire", path, owner="successor")
        self.assertIn("unexpired claimant", self.run_command("audit", json.dumps(original), code=1).stderr)
        self.git("commit", "--allow-empty", "-qm", "new revision with the same file")
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        self.run_command("claim", "renew", path, owner="successor")
        self.assertIn("pinned commit and blob", self.run_command("audit", json.dumps(original),
                                                                  owner="successor", code=1).stderr)
        self.assertIn("different revision", self.run_command("audit", json.dumps(self.complete_audit()),
                                                               owner="successor", code=1).stderr)
        self.assertEqual(json.loads(self.run_command("tally", "--json").stdout)["files_audited"], 0)
        self.assertIn("clean checkout at pinned revision", self.run_command(
            "audit", json.dumps(original), "--ref", original["main"], owner="successor", code=1).stderr)
        self.git("switch", "--quiet", "--detach", original["main"])
        self.run_command("audit", json.dumps(original), "--ref", original["main"], owner="successor")

    def test_inventory_checks_local_imports_at_the_pinned_revision(self):
        path = "library/MathlibExt/A.lean"
        dep = self.repo / "library/MathlibExt/Dependency.lean"
        source = "import MathlibExt.Dependency\ntheorem usesDependency : PinnedFact := pinnedProof\n"
        (self.repo / path).write_text(source)
        old_dep = "abbrev PinnedFact := True\ntheorem pinnedProof : PinnedFact := trivial\n"
        dep.write_text(old_dep)
        self.git("add", "--", "library/MathlibExt")
        self.git("commit", "-qm", "source with a local import")
        old = self.git("rev-parse", "HEAD")
        self.git("update-ref", "refs/remotes/origin/main", old)
        self.env["LEAN_FIXTURES"] = json.dumps({source: ["usesDependency@L2"]})
        self.assertIn("usesDependency@L2", self.inventory(path, "--ref", old)["matrix"])
        dep.write_text("abbrev PinnedFact := False\n")
        self.assertIn("clean checkout at pinned revision", self.run_command(
            "inventory", path, "--ref", old, code=1).stderr)
        self.git("commit", "-qam", "change only the imported module")
        self.assertEqual(self.git("diff", "--name-only", old, "HEAD"), "library/MathlibExt/Dependency.lean")
        self.assertIn("clean checkout at pinned revision", self.run_command(
            "inventory", path, "--ref", old, code=1).stderr)
        self.assertIn("not on refreshed origin/main", self.run_command(
            "inventory", path, "--ref", "HEAD", code=1).stderr)
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        if os.environ.get("ATLAS_REDTEAM_TEST_LEAN"):
            error = self.run_command("inventory", path, "--ref", "HEAD", code=1).stderr
            self.assertIn("pinnedProof", error)
        self.git("switch", "--quiet", "--detach", old)
        self.assertIn("usesDependency@L2", self.inventory(path, "--ref", old)["matrix"])

    def test_inventory_uses_atlas_lake_options(self):
        path = "library/MathlibExt/A.lean"
        (self.repo / path).write_text("def implicitFixture (x : α) := x\n")
        self.git("commit", "-qam", "requires default autoImplicit")
        self.git("update-ref", "refs/remotes/origin/main", "HEAD")
        if lean := os.environ.get("ATLAS_REDTEAM_TEST_LEAN"):
            subprocess.run([lean, path], cwd=self.repo, env=self.env, check=True, capture_output=True)
        error = self.run_command("inventory", path, "--ref", "HEAD", code=1).stderr
        self.assertIn("could not verify the inventory", error)
        if os.environ.get("ATLAS_REDTEAM_TEST_LEAN"):
            self.assertIn("Unknown identifier `α`", error)

    def test_live_queue_checks_later_pr_and_file_pages(self):
        def page(nodes, total, cursor=None):
            return {"nodes": nodes, "totalCount": total,
                    "pageInfo": {"hasNextPage": cursor is not None, "endCursor": cursor}}

        first_path = {"path": "README.md"}
        hidden_path = {"path": "library/MathlibExt/A.lean"}
        revision = {"baseRefOid": "a" * 40, "headRefOid": "b" * 40}
        stub = {
            "": {"pullRequests": page([dict(revision, number=7, files=page([first_path], 1))], 2, "next")},
            "next": {"pullRequests": page([dict(revision, number=9, files=page([first_path], 2, "more"))], 2)},
            "9": {"pullRequest": dict(revision, files=page([first_path], 2, "files"))},
            "9files": {"pullRequest": dict(revision, files=page([hidden_path], 2))},
        }
        self.gh_fixture(pages=stub)
        self.assertEqual(json.loads(self.run_command("next", "--under", hidden_path["path"], "--json").stdout), [])
        stub["9files"]["pullRequest"]["headRefOid"] = "c" * 40
        self.gh_fixture(pages=stub)
        self.assertIn("PR #9: base or head changed", self.run_command("next", "--json", code=2).stderr)
        stub["9files"]["pullRequest"] = dict(revision, files=page([], 2))
        self.gh_fixture(pages=stub)
        self.assertIn("coverage is incomplete", self.run_command("next", "--json", code=2).stderr)

    def test_null_pr_files_fall_back_to_exact_merge_base_diff(self):
        path = "library/MathlibExt/A.lean"
        base = self.git("rev-parse", "HEAD")
        (self.repo / path).unlink()
        self.git("commit", "-qam", "PR removes the candidate file")
        head = self.git("rev-parse", "HEAD")
        # Redirect only this fixture's canonical Git reads to its local object store.
        self.env.update(GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0=f"url.{self.repo.as_uri()}.insteadOf",
                        GIT_CONFIG_VALUE_0="https://github.com/facebookresearch/atlas-lean.git")
        page = {"pullRequests": {"totalCount": 1, "pageInfo": {"hasNextPage": False},
                                 "nodes": [{"number": 7289, "baseRefOid": base, "headRefOid": head, "files": None}]}}
        compare = f"repos/facebookresearch/atlas-lean/compare/{base}...{head}?per_page=1"
        rest = {compare: {"base_commit": {"sha": base}, "merge_base_commit": {"sha": base}},
                "repos/facebookresearch/atlas-lean/pulls/7289": {"base": {"sha": base}, "head": {"sha": head},
                                                                 "state": "open"}}
        self.gh_fixture(pages={"": page}, rest=rest)
        self.assertEqual(json.loads(self.run_command("next", "--under", path, "--json").stdout), [])
        rest[compare]["merge_base_commit"]["sha"] = "0" * 40
        self.gh_fixture(pages={"": page}, rest=rest)
        self.assertIn("PR #7289:", self.run_command("next", "--json", code=2).stderr)

    def test_claims_use_local_git_and_exclude_second_owner(self):
        path = "library/MathlibExt/A.lean"
        self.run_command("claim", "acquire", path)
        ref = "refs/atlas-redteam-claims/redteam/" + path
        self.assertTrue(self.git("rev-parse", "--verify", ref))
        self.run_command("claim", "acquire", path, owner="test-other", code=1)
        self.run_command("claim", "renew", path)
        self.run_command("claim", "release", path)
        self.assertEqual(self.git("for-each-ref", "--format=%(refname)", "refs/atlas-redteam-claims/"), "")

    def test_claims_refuse_public_atlas_remote(self):
        path = "library/MathlibExt/A.lean"
        public = "https://github.com/facebookresearch/atlas-lean.git"
        self.env["GIT_ALLOW_PROTOCOL"] = "file"
        self.git("remote", "add", "origin", public)
        # Command-line Git config reaches the separate claims Git directory too.
        self.env.update(GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0=f"url.{public}.pushInsteadOf",
                        GIT_CONFIG_VALUE_0="https://example.invalid/claims")
        for remote in ("https://github.com/facebookresearch/atlas-lean", public + "/",
                       "git@github.com:FacebookResearch/Atlas-Lean.git",
                       "ssh://git@github.com:22/facebookresearch/atlas-lean/",
                       "origin", "https://example.invalid/claims"):
            with self.subTest(remote=remote):
                result = self.run_command("--remote", remote, "claim", "acquire", path, code=1)
                self.assertIn("not the public ATLAS repository", result.stderr)
        self.assertEqual(self.git("for-each-ref", "refs/atlas-redteam-claims/"), "")
        self.run_command("--remote", str(self.repo / ".git"), "claim", "acquire", path)
        self.assertTrue(self.git("rev-parse", "--verify", "refs/atlas-redteam-claims/redteam/" + path))

    def gh_fixture(self, data=None, pages=None, rest=None):
        bin_dir = Path(self.tmp.name) / "bin"
        bin_dir.mkdir(exist_ok=True)
        script = bin_dir / "gh"
        self.env["PATH"] = str(bin_dir) + os.pathsep + os.environ["PATH"]
        self.env["GH_FIXTURE"] = json.dumps(data)
        self.env["GH_REST"] = json.dumps(rest or {})
        empty = {"totalCount": 0, "nodes": [], "pageInfo": {"hasNextPage": False, "endCursor": None}}
        self.env["GH_PAGES"] = json.dumps(pages or {"": {"pullRequests": empty}})
        script.write_text(f'#!{sys.executable}\n'
                          'import json, os, sys\n'
                          'command = sys.argv[1:3]\n'
                          'if command == ["api", "graphql"]:\n'
                          '    params = dict(arg.split("=", 1) for arg in sys.argv[3:] if "=" in arg)\n'
                          '    key = params.get("number", "") + params.get("endCursor", "")\n'
                          '    page = json.loads(os.environ["GH_PAGES"])[key]\n'
                          '    print(json.dumps({"data": {"repository": page}}))\n'
                          'elif command == ["pr", "view"]:\n'
                          '    print(os.environ["GH_FIXTURE"])\n'
                          'elif command == ["api", "user"]:\n'
                          '    print("fixture-user")\n'
                          'elif command[:1] == ["api"]:\n'
                          '    print(json.dumps(json.loads(os.environ["GH_REST"])[command[1]]))\n'
                          'else:\n'
                          '    sys.exit(1)\n')
        script.chmod(0o755)

    def test_expired_claim_is_visible_and_can_be_recovered(self):
        self.gh_fixture(None)
        path = "library/MathlibExt/A.lean"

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
        path = "library/MathlibExt/A.lean"
        partial = self.inventory(path)
        partial["matrix"] = {"sample@L1": {"generality": "ok"}}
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
        self.run_command("claim", "acquire", path, owner="successor")
        self.run_command("audit", json.dumps(self.complete_audit(path)), owner="successor")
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
        path = "library/MathlibExt/A.lean"
        ref = "refs/atlas-redteam-claims/redteam/" + path
        commit = self.git("commit-tree", "HEAD^{tree}", "-m", '{"owner":"test-owner","expires_at":1}',
                          "-m", "unexpected extra paragraph")
        self.git("update-ref", ref, commit)
        result = self.run_command("next", "--under", path, "--json", owner="successor")
        self.assertEqual(json.loads(result.stdout), [])
        self.run_command("claim", "acquire", path, owner="successor", code=1)

    def test_repair_pr_lifecycle_never_infers_landing_from_closure(self):
        path = "library/MathlibExt/A.lean"
        finding = {"id": "RT-test", "file": path, "decl": "sample", "category": "generality",
                   "severity": "MINOR", "status": "confirmed", "claim": "fixture", "pattern": "test",
                   "rubric": "generality"}
        self.run_command("finding", json.dumps(finding))
        self.assertIn("only the finding owner", self.run_command(
            "finding", json.dumps({"id": "RT-test", "claim": "wrong owner"}), owner="another", code=1).stderr)
        for update in ({"owner": "another"}, {"status": "pr-open", "pr": 123},
                       {"status": "landed", "pr": 123}, {"pr_head": "0" * 40}):
            self.assertIn("use track-pr and sync", self.run_command(
                "finding", json.dumps(dict(update, id="RT-test")), code=1).stderr)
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
