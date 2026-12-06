#!/usr/bin/env python3
"""Unit tests for pinned_bump.py and the bump guard workflow's API reads and CLA step.
No network, no git, no Lake. Run:
python3 scripts/bump/test_pinned_bump.py
"""

import contextlib
import hashlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import pinned_bump
from pinned_bump import GitHub, apply_pin_edits, current_tag, load_config, select_target

CONFIG = {
    "toolchain_repo": "leanprover/lean4",
    "deps": [
        {"name": "mathlib", "repo": "leanprover-community/mathlib4"},
        {"name": "cslib", "repo": "leanprover/cslib"},
    ],
    "doc_replacements": [
        {"path": "README.md", "pattern": "Lean-v[0-9]+\\.[0-9]+\\.[0-9]+",
         "replacement": "Lean-{target}"},
        {"path": "README.md", "pattern": 'alt="Lean v[0-9]+\\.[0-9]+\\.[0-9]+"',
         "replacement": 'alt="Lean {target}"'},
    ],
}

SHAS = {
    ("leanprover/lean4", "v4.35.0"): "1" * 40,
    ("leanprover/lean4", "v4.36.0"): "2" * 40,
    ("leanprover-community/mathlib4", "v4.35.0"): "3" * 40,
    ("leanprover-community/mathlib4", "v4.36.0"): "4" * 40,
    ("leanprover/cslib", "v4.35.0"): "5" * 40,
    ("leanprover/cslib", "v4.36.0"): "6" * 40,
    ("leanprover-community/physlib", "v4.35.0"): "7" * 40,
    ("leanprover-community/physlib", "v4.36.0"): "8" * 40,
    ("leanprover-community/repl", "v4.35.0"): "9" * 40,
    ("leanprover-community/repl", "v4.36.0"): "a" * 40,
}

BATTERIES = {
    "name": "batteries", "type": "git",
    "url": "https://github.com/leanprover-community/batteries",
    "rev": "b" * 40, "inputRev": "main", "inherited": False,
    "configFile": "lakefile.toml", "manifestFile": "lake-manifest.json",
}
QQ = {
    "name": "Qq", "type": "git",
    "url": "https://github.com/leanprover-community/quote4",
    "rev": "c" * 40, "inputRev": "master", "inherited": False,
    "configFile": "lakefile.toml", "manifestFile": "lake-manifest.json",
}


def upstream_manifest(names):
    pkgs = []
    if "batteries" in names:
        pkgs.append(dict(BATTERIES))
    if "Qq" in names:
        pkgs.append(dict(QQ))
    return {"version": "1.3.0", "packages": pkgs}


class FakeGitHub(GitHub):
    def __init__(self, *, tags, run_id=123, upstream=None, module_sources=None,
                 lakefiles=None):
        super().__init__(repo="example/repo")
        self._tags = tags
        self._run_id = run_id
        self._upstream = upstream or {}
        # (slug, path) -> source bytes, for Mathlib module files fetched
        # by the API-existence check (ref is ignored: the fixture APIs
        # are the same names at both SHAs).
        self._module_sources = module_sources or {}
        # (slug, lakefile) pairs present upstream; default is that every
        # upstream slug has lakefile.toml (matching the fixture
        # manifests, whose direct entries all use lakefile.toml).
        self._lakefiles = lakefiles if lakefiles is not None else {
            (slug, "lakefile.toml") for (slug, _ref) in self._upstream
        }

    def tags(self, slug):
        self.tag_calls.append(slug)
        return [{"name": t, "commit": {"sha": SHAS[(slug, t)]}} for t in self._tags.get(slug, [])]

    def tag_sha(self, slug, tag):
        self.tag_calls.append(slug)
        return SHAS.get((slug, tag))

    @property
    def tag_calls(self):
        # Every tag lookup, by repository: each stands for an API read of
        # the repository's tags in the real client.
        return self.__dict__.setdefault("_tag_calls", [])

    def successful_master_build_run(self, slug, sha):
        return self._run_id

    def contents(self, slug, path, ref):
        if (slug, path) in self._module_sources:
            return self._module_sources[(slug, path)]
        if path in ("lakefile.toml", "lakefile.lean"):
            if (slug, path) in self._lakefiles:
                return b"# fixture lakefile\n"
            raise pinned_bump.GitHubNotFound(
                f"gh api repos/{slug}/contents/{path} failed: Not Found (HTTP 404)")
        return json.dumps(self._upstream[(slug, ref)]).encode()

    def open_prs(self):
        return []

    def pr_commits(self, number):
        return []

    def close_pr(self, number, comment):
        raise AssertionError("close_pr should not be called in these tests")


class CountingGitHub(FakeGitHub):
    """FakeGitHub with the real tag lookups, over an `api` that serves the
    fixture tags and records every path it is asked for."""

    tags = GitHub.tags
    tag_sha = GitHub.tag_sha

    def api(self, path):
        self.__dict__.setdefault("api_paths", []).append(path)
        match = re.fullmatch(r"repos/(.+)/tags\?per_page=100", path)
        if not match:
            raise AssertionError(f"unexpected API read: {path}")
        return [{"name": tag, "commit": {"sha": sha}}
                for (slug, tag), sha in SHAS.items() if slug == match.group(1)]


MODULE_SOURCES = {
    ("leanprover-community/mathlib4", "Mathlib/Foo.lean"):
        b"theorem N1 : True := trivial\n",
}


def write_tree(root: Path, tag: str, *, tamper_toolchain=False, tamper_transitive=False,
               config=CONFIG):
    (root / "lean-toolchain").write_text(
        f"leanprover/lean4:{'v4.35.0' if tamper_toolchain else tag}\n")
    requires = "\n".join(
        '[[require]]\nname = "%s"\nrev = "%s"' % (d["name"], tag) for d in config["deps"]
    )
    (root / "lakefile.toml").write_text('name = "fixture"\n\n' + requires + "\n")
    (root / "README.md").write_text(
        'badge Lean-v4.35.0 <img alt="Lean v4.35.0" /> end\n')
    (root / "BACKPORTS.md").write_text("The repository now pins Mathlib and Lean `v4.35.0`.\n")
    direct = []
    for dep in config["deps"]:
        direct.append({
            "name": dep["name"], "type": "git",
            "url": f"https://github.com/{dep['repo']}",
            "rev": SHAS[(dep["repo"], tag)], "inputRev": tag, "inherited": False,
            "configFile": "lakefile.toml", "manifestFile": "lake-manifest.json",
            "scope": "", "subDir": None,
        })
    transitive = [dict(BATTERIES, inherited=True), dict(QQ, inherited=True)]
    if tamper_transitive:
        transitive[0] = dict(transitive[0], rev="d" * 40)
    (root / "lake-manifest.json").write_text(
        json.dumps({"version": "1.3.0", "packages": direct + transitive}, indent=1))


# --- Migration-ledger fixtures (independent of pinned_bump) ---
# Canonical hashes recomputed here from scratch, so the tests check
# pinned_bump's re-pinning rather than re-stating it.

def _canonical(value):
    return json.dumps(
        value, ensure_ascii=False, sort_keys=True, separators=(",", ":"),
        allow_nan=False,
    ).encode("utf-8")


def _test_sha(value):
    return hashlib.sha256(_canonical(value)).hexdigest()


def _test_row_sha(row):
    return _test_sha(
        {key: value for key, value in row.items() if key != "row_content_sha256"}
    )


def _test_lane_fp(lane, triage, apis):
    lane_triage = sorted(
        ({k: v for k, v in r.items() if k != "row_content_sha256"}
         for r in triage if r["lane"] == lane),
        key=lambda r: r["ordinal"],
    )
    declarations = [
        {"ordinal": r["ordinal"], "legacy_declarations": r["legacy_declarations"]}
        for r in lane_triage
    ]
    lane_apis = sorted(
        ({k: v for k, v in r.items() if k != "row_content_sha256"}
         for r in apis if r["lane"] == lane),
        key=lambda r: r["id"],
    )
    return {
        "targets_content_sha256": _test_sha(lane_triage),
        "declarations_content_sha256": _test_sha(declarations),
        "api_rows_content_sha256": _test_sha(lane_apis),
    }


MIGRATION_BASE = "b" * 40


def migration_fixture(*, mathlib_sha, lean_tag, base=MIGRATION_BASE):
    """A minimal but hash-consistent (ledger, checks) pair at the given pins."""
    ledger = {
        "book": "AlgebraNotes",
        "base": base,
        "sources": [{"path": "v1/x", "git_blob": "0" * 40,
                     "sha256": "1" * 64, "bytes": 1}],
        "pins": {"mathlib": mathlib_sha, "lean": lean_tag},
        "destination_apis": [
            {"id": "api-1", "module": "Mathlib.Foo", "name": "N1",
             "relation": "replacement_candidate", "scope": "unverified",
             "reason": "static_shape_only", "revision": mathlib_sha},
            {"id": "api-2", "module": "MathlibExt.Foo", "name": "N2",
             "relation": "replacement_candidate", "scope": "unverified",
             "reason": "static_shape_only", "revision": base},
        ],
    }
    triage_apis = [
        {"id": "lane:api-1", "lane": "lane", "name": "N1", "kind": "named",
         "module": "Mathlib.Foo", "revision": mathlib_sha,
         "row_content_sha256": ""},
        {"id": "lane:api-2", "lane": "lane", "name": "N2", "kind": "named",
         "module": "MathlibExt.Foo", "revision": base,
         "row_content_sha256": ""},
    ]
    for api in triage_apis:
        api["row_content_sha256"] = _test_row_sha(api)
    triage = [{
        "lane": "lane", "ordinal": 0, "sourceHash": "2" * 64,
        "row_content_sha256": "",
        "legacy_declarations": [], "api_refs": ["lane:api-1", "lane:api-2"],
        "disposition": "unresolved", "scope": "unverified", "issues": [],
    }]
    triage[0]["row_content_sha256"] = _test_row_sha(triage[0])
    sources = [{"lane": "lane", "target_count": 1,
                **_test_lane_fp("lane", triage, triage_apis)}]
    checks = {
        "schema": "algebra-notes-checks/2",
        "identity_sha256": _test_sha(
            {k: ledger[k] for k in ("book", "base", "sources", "pins")}),
        "source_fidelity": "unverified",
        "migration_gate": "parent_owned_pending",
        "v1_compiler_gate": "parent_owned_pending",
        "compiler_environments": [],
        "triage_sources": sources,
        "triage_apis": triage_apis,
        "triage": triage,
        "canonical_use_tests": [],
        "pending_targets": [],
    }
    return ledger, checks


def write_migration_ledgers(root: Path, *, mathlib_sha, lean_tag):
    ledger, checks = migration_fixture(mathlib_sha=mathlib_sha, lean_tag=lean_tag)
    dest = root / "blueprint" / "migrations"
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "AlgebraNotes.json").write_text(
        json.dumps(ledger, sort_keys=True, separators=(",", ":")), encoding="utf-8")
    checks_text = json.dumps(checks, sort_keys=True, separators=(",", ":"))
    # The real checks file writes its top-level identity with a space after
    # the colon (pretty top level, compact array rows); keep that shape so
    # the re-pin is exercised against the real formatting.
    checks_text = checks_text.replace(
        f'"identity_sha256":"{checks["identity_sha256"]}"',
        f'"identity_sha256": "{checks["identity_sha256"]}"', 1)
    (dest / "AlgebraNotesChecks.json").write_text(checks_text, encoding="utf-8")
    return ledger, checks


class SelectTests(unittest.TestCase):
    def test_noop_when_a_dep_has_no_new_tag(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_tree(root, "v4.35.0")
            client = FakeGitHub(tags={
                "leanprover/lean4": ["v4.35.0", "v4.36.0"],
                "leanprover-community/mathlib4": ["v4.35.0", "v4.36.0"],
                "leanprover/cslib": ["v4.35.0"],  # no v4.36.0 yet
            })
            target, _, reason = select_target(client, root, CONFIG)
            self.assertEqual(target, "")
            self.assertIn("cslib", reason)

    def test_selects_newest_tag_present_everywhere_with_cache(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_tree(root, "v4.35.0")
            client = FakeGitHub(tags={slug: ["v4.35.0", "v4.36.0"] for slug in [
                "leanprover/lean4", "leanprover-community/mathlib4",
                "leanprover/cslib"]})
            target, run_id, _ = select_target(client, root, CONFIG)
            self.assertEqual(target, "v4.36.0")
            self.assertEqual(run_id, 123)

    def test_noop_when_cache_unpublished(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_tree(root, "v4.35.0")
            client = FakeGitHub(
                tags={slug: ["v4.35.0", "v4.36.0"] for slug in [
                    "leanprover/lean4", "leanprover-community/mathlib4",
                    "leanprover/cslib"]},
                run_id=None)
            target, _, _ = select_target(client, root, CONFIG)
            self.assertEqual(target, "")

    def test_manual_rc_rejected_without_allow_rc(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_tree(root, "v4.35.0")
            client = FakeGitHub(tags={})
            with self.assertRaises(ValueError):
                select_target(client, root, CONFIG, manual="v4.36.0-rc1", allow_rc=False)

    def test_allow_rc_requires_explicit_rc_target(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_tree(root, "v4.35.0")
            client = FakeGitHub(tags={slug: ["v4.35.0", "v4.36.0"] for slug in [
                "leanprover/lean4", "leanprover-community/mathlib4",
                "leanprover/cslib"]})
            # Auto-selection with --allow-rc must not pick a final release
            # (finish would then publish it on an -rc branch).
            target, _, _ = select_target(client, root, CONFIG, allow_rc=True)
            self.assertEqual(target, "")
            # A final target with --allow-rc is not an explicit -rc target.
            with self.assertRaises(ValueError):
                select_target(client, root, CONFIG, manual="v4.36.0", allow_rc=True)

    def test_bump_branch_uses_target_syntax_not_allow_rc(self):
        self.assertEqual(pinned_bump.bump_branch("v4.36.0"), "bump-pinned/v4.36.0")
        self.assertEqual(pinned_bump.bump_branch("v4.36.0-rc1"),
                         "bump-pinned-rc/v4.36.0-rc1")


class EditTests(unittest.TestCase):
    def test_apply_pin_edits(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_tree(root, "v4.35.0")
            changed = apply_pin_edits(root, CONFIG, "v4.35.0", "v4.36.0")
            self.assertEqual(current_tag(root, CONFIG), "v4.36.0")
            self.assertIn("Lean-v4.36.0", (root / "README.md").read_text())
            self.assertIn('alt="Lean v4.36.0"', (root / "README.md").read_text())
            self.assertNotIn('alt="Lean v4.35.0"', (root / "README.md").read_text())
            self.assertIn("README.md", changed)

    def test_apply_pin_edits_updates_pin_policy_constants(self):
        repo_root = Path(__file__).resolve().parent.parent.parent
        real_config = load_config(repo_root)
        shas = {d["name"]: SHAS[(d["repo"], "v4.36.0")] for d in real_config["deps"]}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_tree(root, "v4.35.0", config=real_config)
            write_migration_ledgers(
                root,
                mathlib_sha=SHAS[("leanprover-community/mathlib4", "v4.35.0")],
                lean_tag="leanprover/lean4:v4.35.0")
            with open(root / "README.md", "a", encoding="utf-8") as f:
                f.write("https://github.com/leanprover/lean4/releases/tag/v4.35.0\n")
            (root / "scripts").mkdir()
            policy_src = repo_root / real_config["pin_policy"]["path"]
            (root / real_config["pin_policy"]["path"]).write_text(
                policy_src.read_text())
            changed = apply_pin_edits(root, real_config, "v4.35.0", "v4.36.0", shas)
            self.assertIn("scripts/check_lake_surface.py", changed)
            self.assertIn("blueprint/migrations/AlgebraNotes.json", changed)
            ledger = json.loads(
                (root / "blueprint/migrations/AlgebraNotes.json").read_text())
            self.assertEqual(ledger["pins"]["mathlib"], shas["mathlib"])
            readme = (root / "README.md").read_text()
            self.assertIn('alt="Lean v4.36.0"', readme)
            self.assertNotIn('alt="Lean v4.35.0"', readme)
            policy = (root / real_config["pin_policy"]["path"]).read_text()
            self.assertIn('"v4.36.0"', policy)
            for dep in real_config["deps"]:
                self.assertIn(shas[dep["name"]], policy)
            self.assertNotIn("v4.35.0", policy)


class GuardTests(unittest.TestCase):
    def _run_guard(self, *, tamper_toolchain=False, tamper_transitive=False,
                   tamper_lakefile_name=False, duplicate_require=False,
                   tamper_direct=False, conflict=False, duplicate_package=False,
                   missing_toolchain_tag=False, tamper_pin_policy=False,
                   stale_pin_policy=False, migration="absent",
                   tamper_doc=False, stale_doc=False, missing_doc=False,
                   same_pin=False, add_dep=False, add_dep_no_config=False, config_tamper=None,
                   changed_only_config=False, config_add_doc=False,
                   config_add_dep_only=False, changed_guard_only=False,
                   manifest_rev_tamper=False, remove_dep=False, changed_guard_test=False,
                   duplicate_shadow=False, config_add_ledger=False,
                   malformed_require=False, nonstring_rev=False,
                   scope_repoint=False, add_dep_wrong_source=False, add_dep_scoped=False,
                   add_dep_extra_fields="", config_version_pattern=None,
                   config_add_literal_tag_rule=False, config_literal_revert=False,
                   config_add_oneuse_version=False, config_add_oneuse_sha=False,
                   config_add_tailored_alternation=False, config_add_code_rewrite=False,
                   config_add_permutation=False, config_add_class_encoded=False,
                   config_add_zero_width=False, add_dep_misbound_sha=False,
                   config_scramble_rule=False, config_noncanonical_group=False,
                   delete_assertion_and_rule=False,
                   config_malformed_doc=None, config_malformed_pin=False,
                   config_add_nonmatching_doc=False, config_bad_doc_regex=False,
                   config_unresolved_sha=False, config_bad_group_ref=False,
                   config_missing_doc_file=False, config_bad_pin_regex=False,
                   unrelated=None, counting=False):
        repo_root = Path(__file__).resolve().parent.parent.parent
        real_config = load_config(repo_root)
        # Physlib is already pinned here; REPL must really be new in these fixtures.
        self.assertNotIn("repl", [dep["name"] for dep in real_config["deps"]])
        # A bump must reach the config-change check, not fail on mixed pins.
        new_dep_tag = "v4.35.0" if same_pin else "v4.36.0"
        upstream = {}
        for dep in real_config["deps"]:
            manifest = upstream_manifest(["batteries", "Qq"])
            if conflict and dep["name"] == "cslib":
                manifest = upstream_manifest(["batteries", "Qq"])
                manifest["packages"][0] = dict(
                    manifest["packages"][0], rev="d" * 40)
            upstream[(dep["repo"], SHAS[(dep["repo"], "v4.36.0")])] = manifest
        if add_dep or add_dep_no_config:
            upstream[("leanprover-community/repl",
                      SHAS[("leanprover-community/repl", new_dep_tag)])] = \
                upstream_manifest(["batteries"])
        # Same-pin verification resolves upstream manifests at the base
        # tag, so those entries must exist too (clean: the conflict
        # fixture stays confined to the v4.36.0 entries above).
        for dep in real_config["deps"]:
            upstream[(dep["repo"], SHAS[(dep["repo"], "v4.35.0")])] = \
                upstream_manifest(["batteries", "Qq"])
        client = (CountingGitHub if counting else FakeGitHub)(
            tags={}, upstream=upstream, module_sources=MODULE_SOURCES)
        self.guard_client = client
        if missing_toolchain_tag:
            orig_tag_sha = client.tag_sha
            client.tag_sha = lambda slug, tag: (
                None if slug == "leanprover/lean4" else orig_tag_sha(slug, tag)
            )
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp) / "base"
            pr = Path(tmp) / "pr"
            base.mkdir()
            pr.mkdir()
            base_config_text = json.dumps(real_config, indent=2, sort_keys=True)
            pr_config = json.loads(base_config_text)
            if add_dep and not add_dep_no_config:
                pr_config["deps"].append(
                    {"name": "repl", "repo": "leanprover-community/repl"})
                pr_config["pin_policy"]["replacements"].append({
                    "pattern": "(repl\\.get\\(\"rev\"\\) != \\(\\s*\")[0-9a-f]{40}(\")",
                    "replacement": ("{g1}{sha:mathlib}{g2}" if add_dep_misbound_sha
                                    else "{g1}{sha:repl}{g2}"),
                })

            if config_add_doc:
                pr_config["doc_replacements"].append(
                    {"path": "README.md", "pattern": "badge", "replacement": "badge"})
            if config_add_dep_only:
                pr_config["deps"].append(
                    {"name": "repl", "repo": "leanprover-community/repl"})
            if config_add_nonmatching_doc:
                pr_config["doc_replacements"].append(
                    {"path": "README.md", "pattern": "Foo", "replacement": "Bar"})
            if config_add_code_rewrite:
                pr_config["pin_policy"]["replacements"].append(
                    {"pattern": "(?m)^(?:    main\\(\\)|    pass)$",
                     "replacement": "    pass"})
            if config_add_zero_width:
                pr_config["doc_replacements"].append(
                    {"path": "README.md", "pattern": "(?<=Lean-v[0-9])",
                     "replacement": "0"})
            if config_add_permutation:
                pr_config["doc_replacements"].append(
                    {"path": "FRESH.md",
                     "pattern": "v([0-9]+)\\.([0-9]+)\\.([0-9]+)",
                     "replacement": "v{g3}.{g2}.{g1}"})
            if config_add_class_encoded:
                pr_config["doc_replacements"].append(
                    {"path": "FRESH.md",
                     "pattern": "(?:v[04]\\.[03][05]\\.[09]|v[05]\\.[03][06]\\.[01]|v[06]\\.[03][07]\\.[02])",
                     "replacement": "{target}"})
            if config_add_tailored_alternation:
                pr_config["doc_replacements"].append(
                    {"path": "FRESH.md",
                     "pattern": "(?:v4\\.35\\.0|v5\\.36\\.1|v6\\.37\\.2)",
                     "replacement": "{target}"})
            if config_version_pattern is not None:
                pr_config["doc_replacements"].append({
                    "path": "FRESH.md", "pattern": config_version_pattern,
                    "replacement": "{target}",
                })
            if config_add_oneuse_version:
                pr_config["doc_replacements"].append(
                    {"path": "FRESH.md", "pattern": "v4\\.35\\.0",
                     "replacement": "{target}"})
            if config_add_oneuse_sha:
                pr_config["doc_replacements"].append(
                    {"path": "FRESH.md", "pattern": "3" * 40,
                     "replacement": "{sha:mathlib}"})
            if config_literal_revert:
                pr_config["doc_replacements"].append(
                    {"path": "README.md", "pattern": "Lean-v[0-9]+\\.[0-9]+\\.[0-9]+",
                     "replacement": "Lean-v4.35.0"})
            if config_scramble_rule:
                pr_config["doc_replacements"].append(
                    {"path": "README.md",
                     "pattern": "Lean-v([0-9]+)\\.([0-9]+)\\.([0-9]+)",
                     "replacement": "Lean-v{g3}.{g2}.{g1}"})
            if config_noncanonical_group:
                pr_config["doc_replacements"].append(
                    {"path": "README.md", "pattern": "(badge)",
                     "replacement": "{g01}"})
            if delete_assertion_and_rule:
                pr_config["pin_policy"]["replacements"] = [
                    r for r in pr_config["pin_policy"]["replacements"]
                    if "mathlib" not in json.dumps(r)]
            if config_add_literal_tag_rule:
                pr_config["doc_replacements"].append(
                    {"path": "README.md", "pattern": "v4\\.35\\.0",
                     "replacement": "{target}"})
            if config_malformed_doc == "int":
                pr_config["doc_replacements"].append(42)
            elif config_malformed_doc == "missing_path":
                pr_config["doc_replacements"].append(
                    {"pattern": "x", "replacement": "y"})
            elif config_malformed_doc == "traversal":
                pr_config["doc_replacements"].append(
                    {"path": "../outside.md", "pattern": "x", "replacement": "y"})
            elif config_malformed_doc == "space":
                pr_config["doc_replacements"].append(
                    {"path": "docs/Release Notes.md", "pattern": "x", "replacement": "y"})
            elif config_malformed_doc == "query":
                pr_config["doc_replacements"].append(
                    {"path": "README.md?ref=evil", "pattern": "x", "replacement": "y"})
            elif config_malformed_doc == "unknown_key":
                pr_config["doc_replacements"].append(
                    {"path": "README.md", "pattern": "x", "replacement": "y",
                     "note": "hi"})
            if config_malformed_pin:
                pr_config["pin_policy"]["replacements"].append({"pattern": "x"})
            if config_bad_doc_regex:
                pr_config["doc_replacements"].append(
                    {"path": "README.md", "pattern": "[", "replacement": "x"})
            if config_unresolved_sha:
                pr_config["doc_replacements"].append(
                    {"path": "README.md", "pattern": "badge",
                     "replacement": "{sha:Nope}"})
            if config_bad_group_ref:
                pr_config["doc_replacements"].append(
                    {"path": "README.md", "pattern": "(badge)",
                     "replacement": "{g5}"})
            if config_missing_doc_file:
                pr_config["doc_replacements"].append(
                    {"path": "MISSING.md", "pattern": "x", "replacement": "y"})
            if config_bad_pin_regex:
                pr_config["pin_policy"]["replacements"].append(
                    {"pattern": "[", "replacement": "x"})
            if config_add_ledger:
                pr_config["migration_ledgers"] = (
                    pr_config.get("migration_ledgers", [])
                    + ["blueprint/migrations/Third.json"])
            if config_tamper == "remove_dep" or remove_dep:
                pr_config["deps"] = [
                    d for d in pr_config["deps"] if d["name"] != "cslib"]
                pr_config["pin_policy"]["replacements"] = [
                    r for r in pr_config["pin_policy"]["replacements"]
                    if "cslib" not in json.dumps(r)]
            elif config_tamper == "repoint_dep":
                for d in pr_config["deps"]:
                    if d["name"] == "mathlib":
                        d["repo"] = "example/mathlib-fork"
            elif config_tamper == "remove_replacement":
                pr_config["pin_policy"]["replacements"] = \
                    pr_config["pin_policy"]["replacements"][1:]
            (base / "scripts" / "bump").mkdir(parents=True)
            (base / "scripts" / "bump" / "pinned_deps.json").write_text(base_config_text)
            (pr / "scripts" / "bump").mkdir(parents=True)
            (pr / "scripts" / "bump" / "pinned_deps.json").write_text(
                json.dumps(pr_config, indent=2, sort_keys=True))
            write_tree(base, "v4.35.0", config=real_config)
            write_tree(pr, "v4.35.0" if same_pin or unrelated else "v4.36.0",
                       tamper_toolchain=tamper_toolchain,
                       tamper_transitive=tamper_transitive, config=real_config)
            if scope_repoint:
                # Mirror the real lakefile shape (fixture requires carry
                # no scope), then repoint mathlib's scope in the PR tree.
                for tree in (base, pr):
                    lakefile = tree / "lakefile.toml"
                    text = lakefile.read_text()
                    text = text.replace(
                        'name = "mathlib"\nrev = "v4.35.0"',
                        'name = "mathlib"\nscope = "leanprover-community"\nrev = "v4.35.0"')
                    text = text.replace(
                        'name = "cslib"\nrev = "v4.35.0"',
                        'name = "cslib"\nscope = "leanprover"\nrev = "v4.35.0"')
                    lakefile.write_text(text)
                lakefile = pr / "lakefile.toml"
                lakefile.write_text(lakefile.read_text().replace(
                    'scope = "leanprover-community"', 'scope = "attacker"', 1))
            if add_dep or add_dep_no_config:
                lakefile = pr / "lakefile.toml"
                if add_dep_scoped:
                    source = 'scope = "leanprover-community"\n'
                elif add_dep_wrong_source:
                    source = 'git = "https://github.com/attacker/repl"\n'
                else:
                    source = 'git = "https://github.com/leanprover-community/repl"\n'
                lakefile.write_text(
                    lakefile.read_text()
                    + '\n[[require]]\nname = "repl"\n'
                    + source + add_dep_extra_fields + f'rev = "{new_dep_tag}"\n'
                    '\n[[lean_lib]]\nname = "PhyslibExt"\n'
                    'globs = ["PhyslibExt.+"]\n')
                manifest_path = pr / "lake-manifest.json"
                manifest = json.loads(manifest_path.read_text())
                manifest["packages"].append({
                    "name": "repl", "type": "git",
                    "url": "https://github.com/leanprover-community/repl",
                    "rev": SHAS[("leanprover-community/repl", new_dep_tag)],
                    "inputRev": new_dep_tag, "inherited": False,
                    "configFile": "lakefile.toml",
                    "manifestFile": "lake-manifest.json",
                    "scope": "", "subDir": None,
                })
                manifest_path.write_text(json.dumps(manifest, indent=1))
            elif same_pin:
                # Same-pin library addition without a new dependency, plus
                # unrelated doc / pin-policy restructuring the guard must
                # allow (bump-only exact checks are skipped at the same pin).
                lakefile = pr / "lakefile.toml"
                lakefile.write_text(
                    lakefile.read_text()
                    + '\n[[lean_lib]]\nname = "PhyslibExt"\n'
                    'globs = ["PhyslibExt.+"]\n')
            if config_add_oneuse_version or config_add_oneuse_sha \
                    or config_add_tailored_alternation or config_add_permutation \
                    or config_add_class_encoded or config_version_pattern is not None:
                (pr / "FRESH.md").write_text(
                    "Release v4.35.0\nSHA " + "3" * 40 + "\n")
            if malformed_require:
                (pr / "lakefile.toml").write_text(
                    'name = "fixture"\n\nrequire = ["bogus"]\n')
            if nonstring_rev:
                lakefile = pr / "lakefile.toml"
                lakefile.write_text(lakefile.read_text().replace(
                    'rev = "v4.35.0"', "rev = 123", 1))
            if duplicate_shadow:
                lakefile = pr / "lakefile.toml"
                lakefile.write_text(
                    '[[require]]\nname = "mathlib"\nrev = "v9.99.99"\n\n'
                    + lakefile.read_text())
            if remove_dep:
                lakefile = pr / "lakefile.toml"
                lakefile.write_text(lakefile.read_text().replace(
                    '\n[[require]]\nname = "cslib"\nrev = "v4.35.0"', ""))
                manifest_path = pr / "lake-manifest.json"
                manifest = json.loads(manifest_path.read_text())
                manifest["packages"] = [
                    pkg for pkg in manifest["packages"] if pkg["name"] != "cslib"]
                manifest_path.write_text(json.dumps(manifest, indent=1))
            if manifest_rev_tamper:
                manifest_path = pr / "lake-manifest.json"
                manifest = json.loads(manifest_path.read_text())
                for pkg in manifest["packages"]:
                    if pkg["name"] == "mathlib":
                        pkg["rev"] = "0" * 40
                manifest_path.write_text(json.dumps(manifest, indent=1))
            # write_tree's README carries only the first two doc
            # patterns; the real config has a third (releases/tag),
            # which the real README carries. Give both trees that
            # line at the old pin, as the validate-prepared fixtures do.
            for tree in (base, pr):
                with open(tree / "README.md", "a", encoding="utf-8") as f:
                    f.write("https://github.com/leanprover/lean4/releases/tag/v4.35.0\n")
            if unrelated in ("readme_missing_unlisted", "readme_missing_everywhere"):
                (pr / "README.md").unlink()
                if unrelated == "readme_missing_everywhere":
                    (base / "README.md").unlink()
            if migration != "absent":
                write_migration_ledgers(
                    base, mathlib_sha=SHAS[("leanprover-community/mathlib4", "v4.35.0")],
                    lean_tag="leanprover/lean4:v4.35.0")
                pr_sha = (
                    SHAS[("leanprover-community/mathlib4", "v4.35.0")]
                    if migration == "stale"
                    else SHAS[("leanprover-community/mathlib4", "v4.36.0")]
                )
                pr_tag = "v4.35.0" if migration == "stale" else "v4.36.0"
                write_migration_ledgers(
                    pr, mathlib_sha=pr_sha,
                    lean_tag=f"leanprover/lean4:{pr_tag}")
                if migration == "forged":
                    # Exact re-pin of the base pair, plus a forged
                    # non-pin field: pin-consistent, but not the
                    # derived pair, so the guard must fail.
                    ledger_path = pr / "blueprint/migrations/AlgebraNotes.json"
                    ledger = json.loads(ledger_path.read_text())
                    ledger["records"] = []
                    ledger_path.write_text(
                        json.dumps(ledger, sort_keys=True,
                                   separators=(",", ":")), encoding="utf-8")
            # The guard loads the checked-in config, which carries a
            # pin_policy for check_lake_surface.py: give base/pr the real
            # file at the old pins, and the PR the file with the new
            # tag/SHAs applied (or a tampered / stale variant).
            pin_policy = real_config["pin_policy"]
            real_policy = (repo_root / pin_policy["path"]).read_text()
            (base / "scripts").mkdir(exist_ok=True)
            (base / pin_policy["path"]).write_text(real_policy)
            shas = {d["name"]: SHAS[(d["repo"], "v4.36.0")] for d in real_config["deps"]}
            if unrelated:
                (pr / "scripts").mkdir(exist_ok=True)
                policy = real_policy
                if unrelated == "policy_break":
                    # A pin-policy edit that leaves the mathlib rev rule nothing to match.
                    policy = "\n".join(line for line in policy.splitlines()
                                       if 'mathlib.get("rev")' not in line) + "\n"
                (pr / pin_policy["path"]).write_text(policy)
            elif same_pin:
                # Same-pin: the pin-policy file may be restructured
                # (e.g. a new dep's constants); the guard skips the
                # bump-only exact check, so an added comment must pass.
                (pr / "scripts").mkdir(exist_ok=True)
                (pr / pin_policy["path"]).write_text(
                    real_policy + "\n# same-pin restructuring note\n")
                if delete_assertion_and_rule:
                    policy_path = pr / pin_policy["path"]
                    policy_path.write_text("\n".join(
                        line for line in policy_path.read_text().splitlines()
                        if 'mathlib.get("rev")' not in line) + "\n")
                if add_dep:
                    # The new REPL pin replacement must match the PR
                    # policy file, so the PR adds its assertion line.
                    policy_path = pr / pin_policy["path"]
                    policy_path.write_text(
                        policy_path.read_text()
                        + 'repl.get("rev") != ("'
                        + SHAS[("leanprover-community/repl", new_dep_tag)]
                        + '")\n')
            else:
                pr_policy = pinned_bump.apply_replacements_to_text(
                    real_policy, pin_policy["replacements"], "v4.36.0", shas)
                if tamper_pin_policy:
                    pr_policy = pr_policy.replace(shas["mathlib"], "0" * 40)
                if stale_pin_policy:
                    pr_policy = real_policy
                (pr / "scripts").mkdir(exist_ok=True)
                (pr / pin_policy["path"]).write_text(pr_policy)
            if tamper_lakefile_name:
                lakefile = pr / "lakefile.toml"
                lakefile.write_text(
                    lakefile.read_text().replace('name = "fixture"', 'name = "other"'))
            if duplicate_require:
                lakefile = pr / "lakefile.toml"
                lakefile.write_text(
                    lakefile.read_text()
                    + '\n[[require]]\nname = "mathlib"\nrev = "v4.36.0"\n')
            if tamper_direct or duplicate_package:
                manifest_path = pr / "lake-manifest.json"
                manifest = json.loads(manifest_path.read_text())
                if tamper_direct:
                    for pkg in manifest["packages"]:
                        if pkg["name"] == "mathlib":
                            pkg["configFile"] = "evil.toml"
                if duplicate_package:
                    manifest["packages"].append(dict(manifest["packages"][0]))
                manifest_path.write_text(json.dumps(manifest, indent=1))
            # The valid PR README is the base README with the real
            # config's doc replacements applied for the new tag; a
            # stale README (left at the old pin) or a tampered one
            # (expected text plus an unrelated edit) must fail. At the
            # same pin, doc edits are unrestricted: an added line passes.
            if unrelated in ("readme_break", "readme_break_unlisted"):
                # A doc edit that leaves a doc replacement rule nothing to match.
                readme = pr / "README.md"
                readme.write_text(readme.read_text().replace("Lean-v4.35.0", "Lean"))
            elif unrelated:
                pass
            elif same_pin:
                with open(pr / "README.md", "a", encoding="utf-8") as f:
                    f.write("\nPhyslibExt documentation.\n")
            elif missing_doc:
                (pr / "README.md").unlink()
            elif not stale_doc:
                readme = pinned_bump.apply_replacements_to_text(
                    (pr / "README.md").read_text(),
                    real_config["doc_replacements"], "v4.36.0", shas)
                if tamper_doc:
                    readme += "\nUnrelated doc edit.\n"
                (pr / "README.md").write_text(readme)
            changed = Path(tmp) / "changed.txt"
            if unrelated:
                changed_lines = {
                    "clean": ["blueprint/roadmap/Example/page.md"],
                    "readme_break": ["README.md"],
                    "readme_break_unlisted": ["blueprint/roadmap/Example/page.md"],
                    "readme_missing_unlisted": ["blueprint/roadmap/Example/page.md"],
                    "readme_missing_everywhere": ["blueprint/roadmap/Example/page.md"],
                    "policy_break": [real_config["pin_policy"]["path"]],
                    "config": ["scripts/bump/pinned_deps.json"],
                }[unrelated]
            elif changed_guard_only:
                changed_lines = ["scripts/bump/pinned_bump.py"]
                if changed_guard_test:
                    changed_lines.append("scripts/bump/test_pinned_bump.py")
            elif changed_only_config:
                changed_lines = ["scripts/bump/pinned_deps.json"]
            else:
                changed_lines = ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]
                if add_dep or config_tamper is not None or config_add_doc \
                        or config_add_dep_only or remove_dep or config_add_ledger \
                        or config_malformed_doc is not None or config_malformed_pin \
                        or config_add_nonmatching_doc or config_bad_doc_regex \
                        or config_unresolved_sha or config_bad_group_ref \
                        or config_missing_doc_file or config_bad_pin_regex \
                        or config_add_literal_tag_rule or config_literal_revert \
                        or config_add_oneuse_version or config_add_oneuse_sha \
                        or config_add_tailored_alternation or config_add_code_rewrite \
                        or config_add_zero_width \
                        or config_scramble_rule or config_noncanonical_group \
                        or delete_assertion_and_rule:
                    changed_lines.append("scripts/bump/pinned_deps.json")
                if changed_guard_test:
                    changed_lines.append("scripts/bump/test_pinned_bump.py")
            changed.write_text("\n".join(changed_lines) + "\n")
            import pinned_bump as module
            real_github = module.GitHub
            module.GitHub = lambda: client
            try:
                args = type("A", (), {
                    "base": str(base), "merge_base": str(base),
                    "pr": str(pr), "changed_files": str(changed),
                })()
                return module.cmd_guard(args)
            finally:
                module.GitHub = real_github

    def test_guard_passes_valid_bump(self):
        self.assertEqual(self._run_guard(), 0)

    def test_guard_fails_toolchain_mismatch(self):
        self.assertEqual(self._run_guard(tamper_toolchain=True), 1)

    def test_guard_fails_transitive_tamper(self):
        self.assertEqual(self._run_guard(tamper_transitive=True), 1)

    def test_guard_fails_lakefile_top_level_change(self):
        self.assertEqual(self._run_guard(tamper_lakefile_name=True), 1)

    def test_guard_fails_duplicate_require(self):
        self.assertEqual(self._run_guard(duplicate_require=True), 1)

    def test_guard_fails_direct_manifest_field_tamper(self):
        self.assertEqual(self._run_guard(tamper_direct=True), 1)

    def test_guard_fails_transitive_conflict(self):
        self.assertEqual(self._run_guard(conflict=True), 1)

    def test_guard_fails_duplicate_package(self):
        self.assertEqual(self._run_guard(duplicate_package=True), 1)

    def test_guard_fails_missing_lean_tag(self):
        self.assertEqual(self._run_guard(missing_toolchain_tag=True), 1)

    def test_guard_fails_pin_policy_tamper(self):
        self.assertEqual(self._run_guard(tamper_pin_policy=True), 1)

    def test_guard_fails_stale_pin_policy(self):
        self.assertEqual(self._run_guard(stale_pin_policy=True), 1)

    def test_guard_fails_stale_migration_ledgers(self):
        self.assertEqual(self._run_guard(migration="stale"), 1)

    def test_guard_passes_repinned_migration_ledgers(self):
        self.assertEqual(self._run_guard(migration="repinned"), 0)

    def test_guard_fails_forged_ledger_records(self):
        self.assertEqual(self._run_guard(migration="forged"), 1)

    def test_guard_fails_stale_doc(self):
        self.assertEqual(self._run_guard(stale_doc=True), 1)

    def test_guard_fails_tampered_doc(self):
        self.assertEqual(self._run_guard(tamper_doc=True), 1)

    def test_guard_fails_missing_doc(self):
        self.assertEqual(self._run_guard(missing_doc=True), 1)

    def test_guard_passes_same_pin_library_addition(self):
        # A new [[lean_lib]] at the current pin, plus unrelated doc and
        # pin-policy restructuring, is not a bump and must pass.
        self.assertEqual(self._run_guard(same_pin=True), 0)

    def test_guard_passes_same_pin_dependency_addition(self):
        # A new dependency (REPL) at the current pin, with
        # the config extended in the same PR, must pass.
        self.assertEqual(self._run_guard(same_pin=True, add_dep=True), 0)

    def test_guard_fails_same_pin_addition_without_config(self):
        # Same lakefile addition, but pinned_deps.json not extended: the
        # config would drift from the lakefile, so the guard must fail
        # and tell the author to extend the config in the same PR.
        self.assertEqual(
            self._run_guard(same_pin=True, add_dep_no_config=True), 1)

    def test_guard_fails_same_pin_manifest_rev_tamper(self):
        self.assertEqual(self._run_guard(same_pin=True, manifest_rev_tamper=True), 1)

    def test_guard_fails_config_repoint(self):
        self.assertEqual(self._run_guard(config_tamper="repoint_dep"), 1)

    def test_guard_fails_config_replacement_removal(self):
        self.assertEqual(self._run_guard(config_tamper="remove_replacement"), 1)

    def test_guard_fails_config_change_in_bump(self):
        # Config extension must land in a same-pin PR first, not in a bump.
        self.assertEqual(self._run_guard(add_dep=True), 1)

    def test_guard_fails_config_only_repoint(self):
        # Codex P1: a PR touching only pinned_deps.json must not sail
        # through the old pin-files-only early return.
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_tamper="repoint_dep"), 1)

    def test_guard_passes_config_only_doc_addition(self):
        # A config-only PR that only adds a doc replacement is a valid
        # extension and must pass.
        self.assertEqual(
            self._run_guard(changed_only_config=True, config_add_doc=True), 0)

    def test_guard_passes_guard_code_only(self):
        # Guard-code-only PRs get normal review; they must not fail
        # their own guard run.
        self.assertEqual(self._run_guard(changed_guard_only=True), 0)

    # A pull request that changes no pin file, no config and no file a
    # replacement rule rewrites makes no tag lookup: each costs an API read
    # of the installation's budget, on every merge group and pull request.
    def test_guard_unrelated_change_makes_no_tag_lookup(self):
        self.assertEqual(self._run_guard(unrelated="clean"), 0)
        self.assertEqual(self.guard_client.tag_calls, [])
        self.assertEqual(self._run_guard(unrelated="clean", counting=True), 0)
        self.assertEqual(self.guard_client.__dict__.get("api_paths", []), [])

    def test_guard_fails_readme_only_rule_break(self):
        self.assertEqual(self._run_guard(unrelated="readme_break"), 1)
        self.assertTrue(self.guard_client.tag_calls)

    def test_guard_fails_unlisted_readme_rule_break(self):
        # The changed-file list does not name README.md, but its bytes
        # differ from the merge base: the rules still run.
        self.assertEqual(self._run_guard(unrelated="readme_break_unlisted"), 1)

    def test_guard_fails_missing_rule_target(self):
        # A doc target the pull request deletes without listing it, or one
        # neither tree has, still fails the rule check.
        for unrelated in ("readme_missing_unlisted", "readme_missing_everywhere"):
            with self.subTest(unrelated=unrelated):
                self.assertEqual(self._run_guard(unrelated=unrelated), 1)

    def test_guard_fails_policy_only_rule_break(self):
        self.assertEqual(self._run_guard(unrelated="policy_break"), 1)
        self.assertTrue(self.guard_client.tag_calls)

    def test_guard_config_only_change_looks_up_tags(self):
        # Only pinned_deps.json changes, no file a rule rewrites: the rules
        # still run, and a rule that matches nothing fails.
        self.assertEqual(self._run_guard(unrelated="config", config_add_doc=True), 0)
        self.assertTrue(self.guard_client.tag_calls)
        self.assertEqual(
            self._run_guard(unrelated="config", config_add_nonmatching_doc=True), 1)

    def test_guard_reads_each_repository_tags_once(self):
        for kwargs in ({}, {"same_pin": True}, {"changed_only_config": True,
                                                "config_add_doc": True}):
            with self.subTest(**kwargs):
                self.assertEqual(self._run_guard(counting=True, **kwargs), 0)
                paths = self.guard_client.__dict__.get("api_paths", [])
                self.assertTrue(paths)
                self.assertEqual(len(paths), len(set(paths)), paths)


    def test_config_paths_union_and_defensive(self):
        # Union of base + PR paths; malformed entries skipped, never raised.
        # Traversal (../../evil.py) and URL-delimiter (x?ref=evil) paths
        # are excluded: they must never reach the workflow's downloads.
        base = {"doc_replacements": [{"path": "README.md", "pattern": "x", "replacement": "y"}],
                "pin_policy": {"path": "scripts/check.py", "replacements": []},
                "migration_ledgers": ["a.json", 42]}
        pr = {"doc_replacements": [{"path": "NEW.md", "pattern": "x", "replacement": "y"}, 42,
                                     {"path": "../../evil.py", "pattern": "x", "replacement": "y"},
                                     {"path": "x?ref=evil", "pattern": "x", "replacement": "y"}],
              "pin_policy": {"path": "scripts/new_check.py", "replacements": []}}
        self.assertEqual(
            pinned_bump.config_paths_for("doc", base, pr), ["README.md", "NEW.md"])
        self.assertEqual(
            pinned_bump.config_paths_for("policy", base, pr),
            ["scripts/check.py", "scripts/new_check.py"])
        self.assertEqual(
            pinned_bump.config_paths_for("ledger", base, pr), ["a.json"])

    def test_guard_fails_config_only_malformed_doc_int(self):
        # Codex P1: a bare 42 in doc_replacements must fail schema
        # validation, not merge and brick the workflow's e["path"] read.
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_malformed_doc="int"), 1)

    def test_guard_fails_config_only_malformed_doc_missing_path(self):
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_malformed_doc="missing_path"), 1)

    def test_guard_fails_config_only_malformed_doc_query(self):
        # Codex P1: a ? in a configured path would alter the download URL.
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_malformed_doc="query"), 1)

    def test_guard_fails_config_only_malformed_doc_traversal(self):
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_malformed_doc="traversal"), 1)

    def test_guard_fails_config_only_malformed_doc_unknown_key(self):
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_malformed_doc="unknown_key"), 1)

    def test_guard_fails_config_only_nonmatching_rule(self):
        # Codex P1: a valid but nonmatching rule (the old passing Foo
        # fixture) must fail: it would brick the next bump.
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_add_nonmatching_doc=True), 1)

    def test_guard_fails_config_only_bad_doc_regex(self):
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_bad_doc_regex=True), 1)

    def test_guard_fails_config_only_unresolved_sha(self):
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_unresolved_sha=True), 1)

    def test_guard_fails_config_only_bad_group_ref(self):
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_bad_group_ref=True), 1)

    def test_guard_fails_config_only_missing_doc_file(self):
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_missing_doc_file=True), 1)

    def test_guard_fails_config_only_bad_pin_regex(self):
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_bad_pin_regex=True), 1)

    def test_guard_fails_config_only_malformed_pin_replacement(self):
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_malformed_pin=True), 1)

    def test_guard_fails_same_pin_scope_repoint(self):
        # Codex P1: changing an existing require's scope to an attacker's
        # org must fail, even with names, revs, config, manifest unchanged.
        self.assertEqual(
            self._run_guard(same_pin=True, scope_repoint=True), 1)

    def test_pattern_literal_detection(self):
        # Structural check: literals flagged, classes not.
        cases = [
            ("v[0-9]+\\.[0-9]+\\.[0-9]+", False),
            ("(?:v4\\.35\\.0|v5\\.36\\.1)", True),
            ("v4[.]35[.]0", True),
            ("[0-9a-f]{40}", False),
            ("56a005855ea17e0b0958f73ec801ae140b0a1679", True),
            ("v4\\.35", True),
            ("1\\.2", False),
            ("1\\.2\\.3", True),
            ('(mathlib\\.get\\("rev"\\) != \\(\\s*")[0-9a-f]{40}(")', False),
        ]
        for pattern, should_flag in cases:
            problems = pinned_bump._validate_pattern_literals({"pattern": pattern})
            self.assertEqual(bool(problems), should_flag, pattern)

    def test_replacement_pattern_syntax(self):
        rejected = [
            r"\x76", r"[\x76]", r"\u0076", r"\U00000076",
            r"\N{LATIN SMALL LETTER V}", r"\166", r"(v)\1",
            r"(?=v)", r"(?!v)", r"(?<=v)", r"(?<!v)",
        ]
        for pattern in rejected:
            with self.subTest(pattern=pattern):
                entry = {"pattern": pattern, "replacement": "{g0}"}
                self.assertTrue(pinned_bump._static_rule_problems(entry, set()))
        for pattern in [r"(?:v[0-9]+\.)", r"\(\?", r"\\x76", r"\A\w+\Z"]:
            with self.subTest(pattern=pattern):
                entry = {"pattern": pattern, "replacement": "{g0}"}
                self.assertEqual(pinned_bump._static_rule_problems(entry, set()), [])

    def test_catastrophic_pattern_times_out(self):
        # Codex ReDoS P1: (a+)+$ on 30 a's + X exceeds 3s unguarded;
        # the 1s simulation budget must fail it in ~1s, not hang.
        import time
        pr_config = json.loads(json.dumps(CONFIG))
        pr_config["doc_replacements"].append(
            {"path": "FRESH.md", "pattern": r"(a+)+$", "replacement": "{g0}"})
        with tempfile.TemporaryDirectory() as tmp:
            tree = Path(tmp)
            (tree / "FRESH.md").write_text("a" * 30 + "X\n")
            start = time.monotonic()
            problems = pinned_bump.validate_replacement_rules(
                CONFIG, pr_config, tree, "v4.35.0",
                FakeGitHub(tags={"v4.35.0": SHAS}), timeout_s=1.0)
            self.assertLess(time.monotonic() - start, 5.0)
        self.assertTrue(any("timed out" in p for p in problems), problems)

    def test_repairable_catastrophic_pattern_raises(self):
        base = json.loads(json.dumps(CONFIG))
        base["doc_replacements"].append(
            {"path": "FRESH.md", "pattern": r"(a+)+$", "replacement": "{g0}"})
        with tempfile.TemporaryDirectory() as tmp:
            tree = Path(tmp)
            (tree / "FRESH.md").write_text("a" * 30 + "X\n")
            with self.assertRaises(pinned_bump._RegexTimeout):
                pinned_bump.repairable_rules(
                    base, tree, "v4.35.0",
                    FakeGitHub(tags={"v4.35.0": SHAS}), timeout_s=1.0)

    def test_regex_caps(self):
        self.assertTrue(any(
            "1000-char cap" in p for p in pinned_bump._static_rule_problems(
                {"pattern": "a" * 1001, "replacement": "{g0}"}, set())))
        pr_config = json.loads(json.dumps(CONFIG))
        pr_config["doc_replacements"].extend(
            {"path": "FRESH.md", "pattern": "x", "replacement": "x"}
            for _ in range(65))
        problems = pinned_bump.validate_replacement_rules(
            CONFIG, pr_config, Path("/nonexistent"), "v4.35.0",
            FakeGitHub(tags={"v4.35.0": SHAS}))
        self.assertTrue(any("64-rule cap" in p for p in problems), problems)
        problems = pinned_bump._simulate_file_rules(
            [], [], "x" * 1_000_001, [], set(), "oversize")
        self.assertTrue(any("1,000,000-char" in p for p in problems), problems)

    def test_written_regions_pairs_changed_lines(self):
        # Offsets from the line-by-line diff, with and without a change
        # in the line count.
        original = 'mathlib "' + "3" * 40 + '"\nkeep this line\nlean "v4.35.0"\n'
        current = 'mathlib "' + "4" * 40 + '"\nkeep this line\nlean "v4.36.0"\n'
        self.assertEqual(
            pinned_bump._written_regions(original, current), [(9, 49), (76, 77)])
        self.assertEqual(pinned_bump._written_regions(original, original), [])
        self.assertEqual(
            pinned_bump._written_regions("a\nb\nc 1.0\n", "a\nX\nb\nc 2.0\n"),
            [(2, 4), (8, 9)])

    def test_rule_simulation_fits_budget_on_large_pin_policy(self):
        # The simulation diffs each added rule's input against the text
        # before the transition. A whole-file character diff is
        # quadratic and used up the 10 s budget on the 9 KB pin-policy
        # file, failing valid same-pin dependency additions as
        # "timed out".
        sha_rule = '({name}\\.get\\("rev"\\) != \\(\\s*")[0-9a-f]{{40}}(")'
        base_config = json.loads(json.dumps(CONFIG))
        base_config["doc_replacements"] = []
        base_config["pin_policy"] = {"path": "policy.py", "replacements": [
            {"pattern": '"v[0-9]+\\.[0-9]+\\.[0-9]+"', "replacement": '"{target}"'},
            {"pattern": sha_rule.format(name="mathlib"),
             "replacement": "{g1}{sha:mathlib}{g2}"},
        ]}
        pr_config = json.loads(json.dumps(base_config))
        pr_config["deps"].append({"name": "repl", "repo": "leanprover-community/repl"})
        pr_config["pin_policy"]["replacements"].append(
            {"pattern": sha_rule.format(name="repl"), "replacement": "{g1}{sha:repl}{g2}"})
        filler = "".join(f"# policy note {i}: keep this file in sync\n" for i in range(700))
        policy = (
            filler
            + 'mathlib.get("inputRev") != "v4.35.0"\n'
            + 'mathlib.get("rev") != ("'
            + SHAS[("leanprover-community/mathlib4", "v4.35.0")] + '")\n'
            + filler
            + 'repl.get("rev") != ("' + SHAS[("leanprover-community/repl", "v4.35.0")] + '")\n'
        )
        self.assertGreater(len(policy), 50_000)
        with tempfile.TemporaryDirectory() as tmp:
            tree = Path(tmp)
            (tree / "policy.py").write_text(policy)
            problems = pinned_bump.validate_replacement_rules(
                base_config, pr_config, tree, "v4.35.0", FakeGitHub(tags={}))
        self.assertEqual(problems, [])

    def test_tailored_lookahead_is_rejected_and_removable(self):
        tags = ["v4.35.0", "v5.36.1", "v6.37.2"]
        encoded = ["".join(r"\x" + format(ord(c), "02x") for c in tag) for tag in tags]
        broken = {
            "path": "README.md",
            "pattern": r"\A(?=[\s\S]*(?:" + "|".join(encoded) + "))",
            "replacement": "{g0}",
        }
        text = 'badge Lean-v4.35.0 <img alt="Lean v4.35.0" /> end\n'
        base = json.loads(json.dumps(CONFIG))
        base["doc_replacements"].append(broken)
        entries = base["doc_replacements"]
        transitions = [(tag, {}) for tag in tags]
        dep_names = {dep["name"] for dep in base["deps"]}
        for tag in tags:
            text_at_tag = pinned_bump.apply_replacements_to_text(text, entries, tag, {})
            self.assertIn(tag, text_at_tag)
        with self.assertRaisesRegex(ValueError, "did not match"):
            pinned_bump.apply_replacements_to_text(text, entries, "v4.36.0", {})
        self.assertTrue(pinned_bump._static_rule_problems(broken, dep_names))
        self.assertTrue(pinned_bump._simulate_file_rules(
            entries, CONFIG["doc_replacements"], text, transitions, dep_names, "README.md"))
        with tempfile.TemporaryDirectory() as tmp:
            tree = Path(tmp)
            (tree / "README.md").write_text(text)
            repairable = pinned_bump.repairable_rules(
                base, tree, "v4.35.0", FakeGitHub(tags={}, upstream={}))
            self.assertIn(
                pinned_bump._rule_identity("doc_replacements", "README.md", broken),
                repairable)
            problems = pinned_bump.check_config_extension(base, CONFIG, repairable)
            self.assertNotIn("doc_replacements", " ".join(problems))

    def test_guard_fails_config_only_code_rewrite(self):
        # Codex P1: an added pin-policy rule rewriting main() to pass
        # must fail: rules may change only version/SHA literals.
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_add_code_rewrite=True), 1)

    def test_guard_fails_config_only_zero_width(self):
        # Codex P2: a zero-width lookbehind insertion inside a written
        # span must count as interference.
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_add_zero_width=True), 1)

    def test_guard_fails_config_only_permutation(self):
        # Codex P1: a new-file permutation rule writes the wrong version
        # (v0.35.4), not the transition target. The old normalize check
        # passed it; the token check must fail it.
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_add_permutation=True), 1)

    def test_guard_fails_config_only_class_encoded(self):
        # Codex P1: class-encoded tag list matching exactly the simulated
        # tags must fail at acceptance, not at the first real bump.
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_add_class_encoded=True), 1)

    def test_guard_rejects_new_dependency_extra_fields(self):
        for fields in (
            'subDir = "alternate"\n',
            'subDir = ""\n',
            'configFile = "alternate.lean"\n',
            'manifestFile = "alternate.json"\n',
            'source = { type = "path", dir = "alternate" }\n',
            'options = { custom = "alternate" }\n',
        ):
            with self.subTest(fields=fields):
                self.assertEqual(self._run_guard(
                    same_pin=True, add_dep=True,
                    add_dep_extra_fields=fields,
                ), 1)

    def test_guard_rejects_fixed_width_version_patterns(self):
        for pattern in (
            r"v[0-9]{1}\.[0-9]{2}\.[0-9]{1}",
            r"v[0-9]{1}\.[0-9]+\.[0-9]+",
            r"v[0-9]+\.[0-9]{2}\.[0-9]+",
            r"v[0-9]+\.[0-9]+\.[0-9]{1}",
            r"v\d{1,1}\.\d{1,2}\.\d{1,1}",
            r"v(?:[0-9]){1}\.(?:[0-9]){2}\.(?:[0-9]){1}",
        ):
            with self.subTest(pattern=pattern):
                self.assertEqual(self._run_guard(
                    changed_only_config=True, config_version_pattern=pattern,
                ), 1)

    def test_guard_allows_variable_width_version_patterns(self):
        for pattern in (
            r"v[0-9]+\.[0-9]+\.[0-9]+",
            r"v\d{1,}\.\d{1,}\.\d{1,}",
        ):
            with self.subTest(pattern=pattern):
                self.assertEqual(self._run_guard(
                    changed_only_config=True, config_version_pattern=pattern,
                ), 0)

    def test_class_pinning(self):
        flagged = [
            r"(?:v[04]\.[03][05]\.[09]|v[05]\.[03][06]\.[01]|v[06]\.[03][07]\.[02])",
            r"v[04]\.[03][05]\.[09]",
            r"v[04][\s\S][03][05][\s\S][09]",
            r"[^0-5]\.[0-9]+\.[0-9]+",
            r"[0-9]{40}",
            r"[a-f]{40}",
            r"[0-9a]{40}",
            # Codex P2: split widths fix SHA prefixes without a literal {40}.
            r"newdep=[8ac][0-9a-f]{39}",
            r"newdep=[0-9a-f]{39}[8ac]",
            r"newdep=[8ac][0-9a-f]+",
            r"newdep=8[0-9a-f]{39}",
            r"newdep=\d[0-9a-f]{39}",
            r"newdep=(?:[8ac])(?:[0-9a-f]{39})",
            r"newdep=[0-9]{20}[0-9]{20}",
        ]
        for pattern in flagged:
            with self.subTest(pattern=pattern):
                self.assertTrue(pinned_bump._validate_class_pinning(pattern))
        allowed = [
            r"v[0-9]+\.[0-9]+\.[0-9]+",
            r"[0-9a-f]{40}",
            r"[\d]\.[0-9]+\.[0-9]+",
            r"[^0-9]+\.[0-9]+\.[0-9]+",
            r"[04]",
            r"[a-z]+\.[0-9]+\.[0-9]+",
            r'(rev = ")[0-9a-f]{40}(")',
            r"commit/[0-9a-f]{40}",
            r"\w+",
        ]
        for pattern in allowed:
            with self.subTest(pattern=pattern):
                self.assertEqual(pinned_bump._validate_class_pinning(pattern), [])

    def test_sha_pattern_wildcards_cannot_hide_partial_classes(self):
        deps = [{"name": "newdep"}]
        shas = [{"newdep": "8" * 40}]
        shas += [pinned_bump._transition_shas(deps, label) for label in ("1", "2")]
        prefixes = "0123456789" + "".join(sorted(
            {sha["newdep"][0] for sha in shas} - set("0123456789")))
        transitions = list(zip(["v4.35.0", "v5.36.1", "v6.37.2"], shas))
        for suffix in (r".{39}", r'[^\"]{39}', r"[\s\S]{39}"):
            with self.subTest(suffix=suffix):
                entry = {
                    "pattern": "(newdep=)[" + prefixes + "]" + suffix,
                    "replacement": "{g1}{sha:newdep}",
                }
                self.assertTrue(pinned_bump._static_rule_problems(entry, {"newdep"}))
                self.assertTrue(pinned_bump._simulate_file_rules(
                    [entry], [], "newdep=" + shas[0]["newdep"],
                    transitions, {"newdep"}, "new dependency"))

    def test_guard_fails_config_only_tailored_alternation(self):
        # Codex P2: an alternation enumerating exactly the simulated
        # tags passes chained simulation but blocks the first real
        # bump to an unlisted tag; the structural check rejects it.
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_add_tailored_alternation=True), 1)

    def test_guard_fails_config_only_space_path(self):
        # Codex P3: a space in a configured path breaks shell word
        # splitting on config-paths output, so the schema rejects it.
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_malformed_doc="space"), 1)

    def test_guard_fails_config_only_oneuse_version(self):
        # Codex P1: a one-use literal-version rule on a fresh file
        # (no generic rule before it) passes single-target simulation
        # but fails the second chained transition.
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_add_oneuse_version=True), 1)

    def test_guard_fails_config_only_oneuse_sha(self):
        # Codex P1: same for a literal-SHA pattern, via distinct fake
        # SHAs per transition.
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_add_oneuse_sha=True), 1)

    def test_guard_fails_config_only_literal_revert(self):
        # Codex P1: an added rule rewriting the generic output back to
        # the literal old tag must fail (hardcoded literal in replacement).
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_literal_revert=True), 1)

    def test_guard_fails_config_only_scramble_rule(self):
        # Codex P1: an added rule matching an earlier rule's output and
        # scrambling it (no literal, every regex still matches) must fail.
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_scramble_rule=True), 1)

    def test_guard_fails_config_only_noncanonical_group(self):
        # Codex P2: {g01} passes numeric validation but stays literal.
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_noncanonical_group=True), 1)

    def test_guard_fails_delete_assertion_and_rule(self):
        # Codex P1: deleting the Mathlib assertion from the PR policy
        # file and removing its rule must NOT make the rule repairable;
        # eligibility comes from the trusted base tree, not PR text.
        self.assertEqual(
            self._run_guard(same_pin=True, delete_assertion_and_rule=True), 1)

    def test_guard_fails_new_dep_scoped(self):
        # Codex P2: a new dependency with scope alone (even the correct
        # org) must fail; scope does not prove the exact repository.
        self.assertEqual(
            self._run_guard(same_pin=True, add_dep=True, add_dep_scoped=True), 1)

    def test_guard_fails_config_only_literal_tag_rule(self):
        # Codex P1: a rule with a literal current-tag pattern passes
        # current-tag simulation but breaks the next forward bump, when
        # the generic rules rewrite the text first.
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_add_literal_tag_rule=True), 1)

    def test_config_extension_allows_removing_forward_broken_rule(self):
        # Repair path: a rule the forward simulation shows cannot apply
        # may be removed.
        import tempfile as _tempfile
        broken = {"path": "README.md", "pattern": "v4\\.35\\.0",
                  "replacement": "{target}"}
        base = json.loads(json.dumps(CONFIG))
        base["doc_replacements"] = base.get("doc_replacements", []) + [broken]
        pr = json.loads(json.dumps(base))
        pr["doc_replacements"] = [e for e in pr["doc_replacements"] if e != broken]
        with _tempfile.TemporaryDirectory() as tmp:
            tree = Path(tmp)
            (tree / "README.md").write_text(
                'badge Lean-v4.35.0 <img alt="Lean v4.35.0" /> end\n')
            client = FakeGitHub(tags={}, upstream={})
            repairable = pinned_bump.repairable_rules(
                base, tree, "v4.35.0", client)
            self.assertIn(
                pinned_bump._rule_identity("doc_replacements", "README.md", broken),
                repairable)
            problems = pinned_bump.check_config_extension(base, pr, repairable)
            self.assertNotIn("doc_replacements", " ".join(problems))

    def test_guard_fails_sha_rule_bound_to_other_dep(self):
        # Codex P1: a Physlib assertion rule writing {sha:mathlib}
        # rewrites one dependency's SHA with another's; any configured
        # SHA used to be accepted, so the rule passed validation.
        self.assertEqual(
            self._run_guard(same_pin=True, add_dep=True,
                            add_dep_misbound_sha=True), 1)

    def test_changed_sha_is_bound_to_one_dependency(self):
        mathlib, cslib = "3" * 40, "5" * 40
        shas = {"mathlib": mathlib, "cslib": cslib}
        before = 'rev "' + "e" * 40 + '"'
        after = 'rev "' + mathlib + '"'

        def valid(replacement, prev=None, text_before=before, text_after=after):
            return pinned_bump._changed_tokens_valid(
                text_before, text_after, "v4.35.0", shas,
                {"pattern": "x", "replacement": replacement}, prev)

        self.assertTrue(valid('"{sha:mathlib}"'))
        # Wrong dependency, none, or more than one placeholder.
        self.assertFalse(valid('"{sha:cslib}"'))
        self.assertFalse(valid('"{g1}"'))
        self.assertFalse(valid('"{sha:mathlib}{sha:cslib}"'))
        # The old token is a known SHA of another dependency.
        self.assertFalse(valid('"{sha:mathlib}"', prev=shas,
                               text_before='rev "' + cslib + '"'))
        # Unchanged SHAs need no binding.
        self.assertTrue(valid('"{g1}"', text_before=after))

    def test_config_extension_repair_keyed_by_exact_rule(self):
        # Codex P2: a broken rule must not let a healthy rule sharing its
        # regex (same file, or the other rule kind) be removed with it.
        healthy = {"path": "README.md", "pattern": "badge", "replacement": "badge"}
        broken = {"path": "README.md", "pattern": "badge",
                  "replacement": "{sha:Nope}"}
        healthy_pin = {"pattern": "badge", "replacement": "badge"}
        base = json.loads(json.dumps(CONFIG))
        base["doc_replacements"] += [healthy, broken]
        base["pin_policy"] = {"path": "policy.py", "replacements": [healthy_pin]}
        with tempfile.TemporaryDirectory() as tmp:
            tree = Path(tmp)
            (tree / "README.md").write_text(
                'badge Lean-v4.35.0 <img alt="Lean v4.35.0" /> end\n')
            (tree / "policy.py").write_text("# badge\n")
            repairable = pinned_bump.repairable_rules(
                base, tree, "v4.35.0", FakeGitHub(tags={}, upstream={}))
        self.assertEqual(
            repairable,
            {pinned_bump._rule_identity("doc_replacements", "README.md", broken)})
        repaired = json.loads(json.dumps(base))
        repaired["doc_replacements"].remove(broken)
        self.assertEqual(
            pinned_bump.check_config_extension(base, repaired, repairable), [])
        same_file = json.loads(json.dumps(repaired))
        same_file["doc_replacements"].remove(healthy)
        self.assertTrue(any(
            "doc_replacements" in p
            for p in pinned_bump.check_config_extension(base, same_file, repairable)))
        cross_kind = json.loads(json.dumps(repaired))
        cross_kind["pin_policy"]["replacements"] = []
        self.assertTrue(any(
            "pin_policy" in p
            for p in pinned_bump.check_config_extension(base, cross_kind, repairable)))

    def test_verify_manifest_new_dep_schema(self):
        # Codex P2: a new direct entry has no base entry to compare
        # against, so every field must be derived from trusted sources.
        import copy
        config = json.loads(json.dumps(CONFIG))
        config["deps"].append(
            {"name": "Physlib", "repo": "leanprover-community/physlib"})
        upstream = {}
        for dep in config["deps"]:
            upstream[(dep["repo"], SHAS[(dep["repo"], "v4.35.0")])] = \
                upstream_manifest(["batteries", "Qq"])
        client = FakeGitHub(tags={}, upstream=upstream)
        physlib_sha = SHAS[("leanprover-community/physlib", "v4.35.0")]

        def build(entry, *, require=""):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                write_tree(root, "v4.35.0")
                base_manifest = json.loads(
                    (root / "lake-manifest.json").read_text())
                lakefile = root / "lakefile.toml"
                lakefile.write_text(
                    lakefile.read_text()
                    + '\n[[require]]\nname = "Physlib"\n' + require
                    + 'git = "https://github.com/leanprover-community/physlib"\n'
                    + 'rev = "v4.35.0"\n')
                manifest = json.loads(
                    (root / "lake-manifest.json").read_text())
                manifest["packages"].append(entry)
                (root / "lake-manifest.json").write_text(
                    json.dumps(manifest, indent=1))
                return pinned_bump.verify_manifest(
                    client, root, config, "v4.35.0", base_manifest)

        def physlib_entry(**overrides):
            entry = {
                "name": "Physlib", "type": "git",
                "url": "https://github.com/leanprover-community/physlib",
                "rev": physlib_sha, "inputRev": "v4.35.0",
                "inherited": False, "configFile": "lakefile.toml",
                "manifestFile": "lake-manifest.json",
                "scope": "", "subDir": None,
            }
            entry.update(overrides)
            return entry

        # The Codex repro: attacker scope, omitted inherited, altered
        # configFile, extra field -- all must be reported.
        repro = physlib_entry()
        del repro["inherited"]
        repro["scope"] = "attacker"
        repro["configFile"] = "lakefile.lean"
        repro["bogus"] = 1
        problems = build(repro)
        self.assertTrue(any("scope" in p for p in problems), problems)
        self.assertTrue(any("inherited" in p for p in problems), problems)
        self.assertTrue(any("configFile" in p for p in problems), problems)
        self.assertTrue(any("keys" in p for p in problems), problems)
        # Fixed: no problems.
        self.assertEqual(build(physlib_entry()), [])
        # Explicit lakefile scope is carried into the manifest.
        scoped = physlib_entry(scope="leanprover-community")
        self.assertEqual(
            build(scoped, require='scope = "leanprover-community"\n'), [])
        self.assertTrue(any(
            "scope" in p
            for p in build(physlib_entry(),
                           require='scope = "leanprover-community"\n')))

    def test_verify_manifest_configfile_pinned_upstream(self):
        # configFile is the dep's own upstream lakefile, not a free choice.
        config = json.loads(json.dumps(CONFIG))
        config["deps"].append(
            {"name": "Physlib", "repo": "leanprover-community/physlib"})
        upstream = {}
        for dep in config["deps"]:
            upstream[(dep["repo"], SHAS[(dep["repo"], "v4.35.0")])] = \
                upstream_manifest(["batteries", "Qq"])
        lakefiles = {
            (dep["repo"], "lakefile.toml")
            for dep in config["deps"] if dep["name"] != "Physlib"
        } | {("leanprover-community/physlib", "lakefile.lean")}
        client = FakeGitHub(tags={}, upstream=upstream, lakefiles=lakefiles)
        physlib_sha = SHAS[("leanprover-community/physlib", "v4.35.0")]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            write_tree(root, "v4.35.0")
            base_manifest = json.loads(
                (root / "lake-manifest.json").read_text())
            lakefile = root / "lakefile.toml"
            lakefile.write_text(
                lakefile.read_text()
                + '\n[[require]]\nname = "Physlib"\n'
                + 'git = "https://github.com/leanprover-community/physlib"\n'
                + 'rev = "v4.35.0"\n')
            for config_file, should_pass in (("lakefile.toml", False),
                                              ("lakefile.lean", True)):
                manifest = json.loads(json.dumps(base_manifest))
                manifest["packages"].append({
                    "name": "Physlib", "type": "git",
                    "url": "https://github.com/leanprover-community/physlib",
                    "rev": physlib_sha, "inputRev": "v4.35.0",
                    "inherited": False, "configFile": config_file,
                    "manifestFile": "lake-manifest.json",
                    "scope": "", "subDir": None,
                })
                (root / "lake-manifest.json").write_text(
                    json.dumps(manifest, indent=1))
                problems = pinned_bump.verify_manifest(
                    client, root, config, "v4.35.0", base_manifest)
                if should_pass:
                    self.assertEqual(problems, [], config_file)
                else:
                    self.assertTrue(any(
                        "configFile" in p for p in problems), problems)

    def test_config_extension_rejects_removing_healthy_rule(self):
        healthy = {"path": "README.md", "pattern": "badge", "replacement": "badge"}
        base = json.loads(json.dumps(CONFIG))
        base["doc_replacements"] = base.get("doc_replacements", []) + [healthy]
        pr = json.loads(json.dumps(base))
        pr["doc_replacements"] = [e for e in pr["doc_replacements"] if e != healthy]
        problems = pinned_bump.check_config_extension(base, pr, frozenset())
        self.assertTrue(any("doc_replacements" in p for p in problems))

    def test_guard_fails_new_dep_wrong_source(self):
        # Codex P1: a new require sourcing from the wrong org must fail.
        self.assertEqual(
            self._run_guard(same_pin=True, add_dep=True,
                            add_dep_wrong_source=True), 1)

    def test_guard_fails_malformed_require_entry(self):
        # Audit: a non-table [[require]] entry must fail cleanly, not crash.
        self.assertEqual(
            self._run_guard(same_pin=True, malformed_require=True), 1)

    def test_guard_fails_nonstring_rev(self):
        # Audit: a non-string rev must fail cleanly, not crash in tag math.
        self.assertEqual(
            self._run_guard(same_pin=True, nonstring_rev=True), 1)

    def test_guard_fails_same_pin_duplicate_require(self):
        # Codex P1: a shadowed mathlib entry (v9.99.99 before the real
        # v4.35.0 entry) must fail; set/dict collapse must not hide it.
        self.assertEqual(
            self._run_guard(same_pin=True, duplicate_shadow=True), 1)

    def test_guard_fails_third_migration_ledger(self):
        # Codex P2: migration_ledgers must stay unchanged; a third entry
        # would disable all subsequent automated bumps. Same-pin mode
        # isolates the ledger check (bump mode would fail earlier on the
        # config change itself).
        self.assertEqual(
            self._run_guard(same_pin=True, config_add_ledger=True), 1)

    def test_guard_fails_dependency_removal(self):
        # Codex P1: removing a dep from config, lakefile, manifest, and
        # pin-policy replacements must fail the monotone-additions policy.
        self.assertEqual(self._run_guard(same_pin=True, remove_dep=True), 1)

    def test_guard_passes_same_pin_addition_with_test_update(self):
        # Codex P1: a dep addition that also updates the test fixtures
        # must pass; the test module is not guard code.
        self.assertEqual(
            self._run_guard(same_pin=True, add_dep=True,
                            changed_guard_test=True), 0)

    def test_guard_fails_config_only_dep_without_lakefile(self):
        # A config-only dependency addition without the lakefile half
        # would drift the config from the lakefile, so it must fail.
        self.assertEqual(
            self._run_guard(changed_only_config=True,
                            config_add_dep_only=True), 1)

    def test_replacement_sha_placeholder(self):
        out = pinned_bump.apply_replacements_to_text(
            'rev "' + "a" * 40 + '"',
            [{"pattern": '"[0-9a-f]{40}"', "replacement": '"{sha:mathlib}"'}],
            "v4.36.0", {"mathlib": "f" * 40},
        )
        self.assertIn("f" * 40, out)


class PushTests(unittest.TestCase):
    def test_run_redacts_secrets_in_error(self):
        import subprocess
        import unittest.mock
        secret = "SECRET-TOKEN-123"
        fake = subprocess.CompletedProcess(
            args=["git", "push", f"https://x-access-token:{secret}@github.com/x.git"],
            returncode=1, stdout="", stderr=f"fatal: could not read from {secret}\n")
        with unittest.mock.patch.object(
                pinned_bump.subprocess, "run", return_value=fake):
            with self.assertRaises(RuntimeError) as caught:
                pinned_bump.run(["git", "push", "https://example.invalid/x.git"],
                                redact=(secret,))
        self.assertNotIn(secret, str(caught.exception))
        self.assertIn("[redacted]", str(caught.exception))

    def test_push_branch_uses_credential_helper_not_url_token(self):
        import unittest.mock
        captured = {}

        def fake_run(cmd, **kwargs):
            captured["cmd"] = cmd
            captured.update(kwargs)
            return ""

        with unittest.mock.patch.object(pinned_bump, "run", side_effect=fake_run):
            pinned_bump.push_branch("example/repo", "bump-pinned/v4.36.0",
                                    "TOKEN-ABC-123")
        argv = captured["cmd"]
        self.assertNotIn("TOKEN-ABC-123", " ".join(argv))
        self.assertNotIn("x-access-token:TOKEN", " ".join(argv))
        self.assertIn("credential.helper", " ".join(argv))
        helper = argv[argv.index("-c") + 1]
        self.assertIn("$APP_TOKEN", helper)
        self.assertIn("https://github.com/example/repo.git", argv)
        self.assertEqual(captured["env"]["APP_TOKEN"], "TOKEN-ABC-123")
        self.assertEqual(captured["redact"], ("TOKEN-ABC-123",))


class PreparedFilesTests(unittest.TestCase):
    def test_prepared_files(self):
        self.assertEqual(
            pinned_bump.prepared_files(CONFIG),
            ["README.md", "lake-manifest.json", "lakefile.toml", "lean-toolchain"],
        )
        config = dict(CONFIG, pin_policy={"path": "scripts/check_lake_surface.py"})
        self.assertIn("scripts/check_lake_surface.py", pinned_bump.prepared_files(config))
        config = dict(CONFIG, migration_ledgers=[
            "blueprint/migrations/AlgebraNotes.json",
            "blueprint/migrations/AlgebraNotesChecks.json",
        ])
        self.assertIn(
            "blueprint/migrations/AlgebraNotes.json",
            pinned_bump.prepared_files(config))
        self.assertIn(
            "blueprint/migrations/AlgebraNotesChecks.json",
            pinned_bump.prepared_files(config))

    def test_stage_and_verify_prepared(self):
        import os
        repo_root = Path(__file__).resolve().parent.parent.parent
        real_config = load_config(repo_root)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for rel in ["lean-toolchain", "lakefile.toml", "lake-manifest.json",
                        "README.md"]:
                (root / rel).write_text("placeholder\n")
            (root / "scripts").mkdir()
            (root / "scripts/check_lake_surface.py").write_text("placeholder\n")
            migrations = root / "blueprint" / "migrations"
            migrations.mkdir(parents=True)
            (migrations / "AlgebraNotes.json").write_text("placeholder\n")
            (migrations / "AlgebraNotesChecks.json").write_text("placeholder\n")
            old_cwd = os.getcwd()
            os.chdir(root)
            try:
                args = type("A", (), {"dest": str(root / "staged")})()
                self.assertEqual(pinned_bump.cmd_stage_prepared(args), 0)
                vargs = type("A", (), {"dir": str(root / "staged")})()
                self.assertEqual(pinned_bump.cmd_verify_staged(vargs), 0)
                (root / "staged" / "evil.py").write_text("x\n")
                self.assertEqual(pinned_bump.cmd_verify_staged(vargs), 1)
                (root / "staged" / "evil.py").unlink()
                (root / "staged" / "README.md").unlink()
                self.assertEqual(pinned_bump.cmd_verify_staged(vargs), 1)
            finally:
                os.chdir(old_cwd)


class ValidatePreparedTests(unittest.TestCase):
    OLD = SHAS[("leanprover-community/mathlib4", "v4.35.0")]
    NEW = SHAS[("leanprover-community/mathlib4", "v4.36.0")]

    def _setup(self, tmp):
        repo_root = Path(__file__).resolve().parent.parent.parent
        real_config = load_config(repo_root)
        base = Path(tmp) / "base"
        prepared = Path(tmp) / "prepared"
        base.mkdir()
        write_tree(base, "v4.35.0", config=real_config)
        write_migration_ledgers(
            base, mathlib_sha=self.OLD, lean_tag="leanprover/lean4:v4.35.0")
        with open(base / "README.md", "a", encoding="utf-8") as f:
            f.write("https://github.com/leanprover/lean4/releases/tag/v4.35.0\n")
        (base / "scripts").mkdir()
        (base / real_config["pin_policy"]["path"]).write_text(
            (repo_root / real_config["pin_policy"]["path"]).read_text())
        shutil.copytree(base, prepared)
        shas = {d["name"]: SHAS[(d["repo"], "v4.36.0")]
                for d in real_config["deps"]}
        pinned_bump.apply_pin_edits(
            prepared, real_config, "v4.35.0", "v4.36.0", shas)
        # Simulate `lake update` in prepare: it rewrites the direct
        # manifest entries to the new rev/inputRev; apply_pin_edits
        # does not touch the manifest.
        manifest_path = prepared / "lake-manifest.json"
        manifest = json.loads(manifest_path.read_text())
        for pkg in manifest["packages"]:
            if not pkg.get("inherited"):
                pkg["rev"] = shas[pkg["name"]]
                pkg["inputRev"] = "v4.36.0"
        manifest_path.write_text(json.dumps(manifest, indent=1))
        base_files = {
            rel: (base / rel).read_text(encoding="utf-8")
            for rel in ["lake-manifest.json", "lakefile.toml", "README.md",
                        "lean-toolchain",
                        "blueprint/migrations/AlgebraNotes.json",
                        "blueprint/migrations/AlgebraNotesChecks.json",
                        real_config["pin_policy"]["path"]]
        }
        upstream = {}
        for dep in real_config["deps"]:
            upstream[(dep["repo"], SHAS[(dep["repo"], "v4.36.0")])] = (
                upstream_manifest(["batteries", "Qq"]))
        client = FakeGitHub(
            tags={slug: ["v4.35.0", "v4.36.0"] for slug in [
                real_config["toolchain_repo"],
                *(dep["repo"] for dep in real_config["deps"])]},
            upstream=upstream, module_sources=MODULE_SOURCES)
        return prepared, real_config, base_files, client

    def test_valid_prepared_tree_passes(self):
        with tempfile.TemporaryDirectory() as tmp:
            prepared, config, base_files, client = self._setup(tmp)
            self.assertEqual(
                pinned_bump.validate_prepared_contents(
                    client, prepared, config, "v4.36.0", allow_rc=False,
                    base_files=base_files),
                [])

    def test_pin_policy_tamper_fails(self):
        with tempfile.TemporaryDirectory() as tmp:
            prepared, config, base_files, client = self._setup(tmp)
            path = prepared / config["pin_policy"]["path"]
            shas = {d["name"]: SHAS[(d["repo"], "v4.36.0")]
                    for d in config["deps"]}
            path.write_text(path.read_text().replace(shas["mathlib"], "0" * 40))
            self.assertNotEqual(
                pinned_bump.validate_prepared_contents(
                    client, prepared, config, "v4.36.0", allow_rc=False,
                    base_files=base_files),
                [])

    def test_manifest_tamper_fails(self):
        with tempfile.TemporaryDirectory() as tmp:
            prepared, config, base_files, client = self._setup(tmp)
            path = prepared / "lake-manifest.json"
            manifest = json.loads(path.read_text())
            for pkg in manifest["packages"]:
                if pkg.get("inherited"):
                    pkg["rev"] = "d" * 40
            path.write_text(json.dumps(manifest, indent=1))
            self.assertNotEqual(
                pinned_bump.validate_prepared_contents(
                    client, prepared, config, "v4.36.0", allow_rc=False,
                    base_files=base_files),
                [])

    def test_doc_tamper_fails(self):
        with tempfile.TemporaryDirectory() as tmp:
            prepared, config, base_files, client = self._setup(tmp)
            path = prepared / "README.md"
            path.write_text(path.read_text().replace("v4.36.0", "v4.35.0"))
            self.assertNotEqual(
                pinned_bump.validate_prepared_contents(
                    client, prepared, config, "v4.36.0", allow_rc=False,
                    base_files=base_files),
                [])

    def test_stale_ledger_fails(self):
        with tempfile.TemporaryDirectory() as tmp:
            prepared, config, base_files, client = self._setup(tmp)
            write_migration_ledgers(
                prepared, mathlib_sha=self.OLD,
                lean_tag="leanprover/lean4:v4.35.0")
            self.assertNotEqual(
                pinned_bump.validate_prepared_contents(
                    client, prepared, config, "v4.36.0", allow_rc=False,
                    base_files=base_files),
                [])

    def test_forged_ledger_records_fail(self):
        # Pin-consistent (same pins/hashes) but with replaced records:
        # the exact-derived-content check must fail it.
        with tempfile.TemporaryDirectory() as tmp:
            prepared, config, base_files, client = self._setup(tmp)
            path = prepared / "blueprint/migrations/AlgebraNotes.json"
            ledger = json.loads(path.read_text())
            ledger["records"] = []
            path.write_text(json.dumps(
                ledger, sort_keys=True, separators=(",", ":")),
                encoding="utf-8")
            self.assertNotEqual(
                pinned_bump.validate_prepared_contents(
                    client, prepared, config, "v4.36.0", allow_rc=False,
                    base_files=base_files),
                [])

    def test_missing_api_at_new_pin_fails(self):
        # The re-pinned pointers advance, but Mathlib/Foo.lean at the
        # new SHA no longer declares N1: the existence check must fail.
        with tempfile.TemporaryDirectory() as tmp:
            prepared, config, base_files, client = self._setup(tmp)
            client.contents = lambda slug, path, ref: (
                b"theorem Other : True := trivial\n")
            self.assertNotEqual(
                pinned_bump.validate_prepared_contents(
                    client, prepared, config, "v4.36.0", allow_rc=False,
                    base_files=base_files),
                [])


class ValidatePreparedGitTests(unittest.TestCase):
    """cmd_validate_prepared end-to-end via git HEAD as the base tree."""

    def _repo(self, tmp, *, tamper=False):
        import os
        import subprocess
        repo_root = Path(__file__).resolve().parent.parent.parent
        real_config = load_config(repo_root)
        root = Path(tmp)
        subprocess.run(["git", "init", "-q"], cwd=root, check=True)
        subprocess.run(["git", "config", "user.name", "t"], cwd=root, check=True)
        subprocess.run(["git", "config", "user.email", "t@t"], cwd=root, check=True)
        write_tree(root, "v4.35.0", config=real_config)
        write_migration_ledgers(
            root, mathlib_sha=SHAS[("leanprover-community/mathlib4", "v4.35.0")],
            lean_tag="leanprover/lean4:v4.35.0")
        with open(root / "README.md", "a", encoding="utf-8") as f:
            f.write("https://github.com/leanprover/lean4/releases/tag/v4.35.0\n")
        (root / "scripts").mkdir()
        (root / real_config["pin_policy"]["path"]).write_text(
            (repo_root / real_config["pin_policy"]["path"]).read_text())
        subprocess.run(["git", "add", "-A"], cwd=root, check=True)
        subprocess.run(["git", "commit", "-qm", "base"], cwd=root, check=True)
        shas = {d["name"]: SHAS[(d["repo"], "v4.36.0")]
                for d in real_config["deps"]}
        pinned_bump.apply_pin_edits(root, real_config, "v4.35.0", "v4.36.0", shas)
        manifest_path = root / "lake-manifest.json"
        manifest = json.loads(manifest_path.read_text())
        for pkg in manifest["packages"]:
            if not pkg.get("inherited"):
                pkg["rev"] = shas[pkg["name"]]
                pkg["inputRev"] = "v4.36.0"
        manifest_path.write_text(json.dumps(manifest, indent=1))
        if tamper:
            path = root / real_config["pin_policy"]["path"]
            path.write_text(
                path.read_text().replace(shas["mathlib"], "0" * 40))
        upstream = {}
        for dep in real_config["deps"]:
            upstream[(dep["repo"], SHAS[(dep["repo"], "v4.36.0")])] = (
                upstream_manifest(["batteries", "Qq"]))
        client = FakeGitHub(
            tags={slug: ["v4.35.0", "v4.36.0"] for slug in [
                real_config["toolchain_repo"],
                *(dep["repo"] for dep in real_config["deps"])]},
            upstream=upstream, module_sources=MODULE_SOURCES)
        return root, client

    def test_validate_prepared_cli_passes_and_fails_tamper(self):
        import os
        for tamper, expected in [(False, 0), (True, 1)]:
            with tempfile.TemporaryDirectory() as tmp:
                root, client = self._repo(tmp, tamper=tamper)
                import pinned_bump as module
                real_github = module.GitHub
                module.GitHub = lambda: client
                old_cwd = os.getcwd()
                os.chdir(root)
                try:
                    args = type("A", (), {
                        "target": "v4.36.0", "allow_rc": False,
                    })()
                    self.assertEqual(module.cmd_validate_prepared(args), expected)
                finally:
                    os.chdir(old_cwd)
                    module.GitHub = real_github


class MergeGroupTests(unittest.TestCase):
    def test_parses_merge_group_head_ref(self):
        self.assertEqual(
            pinned_bump.parse_merge_group_head_ref(
                "gh-readonly-queue/main/pr-928-abcdef"),
            928)
        self.assertEqual(
            pinned_bump.parse_merge_group_head_ref("pr-123"), 123)

    def test_unparseable_head_ref_fails_closed(self):
        self.assertIsNone(pinned_bump.parse_merge_group_head_ref("main"))
        self.assertIsNone(pinned_bump.parse_merge_group_head_ref(
            "gh-readonly-queue/main/pr-abc"))
        self.assertIsNone(pinned_bump.parse_merge_group_head_ref(""))


class MigrationLedgerTests(unittest.TestCase):
    OLD = SHAS[("leanprover-community/mathlib4", "v4.35.0")]
    NEW = SHAS[("leanprover-community/mathlib4", "v4.36.0")]

    def _tree(self, tmp):
        root = Path(tmp)
        write_tree(root, "v4.35.0")
        write_migration_ledgers(
            root, mathlib_sha=self.OLD, lean_tag="leanprover/lean4:v4.35.0")
        return root

    def test_repin_moves_mathlib_pins_and_recomputes_hashes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self._tree(tmp)
            ledger_path = root / "blueprint/migrations/AlgebraNotes.json"
            checks_path = root / "blueprint/migrations/AlgebraNotesChecks.json"
            old_ledger_text = ledger_path.read_text()
            old_checks_text = checks_path.read_text()
            changed = pinned_bump.repin_migration_ledgers(
                root, "v4.36.0", {"mathlib": self.NEW})
            self.assertEqual(changed, [
                "blueprint/migrations/AlgebraNotes.json",
                "blueprint/migrations/AlgebraNotesChecks.json",
            ])
            ledger = json.loads(ledger_path.read_text())
            checks = json.loads(checks_path.read_text())
            self.assertEqual(ledger["pins"],
                             {"mathlib": self.NEW, "lean": "leanprover/lean4:v4.36.0"})
            self.assertEqual(
                [a["revision"] for a in ledger["destination_apis"]],
                [self.NEW, MIGRATION_BASE])
            self.assertEqual(
                [a["revision"] for a in checks["triage_apis"]],
                [self.NEW, MIGRATION_BASE])
            # Hashes recomputed independently in this test, not by pinned_bump.
            expected_ledger, expected_checks = migration_fixture(
                mathlib_sha=self.NEW, lean_tag="leanprover/lean4:v4.36.0")
            self.assertEqual(ledger, expected_ledger)
            self.assertEqual(checks, expected_checks)
            self.assertEqual(
                pinned_bump.check_migration_ledger_pins(
                    ledger, checks, mathlib_sha=self.NEW,
                    lean_tag="leanprover/lean4:v4.36.0"), [])
            # Formatting preserved: the new texts are the old texts with
            # exactly the intended token swaps applied.
            expected_ledger_text = old_ledger_text.replace(
                f'"mathlib":"{self.OLD}"', f'"mathlib":"{self.NEW}"').replace(
                '"lean":"leanprover/lean4:v4.35.0"',
                '"lean":"leanprover/lean4:v4.36.0"').replace(
                f'"revision":"{self.OLD}"', f'"revision":"{self.NEW}"')
            self.assertEqual(ledger_path.read_text(), expected_ledger_text)

    def test_exact_check_accepts_derived_pair(self):
        base_ledger, base_checks = migration_fixture(
            mathlib_sha=self.OLD, lean_tag="leanprover/lean4:v4.35.0")
        expected_ledger, expected_checks = migration_fixture(
            mathlib_sha=self.NEW, lean_tag="leanprover/lean4:v4.36.0")
        self.assertEqual(
            pinned_bump.check_ledgers_match_expected(
                expected_ledger, expected_checks,
                base_ledger=base_ledger, base_checks=base_checks,
                old_mathlib=self.OLD, old_lean="leanprover/lean4:v4.35.0",
                new_mathlib=self.NEW, new_lean="leanprover/lean4:v4.36.0"),
            [])

    def test_exact_check_rejects_changed_migration_status(self):
        base_ledger, base_checks = migration_fixture(
            mathlib_sha=self.OLD, lean_tag="leanprover/lean4:v4.35.0")
        expected_ledger, expected_checks = migration_fixture(
            mathlib_sha=self.NEW, lean_tag="leanprover/lean4:v4.36.0")
        expected_ledger = dict(expected_ledger, migration="complete")
        self.assertNotEqual(
            pinned_bump.check_ledgers_match_expected(
                expected_ledger, expected_checks,
                base_ledger=base_ledger, base_checks=base_checks,
                old_mathlib=self.OLD, old_lean="leanprover/lean4:v4.35.0",
                new_mathlib=self.NEW, new_lean="leanprover/lean4:v4.36.0"),
            [])

    def test_repin_refuses_stale_pre_bump_pair(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self._tree(tmp)
            path = root / "blueprint/migrations/AlgebraNotes.json"
            ledger = json.loads(path.read_text())
            ledger["pins"]["mathlib"] = "0" * 40
            path.write_text(json.dumps(
                ledger, sort_keys=True, separators=(",", ":")), encoding="utf-8")
            with self.assertRaises(ValueError):
                pinned_bump.repin_migration_ledgers(
                    root, "v4.36.0", {"mathlib": self.NEW})

    def test_repin_refuses_unexpected_api_revision(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self._tree(tmp)
            path = root / "blueprint/migrations/AlgebraNotes.json"
            ledger = json.loads(path.read_text())
            ledger["destination_apis"][0]["revision"] = "0" * 40
            path.write_text(json.dumps(
                ledger, sort_keys=True, separators=(",", ":")), encoding="utf-8")
            with self.assertRaises(ValueError):
                pinned_bump.repin_migration_ledgers(
                    root, "v4.36.0", {"mathlib": self.NEW})

    def test_repin_is_noop_when_already_at_target(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self._tree(tmp)
            ledger_path = root / "blueprint/migrations/AlgebraNotes.json"
            before = ledger_path.read_text()
            self.assertEqual(pinned_bump.repin_migration_ledgers(
                root, "v4.35.0", {"mathlib": self.OLD}), [])
            self.assertEqual(ledger_path.read_text(), before)

    def test_apply_pin_edits_repins_ledgers(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self._tree(tmp)
            config = dict(CONFIG, migration_ledgers=[
                "blueprint/migrations/AlgebraNotes.json",
                "blueprint/migrations/AlgebraNotesChecks.json",
            ])
            changed = pinned_bump.apply_pin_edits(
                root, config, "v4.35.0", "v4.36.0", {"mathlib": self.NEW})
            self.assertIn("blueprint/migrations/AlgebraNotes.json", changed)
            ledger = json.loads(
                (root / "blueprint/migrations/AlgebraNotes.json").read_text())
            self.assertEqual(ledger["pins"]["mathlib"], self.NEW)
            self.assertEqual(pinned_bump.current_tag(root, config), "v4.36.0")


class ApiExistenceTests(unittest.TestCase):
    OLD = SHAS[("leanprover-community/mathlib4", "v4.35.0")]
    NEW = SHAS[("leanprover-community/mathlib4", "v4.36.0")]

    def _client(self, sources):
        class C:
            def contents(self, slug, path, ref):
                if (slug, path) in sources:
                    return sources[(slug, path)]
                raise RuntimeError(f"not found: {slug} {path}@{ref}")
        return C()

    def test_passes_when_apis_declared(self):
        ledger, checks = migration_fixture(
            mathlib_sha=self.NEW, lean_tag="leanprover/lean4:v4.36.0")
        client = self._client({
            ("leanprover-community/mathlib4", "Mathlib/Foo.lean"):
                b"theorem N1 : True := trivial\n",
        })
        self.assertEqual(pinned_bump.verify_apis_exist_at_pin(
            client, ledger, checks, mathlib_sha=self.NEW,
            mathlib_repo="leanprover-community/mathlib4"), [])

    def test_fails_when_api_renamed_away(self):
        ledger, checks = migration_fixture(
            mathlib_sha=self.NEW, lean_tag="leanprover/lean4:v4.36.0")
        client = self._client({
            ("leanprover-community/mathlib4", "Mathlib/Foo.lean"):
                b"theorem Other : True := trivial\n",
        })
        problems = pinned_bump.verify_apis_exist_at_pin(
            client, ledger, checks, mathlib_sha=self.NEW,
            mathlib_repo="leanprover-community/mathlib4")
        self.assertTrue(any("N1" in p for p in problems), problems)

    def test_fails_when_api_only_in_comment(self):
        ledger, checks = migration_fixture(
            mathlib_sha=self.NEW, lean_tag="leanprover/lean4:v4.36.0")
        client = self._client({
            ("leanprover-community/mathlib4", "Mathlib/Foo.lean"):
                b"-- theorem N1 : True := trivial\n",
        })
        problems = pinned_bump.verify_apis_exist_at_pin(
            client, ledger, checks, mathlib_sha=self.NEW,
            mathlib_repo="leanprover-community/mathlib4")
        self.assertTrue(any("N1" in p for p in problems), problems)

    def test_fails_when_api_in_wrong_namespace(self):
        ledger, checks = migration_fixture(
            mathlib_sha=self.NEW, lean_tag="leanprover/lean4:v4.36.0")
        # The ledger wants N1 in Mathlib.Foo; a declaration of Other.N1
        # (qualified, or N1 under `namespace Other`) is not it.
        for source in (
            b"theorem Other.N1 : True := trivial\n",
            b"namespace Other\ntheorem N1 : True := trivial\nend Other\n",
        ):
            client = self._client({
                ("leanprover-community/mathlib4", "Mathlib/Foo.lean"): source,
            })
            problems = pinned_bump.verify_apis_exist_at_pin(
                client, ledger, checks, mathlib_sha=self.NEW,
                mathlib_repo="leanprover-community/mathlib4")
            self.assertTrue(any("N1" in p for p in problems), (source, problems))

    def test_passes_when_api_declared_under_matching_namespace(self):
        # Fixture API is bare "N1"; a module declaring it as N1 under no
        # namespace passes, and a qualified ledger name passes when the
        # namespace matches. Use a qualified ledger entry for the latter.
        ledger, checks = migration_fixture(
            mathlib_sha=self.NEW, lean_tag="leanprover/lean4:v4.36.0")
        ledger["destination_apis"][0]["name"] = "Wanted.N1"
        checks["triage_apis"][0]["name"] = "Wanted.N1"
        client = self._client({
            ("leanprover-community/mathlib4", "Mathlib/Foo.lean"):
                b"namespace Wanted\ntheorem N1 : True := trivial\nend Wanted\n",
        })
        self.assertEqual(pinned_bump.verify_apis_exist_at_pin(
            client, ledger, checks, mathlib_sha=self.NEW,
            mathlib_repo="leanprover-community/mathlib4"), [])

    def test_fails_closed_when_module_fetch_fails(self):
        ledger, checks = migration_fixture(
            mathlib_sha=self.NEW, lean_tag="leanprover/lean4:v4.36.0")
        client = self._client({})
        problems = pinned_bump.verify_apis_exist_at_pin(
            client, ledger, checks, mathlib_sha=self.NEW,
            mathlib_repo="leanprover-community/mathlib4")
        self.assertTrue(any("cannot fetch" in p for p in problems), problems)

    def test_unnamed_instance_needs_only_module_file(self):
        ledger, checks = migration_fixture(
            mathlib_sha=self.NEW, lean_tag="leanprover/lean4:v4.36.0")
        checks["triage_apis"].append({
            "id": "lane:anon", "lane": "lane", "name": None,
            "kind": "unnamed_instance", "module": "Mathlib.Bar",
            "revision": self.NEW, "row_content_sha256": "0" * 64,
        })
        client = self._client({
            ("leanprover-community/mathlib4", "Mathlib/Foo.lean"):
                b"theorem N1 : True := trivial\n",
            ("leanprover-community/mathlib4", "Mathlib/Bar.lean"):
                b"-- no named declarations here\n",
        })
        self.assertEqual(pinned_bump.verify_apis_exist_at_pin(
            client, ledger, checks, mathlib_sha=self.NEW,
            mathlib_repo="leanprover-community/mathlib4"), [])


class ForkPrTests(unittest.TestCase):
    def _pr(self, *, head_repo, head_ref, base_ref="main"):
        return {
            "head": {"ref": head_ref, "repo": {"full_name": head_repo}},
            "base": {"ref": base_ref},
        }

    def test_existing_bump_pr_requires_same_repo_and_main(self):
        branch = "bump-pinned/v4.36.0"
        self.assertTrue(pinned_bump._is_existing_bump_pr(
            self._pr(head_repo="example/repo", head_ref=branch),
            "example/repo", branch))
        self.assertFalse(pinned_bump._is_existing_bump_pr(
            self._pr(head_repo="fork/repo", head_ref=branch),
            "example/repo", branch))
        self.assertFalse(pinned_bump._is_existing_bump_pr(
            self._pr(head_repo="example/repo", head_ref=branch, base_ref="develop"),
            "example/repo", branch))
        self.assertFalse(pinned_bump._is_existing_bump_pr(
            self._pr(head_repo="example/repo", head_ref="bump-pinned/v4.35.0"),
            "example/repo", branch))

    def test_superseded_candidate_ignores_forks_and_current_branch(self):
        branch = "bump-pinned/v4.36.0"
        self.assertTrue(pinned_bump._is_superseded_candidate(
            self._pr(head_repo="example/repo", head_ref="bump-pinned/v4.35.0"),
            "example/repo", branch, "v4.36.0"))
        self.assertFalse(pinned_bump._is_superseded_candidate(
            self._pr(head_repo="fork/repo", head_ref="bump-pinned/v4.35.0"),
            "example/repo", branch, "v4.36.0"))
        self.assertFalse(pinned_bump._is_superseded_candidate(
            self._pr(head_repo="example/repo", head_ref=branch),
            "example/repo", branch, "v4.36.0"))
        self.assertFalse(pinned_bump._is_superseded_candidate(
            self._pr(head_repo="example/repo", head_ref="some-feature"),
            "example/repo", branch, "v4.36.0"))

    def test_superseded_candidate_ignores_non_main_base(self):
        branch = "bump-pinned/v4.36.0"
        # An older bump PR intentionally targeting a release branch must
        # never be closed when this run publishes to main.
        self.assertFalse(pinned_bump._is_superseded_candidate(
            self._pr(head_repo="example/repo", head_ref="bump-pinned/v4.35.0",
                     base_ref="release"),
            "example/repo", branch, "v4.36.0"))
        self.assertTrue(pinned_bump._is_superseded_candidate(
            self._pr(head_repo="example/repo", head_ref="bump-pinned/v4.35.0",
                     base_ref="main"),
            "example/repo", branch, "v4.36.0"))

    def test_superseded_candidate_requires_strictly_older_target(self):
        branch = "bump-pinned/v4.36.0"
        # A newer open bump PR must never be closed when this run publishes
        # an older manual target.
        self.assertFalse(pinned_bump._is_superseded_candidate(
            self._pr(head_repo="example/repo", head_ref="bump-pinned/v4.37.0"),
            "example/repo", branch, "v4.36.0"))
        # An unparseable branch suffix is not a superseded target.
        self.assertFalse(pinned_bump._is_superseded_candidate(
            self._pr(head_repo="example/repo", head_ref="bump-pinned/not-a-tag"),
            "example/repo", branch, "v4.36.0"))
        # The same target on another branch is not strictly older.
        self.assertFalse(pinned_bump._is_superseded_candidate(
            self._pr(head_repo="example/repo", head_ref="bump-pinned/v4.36.0"),
            "example/repo", "bump-pinned/v4.36.0-other", "v4.36.0"))

    def test_bot_only_fails_closed_on_partial_commit_fetch(self):
        bot = [{"author": {"login": "bump-bot[bot]"}}]
        self.assertTrue(pinned_bump._pr_is_bot_only(bot, 1))
        self.assertTrue(pinned_bump._pr_is_bot_only(bot, None))
        # The PR reports more commits than were fetched: a human repair
        # commit may have been omitted, so this is not bot-only.
        self.assertFalse(pinned_bump._pr_is_bot_only(bot, 101))
        self.assertFalse(pinned_bump._pr_is_bot_only(
            bot + [{"author": {"login": "akiezun"}}], 2))
        self.assertFalse(pinned_bump._pr_is_bot_only([], None))

    def test_pr_commits_paginates(self):
        pages = {
            1: [{"author": {"login": "bump-bot[bot]"}}] * 100,
            2: [{"author": {"login": "bump-bot[bot]"}}],
            3: [],
        }

        class PagingGitHub(pinned_bump.GitHub):
            def __init__(self):
                super().__init__(repo="example/repo")
                self.paths = []

            def api(self, path):
                self.paths.append(path)
                import re as _re
                page = int(_re.search(r"[?&]page=(\d+)", path).group(1))
                return pages[page]

        client = PagingGitHub()
        self.assertEqual(len(client.pr_commits(123)), 101)
        self.assertEqual(
            client.paths,
            ["repos/example/repo/pulls/123/commits?per_page=100&page=1",
             "repos/example/repo/pulls/123/commits?per_page=100&page=2"])


class PrepareBaseTests(unittest.TestCase):
    def test_check_prepare_base(self):
        import os
        import subprocess
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            subprocess.run(["git", "config", "user.name", "t"], cwd=root, check=True)
            subprocess.run(["git", "config", "user.email", "t@t"], cwd=root, check=True)
            (root / "f").write_text("x\n")
            subprocess.run(["git", "add", "f"], cwd=root, check=True)
            subprocess.run(["git", "commit", "-qm", "c"], cwd=root, check=True)
            head = subprocess.run(
                ["git", "rev-parse", "HEAD"], cwd=root, check=True,
                text=True, capture_output=True).stdout.strip()
            old_cwd = os.getcwd()
            old_env = os.environ.get("PREPARE_BASE_SHA")
            os.chdir(root)
            try:
                os.environ["PREPARE_BASE_SHA"] = "0" * 40
                with self.assertRaises(ValueError):
                    pinned_bump.check_prepare_base()
                os.environ["PREPARE_BASE_SHA"] = head
                pinned_bump.check_prepare_base()
                del os.environ["PREPARE_BASE_SHA"]
                pinned_bump.check_prepare_base()
            finally:
                os.chdir(old_cwd)
                if old_env is None:
                    os.environ.pop("PREPARE_BASE_SHA", None)
                else:
                    os.environ["PREPARE_BASE_SHA"] = old_env


class ConfigTests(unittest.TestCase):
    def test_checked_in_config_matches_this_repo(self):
        config = load_config(Path(__file__).resolve().parent.parent.parent)
        self.assertEqual(
            [d["name"] for d in config["deps"]],
            ["mathlib", "cslib", "Physlib"],
        )
        repo_root = Path(__file__).resolve().parent.parent.parent
        # The pinned set is stable; the tag itself moves with each bump,
        # so only assert it is a final release tag the repo agrees on.
        self.assertTrue(pinned_bump.is_final(current_tag(repo_root, config)))
        self.assertEqual(
            config.get("migration_ledgers"),
            ["blueprint/migrations/AlgebraNotes.json",
             "blueprint/migrations/AlgebraNotesChecks.json"],
        )


class VersionTests(unittest.TestCase):
    def test_release_sorts_after_rc(self):
        self.assertGreater(pinned_bump.version_key("v4.36.0"),
                           pinned_bump.version_key("v4.36.0-rc2"))


def http_answer(status, body=b"", headers=()):
    """What `gh api --include` prints for an HTTP answer."""
    head = f"HTTP/2.0 {status} Status\n".encode()
    head += b"".join(f"{name}: {value}\r\n".encode() for name, value in headers)
    return head + b"Content-Type: application/json\r\n\r\n" + body


# (returncode, stdout, stderr) of `gh api --include` for each kind of transient failure.
TRANSIENT_ANSWERS = {
    "no answer": (1, b"", b'Get "https://api.github.com/x": dial tcp: i/o timeout'),
    "empty 200": (0, http_answer(200), b""),
    "cut-off 200": (0, http_answer(200, b'{"a": '), b""),
    "cut-off character": (0, http_answer(200, b'"\xe2\x82'), b""),
    "HTML 502": (1, http_answer(502, b"<html>"), b"gh: HTTP 502"),
    "503 without its status in gh's message": (1, http_answer(503, b'{"errors": "x"}'),
                                               b"gh: Service unavailable"),
    "408": (1, http_answer(408, b"{}"), b"gh: Request Timeout (HTTP 408)"),
    "200 with a leading zero": (0, http_answer(200, b'{"count": 01, "content": "aGk="}'), b""),
    "200 with NaN": (0, http_answer(200, b'{"count": NaN, "content": "aGk="}'), b""),
}
NOW = 1_800_000_000
SECONDARY = b'{"message": "You have exceeded a secondary rate limit. Please wait."}'


def rate_limited(status, headers, body=b"{}"):
    return (1, http_answer(status, body, headers), f"gh: rate limited (HTTP {status})".encode())


# A rate limit that asks for a wait, and how long it asks for, in seconds, at NOW.
RATE_LIMITS = {
    "Retry-After": (rate_limited(403, [("Retry-After", "30")]), 30),
    "429 with Retry-After": (rate_limited(429, [("Retry-After", "45")]), 45),
    "no request left": (rate_limited(403, [("X-Ratelimit-Remaining", "0"),
                                           ("X-Ratelimit-Reset", str(NOW + 20))]), 21),
    "secondary limit, by its message": (
        rate_limited(403, [("X-Ratelimit-Remaining", "4000")], SECONDARY), 60),
    "429 without timing headers": (rate_limited(429, []), 60),
}
# A rate limit that asks for more than the guard waits.
LONG_RATE_LIMITS = {
    "Retry-After": rate_limited(429, [("Retry-After", "120")]),
    "no request left": rate_limited(403, [("X-Ratelimit-Remaining", "0"),
                                          ("X-Ratelimit-Reset", str(NOW + 3600))]),
}
# Failures that are not retried; the stderr of the first misleads on purpose.
PERMANENT_ANSWERS = {
    "403 that mentions 404": (1, http_answer(403, b"{}", [("X-Ratelimit-Remaining", "4404")]),
                              b"gh: Not Found (HTTP 404); rate limit; timeout"),
    "401": (1, http_answer(401, b"{}"), b"gh: Bad credentials (HTTP 401)"),
    "422": (1, http_answer(422, b"{}"), b"gh: No commit found for SHA: abc (HTTP 422)"),
    "204": (0, http_answer(204), b""),
}


class GitHubApiRetryTests(unittest.TestCase):
    """GitHub.api retries a transient failure, judged by HTTP status only."""

    PATH = "repos/o/r/contents/f?ref=abc"
    OK = (0, http_answer(200, b"[]"), b"")

    def call(self, *outcomes):
        """Run GitHub.api with each gh call producing the next outcome: an
        exception to raise, or (returncode, stdout, stderr). Returns the result
        (or the exception raised), the gh calls, the sleeps and stderr."""
        calls, sleeps = [], []

        def run(args, **kwargs):
            calls.append((args, kwargs))
            outcome = outcomes[len(calls) - 1]
            if isinstance(outcome, BaseException):
                raise outcome
            code, stdout, stderr = outcome
            return subprocess.CompletedProcess(args, code, stdout, stderr)

        err = io.StringIO()
        with mock.patch.object(pinned_bump.subprocess, "run", run), \
                mock.patch.object(pinned_bump.time, "sleep", sleeps.append), \
                contextlib.redirect_stderr(err):
            try:
                result = GitHub("o/r").api(self.PATH)
            except (RuntimeError, ValueError) as exc:
                result = exc
        return result, calls, sleeps, err.getvalue()

    def test_returns_the_json_of_a_200(self):
        result, calls, sleeps, err = self.call((0, http_answer(200, b'{"a": "\xc3\xa9"}'), b""))
        self.assertEqual((result, sleeps, err), ({"a": "\u00e9"}, [], ""))
        self.assertEqual(calls[0][0], ["gh", "api", "--include", self.PATH])
        self.assertEqual(calls[0][1]["timeout"], 30)

    def test_a_transient_failure_is_retried(self):
        answers = [*TRANSIENT_ANSWERS.items(), ("timeout", subprocess.TimeoutExpired(["gh"], 30))]
        for kind, first in answers:
            with self.subTest(kind):
                result, calls, sleeps, err = self.call(first, self.OK)
                self.assertEqual(result, [])
                self.assertEqual((len(calls), len(sleeps)), (2, 1))
                self.assertIn(f"::warning::gh api {self.PATH}: attempt 1 of 5 failed", err)

    def test_waits_double_between_attempts(self):
        result, calls, sleeps, _ = self.call(*[TRANSIENT_ANSWERS["HTML 502"]] * 4, self.OK)
        self.assertEqual((result, len(calls)), ([], 5))
        for wait, base in zip(sleeps, (2, 4, 8, 16), strict=True):
            self.assertTrue(base <= wait <= 2 * base, (wait, base))

    def test_the_last_transient_failure_is_raised_as_before(self):
        result, calls, sleeps, _ = self.call(*[TRANSIENT_ANSWERS["HTML 502"]] * 5)
        self.assertNotIsInstance(result, pinned_bump.GitHubNotFound)
        self.assertEqual(str(result), f"gh api {self.PATH} failed: gh: HTTP 502")
        self.assertEqual((len(calls), len(sleeps)), (5, 4))
        result, _, _, _ = self.call(*[TRANSIENT_ANSWERS["empty 200"]] * 5)
        self.assertIsInstance(result, json.JSONDecodeError)
        result, _, _, _ = self.call(*[TRANSIENT_ANSWERS["cut-off character"]] * 5)
        self.assertIsInstance(result, UnicodeDecodeError)
        result, _, _, _ = self.call(*[subprocess.TimeoutExpired(["gh"], 30)] * 5)
        self.assertEqual(str(result), f"gh api {self.PATH} failed: no answer within 30 seconds")

    def test_a_404_raises_not_found_at_once(self):
        result, calls, sleeps, err = self.call(
            (1, http_answer(404, b'{"message": "Not Found"}'), b"gh: Not Found (HTTP 404)"))
        self.assertIsInstance(result, pinned_bump.GitHubNotFound)
        self.assertEqual(str(result), f"gh api {self.PATH} failed: gh: Not Found (HTTP 404)")
        self.assertEqual((len(calls), sleeps, err), (1, [], ""))

    def test_any_other_status_raises_at_once(self):
        for kind, answer in PERMANENT_ANSWERS.items():
            with self.subTest(kind):
                result, calls, sleeps, err = self.call(answer)
                self.assertIs(type(result), RuntimeError)
                self.assertEqual((len(calls), sleeps, err), (1, [], ""))
        self.assertEqual(str(self.call(PERMANENT_ANSWERS["204"])[0]),
                         f"gh api {self.PATH} failed: HTTP 204")

    def test_a_rate_limit_waits_as_long_as_it_asks(self):
        with mock.patch.object(pinned_bump.time, "time", return_value=float(NOW)):
            for kind, (answer, wait) in RATE_LIMITS.items():
                with self.subTest(kind):
                    result, calls, sleeps, _ = self.call(answer, self.OK)
                    self.assertEqual((result, len(calls), sleeps), ([], 2, [wait]))
            for kind, answer in LONG_RATE_LIMITS.items():
                with self.subTest(kind):
                    result, calls, sleeps, err = self.call(answer, self.OK)
                    self.assertIs(type(result), RuntimeError)
                    self.assertEqual((len(calls), sleeps), (1, []))
                    self.assertIn("longer than the guard waits", err)

    def test_a_second_fallback_wait_fails_at_once(self):
        for answer in (rate_limited(429, []),
                       rate_limited(403, [("X-Ratelimit-Remaining", "4000")], SECONDARY)):
            with self.subTest(answer=answer[1][:12]):
                result, calls, sleeps, err = self.call(answer, answer, self.OK)
                self.assertIs(type(result), RuntimeError)
                self.assertEqual((len(calls), sleeps), (2, [60]))
                self.assertIn("rate limited for 120 s, longer than the guard waits", err)

    def test_a_retry_notice_is_one_workflow_command(self):
        _, _, _, err = self.call((1, http_answer(500), b"50%\r\nfine"), self.OK)
        self.assertEqual(err.count("\n"), 1)
        self.assertIn("50%25%0D%0Afine", err)

    def test_tags_reads_once_and_returns_a_copy(self):
        # The per-run tag cache must not be changed through what it returns.
        client = CountingGitHub(tags={})
        slug = "leanprover-community/mathlib4"
        first = client.tags(slug)
        for entry in first:
            entry["commit"]["sha"] = "0" * 40
        first.clear()
        self.assertEqual(client.tag_sha(slug, "v4.35.0"), SHAS[(slug, "v4.35.0")])
        self.assertEqual(client.api_paths, [f"repos/{slug}/tags?per_page=100"])


class UpstreamConfigFilesTests(unittest.TestCase):
    def probe(self, lean_error):
        class Client:
            def contents(self, slug, path, ref):
                if path == "lakefile.lean":
                    raise lean_error
                return b""
        return pinned_bump._upstream_config_files(Client(), "o/r", "404" * 13 + "4")

    def test_only_a_404_means_absent(self):
        self.assertEqual(self.probe(pinned_bump.GitHubNotFound("gh: Not Found (HTTP 404)")),
                         {"lakefile.toml"})
        # Any other failure is indeterminate, even when its text mentions 404.
        self.assertIsNone(self.probe(RuntimeError(
            "gh api repos/o/r/contents/lakefile.lean?ref=4044 failed: no answer within 30 seconds")))


class GuardWorkflowApiReadTests(unittest.TestCase):
    """bump-guard.yml reads GitHub through gh_api, which retries a transient
    failure, judged by HTTP status only; download_one tolerates only a 404."""

    WORKFLOW = Path(__file__).resolve().parents[2] / ".github" / "workflows" / "bump-guard.yml"
    FAKE_GH = textwrap.dedent("""\
        #!/usr/bin/env bash
        n=$(( $(cat "$FAKE_DIR/count") + 1 ))
        echo "$n" > "$FAKE_DIR/count"
        printf '%s\\n' "$*" >> "$FAKE_DIR/calls"
        cat "$FAKE_DIR/$n.out"
        cat "$FAKE_DIR/$n.err" >&2
        exit "$(cat "$FAKE_DIR/$n.code")"
        """)
    OK = (0, http_answer(200, b'{"type": "file", "encoding": "base64", "content": "aGVsbG8K"}'), b"")
    # Valid answers without the wanted value: not retried.
    WITHOUT_CONTENT = {
        "directory": (0, http_answer(200, b'[{"name": "f", "type": "file"}]'), b""),
        "file over 1 MB": (0, http_answer(200, b'{"type": "file", "encoding": "none", "content": ""}'), b""),
        "no content": (0, http_answer(200, b'{"type": "file", "encoding": "base64"}'), b""),
        "invalid base64": (0, http_answer(200, b'{"encoding": "base64", "content": "aGVs\\u0000bG8K"}'), b""),
    }

    @classmethod
    def setUpClass(cls):
        cls.text = cls.WORKFLOW.read_text(encoding="utf-8")
        helpers = re.search(r"^( +)exec 3>&2\n.*?^\1GH_API_VALUE='\n.*?^\1'\n", cls.text, re.S | re.M)
        download = re.search(r"^( +)download_one\(\) \{\n.*?^\1\}\n", cls.text, re.S | re.M)
        assert helpers and download, "gh_api or download_one not found in bump-guard.yml"
        cls.helpers = textwrap.dedent(helpers.group(0))
        cls.download_one = textwrap.dedent(download.group(0))

    def run_step(self, command, *outcomes, awk_fails=False, cat_fails=False):
        """Run `command` after the workflow's helpers, each gh call producing
        the next (returncode, stdout, stderr). Returns its status, stdout, the
        stderr of `command`, the job log (fd 3), the gh calls, the sleeps and
        the guard tree."""
        with tempfile.TemporaryDirectory() as tmp:
            fake = Path(tmp)
            bin_dir = fake / "bin"
            bin_dir.mkdir()
            fakes = {"gh": self.FAKE_GH,
                     "sleep": '#!/usr/bin/env bash\necho "$1" >> "$FAKE_DIR/sleeps"\n',
                     # As the real one runs `timeout --kill-after=5 30 gh ...`.
                     "timeout": '#!/usr/bin/env bash\nshift 2\nexec "$@"\n',
                     # The clock that rate-limit resets are measured against.
                     "date": f'#!/usr/bin/env bash\necho {NOW}\n'}
            if awk_fails:
                fakes["awk"] = "#!/usr/bin/env bash\nexit 2\n"
            if cat_fails:
                # Fails to copy only the value gh_api prints, the line "hello".
                real = shutil.which("cat")
                fakes["cat"] = (f'#!/usr/bin/env bash\nif [ -f "$1" ] && grep -qx hello "$1"; '
                                f'then exit 1; fi\nexec {real} "$@"\n')
            for name, body in fakes.items():
                (bin_dir / name).write_text(body)
                (bin_dir / name).chmod(0o755)
            for n, (code, out, err) in enumerate(outcomes, 1):
                (fake / f"{n}.code").write_text(str(code))
                (fake / f"{n}.out").write_bytes(out)
                (fake / f"{n}.err").write_bytes(err + b"\n" if err else err)
            (fake / "count").write_text("0")
            for name in ("calls", "sleeps", "command-err"):
                (fake / name).write_text("")
            guard = fake / "guard"
            script = ("set -euo pipefail\nGITHUB_REPOSITORY=o/r\n" + self.helpers
                      + self.download_one.replace("/tmp/guard", str(guard))
                      + command + ' 2>"$FAKE_DIR/command-err"\n')
            result = subprocess.run(
                ["bash", "-c", script], capture_output=True, text=True, check=False,
                env={**os.environ, "FAKE_DIR": tmp,
                     "PATH": f"{bin_dir}{os.pathsep}{os.environ['PATH']}"})
            tree = {path.relative_to(guard).as_posix(): path.read_bytes()
                    for path in guard.rglob("*") if path.is_file()} if guard.exists() else {}
            return (result.returncode, result.stdout, (fake / "command-err").read_text(),
                    result.stderr, (fake / "calls").read_text().splitlines(),
                    [int(line) for line in (fake / "sleeps").read_text().split()], tree)

    def read(self, *outcomes):
        return self.run_step('gh_api "repos/o/r/contents/f?ref=abc" content', *outcomes)

    def download(self, required, *outcomes, **options):
        return self.run_step(f"download_one tree abc dir/f {required}", *outcomes, **options)

    def test_every_api_read_goes_through_gh_api(self):
        self.assertNotRegex(self.text, r'(?<![\w-])gh api "repos/')
        self.assertEqual(len(re.findall(r'\bgh_api "repos/', self.text)), 2)
        self.assertIn('timeout --kill-after=5 30 gh api --include "$path" >', self.helpers)

    def test_a_200_prints_the_value(self):
        status, out, err, log, calls, sleeps, _ = self.read(self.OK)
        self.assertEqual((status, out, err, log, sleeps), (0, "hello\n", "", "", []))
        self.assertEqual(calls, ["api --include repos/o/r/contents/f?ref=abc"])

    def test_a_transient_failure_is_retried(self):
        answers = [*TRANSIENT_ANSWERS.items(), ("timeout", (124, b"", b""))]
        for kind, first in answers:
            with self.subTest(kind):
                status, out, err, log, calls, sleeps, _ = self.read(first, self.OK)
                self.assertEqual((status, out, err), (0, "hello\n", ""))
                self.assertEqual(len(calls), 2)
                self.assertEqual(len(sleeps), 1)
                self.assertTrue(2 <= sleeps[0] <= 3, sleeps)
                self.assertIn("::warning::gh api repos/o/r/contents/f?ref=abc: attempt 1 of 5 "
                              "failed", log)

    def test_gives_up_after_five_attempts(self):
        last = TRANSIENT_ANSWERS["503 without its status in gh's message"]
        status, out, err, log, calls, sleeps, _ = self.read(
            *[TRANSIENT_ANSWERS["HTML 502"]] * 4, last)
        self.assertEqual((status, out), (1, ""))
        self.assertEqual(err, "gh: Service unavailable\n"
                              "gh api repos/o/r/contents/f?ref=abc failed: HTTP 503\n")
        self.assertEqual(len(calls), 5)
        for wait, base in zip(sleeps, (2, 4, 8, 16), strict=True):
            self.assertTrue(base <= wait < 2 * base, (wait, base))
        self.assertEqual(log.count("::warning::"), 4)
        self.assertIn("::error::gh api repos/o/r/contents/f?ref=abc failed 5 times (503)", log)

    def test_408_is_retried_until_the_attempts_run_out(self):
        status, _, err, _, calls, sleeps, _ = self.read(*[TRANSIENT_ANSWERS["408"]] * 5)
        self.assertEqual((status, len(calls), len(sleeps)), (1, 5, 4))
        self.assertTrue(err.endswith("failed: HTTP 408\n"), err)

    def test_a_rate_limit_waits_as_long_as_it_asks(self):
        for kind, (answer, wait) in RATE_LIMITS.items():
            with self.subTest(kind):
                status, value, _, log, calls, sleeps, _ = self.read(answer, self.OK)
                self.assertEqual((status, value, len(calls), sleeps), (0, "hello\n", 2, [wait]))
                self.assertIn(f"retrying in {wait} s", log)
        for kind, answer in LONG_RATE_LIMITS.items():
            with self.subTest(kind):
                status, _, _, log, calls, sleeps, _ = self.read(answer, self.OK)
                self.assertEqual((status, len(calls), sleeps), (1, 1, []))
                self.assertIn("longer than the guard waits", log)

    def test_a_second_fallback_wait_fails_at_once(self):
        for answer in (rate_limited(429, []),
                       rate_limited(403, [("X-Ratelimit-Remaining", "4000")], SECONDARY)):
            with self.subTest(answer=answer[1][:12]):
                status, _, _, log, calls, sleeps, _ = self.read(answer, answer, self.OK)
                self.assertEqual((status, len(calls), sleeps), (1, 2, [60]))
                self.assertIn("rate limited for 120 s, longer than the guard waits", log)

    def test_the_value_check_is_strict(self):
        program = re.search(r"^ *GH_API_VALUE='\n(.*?)\n *'\n", self.text, re.S | re.M).group(1)
        program = textwrap.dedent(program)

        def check(kind, body):
            result = subprocess.run([sys.executable, "-c", program, kind], input=body,
                                    capture_output=True, check=False)
            self.check_stderr = result.stderr
            return result.returncode, result.stdout

        self.assertEqual(check("content", b'{"encoding": "base64", "content": "aGVs\\nbG8K\\n"}'),
                         (0, b"hello\n"))
        self.assertEqual(check("content", b'{"encoding": "base64", "content": ""}'), (0, b""))
        for body in (b"", b'{"a": ', b'{"count": 01, "encoding": "base64", "content": "aGk="}',
                     b'{"count": NaN, "encoding": "base64", "content": "aGk="}', b"<html>",
                     b'"\xe2\x82"'):
            with self.subTest(body=body):
                self.assertEqual(check("content", body), (3, b""))
        for body in (b'{"encoding": "base64"}', b'{"encoding": "base64", "content": null}',
                     b'{"encoding": "none", "content": ""}', b'[{"name": "f"}]', b"null",
                     b'{"encoding": "base64", "content": "aGVs\\u0000bG8K"}',
                     b'{"encoding": "base64", "content": "aGVsbG8K!"}',
                     '{"encoding": "base64", "content": "aGVs\u00e9bG8K"}'.encode()):
            with self.subTest(body=body):
                self.assertEqual(check("content", body), (1, b""))
                self.assertNotIn(b"Traceback", self.check_stderr)
        sha = "0123456789abcdef" * 2 + "01234567"
        self.assertEqual(check("merge-base", f'{{"merge_base_commit": {{"sha": "{sha}"}}}}'.encode()),
                         (0, f"{sha}\n".encode()))
        for value in ("{}", '{"merge_base_commit": null}', f'{{"merge_base_commit": {{"sha": "{sha.upper()}"}}}}',
                      f'{{"merge_base_commit": {{"sha": "{sha[:-1]}"}}}}',
                      f'{{"merge_base_commit": {{"sha": "{sha}\\n"}}}}', '{"merge_base_commit": {"sha": 1}}'):
            with self.subTest(value=value):
                self.assertEqual(check("merge-base", value.encode()), (1, b""))

    def test_a_404_returns_44_at_once(self):
        status, out, err, log, calls, sleeps, _ = self.read(
            (1, http_answer(404, b"{}"), b"gh: Not Found (HTTP 404)"))
        self.assertEqual((status, out, log, len(calls), sleeps), (44, "", "", 1, []))
        self.assertIn("gh: Not Found (HTTP 404)", err)

    def test_any_other_status_returns_1_at_once(self):
        for kind, answer in PERMANENT_ANSWERS.items():
            with self.subTest(kind):
                status, out, err, log, calls, sleeps, _ = self.read(answer)
                self.assertEqual((status, out, log, len(calls), sleeps), (1, "", "", 1, []))
                self.assertTrue(err.endswith(f"failed: HTTP {answer[1][9:12].decode()}\n"), err)

    def test_a_retry_notice_is_one_workflow_command(self):
        _, _, _, log, _, _, _ = self.read((1, http_answer(500), b"50%\rfine"), self.OK)
        self.assertEqual(log.count("\n"), 1)
        self.assertIn("50%25%0Dfine", log)

    def test_download_one_writes_the_decoded_file(self):
        status, _, err, _, _, _, tree = self.download("true", self.OK)
        self.assertEqual((status, err, tree), (0, "", {"tree/dir/f": b"hello\n"}))
        empty = b'{"type": "file", "encoding": "base64", "content": ""}'
        status, _, _, _, _, _, tree = self.download("true", (0, http_answer(200, empty), b""))
        self.assertEqual((status, tree), (0, {"tree/dir/f": b""}))
        status, _, _, _, calls, _, tree = self.download("false", self.WITHOUT_CONTENT["directory"])
        self.assertEqual((status, tree, len(calls)), (1, {}, 1))

    def test_download_one_tolerates_only_a_404_of_an_optional_file(self):
        missing = (1, http_answer(404, b"{}"), b"gh: Not Found (HTTP 404)")
        status, _, _, _, _, _, tree = self.download("false", missing)
        self.assertEqual((status, tree), (0, {}))
        status, _, err, _, _, _, tree = self.download("true", missing)
        self.assertEqual((status, tree), (1, {}))
        self.assertIn("gh: Not Found (HTTP 404)", err)
        for answers in ([PERMANENT_ANSWERS["403 that mentions 404"]],
                        [TRANSIENT_ANSWERS["HTML 502"]] * 5):
            status, _, _, _, calls, _, tree = self.download("false", *answers)
            self.assertEqual((status, tree, len(calls)), (1, {}, len(answers)))

    def test_download_one_fails_when_the_value_cannot_be_copied(self):
        for fault in ("awk_fails", "cat_fails"):
            with self.subTest(fault):
                status, _, _, _, _, _, tree = self.download("true", self.OK, **{fault: True})
                self.assertEqual((status, tree), (1, {}))



class GuardWorkflowClaTests(unittest.TestCase):
    """bump-guard.yml's CLA step: the pull requests a run checks, the Meta CLA
    app's verdict on each, and a failure that names the pull request."""

    WORKFLOW = Path(__file__).resolve().parents[2] / ".github" / "workflows" / "bump-guard.yml"
    STEP = "Check that each pull request's author signed the CLA"
    BASE, A, B, C = "b" * 40, "1" * 40, "2" * 40, "3" * 40
    REF = "refs/heads/gh-readonly-queue/main/pr-12-" + "b" * 40

    @classmethod
    def setUpClass(cls):
        cls.text = cls.WORKFLOW.read_text(encoding="utf-8")
        step = re.search(r"^( +)- name: " + re.escape(cls.STEP) + r"\n(.*?)(?=^\1- |\Z)", cls.text, re.S | re.M)
        assert step, "the CLA step is not in bump-guard.yml"
        cls.step = step.group(2)
        run = re.search(r"^( +)run: \|\n(.*)", cls.step, re.S | re.M)
        cls.script = textwrap.dedent(run.group(2))

    def setUp(self):
        self.ns = {"__name__": "bump_guard_cla"}
        exec(compile(self.script, "bump-guard.yml (CLA step)", "exec"), self.ns)
        self.Failure = self.ns["Failure"]

    def commits(self, table):
        """A commit reader over {sha: (parents, subject)}."""
        def read(sha):
            if sha not in table:
                raise self.Failure(f"commit {sha} of the merge group cannot be fetched")
            return table[sha]
        return read

    def group(self):
        # Three queue entries on BASE: #10, then #11, then #12 at the head.
        return {
            self.A: ([self.BASE, "a" * 40], "Merge pull request #10 from someone/branch-a"),
            self.B: ([self.A, "c" * 40], "Merge pull request #11 from facebookresearch/b"),
            self.C: ([self.B, "d" * 40], "Merge pull request #12 from fork/c"),
        }

    def test_the_job_runs_it_on_label_events_with_read_only_checks(self):
        events = re.search(r"^on:\n(.*?)^\S", self.text, re.S | re.M).group(1)
        self.assertIn("types: [opened, synchronize, reopened, edited, labeled, unlabeled]", events)
        permissions = re.search(r"^permissions:\n((?:  .*\n)+)", self.text, re.M).group(1).split()
        self.assertEqual(permissions, ["contents:", "read", "pull-requests:", "read", "checks:", "read"])
        self.assertIn("if: ${{ !cancelled() }}", self.step)
        self.assertIn("shell: python3 {0}", self.step)

    def test_parse_commit_reads_parents_and_subject_past_a_signature(self):
        raw = ("tree " + "e" * 40 + "\nparent " + self.A + "\nparent " + self.B
               + "\nauthor A <a@x> 1 +0000\ncommitter GitHub <noreply@github.com> 1 +0000\n"
               "gpgsig -----BEGIN PGP SIGNATURE-----\n \n wsBcBAABCAAQ\n -----END PGP SIGNATURE-----\n"
               "\nMerge pull request #7 from o/b\n\nTitle\n")
        self.assertEqual(self.ns["parse_commit"](raw), ([self.A, self.B], "Merge pull request #7 from o/b"))

    def test_queue_entries_walks_first_parents_from_head_to_base(self):
        entries = self.ns["queue_entries"](self.BASE, self.C, self.REF, self.commits(self.group()))
        self.assertEqual(entries, [(12, "d" * 40), (11, "c" * 40), (10, "a" * 40)])

    def test_queue_entries_fails_closed(self):
        group = self.group()
        cases = {
            "not a merge": {**group, self.B: ([self.A], "Merge pull request #11 from o/b")},
            "another subject": {**group, self.B: ([self.A, "c" * 40], "Merge branch 'main' into b")},
            "merged twice": {**group, self.B: ([self.A, "c" * 40], "Merge pull request #10 from o/a")},
            "base unreachable": {**group, self.A: (["f" * 40, "a" * 40], "Merge pull request #10 from o/a")},
        }
        for name, table in cases.items():
            with self.subTest(name), self.assertRaises(self.Failure):
                self.ns["queue_entries"](self.BASE, self.C, self.REF, self.commits(table))
        for name, ref in {"another head": self.REF.replace("pr-12", "pr-11"),
                          "no queue ref": "refs/heads/main", "none": None}.items():
            with self.subTest(name), self.assertRaises(self.Failure):
                self.ns["queue_entries"](self.BASE, self.C, ref, self.commits(group))
        with self.subTest("empty group"), self.assertRaises(self.Failure):
            self.ns["queue_entries"](self.C, self.C, self.REF, self.commits(group))
        self.ns["MAX_ENTRIES"] = 2
        with self.subTest("too long"), self.assertRaises(self.Failure):
            self.ns["queue_entries"](self.BASE, self.C, self.REF, self.commits(group))

    def test_read_pull_requests_asks_once_for_labels_and_the_apps_check_runs(self):
        queries = []
        def query(text):
            queries.append(text)
            return {"repository": {
                "p0": {"author": {"login": "alice"}, "labels": {"nodes": [{"name": "CLA Signed"}]}},
                "c0": None,
                "p1": {"author": None, "labels": {"nodes": []}},
                "c1": {"checkSuites": {"nodes": [{"checkRuns": {"nodes": [{"conclusion": "SUCCESS"}]}}]}},
            }}
        pulls = self.ns["read_pull_requests"]([(12, "d" * 40), (11, "c" * 40)], query)
        self.assertEqual(len(queries), 1)
        self.assertIn("pullRequest(number: 12)", queries[0])
        self.assertIn('object(oid: "' + "c" * 40 + '")', queries[0])
        self.assertIn("filterBy: {appId: 1425812}", queries[0])
        self.assertIn('checkName: "Meta CLA Check", checkType: LATEST', queries[0])
        self.assertEqual([(p["number"], p["author"], p["labels"], p["cla_checks"]) for p in pulls],
                         [(12, "alice", ["CLA Signed"], []), (11, "a deleted account", [], ["SUCCESS"])])
        with self.assertRaises(self.Failure):
            self.ns["read_pull_requests"]([(12, "d" * 40)], lambda text: {"repository": {"p0": None}})

    def test_the_label_or_a_successful_check_run_counts_as_signed(self):
        signed = self.ns["cla_signed"]
        self.assertTrue(signed({"labels": ["CLA Signed"], "cla_checks": []}))
        self.assertTrue(signed({"labels": [], "cla_checks": ["FAILURE", "SUCCESS"]}))
        self.assertFalse(signed({"labels": ["cla signed", "hold"], "cla_checks": ["FAILURE", None]}))

    def run_main(self, env, pulls):
        self.ns["read_pull_requests"] = lambda entries, query: [
            {"number": n, "head": h, "author": "bob", **pulls[n]} for n, h in entries]
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            status = self.ns["main"]({"GITHUB_REPOSITORY": "o/r", "GH_TOKEN": "t",
                                      "GITHUB_GRAPHQL_URL": "https://api.invalid/graphql", **env})
        return status, out.getvalue()

    def test_a_pull_request_run_checks_its_pull_request(self):
        env = {"EVENT_NAME": "pull_request", "PR_NUMBER": "41", "PR_HEAD_SHA": "e" * 40}
        status, out = self.run_main(env, {41: {"labels": ["CLA Signed"], "cla_checks": []}})
        self.assertEqual(status, 0)
        self.assertIn("PR #41 (bob): CLA signed.", out)
        status, out = self.run_main(env, {41: {"labels": [], "cla_checks": ["ACTION_REQUIRED"]}})
        self.assertEqual(status, 1)
        errors = [line for line in out.splitlines() if line.startswith("::error")]
        self.assertEqual(len(errors), 1)
        self.assertIn("PR #41 (bob)", errors[0])
        self.assertIn("eeeeeeeeeeee", errors[0])
        with self.assertRaises(self.Failure):
            self.run_main({**env, "PR_HEAD_SHA": "main"}, {})

    def test_a_pull_request_run_waits_for_the_apps_verdict_before_failing(self):
        # The app marks a pull request minutes after it opens: #21918 opened at 10:20:16Z, its
        # first run failed at 10:21:22Z, and the app labelled it at 10:25:42Z; #22079 waited 11
        # minutes.
        env = {"EVENT_NAME": "pull_request", "PR_NUMBER": "41", "PR_HEAD_SHA": "e" * 40}
        clock, sleeps = [0.0], []
        def sleep(seconds):
            sleeps.append(seconds)
            clock[0] += seconds
        self.ns["time"] = mock.Mock(monotonic=lambda: clock[0], sleep=sleep)
        unmarked, signed = {"labels": [], "cla_checks": []}, {"labels": ["CLA Signed"], "cla_checks": []}
        for name, answers, expected, waits in (
            ("labelled while it waits", [unmarked, {"labels": [], "cla_checks": [None]}, signed], 0, 2),
            ("a verdict against it", [{"labels": [], "cla_checks": ["ACTION_REQUIRED"]}], 1, 0),
            ("no verdict in time", [unmarked] * 40, 1, 30),
        ):
            with self.subTest(name):
                clock[0], sleeps[:] = 0.0, []
                left = list(answers)
                self.ns["read_pull_requests"] = lambda entries, query: [
                    {"number": n, "head": h, "author": "bob", **left.pop(0)} for n, h in entries]
                out = io.StringIO()
                with contextlib.redirect_stdout(out):
                    status = self.ns["main"]({"GITHUB_REPOSITORY": "o/r", "GH_TOKEN": "t",
                                              "GITHUB_GRAPHQL_URL": "https://api.invalid/graphql", **env})
                self.assertEqual((status, sleeps), (expected, [30] * waits))
                self.assertEqual(out.getvalue().count("the CLA app has not marked it yet"), waits)
        timeout = re.search(r"(?m)^    timeout-minutes: (\d+)$", self.text)
        self.assertLessEqual(self.ns["WAIT_SECONDS"] + 300, int(timeout.group(1)) * 60)  # with the pin guard

    def test_a_merge_group_run_checks_every_pull_request_in_the_group(self):
        group = self.group()
        self.ns["Commits"] = lambda directory, url: self.commits(group)
        env = {"EVENT_NAME": "merge_group", "RUNNER_TEMP": "/nonexistent", "GITHUB_SERVER_URL": "https://x",
               "MERGE_GROUP_BASE_SHA": self.BASE, "MERGE_GROUP_HEAD_SHA": self.C, "MERGE_GROUP_HEAD_REF": self.REF}
        signed = {"labels": ["CLA Signed"], "cla_checks": []}
        status, out = self.run_main(env, {10: signed, 11: {"labels": [], "cla_checks": []}, 12: signed})
        self.assertEqual(status, 1)
        errors = [line for line in out.splitlines() if line.startswith("::error")]
        self.assertEqual(len(errors), 1)
        self.assertIn("PR #11 (bob)", errors[0])
        status, _ = self.run_main(env, {10: signed, 11: signed, 12: signed})
        self.assertEqual(status, 0)

    def test_graphql_retries_transient_failures_only(self):
        import urllib.error
        answers = []
        def urlopen(request, timeout):
            answer = answers.pop(0)
            if isinstance(answer, Exception):
                raise answer
            return io.BytesIO(answer)
        sleeps = []
        self.ns["time"] = mock.Mock(sleep=sleeps.append)
        with mock.patch("urllib.request.urlopen", urlopen), contextlib.redirect_stdout(io.StringIO()):
            answers[:] = [urllib.error.URLError("reset"), b"{\"data\": ", urllib.error.HTTPError("u", 502, "", {}, None),
                          b'{"errors": [{"type": "RATE_LIMITED", "message": "slow down"}]}', b'{"data": {"x": 1}}']
            self.assertEqual(self.ns["graphql"]("q", {}, "t", "https://api.invalid/graphql"), {"x": 1})
            self.assertEqual(sleeps, [2, 4, 8, 16])
            for answer in (urllib.error.HTTPError("u", 401, "", {}, None),
                           b'{"errors": [{"type": "NOT_FOUND", "message": "no such pull request"}]}'):
                answers[:] = [answer]
                with self.subTest(answer=answer), self.assertRaises(self.Failure):
                    self.ns["graphql"]("q", {}, "t", "https://api.invalid/graphql")
            answers[:] = [urllib.error.URLError("down")] * 5
            with self.assertRaises(self.Failure):
                self.ns["graphql"]("q", {}, "t", "https://api.invalid/graphql")


if __name__ == "__main__":
    unittest.main()
