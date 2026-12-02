#!/usr/bin/env python3
"""Tests for scripts/check_open_conjectures_provenance.py and the OpenConjectures graph exclusion.

Fixtures are fake files in temporary directories; none is a public mathematical target.
"""
import copy
import hashlib
import os
import json
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path

sys.dont_write_bytecode = True
SCRIPTS = Path(__file__).resolve().parent
ROOT = SCRIPTS.parent
sys.path.insert(0, str(SCRIPTS))
import check_open_conjectures_provenance as checker  # noqa: E402

NOTICE = "/-\nCopyright 2025 Fixture Upstream Authors.\n\nLicensed under the Apache License, Version 2.0.\n-/"
SOURCE = (NOTICE + "\nmodule\n\npublic import Mathlib.Logic.Basic\n\n@[expose] public section\n\n"
          "namespace OpenConjectures.Fixture.Example\n\n"
          "/-- A fixture proposition. -/\ndef fixtureClaim : Prop :=\n  ∀ n : Nat, n ≤ n\n\n"
          "end OpenConjectures.Fixture.Example\n")
LICENSE = "Fixture license text.\n"
REV = "0123456789abcdef0123456789abcdef01234567"
SHA = lambda s: hashlib.sha256(s.encode()).hexdigest()


def record(path="OpenConjectures/Fixture/Example/Statement.lean", source=SOURCE):
    return {
        "path": path,
        "imported_sha256": SHA(source),
        "statements": ["OpenConjectures.Fixture.Example.fixtureClaim"],
        "upstream_code": [{
            "repo": "fixture-owner/fixture-repo", "revision": REV, "path": "Fixture/Example.lean",
            "url": f"https://github.com/fixture-owner/fixture-repo/blob/{REV}/Fixture/Example.lean",
            "sha256": SHA("upstream fixture bytes"), "license": "Apache-2.0",
            "license_file": "OpenConjectures/LICENSES/fixture.txt", "license_file_sha256": SHA(LICENSE),
            "notice": NOTICE}],
        "source_review": {
            "status": "faithful", "statements": ["OpenConjectures.Fixture.Example.fixtureClaim"],
            "sources": [{"citation": "Fixture Author, A fixture source (2000)", "url": "https://example.org/fixture"},
                        {"citation": "A bibliography-only fixture source"}],
            "comparison": "Binders, domain and conclusion compared clause by clause with the fixture source."},
        "historical_labels": {"source_status": "open", "source_adequacy": "source_faithful"},
    }


class ProvenanceTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp())
        (self.tmp / "provenance").mkdir()
        (self.tmp / "OpenConjectures/LICENSES").mkdir(parents=True)
        (self.tmp / "OpenConjectures/LICENSES/fixture.txt").write_text(LICENSE)
        (self.tmp / "OpenConjectures/README.md").write_text("fixture\n")

    def tearDown(self):
        shutil.rmtree(self.tmp)

    def write(self, entries, source=SOURCE, path="OpenConjectures/Fixture/Example/Statement.lean", **top):
        if source is not None:
            p = self.tmp / path
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(source)
        manifest = {"schema": checker.SCHEMA, "library": "OpenConjectures", "entries": entries}
        manifest.update(top)
        (self.tmp / checker.MANIFEST).write_text(json.dumps(manifest, indent=2, ensure_ascii=False))

    def fails(self, message):
        with self.assertRaisesRegex(checker.Failure, message):
            checker.check(self.tmp)

    # --- success cases
    def test_empty_foundation_passes(self):
        self.write([], source=None)
        self.assertEqual(checker.check(self.tmp), 0)

    def test_repository_manifest_passes(self):
        self.assertEqual(checker.main(["--root", str(ROOT)]), 0)

    def test_reviewed_fixture_passes(self):
        self.write([record()])
        self.assertEqual(checker.check(self.tmp), 1)

    def test_parameterized_predicate_and_lemma_need_no_listing(self):
        src = SOURCE.replace("end OpenConjectures", "def fixturePred (n : Nat) : Prop := n = n\n"
                             "theorem fixtureLemma : True := trivial\nend OpenConjectures")
        self.write([record(source=src)], source=src)
        self.assertEqual(checker.check(self.tmp), 1)

    def helper_record(self):
        src = SOURCE.replace("def fixtureClaim : Prop", "def fixtureClaim (_n : Nat) : Prop")
        r = record(source=src)
        r["statements"] = r["source_review"]["statements"] = []
        r["source_review"]["comparison"] = "The parameterized helper matches its source; it is not a closed target."
        return src, r

    def test_reviewed_helper_only_module_passes(self):
        src, r = self.helper_record()
        self.write([r], source=src)
        self.assertEqual(checker.check(self.tmp), 1)
        out = self.tmp / "inventory.lean"
        self.assertEqual(checker.compiled(self.tmp, out), 1)
        self.assertIn("(`OpenConjectures.Fixture.Example.Statement, #[])", out.read_text())

    def test_helper_still_needs_source_review(self):
        src, r = self.helper_record()
        del r["source_review"]
        self.write([r], source=src)
        self.fails("needs a source_review")

    def test_helper_still_needs_upstream_and_notice(self):
        src, r = self.helper_record()
        r["upstream_code"] = []
        self.write([r], source=src)
        self.fails("immutable public code")
        src, r = self.helper_record()
        r["upstream_code"][0]["notice"] = "Missing upstream notice"
        self.write([r], source=src)
        self.fails("notice is not kept")

    def test_empty_statement_list_cannot_hide_closed_target(self):
        r = record()
        r["statements"] = r["source_review"]["statements"] = []
        self.write([r])
        self.fails("closed propositions without a source review")

    def test_closed_inductive_propositions_are_not_helper_definitions(self):
        declarations = (
            "structure hidden : Prop where\n  holds : True",
            "class hidden : Prop where\n  holds : True",
            "inductive hidden : Prop where\n  | intro : True → hidden",
        )
        for decl in declarations:
            for helper_only in (False, True):
                with self.subTest(decl=decl, helper_only=helper_only):
                    src, r = self.helper_record() if helper_only else (SOURCE, record())
                    src = src.replace("end OpenConjectures", decl + "\nend OpenConjectures")
                    r["imported_sha256"] = SHA(src)
                    self.write([r], source=src)
                    self.fails("closed .* proposition hidden must use a reviewed def")

    def test_parameterized_inductive_propositions_can_be_helpers(self):
        src, r = self.helper_record()
        src = src.replace("end OpenConjectures",
                          "structure helper (n : Nat) : Prop where\n  holds : n = n\nend OpenConjectures")
        r["imported_sha256"] = SHA(src)
        self.write([r], source=src)
        self.assertEqual(checker.check(self.tmp), 1)

    def test_helper_with_mismatched_review_statements_fails(self):
        src, r = self.helper_record()
        r["source_review"]["statements"] = ["OpenConjectures.Fixture.Example.fixtureClaim"]
        self.write([r], source=src)
        self.fails("exactly the record's statements")

    def test_statement_list_still_requires_strings(self):
        for bad in (None, "", False, [None], [7], [[]]):
            with self.subTest(value=bad):
                src, r = self.helper_record()
                r["statements"] = r["source_review"]["statements"] = bad
                self.write([r], source=src)
                self.fails("list of fully qualified names")

    def test_public_bibliography_references_use_prose_scanning(self):
        citations = (
            "Machis, On Euler's hypothetical proof, doi: 10.1134/S0001434607090088",
            "Wooley, Sums of three cubes, doi: 10.1112/S0025579300015710",
            "https://mathoverflow.net/users/10909/david-feldman",
            "https://www.mathpages.com/home/kmath071.htm",
        )
        for citation in citations:
            with self.subTest(citation=citation):
                r = record()
                r["source_review"]["sources"].append({"citation": citation})
                self.write([r])
                self.assertEqual(checker.check(self.tmp), 1)

    def test_public_citation_does_not_exempt_adjacent_private_reference(self):
        r = record()
        r["source_review"]["sources"].append({"citation":
            "doi: 10.1134/S0001434607090088; see " + "D" + "1234567"})
        self.write([r])
        self.fails("non-public reference")

    def test_public_url_does_not_exempt_separate_filesystem_path(self):
        r = record()
        r["source_review"]["sources"].append({"citation":
            "https://www.mathpages.com/home/kmath071.htm; local " + "/" + "home/fixture-owner/private"})
        self.write([r])
        self.fails("non-public reference")

    def test_invalid_publisher_identifier_stays_strict(self):
        r = record()
        r["source_review"]["sources"].append({"citation": "doi: 10.1134/" + "S" + "1234567"})
        self.write([r])
        self.fails("non-public reference")

    def test_root_and_nested_namespaces_bind(self):
        src = SOURCE.replace("def fixtureClaim", "namespace Inner\ndef nested : Prop := True\nend Inner\n"
                             "def _root_.OpenConjectures.Fixture.rootClaim : Prop := True\ndef fixtureClaim")
        names = ["OpenConjectures.Fixture.Example.Inner.nested", "OpenConjectures.Fixture.rootClaim",
                 "OpenConjectures.Fixture.Example.fixtureClaim"]
        r = record(source=src)
        r["statements"] = r["source_review"]["statements"] = names
        self.write([r], source=src)
        self.assertEqual(checker.check(self.tmp), 1)

    # --- coverage and paths
    def test_source_without_record_fails(self):
        self.write([])
        self.fails("without a provenance record")

    def test_nested_source_without_record_fails(self):
        self.write([record()])
        extra = self.tmp / "OpenConjectures/Fixture/Other/Helper.lean"
        extra.parent.mkdir(parents=True)
        extra.write_text(SOURCE)
        self.fails("without a provenance record")

    def test_record_without_source_fails(self):
        self.write([record()], source=None)
        self.fails("no such regular file")

    def test_duplicate_and_case_duplicate_paths_fail(self):
        self.write([record(), record()])
        self.fails("duplicate entry paths")
        upper = record("OpenConjectures/Fixture/Example/statement.lean")
        self.write([upper, record()])
        self.fails("duplicate entry paths")

    def test_unsorted_entries_fail(self):
        z = record("OpenConjectures/Fixture/Z/Statement.lean")
        self.write([z], path="OpenConjectures/Fixture/Z/Statement.lean")
        self.write([z, record()])
        self.fails("sorted by path")

    def test_non_normalized_paths_fail(self):
        for bad in ("OpenConjectures/Fixture/../Fixture/Example/Statement.lean", "./OpenConjectures/X.lean",
                    "OpenConjectures//X.lean", "OpenConjectures\\X.lean", "MathlibExt/X.lean",
                    "OpenConjectures/X.txt", "OpenConjectures/.hidden/X.lean"):
            with self.subTest(path=bad):
                self.write([record(bad)])
                self.fails("normalized")

    def test_symlinked_source_fails(self):
        self.write([record()])
        link = self.tmp / "OpenConjectures/Fixture/Link.lean"
        link.symlink_to(self.tmp / "OpenConjectures/Fixture/Example/Statement.lean")
        self.fails("symlink")

    def test_test_library_file_in_manifest_fails(self):
        self.write([record("OpenConjecturesTest/Fixture.lean")], path="OpenConjecturesTest/Fixture.lean")
        self.fails("normalized")

    # --- bytes, upstream, license, notice
    def test_imported_hash_mismatch_fails(self):
        self.write([record()], source=SOURCE + "\n")
        self.fails("imported_sha256")

    def test_upstream_corruptions_fail(self):
        cases = {
            "revision": ("main", "40-hex commit"),
            "repo": ("not a repo", "owner/name"),
            "url": (f"https://github.com/fixture-owner/fixture-repo/blob/main/Fixture/Example.lean", "immutable blob URL"),
            "sha256": ("ABC", "lowercase sha256"),
            "license": ("GPL-3.0-only", "license must be"),
            "license_file": ("LICENSE", "license_file must be"),
            "license_file_sha256": (SHA("other"), "does not match"),
            "notice": ("/- Copyright 1999 Someone Else. -/", "notice is not kept"),
            "path": ("../Fixture.lean", "normalized relative path"),
        }
        for field, (value, message) in cases.items():
            with self.subTest(field=field):
                r = record()
                r["upstream_code"][0][field] = value
                self.write([r])
                self.fails(message)

    def test_missing_upstream_and_duplicate_upstream_fail(self):
        r = record(); r["upstream_code"] = []
        self.write([r]); self.fails("immutable public code")
        r = record(); r["upstream_code"] = r["upstream_code"] * 2
        self.write([r]); self.fails("duplicate upstream_code")

    # --- fresh source review
    def test_missing_review_fails(self):
        r = record(); del r["source_review"]; del r["historical_labels"]
        self.write([r]); self.fails("needs a source_review$")

    def test_helper_label_cannot_evade_review(self):
        # The former `role: helper` escape: a closed proposition with no listed statement and no review.
        r = record(); r["role"] = "helper"
        self.write([r]); self.fails("unknown fields")
        r = record(); r["statements"] = []; del r["source_review"]
        self.write([r]); self.fails("closed propositions without a source review")

    def test_unlisted_closed_proposition_fails(self):
        for decl in ("def smuggled : Prop := False", "abbrev smuggled : Prop := False",
                     "noncomputable def smuggled : Prop := False", "@[simp] def smuggled : Prop := False"):
            with self.subTest(decl=decl):
                src = SOURCE.replace("end OpenConjectures", decl + "\nend OpenConjectures")
                self.write([record(source=src)], source=src)
                self.fails("closed propositions without a source review: .*smuggled")

    def test_historical_label_never_substitutes_for_review(self):
        r = record(); del r["source_review"]
        self.write([r]); self.fails("historical labels are not a source review")

    def test_historical_label_inside_review_fails(self):
        r = record(); r["source_review"]["source_adequacy"] = "source_faithful"
        self.write([r]); self.fails("unknown fields")

    def test_review_corruptions_fail(self):
        cases = [
            ("status", "needs_review", "must be 'faithful'"),
            ("status", "source_faithful", "must be 'faithful'"),
            ("statements", [], "exactly the record's statements"),
            ("sources", [], "at least one source"),
            ("sources", [{"url": "https://example.org"}], "missing fields"),
            ("sources", [{"citation": "x", "url": "http://example.org"}], "https URL"),
            ("comparison", " ", "nonempty string"),
        ]
        for field, value, message in cases:
            with self.subTest(field=field, value=value):
                r = record(); r["source_review"][field] = value
                self.write([r]); self.fails(message)

    def test_statement_names_bind_to_namespace(self):
        for name in ("OpenConjectures.Fixture.Example.absent", "OpenConjectures.DoesNotExist.fixtureClaim",
                     "OpenConjectures.Fixture.fixtureClaim", "OpenConjectures.fixtureClaim", "fixtureClaim",
                     "Mathlib.fixtureClaim", "OpenConjectures.Fixture.Example.fixtureClaim.extra"):
            with self.subTest(name=name):
                r = record(); r["statements"] = r["source_review"]["statements"] = [name]
                self.write([r]); self.fails("is not a closed `Prop` definition of this file")

    def test_namespace_outside_or_unbalanced_fails(self):
        moved = SOURCE.replace("namespace OpenConjectures.Fixture.Example\n\n", "").replace(
            "end OpenConjectures.Fixture.Example\n", "")
        self.write([record(source=moved)], source=moved); self.fails("not a closed `Prop` definition")
        for broken in (SOURCE.replace("end OpenConjectures.Fixture.Example", "end OpenConjectures.Other"),
                       SOURCE.replace("end OpenConjectures.Fixture.Example", "end Example\nend Fixture\nend")):
            with self.subTest(broken=broken[-60:]):
                self.write([record(source=broken)], source=broken); self.fails("does not close")
        # Lean closes scopes left open at the end of a file, so a missing final `end` still binds.
        unclosed = SOURCE.replace("end OpenConjectures.Fixture.Example\n", "")
        self.write([record(source=unclosed)], source=unclosed)
        self.assertEqual(checker.check(self.tmp), 1)

    def test_theorem_shaped_statement_fails(self):
        src = SOURCE.replace("def fixtureClaim : Prop :=\n  ∀ n : Nat, n ≤ n", "theorem fixtureClaim : ∀ n : Nat, n ≤ n := fun _ => le_rfl")
        self.write([record(source=src)], source=src); self.fails("not a closed `Prop` definition")
        src = SOURCE.replace("def fixtureClaim : Prop", "def fixtureClaim (k : Nat) : Prop")
        self.write([record(source=src)], source=src); self.fails("not a closed `Prop` definition")

    def test_forbidden_tokens_fail_but_comments_do_not(self):
        for token in ("sorry", "axiom", "theorem_wanted", "native_decide", "admit"):
            with self.subTest(token=token):
                src = SOURCE.replace("end OpenConjectures", f"theorem t : True := by {token}\nend OpenConjectures")
                self.write([record(source=src)], source=src); self.fails(f"forbidden token '{token}'")
        src = SOURCE.replace("end OpenConjectures", "-- sorry axiom in a comment\n/- nested /- sorry -/ -/\nend OpenConjectures")
        self.write([record(source=src)], source=src)
        self.assertEqual(checker.check(self.tmp), 1)

    def test_disallowed_imports_fail(self):
        for module in ("WantedExt.Foo", "MathlibExtTest.Foo", "OpenConjecturesTest.Foo"):
            with self.subTest(module=module):
                src = SOURCE.replace("public import Mathlib.Logic.Basic", f"public import {module}")
                self.write([record(source=src)], source=src); self.fails(f"may not import {module}")

    def test_compiled_inventory_source(self):
        b = record("OpenConjectures/Fixture/Other/Statement.lean",
                   SOURCE.replace("Fixture.Example", "Fixture.Other"))
        b["statements"] = b["source_review"]["statements"] = ["OpenConjectures.Fixture.Other.fixtureClaim"]
        self.write([b], source=SOURCE.replace("Fixture.Example", "Fixture.Other"),
                   path="OpenConjectures/Fixture/Other/Statement.lean")
        self.write([record(), b])
        out = self.tmp / "inventory.lean"
        self.assertEqual(checker.main(["--root", str(self.tmp), "--emit-lean", str(out)]), 0)
        text = out.read_text()
        self.assertTrue(text.startswith("import OpenConjectures.Fixture.Example.Statement\n"
                                        "import OpenConjectures.Fixture.Other.Statement\n"
                                        "import Lean\n"))
        self.assertIn("  (`OpenConjectures.Fixture.Example.Statement, #[`OpenConjectures.Fixture.Example.fixtureClaim]),\n"
                      "  (`OpenConjectures.Fixture.Other.Statement, #[`OpenConjectures.Fixture.Other.fixtureClaim])\n]", text)
        # The inventory reads each module's compiled constants and their stored types; it never
        # elaborates a statement name, so universe parameters need no instantiation.
        for fragment in ("env.header.moduleData[i]!.constNames", "Meta.whnf info.type", "type.isProp",
                          ".defnInfo _ | .opaqueInfo _",
                         "unless found.contains name", "unless expected.contains name",
                         "open-conjectures statement inventory: {checked} modules checked"):
            self.assertIn(fragment, text)
        self.assertNotIn("example", text)

    def test_preflight_sees_only_explicit_prop_signatures(self):
        # Valid declarations whose type is Prop without an explicit `: Prop`: preflight cannot see them,
        # so only the compiled inventory (test_compiled_audit_native.py) rejects them.
        for decl in ("def unreviewed := True", "def unreviewed : (Prop) := True"):
            with self.subTest(decl=decl):
                src = SOURCE.replace("end OpenConjectures", decl + "\nend OpenConjectures")
                self.write([record(source=src)], source=src)
                self.assertEqual(checker.check(self.tmp), 1)

    def test_names_and_paths_are_plain_identifiers(self):
        r = record(); r["statements"] = r["source_review"]["statements"] = ["OpenConjectures.Fixture.«Example».fixtureClaim"]
        self.write([r]); self.fails("plain identifiers")
        self.write([record("OpenConjectures/Fixture/Ex-ample/Statement.lean")],
                   path="OpenConjectures/Fixture/Ex-ample/Statement.lean")
        self.fails("plain Lean identifier")

    def fake_lake(self, output):
        bin_dir = self.tmp / "bin"
        bin_dir.mkdir(exist_ok=True)
        lake = bin_dir / "lake"
        lake.write_text('#!/usr/bin/env bash\nprintf "%s\\n" "$*" >> "$FAKE_LAKE_LOG"\n'
                        'cat "${@: -1}" >> "$FAKE_LAKE_LOG"\n' + output + '\nexit "${FAKE_LAKE_STATUS:-0}"\n')
        lake.chmod(0o755)
        return bin_dir

    def run_compiled(self, bin_dir, status="0"):
        env = {**os.environ, "PATH": f"{bin_dir}:{os.environ['PATH']}", "FAKE_LAKE_STATUS": status,
               "FAKE_LAKE_LOG": str(self.tmp / "lake.log"), "PYTHONDONTWRITEBYTECODE": "1"}
        return subprocess.run([sys.executable, str(SCRIPTS / "check_open_conjectures_provenance.py"),
                               "--root", str(self.tmp), "--compiled"], capture_output=True, text=True, env=env)

    def test_compiled_inventory_runs_lean_and_requires_its_report(self):
        self.write([record()])
        report = "echo 'inventory.lean:60:2: info: open-conjectures statement inventory: 1 modules checked'"
        ok = self.run_compiled(self.fake_lake(report))
        self.assertEqual(ok.returncode, 0, ok.stderr)
        self.assertIn("matched to the compiled inventory", ok.stdout)
        log = (self.tmp / "lake.log").read_text()
        self.assertIn("env lean ", log)
        self.assertIn("(`OpenConjectures.Fixture.Example.Statement, #[`OpenConjectures.Fixture.Example.fixtureClaim])", log)

    def test_compiled_inventory_failures(self):
        self.write([record()])
        cases = {
            "lean error": ("echo 'error: OpenConjectures.Fixture.Example.Statement defines the closed proposition x' >&2",
                           "1", "compiled statements do not match the records"),
            "silent success": ("true", "0", "did not report checking every recorded module"),
            "wrong module count": ("echo 'open-conjectures statement inventory: 0 modules checked'", "0",
                                   "did not report checking every recorded module"),
        }
        for name, (output, status, message) in cases.items():
            with self.subTest(case=name):
                bad = self.run_compiled(self.fake_lake(output), status)
                self.assertEqual(bad.returncode, 1, bad.stdout)
                self.assertIn(message, bad.stderr)

    def test_compiled_inventory_of_empty_manifest_skips_lean(self):
        self.write([], source=None)
        self.assertEqual(checker.compiled(self.tmp), 0)

    # --- public schema
    def test_unknown_private_fields_fail(self):
        for where in ("entry", "upstream", "top"):
            with self.subTest(where=where):
                r = record()
                if where == "entry":
                    r["source_commit"] = REV
                    self.write([r])
                elif where == "upstream":
                    r["upstream_code"][0]["producer"] = "x"
                    self.write([r])
                else:
                    self.write([r], notes="x")
                self.fails("unknown fields")

    def test_non_public_reference_fails(self):
        r = record(); r["source_review"]["comparison"] = "Compared, see " + "D" + "1234567" + "."
        self.write([r]); self.fails("non-public reference")

    def test_wrong_schema_and_bad_json_fail(self):
        self.write([], source=None, schema="v0"); self.fails("schema must be")
        (self.tmp / checker.MANIFEST).write_text("{")
        self.assertEqual(checker.main(["--root", str(self.tmp)]), 1)

    def test_cli_reports_failure(self):
        self.write([])
        out = subprocess.run([sys.executable, str(SCRIPTS / "check_open_conjectures_provenance.py"), "--root", str(self.tmp)],
                             capture_output=True, text=True)
        self.assertEqual(out.returncode, 1)
        self.assertIn("FAIL [open-conjectures provenance]", out.stderr)


class SourceDiagnosticsWiringTests(unittest.TestCase):
    """The source-diagnostic scanners reject a root with no Lean file, so OpenConjectures joins their
    workflow roots with its first Lean file, and must then."""

    def test_scanner_rejects_an_empty_root(self):
        with tempfile.TemporaryDirectory() as tmp:
            empty = Path(tmp, "OpenConjectures")
            empty.mkdir()
            (empty / "README.md").write_text("fixture\n")
            (Path(tmp) / "Nonempty").mkdir()
            (Path(tmp) / "Nonempty/A.lean").write_text("def a : Nat := 1\n")
            for scanner in ("check_duplicate_defs.py", "check_hypothesis_debt.py"):
                with self.subTest(scanner=scanner):
                    out = subprocess.run([sys.executable, str(SCRIPTS / scanner), "--report-only",
                                          str(Path(tmp) / "Nonempty"), str(empty)], capture_output=True, text=True,
                                         env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
                    self.assertEqual(out.returncode, 2)
                    self.assertIn("no Lean inputs in root", out.stderr)

    def test_scanner_roots_follow_the_library(self):
        workflow = (ROOT / ".github/workflows/source-diagnostics.yml").read_text()
        has_sources = any((ROOT / "OpenConjectures").rglob("*.lean"))
        for library in ("OpenConjectures", "OpenConjecturesTest"):
            with self.subTest(library=library):
                if has_sources:
                    self.assertIn(library, workflow, "add both libraries to the source-diagnostic scanner roots "
                                                     "(and scripts/test_week2_ci.py) with the first Lean file")
                else:
                    self.assertNotIn(library, workflow, "an empty root makes the scanners fail")


class GraphExclusionTests(unittest.TestCase):
    """OpenConjectures is built and audited but excluded from wiki and compiled-index inputs.

    Populated source-index behavior is checked in test_generate_wiki_docstrings.ConjectureIndexExclusion.
    """

    def test_not_a_default_target(self):
        config = tomllib.loads((ROOT / "lakefile.toml").read_text())
        self.assertNotIn("OpenConjectures", config["defaultTargets"])
        names = [lib["name"] for lib in config["lean_lib"]]
        self.assertIn("OpenConjectures", names)
        self.assertIn("OpenConjecturesTest", names)

    def test_graph_and_index_inputs_exclude_it(self):
        for rel in ("scripts/list_v2_modules.sh", ".github/workflows/autoform-index.yml",
                    ".github/workflows/blueprint-pages.yml"):
            with self.subTest(path=rel):
                self.assertNotIn("OpenConjectures", (ROOT / rel).read_text())

    def test_build_and_audit_include_it(self):
        for rel in ("scripts/check_diagnostics.sh", "scripts/audit_compiled_modules.py", "scripts/check_axioms.lean",
                    "scripts/check_health.sh", "scripts/check_lake_surface.py", "scripts/ci_scope.py"):
            with self.subTest(path=rel):
                text = (ROOT / rel).read_text()
                self.assertIn("OpenConjectures", text)
                self.assertIn("OpenConjecturesTest", text)


if __name__ == "__main__":
    unittest.main()
