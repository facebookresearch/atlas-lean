"""Tests for scripts/duplicate_check.py: reading declarations, retrieval, the branch's targets and the judge."""
import json
import subprocess
import sys
import tempfile
import textwrap
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import duplicate_check as dc  # noqa: E402

LEAN = textwrap.dedent('''\
    module

    public import Mathlib.Data.Nat.Basic

    /-! # Sums -/

    namespace Foo.Bar

    /-- **Gauss.** Twice the sum of the first `n` numbers. -/
    @[simp]
    theorem two_mul_sum (n : ℕ) : 2 * (Finset.range (n + 1)).sum id = n * (n + 1) := by
      sorry

    -- theorem commented_out : True := trivial
    private lemma helper {a b : ℕ} (h : a ≤ b) :
        a + 0 ≤ b := by
      simpa using h

    @[expose] public section

    def double (n : ℕ) : ℕ := n + n

    theorem double_eq (n : ℕ) : double n = 2 * n := by omega

    end

    theorem_wanted wanted_bound (n : ℕ) : n ≤ 2 ^ n

    end Foo.Bar
    ''')


def git(cwd, *args):
    subprocess.run(["git", "-C", str(cwd), *args], check=True, capture_output=True)


class DeclarationsTest(unittest.TestCase):
    def test_names_docstrings_statements(self):
        found = {d["name"]: d for d in dc.declarations(LEAN, "MathlibExt/Foo/Sums.lean")}
        self.assertEqual(sorted(found), ["Foo.Bar.double", "Foo.Bar.double_eq", "Foo.Bar.helper",
                                         "Foo.Bar.two_mul_sum", "Foo.Bar.wanted_bound"])
        gauss = found["Foo.Bar.two_mul_sum"]
        self.assertEqual(gauss["docstring"], "**Gauss.** Twice the sum of the first `n` numbers.")
        self.assertEqual(gauss["statement"],
                         "theorem two_mul_sum (n : ℕ) : 2 * (Finset.range (n + 1)).sum id = n * (n + 1)")
        self.assertFalse(gauss["complete"])
        self.assertEqual((gauss["line"], gauss["module"]), (11, "MathlibExt.Foo.Sums"))
        helper = found["Foo.Bar.helper"]
        self.assertTrue(helper["private"])
        self.assertEqual(helper["docstring"], "")
        self.assertEqual(helper["statement"], "private lemma helper {a b : ℕ} (h : a ≤ b) :\n    a + 0 ≤ b")
        self.assertEqual(found["Foo.Bar.wanted_bound"]["kind"], "theorem_wanted")

    def test_library_and_targets(self):
        found = {d["name"]: d for d in dc.declarations(LEAN, "MathlibExt/Foo/Sums.lean")}
        self.assertEqual(sorted(n for n, d in found.items() if dc.is_library(d)),
                         ["Foo.Bar.double_eq", "Foo.Bar.helper"])
        self.assertEqual(sorted(n for n, d in found.items() if dc.is_target(d)),
                         ["Foo.Bar.double_eq", "Foo.Bar.helper", "Foo.Bar.two_mul_sum", "Foo.Bar.wanted_bound"])
        self.assertEqual(dc.imports(LEAN), ["Mathlib.Data.Nat.Basic"])

    def test_universe_parameters(self):
        text = "namespace A\ntheorem lift_id.{u} {α : Type u} (a : α) : id a = a := rfl\nend A\n"
        d = dc.declarations(text, "MathlibExt/U.lean")[0]
        self.assertEqual(d["name"], "A.lift_id")
        self.assertEqual(d["statement"], "theorem lift_id.{u} {α : Type u} (a : α) : id a = a")

    def test_statement_with_let(self):
        text = "theorem t (n : ℕ) :\n    let m := n + 1\n    m > n := by\n  simp\n"
        self.assertEqual(dc.declarations(text, "Domains/T.lean")[0]["statement"],
                         "theorem t (n : ℕ) :\n    let m := n + 1\n    m > n")


class RubricTest(unittest.TestCase):
    def test_actions_are_the_rubric_table(self):
        rubric = dc.RUBRIC.read_text(encoding="utf-8")
        for text in [*dc.ACTION.values(), *dc.PAGE_ACTION.values(), dc.PRIVATE_ACTION, dc.WANTED_ACTION]:
            self.assertIn(f"| {text} |", rubric)
        self.assertEqual(set(dc.ACTION), set(dc.OVERLAP))
        self.assertEqual(set(dc.PAGE_ACTION), set(dc.OVERLAP))

    def test_private_action_is_for_copies_only(self):
        target = {"kind": "theorem", "file": "MathlibExt/A.lean"}
        elsewhere = {"private": True, "file": "MathlibExt/B.lean"}
        same_file = {"private": True, "file": "MathlibExt/A.lean"}
        self.assertEqual(dc.action(target, elsewhere, "exact"), dc.PRIVATE_ACTION)
        self.assertEqual(dc.action(target, elsewhere, "candidate_from_target"), dc.PRIVATE_ACTION)
        # A shared core is no copy: making one public and deleting the other would delete a statement.
        self.assertEqual(dc.action(target, elsewhere, "shared_core"), dc.ACTION["shared_core"])
        self.assertEqual(dc.action(target, same_file, "exact"), dc.ACTION["exact"])


class RetrievalTest(unittest.TestCase):
    def test_tokens(self):
        self.assertEqual(dc.tokens("Nat.card_finRotate_pow ≤ x"), ["nat", "card", "fin", "rotate", "pow", "≤"])

    def test_nearest_and_scope(self):
        rows = [{"name": f"A.lemma{i}", "docstring": "", "statement": f"theorem lemma{i} : unrelated{i} = 0",
                 "private": False, "module": "M"} for i in range(30)]
        rows.append({"name": "B.card_finRotate_pow", "docstring": "The cardinality of rotations.",
                     "statement": "theorem card_finRotate_pow (n : ℕ) : card (finRotate n) = n", "private": True,
                     "module": "N"})
        lib = dc.Library(rows, [])
        query = {"name": "C.card_finRotate_pow'", "docstring": "", "statement": "card (finRotate m) = m"}
        near, scores = lib.nearest(query, lambda i: True)
        self.assertEqual(near[0], 30)
        self.assertEqual(lib.in_scope(["M", "N"], scores, lambda i: i != 0, 2), [1, 2])


class BranchTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.repo = Path(self.tmp.name)
        git(self.repo, "init", "-q", "-b", "main")
        git(self.repo, "config", "user.email", "a@example.com")
        git(self.repo, "config", "user.name", "A")
        self.write("MathlibExt/Old.lean", "namespace Old\n"
                   "theorem card_finRotate_pow (n : ℕ) : card (finRotate n) = n := rfl\n"
                   "theorem gone (n : ℕ) : card (finRotate n) = n + 0 := rfl\nend Old\n")
        self.write("blueprint/roadmap/A/old-page.md", "# Rotations\n\nThe card of finRotate n is n.\n")
        aux = "namespace Old\nprivate theorem rotate_aux (n : ℕ) : card (finRotate n) = n := rfl\nend Old\n"
        self.write("MathlibExt/Aux.lean", aux)
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "-m", "base")
        self.write("MathlibExt/Aux2.lean", aux)
        git(self.repo, "checkout", "-q", "-b", "topic")
        self.write("MathlibExt/Old.lean", "namespace Old\n"
                   "theorem card_finRotate_pow (n : ℕ) : card (finRotate n) = n := rfl\nend Old\n")
        self.write("MathlibExt/New.lean", "import MathlibExt.Old\n\n/-- Rotations. -/\n"
                   "private lemma card_rotate (m : ℕ) : card (finRotate m) = m := card_finRotate_pow m\n"
                   "theorem rotate_card (n : ℕ) : card (finRotate n) = n := rfl\n")
        self.write("blueprint/roadmap/A/new-page.md", "# Counting rotations\n\nThe card of finRotate n is n.\n"
                   "\n## Depends on\n\n- [x](old-page.md)\n")
        self.write("WantedExt/W.lean", "theorem_wanted rotate_wanted (n : ℕ) : card (finRotate n) = n\n")
        git(self.repo, "add", "-A")
        git(self.repo, "commit", "-q", "-m", "topic")
        self.root = dc.ROOT
        dc.ROOT = self.repo

    def tearDown(self):
        dc.ROOT = self.root
        self.tmp.cleanup()

    def write(self, path, text):
        (self.repo / path).parent.mkdir(parents=True, exist_ok=True)
        (self.repo / path).write_text(text)

    def test_targets_and_candidates(self):
        b = dc.branch(dc.git("rev-parse", "main").strip(), dc.git("rev-parse", "topic").strip())
        self.assertEqual([t["name"] for t in b["targets"]],
                         ["Old.rotate_aux", "card_rotate", "rotate_card", "rotate_wanted"])
        self.assertEqual([t["path"] for t in b["page_targets"]], ["blueprint/roadmap/A/new-page.md"])
        # The branch deletes Old.gone, so it is no candidate.
        self.assertEqual([d["name"] for d in b["library"].theorems], ["Old.rotate_aux", "Old.card_finRotate_pow"])
        queries = dc.candidates(b)
        # A private name belongs to its file: the private copy in Aux.lean is a candidate for the one in Aux2.lean.
        self.assertEqual([(c["name"], c["file"]) for c in queries[0]["candidates"]],
                         [("Old.rotate_aux", "MathlibExt/Aux.lean"), ("Old.card_finRotate_pow", "MathlibExt/Old.lean")])
        # card_rotate's proof names the existing theorem: it is left out of the nearest results, and the import
        # scope, which leaves out only full names, shows it.
        self.assertEqual([c["name"] for c in queries[1]["candidates"]], ["Old.rotate_aux"])
        self.assertEqual([c["name"] for c in queries[1]["scope"]], ["Old.card_finRotate_pow"])
        # rotate_card's nearest results include the existing theorem, so the scope does not repeat it.
        self.assertIn("Old.card_finRotate_pow", [c["name"] for c in queries[2]["candidates"]])
        self.assertEqual(queries[2]["scope"], [])
        # The page's own Depends-on link and private theorems are left out.
        self.assertEqual([c.get("path") or c["name"] for c in queries[4]["candidates"]], ["Old.card_finRotate_pow"])

    def fake_judge(self, body):
        judge = Path(self.tmp.name) / "judge.py"
        judge.write_text("import json, re, sys\nprompt = sys.stdin.read()\n"
                         "labels = sorted(set(re.findall(r'unit label=\"(C\\d+)\"', prompt)))\n" + body)
        return f"{sys.executable} {judge}"

    def test_judge_command_and_report(self):
        judge = self.fake_judge("print('noise', json.dumps({'assessments': [{'candidate': c, 'relation': 'exact', "
                                "'level': 3, 'reason': 'Same statement.'} for c in labels] + [{'candidate': 'C9', "
                                "'relation': 'related', 'level': 3, 'reason': 'Invalid pair.'}, 'junk']}))\n")
        out = Path(self.tmp.name) / "out"
        status = dc.main(["--head", "topic", "--main", "main", "--out", str(out), "--judge", judge])
        self.assertEqual(status, 0)
        packet = json.loads((out / "packet.json").read_text())
        self.assertEqual(len(packet["queries"]), 5)
        report = (out / "report.md").read_text()
        self.assertIn("`Old.card_finRotate_pow` (MathlibExt/Old.lean:2): exact. Same statement. Suggested action: "
                      f"{dc.ACTION['exact']}.", report)
        self.assertNotIn("Invalid pair", report)
        # A private theorem of another file cannot be cited; a wanted statement is proved, not dropped.
        self.assertIn(f"`Old.rotate_aux` (private, MathlibExt/Aux.lean:2): exact. Same statement. Suggested action: "
                      f"{dc.PRIVATE_ACTION}.", report)
        wanted = report[report.index("rotate_wanted"):]
        self.assertIn(f"`Old.card_finRotate_pow` (MathlibExt/Old.lean:2): exact. Same statement. Suggested action: "
                      f"{dc.WANTED_ACTION}.", wanted)
        self.assertIn(f"Suggested action: {dc.PAGE_ACTION['exact']}.", report)

    def test_refusals_and_failures(self):
        out = Path(self.tmp.name) / "out"
        args = ["--head", "topic", "--main", "main", "--out", str(out)]
        judge = self.fake_judge("print(json.dumps([1, 2]))\n")
        # Too many targets to judge: the packet is written, nothing is judged.
        self.assertEqual(dc.main(args + ["--judge", judge, "--max-targets", "2"]), 2)
        self.assertTrue((out / "packet.md").exists())
        self.assertFalse((out / "report.md").exists())
        # A judge command that does not exist, and a Git error, are usage errors.
        self.assertEqual(dc.main(args + ["--judge", "no-such-judge-command --flag"]), 2)
        self.assertEqual(dc.main(["--head", "topic", "--main", "no-such-branch", "--out", str(out)]), 2)
        # A judge that prints JSON of the wrong shape fails each target cleanly.
        self.assertEqual(dc.main(args + ["--judge", judge]), 1)
        self.assertIn("Not judged, as the judge command failed: Target 1, Target 2, Target 3, Target 4, Target 5.",
                      (out / "report.md").read_text())


if __name__ == "__main__":
    unittest.main()
