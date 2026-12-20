#!/usr/bin/env python3
"""Tests for scripts/landing/preflight.py. They need git and Python, not the network.

    python3 -m unittest discover -s scripts/landing -p 'test_*.py' -v
"""
from __future__ import annotations

import base64
import contextlib
import copy
import datetime as dt
import http.client
import importlib.util
import io
import itertools
import json
import os
import posixpath
import random
import re
import shlex
import subprocess
import time
import sys
import tempfile
import unittest
import urllib.parse
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import preflight  # noqa: E402

FIXTURES = HERE / "fixtures" / "preflight"
REPO = preflight.REPO
NOW = dt.datetime(2026, 11, 23, 18, 0, tzinfo=dt.timezone.utc)
# The checks main's rules required when #6650 was read (its fixture's rules); source-diagnostics has since been retired.
REQUIRED = ("repository integrity", "build", "source-diagnostics", "guard")
# The workflow file behind each check, as on main then; the fake repository's main defines the same jobs.
WORKFLOW_OF = {"repository integrity": ".github/workflows/ci.yml", "check the graph": ".github/workflows/ci.yml",
               "build": ".github/workflows/ci.yml", "guard": ".github/workflows/bump-guard.yml",
               "source-diagnostics": ".github/workflows/source-diagnostics.yml",
               "public-references": ".github/workflows/public-references.yml"}
WORKFLOWS = {".github/workflows/ci.yml": "on: pull_request\njobs:\n  preflight:\n    name: repository integrity\n"
                                         "  graph:\n    name: check the graph\n  build:\n    runs-on: x\n",
             ".github/workflows/bump-guard.yml": "on: pull_request\njobs:\n  guard:\n    runs-on: x\n",
             ".github/workflows/source-diagnostics.yml": "on: pull_request\njobs:\n  source-diagnostics:\n    runs-on: x\n"}


def load(name: str):
    return json.loads((FIXTURES / name).read_text())


class FakeGitHub:
    """Answers preflight's GitHub reads from dictionaries, and records the calls."""

    def __init__(self, responses: dict, logs: dict | None = None, queue: dict | None = None):
        self.repo = REPO
        self.responses = responses
        self.logs = logs or {}
        self.queue = queue or queue_answer([])
        self.calls: list[str] = []
        self.graphql_calls = 0
        self.queries: list[str] = []  # what each GraphQL request asked: sizes, queue or enqueue
        self.mutations: list[dict] = []
        self.mutation_error: Exception | None = None
        self.mutation_answer: dict | None = None
        self.queued_after: dict | None = None

    def get(self, path: str):
        self.calls.append(path)
        if path.startswith("/search/issues?"):  # one search, whatever its query (the calls keep it)
            path = "/search/issues"
        if path not in self.responses:  # a file's content at whatever main the test reads: answered at "MAIN"
            path = re.sub(r"(/contents/[^?]+\?ref=)[0-9a-f]{40}$", r"\1MAIN", path)
        if path not in self.responses:
            raise preflight.Failure(f"GET {path}: HTTP 404 Not Found")  # as GitHub.get words GitHub's 404
        return copy.deepcopy(self.responses[path])

    def paged(self, path: str, key: str | None = None, max_pages: int = 10, stop=None) -> list:
        data = self.get(path)
        return data[key] if key else data

    def graphql(self, query: str, variables: dict, attempts: int = 3) -> dict:
        self.graphql_calls += 1
        self.queries.append("sizes" if "byteSize" in query else "enqueue" if "enqueuePullRequest" in query else
                            "search" if "search(" in query else "closures" if "CLOSED_EVENT" in query else "queue")
        if "CLOSED_EVENT" in query:  # "closures" maps a number to its closings and reopenings, None for no answer
            count = self.responses.get("closures", {}).get(variables["number"], 0)
            if isinstance(count, dict):  # an explicit filtered timeline answer, malformed ones included
                items = copy.deepcopy(count)
            elif type(count) is int:
                items = {"totalCount": count, "nodes": [{"__typename": "ClosedEvent"}] if count > 0 else [],
                         "pageInfo": {"hasNextPage": False}}
            else:
                items = {}
            return {"data": {"repository": {"pullRequest": {"timelineItems": items}}}}
        if "search(" in query:  # one search per author: "merge search" maps a login to its numbers, or to
            found = self.responses.get("merge search", {})  # {"count": n, "numbers": [...]} for a saturated one
            data = {}
            for name, text in variables.items():
                listed = found.get(re.search(r"author:(\S+)", text).group(1), [])
                numbers, count = (listed, len(listed)) if isinstance(listed, list) else (listed["numbers"],
                                                                                         listed["count"])
                data["s" + name[1:]] = {"issueCount": count, "nodes": [{"number": n} for n in numbers]}
            return {"data": data}
        if "byteSize" in query:  # blob sizes, before downloading: small unless a test says otherwise
            sizes = getattr(self, "blob_sizes", {})
            return {"data": {"repository": {alias: {"byteSize": sizes.get(oid, 100)} for alias, oid in
                                            re.findall(r'(b\d+): object\(oid: "([0-9a-f]{40})"\)', query)}}}
        if "enqueuePullRequest" in query:
            self.mutations.append(dict(variables, attempts=attempts))
            if self.mutation_error:
                raise self.mutation_error
            return self.mutation_answer or {"data": {"enqueuePullRequest": {"mergeQueueEntry": {"position": 4, "state": "QUEUED"}}}}
        answer = copy.deepcopy(self.queued_after if self.mutations and self.queued_after else self.queue)
        rest = self.responses.get(f"/repos/{REPO}/pulls/{variables.get('number')}")
        if rest and "mergeQueue" in query:  # the pull request comes with the queue, as GraphQL has it
            answer["data"]["repository"].setdefault("pullRequest", {}).update(graphql_pull(rest))
        return answer

    def read_log(self, job_id: int, pattern: re.Pattern, max_bytes: int = 0):
        if job_id not in self.logs:
            raise preflight.Failure(f"GET job {job_id} logs: HTTP 404")
        return pattern.search(self.logs[job_id])


def content(text: str) -> dict:
    """A file as GitHub's contents API answers it."""
    return {"type": "file", "encoding": "base64", "content": base64.b64encode(text.encode()).decode()}


# The code owners the fake repository's main has: its Lean library is reviewer's, its scripts the maintainer's.
CODEOWNERS = "# Code owners\n/library/MathlibExt/ @reviewer @other\n/scripts/ @VivienCabannes @akiezun\n"


# The files #6650 changes, as many as it says it changes (4): made up.
FILES_6650 = [f"library/MathlibExt/AlgebraicGeometry/{name}.lean" for name in ("ProjSpace", "Grading", "Cover", "Basic")]


def graphql_pull(rest: dict) -> dict:
    """A pull request as QUEUE_QUERY reads it, from its REST form."""
    head_repo = (rest["head"].get("repo") or {}).get("full_name")
    return {"headRefOid": rest["head"]["sha"], "baseRefName": rest["base"]["ref"],
            "state": "MERGED" if rest.get("merged") else str(rest.get("state", "open")).upper(),
            "isDraft": bool(rest.get("draft")), "title": rest.get("title"), "id": rest.get("node_id"),
            "mergeable": {True: "MERGEABLE", False: "CONFLICTING"}.get(rest.get("mergeable"), "UNKNOWN"),
            "mergeStateStatus": str(rest.get("mergeable_state") or "unknown").upper(),
            "changedFiles": rest.get("changed_files"), "isCrossRepository": head_repo != REPO,
            "headRepository": {"nameWithOwner": head_repo} if head_repo else None,
            "author": {"login": rest["user"]["login"]} if (rest.get("user") or {}).get("login") else None}


def queue_answer(entries: list[tuple[int, str]], own: dict | None = None, more: bool = False,
                 main: str = "4" * 40) -> dict:
    nodes = [{"position": i + 1, "state": "AWAITING_CHECKS", "enqueuedAt": "2026-11-23T17:00:00Z",
              "pullRequest": {"number": n, "headRefOid": sha}} for i, (n, sha) in enumerate(entries)]
    return {"data": {"repository": {"ref": {"target": {"oid": main}}, "pullRequest": {"mergeQueueEntry": own},
                                    "mergeQueue": {"entries": {"totalCount": len(nodes), "nodes": nodes,
                                                               "pageInfo": {"hasNextPage": more, "endCursor": "c"}}}}}}


def github_6650(head: str | None = None) -> tuple[dict, dict]:
    """The API responses and job logs of #6650, as read on 23 November 2026, optionally for another head."""
    fixture = load("github_6650.json")
    real = fixture["pulls/6650"]["head"]["sha"]
    head = head or real
    swap = lambda value: json.loads(json.dumps(value).replace(real, head))  # noqa: E731
    responses = {
        f"/repos/{REPO}/pulls/6650": swap(fixture["pulls/6650"]),
        f"/repos/{REPO}/pulls/6650/reviews": swap(fixture["reviews"]),
        # Its commits, as /pulls/6650/commits lists them: made up, one commit by its author.
        f"/repos/{REPO}/pulls/6650/commits": [{"sha": head, "author": {"login": "author"},
                                               "committer": {"login": "author"}}],
        # The files it changes and main's code owners, as /pulls/6650/files and the contents API give them: made up.
        f"/repos/{REPO}/pulls/6650/files": [{"filename": path, "status": "modified"} for path in FILES_6650],
        f"/repos/{REPO}/contents/.github/CODEOWNERS?ref=MAIN": content(CODEOWNERS),
        # The repository permission of its approver, as /collaborators/{login}/permission gives it: made up.
        f"/repos/{REPO}/collaborators/reviewer/permission": {"permission": "write", "role_name": "write"},
        f"/repos/{REPO}/commits/{head}/check-runs": swap(fixture["check_runs"]),
        # Its commit statuses, as /commits/{head}/status gives them: none (made up).
        f"/repos/{REPO}/commits/{head}/status": {"state": "pending", "statuses": [], "total_count": 0},
        f"/repos/{REPO}/rules/branches/main": fixture["rules"],
        f"/repos/{REPO}/actions/runs/{fixture['run_id']}": swap(fixture["run"]),
    }
    responses[f"/repos/{REPO}/actions/jobs/{fixture['job_id']}"] = {"run_id": fixture["run_id"], "name": "build"}
    # The workflow runs behind the check runs: pull_request runs that GitHub lists with #6650 and main.
    mine = [{"number": 6650, "base": {"ref": "main"}}]
    for check in fixture["check_runs"]["check_runs"]:
        run_id = re.search(r"/actions/runs/(\d+)/", check.get("details_url") or "")
        if run_id:
            run = responses.setdefault(f"/repos/{REPO}/actions/runs/{run_id.group(1)}",
                                       {"id": int(run_id.group(1)), "event": "pull_request", "head_sha": head})
            run.setdefault("pull_requests", mine)
            run.setdefault("path", WORKFLOW_OF.get(check["name"], ".github/workflows/other.yml"))
            run.setdefault("created_at", check.get("started_at") or "2026-11-23T16:00:00Z")
    logs = {fixture["job_id"]: (FIXTURES / "checkout_log_6650.txt").read_text().replace(real, head)}
    return responses, logs


# --------------------------------------------------------------------------------------------------


class DeclarationTests(unittest.TestCase):
    def names(self, text: str, auxiliary: bool = False, local: bool = False, eqns: bool = False) -> list[str]:
        """The names declarations() reads, without the members Lean adds to every inductive type and
        constructor unless `auxiliary` is set (test_auxiliary_names covers those)."""
        suffixes = tuple(f".{aux}" for aux in preflight._AUXILIARY + preflight._CONSTRUCTOR_AUXILIARY)
        return [name.split("#", 1)[0] for name, _ in preflight.declarations(text)  # markers without fingerprints
                if (auxiliary or not name.endswith(suffixes)) and (local or not name.startswith("?local:"))
                and (eqns or not name.startswith(("?eqns:", "?toproj:")))]

    def test_auxiliary_names(self):
        text = "namespace N\ninductive S where | a\n@[to_additive AddT] structure T where\n  x : Nat\nend N\n"
        aux = [f"N.S.{a}" for a in preflight._AUXILIARY]
        self.assertEqual(self.names(text, auxiliary=True), [
            "N.S", *aux, "N.S.a", "N.S.a.inj", "N.S.a.injEq", "N.S.a.sizeOf_spec", "N.T", "N.AddT",
            *[a.replace(".S.", ".T.") for a in aux], "?gen:to_additive:N.T", "N.T.x", "N.T.mk", "N.T.mk.inj",
            "N.T.mk.injEq", "N.T.mk.sizeOf_spec"])

    def test_namespaces_sections_and_end(self):
        text = """
namespace A.B
def one : Nat := 1
section S
theorem two : True := trivial
end S
namespace C
lemma three : True := trivial
end C
noncomputable section
abbrev four := 4
end
end A.B
def five := 5
"""
        self.assertEqual(self.names(text), ["A.B.one", "A.B.two", "A.B.C.three", "A.B.four", "five"])

    def test_modifiers_attributes_and_skipped_forms(self):
        text = """
namespace N
@[simp, to_additive (attr := simp) "doc [x]"] theorem attr_one : True := trivial
@[simp]
protected noncomputable def two : Nat := 2
private def hidden : Nat := 0
instance : Inhabited Nat := ⟨0⟩
instance (priority := 100) namedInst : Inhabited Nat := ⟨0⟩
open Classical in theorem opened : True := trivial
def _root_.Top.level : Nat := 3
def Sub.dotted : Nat := 4
def «weird name» : Nat := 5
def withUniverses.{u} : Nat := 6
alias aliased := two
alias ⟨mp, mpr⟩ := Iff.rfl
alias ⟨_, onlyBackward⟩ := Iff.rfl
alias ⟨splitForward,
  splitBackward⟩ := Iff.rfl
example : True := trivial
public theorem_wanted wanted_one : True
class inductive Shape | circle
structure Point where
  x : Nat
end N
"""
        self.assertEqual(self.names(text), [
            "N.attr_one", "?gen:to_additive:N.attr_one", "N.two", "N.instInhabitedNat", "?inst:N:Inhabited",
            "N.namedInst", "N.opened", "Top.level", "N.Sub.dotted", "N.«weird name»",
            "N.withUniverses", "N.aliased", "N.mp", "N.mpr", "N.onlyBackward", "N.splitForward",
            "N.splitBackward", "N.Shape", "N.Shape.circle", "N.Point", "N.Point.x", "N.Point.mk"])
        self.assertIn("?local:N.wanted_one", self.names(text, local=True))  # a private placeholder

    def test_comments_strings_and_mutual(self):
        text = """
/- a block comment
   def commented : Nat := 0
   /- nested -/ still a comment
-/
/-- A docstring that says def nope. -/
def real : String := "-- not a comment /- nor this"
-- def lineComment : Nat := 0
namespace M
mutual
def even : Nat → Bool := fun _ => true
def odd : Nat → Bool := fun _ => false
end
def after : Nat := 1
def text : String := "first
end M
theorem ghost : True := trivial
last"
end M
"""
        self.assertEqual(self.names(text), ["real", "M.even", "M.odd", "M.after", "M.text"])
        self.assertEqual(dict(preflight.declarations(text))["real"], 7)

    def test_module_visibility(self):
        text = """/- header -/
module

public import Mathlib.Logic.Basic

namespace Hidden
def privateByDefault := 1
public def exported := 2
end Hidden

@[expose] public noncomputable section
namespace Shown
def visible := 3
private
def hiddenAgain := 4
section
def nested := 5
end
end Shown
end
"""
        self.assertEqual(self.names(text), ["Hidden.exported", "Shown.visible", "Shown.nested"])
        scoped = "module\npublic namespace N\ndef x := 1\nend N\npublic mutual\ndef y := 2\nend\nnamespace M\ndef z := 3\nend M\n"
        self.assertEqual(self.names(scoped), ["N.x", "y"])

    def test_declarations_split_over_lines(self):
        text = """
namespace N
@[simp,
  inline] def afterLongAttribute := 1
public theorem
    nameOnNextLine : True := trivial
instance
    : Inhabited Nat := ⟨0⟩
end N
"""
        self.assertEqual(self.names(text), ["N.afterLongAttribute", "N.nameOnNextLine", "N.instInhabitedNat",
                                            "?inst:N:Inhabited"])

    def test_generated_names(self):
        text = """
namespace N
@[to_additive addFoo] theorem mulFoo : True := trivial
@[to_additive (attr := simp) addBar "doc"]
theorem mulBar : True := trivial
@[to_additive existing] theorem mulBaz : True := trivial
@[simps] def equiv : Nat ≃ Nat := Equiv.refl _
@[reassoc (attr := simp)] theorem comp_id : True := trivial
@[ext] structure Pt where
  x : Nat
instance : Fintype (Fin n → ℕ) := sorry
instance {α : Type} [Inhabited α] : Inhabited (Box α) := ⟨⟨default⟩⟩
end N
"""
        self.assertEqual(self.names(text), [
            "N.mulFoo", "N.addFoo", "N.mulBar", "N.addBar", "N.mulBaz", "N.equiv", "?gen:simps:N.equiv",
            "N.comp_id", "N.comp_id_assoc", "N.Pt",
            "N.Pt.ext", "N.Pt.ext_iff", "N.Pt.x", "N.Pt.mk", "N.instFintypeFinNat", "?inst:N:Fintype", "N.instInhabitedBox",
            "?inst:N:Inhabited"])

    def test_structure_and_inductive_names(self):
        text = """
namespace N
structure S where
  x : Nat
  y z : Nat := 0
  private secret : Nat
  protected w : Nat
structure T extends S, Other.U where
  mk' ::
  (a : Nat)
class C (α : Type) where
  op : α → α
inductive I
  | zero
  | succ (n : I) : I
inductive J | a | b
theorem after : True := trivial
private structure P where
  hidden : Nat
section
  structure Q where
    q : Nat
  theorem indented : True := trivial
end
end N
"""
        self.assertEqual(self.names(text), [
            "N.S", "N.S.x", "N.S.y", "N.S.z", "N.S.w", "N.S.mk", "N.T", "N.T.toS", "N.T.toU", "N.T.mk'", "N.T.a",
            "N.C", "N.C.op", "N.C.mk", "N.I", "N.I.zero", "N.I.succ", "N.J", "N.J.a", "N.J.b", "N.after",
            "N.Q", "N.Q.q", "N.Q.mk", "N.indented"])

    def test_structure_field_forms(self):
        text = """
namespace N
structure S where
  apply (n : Nat) : Nat
  pairwise :
    Pairwise fun i j : Fin 2 => i ≠ j
  restriction (U V : Nat)
      (h : U ≤ V) : Nat
structure M {X Y : Type}
    (f : X → Y)
    extends Base f, Other where
  field : Nat
structure Weird where
  ??? bad line
end N
"""
        self.assertEqual(self.names(text), [
            "N.S", "N.S.apply", "N.S.pairwise", "N.S.restriction", "N.S.mk", "N.M", "N.M.toBase", "N.M.toOther",
            "N.M.field", "N.M.mk", "N.Weird", "?gen:structure:N.Weird", "N.Weird.mk"])
        self.assertIsNone(preflight._field_names("Pairwise fun i j : Fin n => Disjoint"))

    def test_derived_instances(self):
        text = """
namespace N
structure S where
  x : Nat
deriving DecidableEq, Repr
inductive I
  | a | b
  deriving Ord
inductive J | c | d deriving Hashable
structure T extends S
  deriving BEq
deriving instance DecidableEq for Var, Tm
end N
"""
        self.assertEqual(self.names(text), [  # the instances that `deriving` generates are not read
            "N.S", "N.S.x", "N.S.mk", "N.I", "N.I.a", "N.I.b", "N.J", "N.J.c", "N.J.d", "N.T", "N.T.toS", "N.T.mk"])

    def test_deriving_over_several_lines(self):
        text = """
namespace N
deriving instance DecidableEq for
  Var
deriving noncomputable instance Repr, BEq for Var,
  Tm
structure S where
  x : Nat
deriving DecidableEq,
  Repr
inductive I
  | a
  deriving Ord,
    Hashable
deriving instance DecidableEq for (Foo α)
end N
"""
        self.assertEqual(self.names(text), ["N.S", "N.S.x", "N.S.mk", "N.I", "N.I.a"])  # the lists, skipped whole

    def test_attached_deriving_over_several_lines(self):
        text = """
namespace N
inductive K
  | a
  deriving
    DecidableEq
inductive L | b deriving Repr,
  DecidableEq
structure S where
  x : Nat
deriving
  BEq
theorem t : True := trivial
inductive M
  | c
  deriving
theorem u : True := trivial
structure P where
  y : Nat
deriving
theorem v : True := trivial
end N
"""
        self.assertEqual(self.names(text), [
            "N.K", "N.K.a", "N.L", "N.L.b", "N.S", "N.S.x", "N.S.mk", "N.t", "N.M", "N.M.c", "N.u", "N.P", "N.P.y",
            "N.P.mk", "N.v"])

    def test_deriving_with_attributes(self):
        text = """
namespace N
inductive K | a deriving @[expose] DecidableEq
structure S where
  x : Nat
deriving @[expose] Repr, (Weird)
deriving instance @[expose] BEq for Var
end N
"""
        self.assertEqual(self.names(text), ["N.K", "N.K.a", "N.S", "N.S.x", "N.S.mk"])

    def test_markers_change_with_their_declaration(self):
        base = "namespace N\n@[simps apply] def e : Nat ≃ Nat := Equiv.refl _ -- note\ndef other := 1\nend N\n"
        markers = lambda text: [n for n, _ in preflight.declarations(text) if n.startswith("?gen:")]  # noqa: E731
        self.assertEqual(markers(base.replace("other := 1", "other := 2")), markers(base))  # another declaration
        self.assertEqual(markers("-- a comment\n" + base), markers(base))
        self.assertEqual(markers(base.replace("-- note", "-- a much longer note")), markers(base))
        self.assertNotEqual(markers(base.replace("simps apply", "simps apply symm_apply")), markers(base))
        above = base.replace("@[simps apply] def", "@[simps apply]\ndef")  # the attribute on the line above
        self.assertNotEqual(markers(above.replace("simps apply", "simps apply symm_apply")), markers(above))
        last = "namespace N\n@[simps apply] def e : Nat ≃ Nat :=\n  Equiv.refl _\nend N\n"
        appended = last.replace("end N", "theorem t : True := trivial\nend N")
        self.assertEqual(markers(appended), markers(last))  # appending another declaration after it
        changes = [("a", "b", "library/MathlibExt/E.lean")]
        texts = {"a": base, "b": base.replace("simps apply", "simps apply symm_apply")}
        self.assertEqual([n.split("#")[0] for n in preflight.placed_declarations(changes, texts) if n.startswith("?")],
                         ["?gen:simps:N.e"])

    def test_declarations_after_scoped_commands(self):
        text = """
namespace N
attribute [local instance] Classical.propDecidable in theorem dup : True := trivial
local notation "x" => 1 in theorem e : True := trivial
open A in attribute [simp] b in @[simp] theorem c : True := trivial
attribute [simp] foo
local instance inst : Inhabited Nat := ⟨0⟩
open Classical in
theorem f : True := trivial
end N
"""
        self.assertEqual(self.names(text), ["N.dup", "N.e", "N.c", "N.inst", "N.f"])

    def test_initializers_and_syntax(self):
        text = """
namespace N
initialize cache : IO.Ref Nat ← IO.mkRef 0
initialize do pure ()
syntax (name := foo) "foo" : term
notation "‖" x "‖" => x
local notation "x" => 1
scoped infix:50 " ~ " => Eq
macro_rules | `(foo) => `(1)
end N
"""
        self.assertEqual(self.names(text), ["N.cache", "N.foo", "?parser:N.«term‖_‖»", "?parser:N.«term_~_»", "?gen:command:N.macro_rules"])  # a rule may make commands
        module = "module\nnamespace N\ndeclare_syntax_cat step\nend N\n"  # public, outside any public section
        self.assertEqual(self.names(module), ["Lean.Parser.Category.step"])
        syntax = 'module\nnamespace N\nsyntax (name := probe) "a" : term\nlocal syntax (name := mine) "b" : term\nend N\n'
        self.assertEqual(self.names(syntax), ["N.probe"])  # exported unless local, outside a public section too
        split = "namespace N\ninitialize\n  cache : IO.Ref Nat ← IO.mkRef 0\ninitialize\n  pure ()\nend N\n"
        self.assertEqual(self.names(split), ["N.cache"])
        literal = "namespace N\nsyntax \"foo\" : term\nend N\n"  # Lean names the parser after its literal
        self.assertNotEqual(preflight.declarations(literal), preflight.declarations(literal.replace("foo", "bar")))

    def test_where_helpers_and_let_rec(self):
        text = ("namespace B\npublic def contains (x : Nat) : List Nat → Bool\n  | _ => containsList x []\nwhere\n"
                "  containsList (x : Nat) : List Nat → Bool\n    | [] => false\n  @[simp] other : Nat := 1\n"
                "termination_by t => t\ninstance : Foo where\n  bar := 1\ndef f := go 1\nwhere go (n : Nat) : Nat := n\n"
                "def g : Nat :=\n  let rec loop (n : Nat) : Nat := n\n  loop 1\ntheorem after : True := trivial\nend B\n")
        self.assertEqual(self.names(text), ["B.contains", "B.contains.containsList", "B.contains.other", "B.instFoo",
                                            "?inst:B:Foo", "B.f", "B.f.go", "B.g", "B.g.loop", "B.after"])
        same_line = ("namespace N\ndef f : Nat := go where\n  go : Nat := 1\ndef g : Nat := let rec loop : Nat := 1; loop\n"
                     "def h := k where k := 2\ntheorem t : True := trivial\nend N\n")
        self.assertEqual(self.names(same_line), ["N.f", "N.f.go", "N.g", "N.g.loop", "N.h", "N.h.k", "N.t"])
        nested = ("namespace N\ndef f := g 1\nwhere\n  g (n : Nat) : Nat := h n\n  where\n    h (m : Nat) : Nat := m\n"
                  "  k : Nat := 2\ndef f2 := g 1\nwhere\n  g (n : Nat) : Nat := h n where\n"
                  "    h (m : Nat) : Nat := let rec q : Nat := 1; q\nend N\n")
        self.assertEqual(self.names(nested), ["N.f", "N.f.g", "N.f.g.h", "N.f.k", "N.f2", "N.f2.g", "N.f2.g.h", "N.f2.g.h.q"])

    def test_commands_it_does_not_know(self):
        text = ("namespace N\nmy_macro foo\nregister_grind_attr multiset\n#print axioms foo\nadd_decl_doc foo\n"
                "theorem t : True :=\ntrivial\nprivate def p : Nat := 1\ntermination_by 1\nu = v\nend N\n")
        self.assertEqual(self.names(text), ["?gen:command:N.my_macro", "?gen:command:N.register_grind_attr", "N.t"])
        after_def = "namespace N\ndef preceding : Nat := 0\nemit_helper dup\nproof_wanted wanted : True\nend N\n"
        self.assertEqual(self.names(after_def, local=True), ["N.preceding", "?gen:command:N.emit_helper", "?local:N.wanted"])
        forms = ("namespace N\n  my_macro a\npublic my_macro b\n@[simp] my_macro c\nopen Foo in my_macro d\n"
                 "theorem t : True := by\n  simp_all\nvariable (x : Nat)\n  (y : Nat)\nattribute [simp]\n  foo bar\n"
                 "public instance_wanted instFoo : Foo\nend N\n")
        self.assertEqual(self.names(forms), ["?gen:command:N.my_macro"] * 4 + ["N.t"])  # continuations aside
        siblings = "namespace N\n  def preceding : Nat := 0\n  emit_helper dup\n  emit_helper dup2\nend N\n"
        self.assertEqual(self.names(siblings), ["N.preceding", "?gen:command:N.emit_helper", "?gen:command:N.emit_helper"])
        local = "namespace N\nprivate def hidden := 1\ninstance_wanted instLocal : Inhabited Nat\nend N\n"
        self.assertEqual(self.names(local, local=True), ["?local:N.hidden", "?local:N.instLocal"])  # module-local
        hashed = ("namespace N\n#emit_def dup\n#print axioms foo\n#guard_msgs in theorem g : True := trivial\n"
                  "theorem t : True := by\n  #check 1\n  trivial\nend N\n")
        self.assertEqual(self.names(hashed), ["?gen:command:N.emit_def", "N.g", "N.t"])  # `#print` and `#check` aside
        for custom in ("EmitDef duplicateName", "emit2 dup", "EmitDef! dup", "Foo.bar x", "«my cmd» x"):  # any form
            self.assertEqual(self.names(f"namespace N\n{custom}\nend N\n")[0][:len("?gen:command:N.")], "?gen:command:N.", custom)
        self.assertEqual(self.names("theorem foo :\nNat.succ 0 = 1 := rfl\n"), ["foo"])  # a line left open goes on
        self.assertEqual(self.names("namespace N\nopen Nat in\nemit_named dup\nend N\n"), ["?gen:command:N.emit_named"])  # a command follows
        self.assertEqual(self.names("namespace N\nopen Nat in\n  emit_named dup\nend N\n"), ["?gen:command:N.emit_named"])  # indented too
        self.assertEqual(self.names("namespace N\nopen Nat in\n§ dup\nend N\n"), ["?gen:command:N.command"])  # any first character
        deriving = "namespace N\nstructure Earlier where\n  z : Nat\nprivate structure A where\n  x : Nat\nderiving Inhabited\nend N\n"
        self.assertEqual(self.names(deriving), ["N.Earlier", "N.Earlier.z", "N.Earlier.mk"])  # nothing derived is read
        rules = "namespace N\nmacro_rules\n| `(emit_dup) => `(def {name} := 1)\nend N\n"
        marker = lambda text: [n for n, _ in preflight.declarations(text) if n.startswith("?gen:command")]
        self.assertNotEqual(marker(rules.format(name="previous")), marker(rules.format(name="dup")))  # its alternatives count
        elab = "@[command_elab {key}] def serve : CommandElab := fun _ => pure ()\n"
        self.assertNotEqual(marker(elab.format(key="emitAlpha")), marker(elab.format(key="emitBeta")))  # its registration counts
        self.assertEqual(self.names("namespace N\nλemit dup\nend N\n"), ["?gen:command:N.λemit"])  # a letter of any script
        self.assertIn("?gen:command:N.elab_rules", self.names("namespace N\nelab_rules : command\n  | `(emit_dup) => pure ()\nend N\n"))
        self.assertEqual(self.names("namespace A.B\ndef x := 1\nend B\ndef y := 2\nend A\ndef z := 3\n"), ["A.B.x", "A.y", "z"])
        self.assertEqual(self.names("namespace Set\nnamespace HasDensity\ndef x := 1\nend Set.HasDensity\ndef z := 1\n"),
                         ["Set.HasDensity.x", "z"])  # `end A.B` closes both
        self.assertIn("N.S.x", self.names("namespace N\nstructure S (α : Type)\nwhere\n  x : α\nend N\n"))  # `where` below
        self.assertIn("N.I.a", self.names("namespace N\ninductive I (α : Type)\nwhere\n  | a : α → I α\nend N\n"))
        self.assertTrue({"N.I.a", "N.I.b"} <= set(self.names("namespace N\ninductive I (α : Type)\nwhere | a | b\nend N\n")))
        shades = set(self.names("namespace N\ninductive Shade\nwhere | blue: Shade | «blue moon» : Shade\nend N\n"))
        self.assertTrue({"N.Shade.blue", "N.Shade.«blue moon»"} <= shades, shades)  # up to the type, quoted or not
        quoted = set(self.names("namespace N\ninductive Hue where | «blue|green» : Hue | «deriving» : Hue\nend N\n"))
        self.assertTrue({"N.Hue.«blue|green»", "N.Hue.«deriving»"} <= quoted, quoted)  # a bar or keyword in quotes
        later = set(self.names("namespace N\ninductive Tint\nwhere | «blue|green» : Tint | «deriving» : Tint\nend N\n"))
        self.assertTrue({"N.Tint.«blue|green»", "N.Tint.«deriving»"} <= later, later)
        forms = ("inductive Shade where | a\n  deriving Repr", "inductive Shade where | a\n  deriving @[expose]\n    Repr",
                 "inductive Shade where | a\n  deriving BEq\n    , Repr,\n      Inhabited",
                 "inductive Shade where | a\nderiving @[expose]\n  Repr, BEq", "def Shade : Type := Nat deriving Repr",
                 "def P := Nat\nderiving Coe\n  (List Nat), Group", "inductive δ where | point\n  deriving Repr",
                 "def shade : Type := Nat\nderiving instance Repr for shade\n  , Nat",
                 "open N renaming shade → tint\nderiving instance Repr for tint",
                 "def f : Nat := go 3\nwhere\n  go : Nat → Nat\n    | n => let rec h := n; h\ninductive Shade where | a\n  deriving Repr")
        for text, expected in (("inductive Shade where\n  | deriving : Shade\n  | blue : Shade", ["N.Shade.«deriving»", "N.Shade.blue"]),
                               ("inductive Shade where\n  |\n    deriving : Shade\n  | blue : Shade", ["N.Shade.«deriving»", "N.Shade.blue"]),
                               ("inductive Shade where\n  |\n    blue : Shade\n  | red", ["N.Shade.blue", "N.Shade.red"]),
                               ("inductive Shade where\n  | a |\n    blue : Shade\n  deriving Repr", ["N.Shade.a", "N.Shade.blue"]),
                               ("inductive Shade | a |\n  blue", ["N.Shade.a", "N.Shade.blue"])):
            # a constructor named like a keyword, or on the line after its `|`
            self.assertEqual(self.names(f"namespace N\n{text}\nend N\n")[1:], expected, text)
        self.assertEqual(self.names("def Shade.«deriving» : Nat := 3\n"), ["Shade.«deriving»"])  # the same name, quoted
        self.assertEqual(self.names("theorem Formula.exists : True := trivial\n"), ["Formula.«exists»"])  # however written
        self.assertEqual(self.names("inductive T\n  | a.b : T\n")[1:], ["T.a.b"])  # a dotted constructor stays dotted
        self.assertEqual(self.names("namespace N\nprivate inductive Shade |\n  blue : Shade\n  | red\nend N\n", local=True),
                         ["?local:N.Shade", "?local:N.Shade.blue", "?local:N.Shade.red"])  # a module-local type too
        for text in forms:  # the instances that `deriving` generates are not read (a known limitation)
            found = [name for name, _ in preflight.declarations(f"namespace N\n{text}\ntheorem after : True := trivial\nend N\n")]
            self.assertFalse([n for n in found if "inst" in n or n.startswith("?gen:deriving")], (text, found))
            self.assertIn("N.after", found)  # and what follows the clause is read
        helper = set(self.names("def shade : Nat := where' where\n  where' : Nat := 3\n"))
        self.assertTrue({"shade", "shade.where'"} <= helper, helper)  # `where'` is a name, not the keyword
        primed = set(self.names("namespace N\ninductive Tone\nwhere | deriving' : Tone | «blue--green» : Tone | tan : Tone\nend N\n"))
        self.assertTrue({"N.Tone.deriving'", "N.Tone.«blue--green»", "N.Tone.tan"} <= primed, primed)  # no keyword, no comment
        self.assertIn("N.I.a", self.names("namespace N\ninductive I\n  | @[simp] a\n  | b\nend N\n"))  # an attributed constructor
        additive = self.names("namespace N\n@[to_additive (attr := reassoc) addFoo] theorem mulFoo : True := trivial\nend N\n", auxiliary=True)
        self.assertIn("N.addFoo_assoc", additive)  # the additive copy's generated name
        self.assertIn("?gen:simps:N.addEquiv",
                      self.names("namespace N\n@[to_additive (attr := simps) addEquiv] def mulEquiv : Nat := 0\nend N\n"))
        self.assertEqual(self.names("def c : Char := '\\\"'\ndef after := 1\n"), ["c", "after"])  # the literal '\"'
        self.assertIn("S", self.names("attribute [local instance] bar in\n  public structure S where\n  x : Nat\n"))
        self.assertIn("?gen:command:N.macro", self.names("namespace N\nmacro \"emit\" x:ident : command => `(def $x := 1)\nend N\n", auxiliary=True))
        self.assertNotIn("?gen:command:N.macro", self.names("namespace N\nmacro \"twice\" x:term : term => `($x + $x)\nend N\n"))
        aux = ("rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "below", "brecOn", "ctorIdx", "_impl")
        derived = [n for n in self.names("namespace N\nprivate inductive T | a | b deriving DecidableEq\nend N\n", local=True)]
        self.assertFalse([n for n in derived if "inst" in n], derived)  # the instances that `deriving` generates: not read
        self.assertIn("?gen:structure:N.S", self.names("namespace N\nstructure S extends (id Parent) where\nend N\n"))  # a term
        self.assertIn("?toproj:N.S", self.names("namespace N\nstructure S extends Alias where\nend N\n", eqns=True))  # maybe an alias
        bare = "namespace N\nemit_fixed\ntheorem t : True :=\ntrivial\nend N\n"
        self.assertEqual(self.names(bare), ["?gen:command:N.emit_fixed", "N.t"])  # a bare word may be a command
        tactics = ("theorem t : True := by\n  have h : True := by\n    rw [x]\n    module\n  have k : True := by\n"
                   "    rw [y]\n    simp\n  open Classical in\n  exact trivial\n")
        self.assertEqual(self.names(tactics), ["t"])  # a tactic named like a command does not end the proof
        self.assertEqual(preflight._let_recs("  let rec @[reducible] go (n : Nat) :"), ["go"])

    def test_attribute_commands_that_generate_names(self):
        text = ("namespace A.B\nopen Foo\nattribute [reassoc] Hom.j_comp\nattribute [instance] Shtuka.mono_j\n"
                "attribute [simps] Q.e\nattribute [to_additive bar] baz\nattribute [reassoc] _root_.r\nend A.B\n")
        self.assertEqual(self.names(text), [  # where a relative target resolves is open: possible names only
            "?maybe:A.B.Hom.j_comp_assoc", "?maybe:A.Hom.j_comp_assoc", "?maybe:Hom.j_comp_assoc",
            "?maybe:A.B.Foo.Hom.j_comp_assoc", "?maybe:A.Foo.Hom.j_comp_assoc", "?maybe:Foo.Hom.j_comp_assoc",
            "?gen:simps:A.B.Q.e", "?gen:simps:A.Q.e", "?gen:simps:Q.e", "?gen:simps:A.B.Foo.Q.e", "?gen:simps:A.Foo.Q.e",
            "?gen:simps:Foo.Q.e", "?maybe:A.B.bar", "r_assoc"])
        over_lines = "attribute [reassoc]\n  _root_.Outer.Inner.foo «two words»\ntheorem t : True := trivial\n"
        self.assertEqual(self.names(over_lines), ["Outer.Inner.foo_assoc", "«two words_assoc»", "t"])
        opened = "namespace Outer\nopen Inner\nattribute [reassoc] foo\nend Outer\n"
        self.assertIn("?maybe:Outer.Inner.foo_assoc", self.names(opened))  # a relative open, read in Outer
        declared = "namespace N\ntheorem foo : True := trivial\nattribute [reassoc] foo\nend N\n"
        self.assertEqual(self.names(declared), ["N.foo", "N.foo_assoc"])  # the nearest target is declared above
        farther = "def foo := 1\nnamespace N\nattribute [reassoc] foo\nend N\n"
        self.assertEqual(self.names(farther), ["foo", "?maybe:N.foo_assoc", "?maybe:foo_assoc"])  # N.foo may exist
        listed = "attribute [reassoc,\n  simp] _root_.MyNs.probe\n"
        self.assertEqual(self.names(listed), ["MyNs.probe_assoc"])  # an attribute list over two lines
        self.assertIn("?maybe:MyNs.probe_assoc", self.names("open MyNs in attribute [reassoc] probe\n"))
        renamed = "namespace X\nopen N renaming original → localName\nattribute [reassoc] localName\nend X\n"
        self.assertIn("?maybe:N.original_assoc", self.names(renamed))  # the name it stands for
        ascii_arrow = "namespace X\nopen N renaming original -> aliasName\nattribute [reassoc] aliasName.sub\nend X\n"
        self.assertIn("?maybe:N.original.sub_assoc", self.names(ascii_arrow))  # `->`, and a name under the alias
        next_line = "namespace X\nopen N renaming\n  original → localName\nattribute [reassoc] localName\nend X\n"
        self.assertIn("?maybe:N.original_assoc", self.names(next_line))  # the rename list on the next line
        self.assertEqual(self.names("attribute [reassoc] _root_.N.«right]bracket»\n"), ["N.«right]bracket_assoc»"])
        quoted = "namespace X\nopen N renaming «two words» → aliasName\nattribute [reassoc] aliasName\nend X\n"
        self.assertIn("?maybe:N.«two words_assoc»", self.names(quoted))
        alias = "namespace X\nopen N renaming original → «quoted alias»\nattribute [reassoc] «quoted alias»\nend X\n"
        self.assertIn("?maybe:N.original_assoc", self.names(alias))
        self.assertEqual(self.names("attribute\n  [reassoc] _root_.N.original\n"), ["N.original_assoc"])  # list on the next line
        self.assertEqual(self.names("open N renaming → broken\n"), ["?gen:open:root.N"])  # a rename it cannot read
        absolute = "namespace X\nopen _root_.N renaming original → localName\nattribute [reassoc] localName\nend X\n"
        self.assertIn("?maybe:N.original_assoc", self.names(absolute))
        self.assertNotIn("?maybe:X.N.original_assoc", self.names(absolute))  # `_root_.N` is N wherever it is opened
        self.assertIn("?maybe:«Two Words».original_assoc",
                      self.names("namespace X\nopen «Two Words»\nattribute [reassoc] original\nend X\n"))
        bracket = "attribute [reassoc] _root_.N.«bracket[»\ndef rootAfter := 1\n"
        self.assertEqual(self.names(bracket), ["N.«bracket[_assoc»", "rootAfter"])  # a bracket inside a quoted name
        self.assertEqual(self.names("attribute [reassoc,\n"), ["?gen:attribute:file"])  # open at the end
        wrapped = "namespace N\n#time def dup := 1\n#count_heartbeats in theorem h : True := trivial\nend N\n"
        self.assertEqual(self.names(wrapped), ["N.dup", "N.h"])  # the commands they wrap

    def test_a_second_command_on_one_line(self):
        self.assertEqual(self.names("namespace N\ndef a := 1 def b := 2\nend N\n"), ["N.a", "?gen:line:N.def"])
        plain = ("deriving instance Repr for Foo\nderiving noncomputable instance Repr for Foo\nclass inductive Bar | a\n"
                 "attribute [local instance 5] f\n")
        self.assertFalse([n for n in self.names(plain) if n.startswith("?")])  # one command each

    def test_private_fields_and_structures(self):
        text = ("namespace N\nstructure S where\n  x : Nat\n  private y : Nat\nprivate structure P where\n  mk' ::\n"
                "  a : Nat\nprivate structure Q extends S\nend N\n")
        self.assertEqual(self.names(text, local=True), ["N.S", "N.S.x", "?local:N.S.x", "?local:N.S.y", "N.S.mk",
                                                        "?local:N.P", "?local:N.P.mk'", "?local:N.P.a", "?local:N.Q",
                                                        "?local:N.Q.toS", "?local:N.Q.mk"])  # every field is a label too
        self.assertIn("?gen:structure:N.S", self.names("namespace N\nstructure S where x : Nat y : Bool\nend N\n"))  # two fields, one line
        self.assertIn("?gen:structure:N.S", self.names("namespace N\nstructure S where\n  (a : Nat) x : Nat\nend N\n"))  # mixed
        self.assertIn("N.S.«parent part»", self.names("namespace N\nstructure S extends «parent part» : P where\nend N\n"))
        self.assertIn("N.S.toParent", self.names("namespace N\nstructure S extends (Parent) where\nend N\n"))
        self.assertIn("?gen:structure:N.S", self.names("namespace N\nstructure S extends «Parent.Type» where\nend N\n"))
        named = self.names("namespace N\nstructure S extends parentPart : P, Q where\n  a : Nat\nend N\n", local=True)
        self.assertTrue({"N.S.parentPart", "?local:N.S.parentPart", "N.S.toQ"} <= set(named))  # its own name, else toQ
        self.assertNotIn("N.S.toparentPart", named)
        header = "namespace N\nprivate structure P extends S where\n  a : Nat\nend N\n"
        self.assertIn("?local:N.P.toS", self.names(header, local=True))  # `where` on the header line

    def test_scoped_to_a_namespace(self):
        text = ('namespace M\nscoped[N] notation "‖" x "‖" => x\nscoped[N] syntax (name := foo) "foo" : term\n'
                'theorem after : True := trivial\nscoped notation "z" => 1\nend M\n')
        self.assertEqual(self.names(text), ["?parser:N.«term‖_‖»", "N.foo", "M.after", "?parser:M.termZ"])
        split = ('namespace M\nscoped[N]\nnotation "quuxprobe" => 1\ntheorem after : True := trivial\n'
                 'scoped[N]\n@[simp]\ntheorem t2 : True := trivial\ntheorem back : True := trivial\nend M\n')
        self.assertEqual(self.names(split), ["?parser:N.termQuuxprobe", "M.after", "N.t2", "M.back"])  # for the next command
        self.assertEqual(self.names("namespace N\n@[reassoc] theorem «x.y» : True := trivial\nend N\n"),
                         ["N.«x.y»", "N.«x.y_assoc»"])  # the suffix goes inside the quoted component

    def test_namespace_name_on_the_next_line(self):
        self.assertEqual(self.names("namespace\n  Foo\ndef dup := 1\nend Foo\ndef top := 1\n"), ["Foo.dup", "top"])

    def test_namespaces_in_either_spelling(self):
        for text in ("namespace «N»\ndef a := 1\nend N\ndef dup := 1\n", "namespace N\ndef a := 1\nend «N»\ndef dup := 1\n"):
            self.assertEqual(self.names(text), ["N.a", "dup"])

    def test_raw_strings(self):
        text = 'namespace N\ndef payload := r#"x"\nnamespace Shadow\n"#\ndef dup := 1\ndef s := r"a\\"\ndef after := 2\nend N\n'
        self.assertEqual(self.names(text), ["N.payload", "N.dup", "N.s", "N.after"])

    def test_comment_markers_inside_literals(self):
        """A `--` or `/-` inside a guillemet name, a string (an interpolated one's terms included) or a char literal
        opens no comment, so no later declaration is hidden (ea688108's hole in comment strippers)."""
        cases = {
            "def «a--b» : Nat := 1\ndef after1 := 2\n": ["«a--b»", "after1"],
            "def «x/-y» : Nat := 1\ndef after2 := 2\n": ["«x/-y»", "after2"],
            "def n := `«a--b»\ndef after3 := 2\n": ["n", "after3"],
            'def s := s!"a {f "--"} b"\ndef after4 := 2\n': ["s", "after4"],
            "def q := s!\"q{'\"'}q\"\ndef after5 := 2\n": ["q", "after5"],
            "def c := '«'\ndef after6 := 2 -- »\n": ["c", "after6"],
            "def d := '\\\\'\ndef after7 := 2\n": ["d", "after7"],
            'def r := r#"a " -- b"#\ndef after8 := 2\n': ["r", "after8"],
        }
        for text, expected in cases.items():
            with self.subTest(text=text):
                self.assertEqual([n for n in self.names(text) if not n.startswith("?")], expected)

    def test_unterminated_literals_fail(self):
        """Where the code resumes after an unterminated literal or comment cannot be known: the check fails."""
        for text in ('def s := "abc\ndef later := 1\n', "def «abc : Nat := 1\ndef later := 1\n",
                     "def a := 1\n/- open\ndef later := 1\n", 'def r := r#"abc"\ndef later := 1\n',
                     'def s := s!"a {f x"\ndef later := 1\n'):
            with self.subTest(text=text):
                with self.assertRaises(preflight.Failure):
                    preflight.declarations(text)

    def test_placed_declarations(self):
        texts = {"o1": "namespace X\ndef moved := 1\ndef stays := 2\nend X\n",
                 "n1": "namespace X\ndef stays := 2\nend X\n",
                 "n2": "namespace X\ndef moved := 1\ndef fresh := 3\nend X\n"}
        changes = [("o1", "n1", "library/MathlibExt/A.lean"), (preflight.ZERO_OID, "n2", "library/MathlibExt/B.lean")]
        placed = preflight.placed_declarations(changes, texts)
        self.assertEqual({k: v for k, v in placed.items() if not k.startswith("?eqns:")},
                         {"X.moved": [("library/MathlibExt/B.lean", 2)], "X.fresh": [("library/MathlibExt/B.lean", 3)]})
        self.assertIn("?eqns:X.fresh", placed)  # its reserved equation names

    def test_backtest_6645_6650(self):
        """The two pull requests that blocked the queue on 23 November 2026 share four names."""
        fixture = load("projspace_6645_6650.json")
        first = {name for name, _ in preflight.declarations(fixture["6645"]["text"]) if not name.startswith("?eqns:")}
        second = {name for name, _ in preflight.declarations(fixture["6650"]["text"]) if not name.startswith("?eqns:")}
        self.assertIn("AlgebraicGeometry.ProjSpace.grad0Equiv", first)
        self.assertEqual(sorted(first & second), fixture["shared"])


# --------------------------------------------------------------------------------------------------


SELF_PATH = "scripts/landing/preflight.py"


class FakeResponse(io.BytesIO):
    def __init__(self, body: bytes, link: str = ""):
        super().__init__(body)
        self.headers = {"Link": link} if link else {}


class CheckCodeTests(unittest.TestCase):
    def test_code_and_data(self):
        for path in (".github/workflows/ci.yml", ".github/autoform-ref", ".github/actions/setup/action.yml",
                     "scripts/check.sh", "scripts/bump/pinned_bump.py", "scripts/checks/check_axioms.lean", "tools/verify.py",
                     "scripts/requirements-extra.txt", "requirements.txt", "pyproject.toml", "poetry.lock",
                     "scripts/bump/pinned_deps.json", "scripts/suite.json", "policies/a.json", "lean-toolchain",
                     "scripts/landing/fixtures/preflight/github_6650.json", "tools/lint", "v1/Atlas/targets.yaml",
                     "blueprint/records/Ledger.json", "config/checks.list", "Makefile",
                     "website/hooks/card_pages.py",
                     "blueprint/roadmap/run.sh", "scripts/card-moves.d/0002", "scripts/card-moves.d/limits.json",
                     "blueprint/links/rules.cfg", "blueprint/links/schema.json", "blueprint/links/_defaults.json",
                     "blueprint/atlas.json", "blueprint/priorities.json"):  # settings that scripts read
            self.assertTrue(preflight.is_check_code(path), path)  # unlisted, or code by its kind wherever it is
        self.assertTrue(preflight.is_check_code("scripts/taxonomy.json", "100755"))  # runs, whatever its name
        for path in ("blueprint/roadmap/.gitattributes", "blueprint/links/.gitignore"):
            self.assertTrue(preflight.is_check_code(path), path)  # git's own configuration, wherever it is
        self.assertTrue(preflight.is_check_code("lakefile.lean"))  # Lake's configuration, though written in Lean
        for mode in ("120000", "160000", "100755"):  # a link, a submodule, an executable: no regular file
            self.assertTrue(preflight.is_check_code("blueprint/links/x.jsonl", mode), mode)
        self.assertFalse(preflight.is_check_code("blueprint/links/x.jsonl", "100644"))  # a regular record
        # The wiki's folder after its move, graph/, holds the same records and settings, a file a row since the graph
        # data cutover, which retired the combined links files: one brought back is code.
        self.assertFalse(preflight.is_check_code("graph/links/ab/af_abababababababababababab.json", "100644"))
        self.assertTrue(preflight.is_check_code("graph/links/x.jsonl", "100644"))
        # Below the graph's folders of data files, a file is data only in its entity's shape (DATA_SHAPES): a row's in
        # the folder of its id's first two digits, a placement's named by a module, an entry's by a citation key.
        row = "af_ab0123456789abcdef012345"
        for path in (f"graph/links/ab/{row}.json", "graph/taxonomy/MathlibExt/Algebra/Foo.json",
                     "graph/taxonomy/PhyslibExt/A_1/b.json", "graph/references/Example.bib",
                     "graph/references/smith-2001_b.bib", "graph/taxonomy.json"):
            self.assertFalse(preflight.is_check_code(path, "100644"), path)
            for mode in ("100755", "120000", "160000"):  # no regular file: code, whatever its name
                self.assertTrue(preflight.is_check_code(path, mode), (path, mode))
        for path in ("graph/links/ab/unrelated.json", f"graph/links/cd/{row}.json",
                     f"graph/links/ab/{row.upper()}.json", f"graph/links/ab/{row[:-1]}.json",
                     f"graph/links/ab/{row}.json.orig", f"graph/links/ab/x/{row}.json", f"graph/links/{row}.json",
                     "graph/links/ab/notes.md", "graph/links/ab/X.lean",
                     "graph/taxonomy/Foo.json", "graph/taxonomy/MathlibExt/Foo-bar.json",
                     "graph/taxonomy/MathlibExt/Foo.md", "graph/taxonomy/MathlibExt/Foo.jsonl",
                     "graph/taxonomy/MathlibExt/.json", "graph/references/1x.bib", "graph/references/Example.txt",
                     "graph/references/sub/Example.bib", "graph/references/Ex ample.bib", "graph/references/README.md"):
            self.assertTrue(preflight.is_check_code(path, "100644"), path)
        for path in ("graph/links/schema.json", "graph/links/_defaults.json", "graph/atlas.json", "graph/roadmap/run.sh"):
            self.assertTrue(preflight.is_check_code(path), path)
        for path in ("graph/taxonomy.json", "graph/taxonomy/MathlibExt/Algebra/Foo.json", "scripts/mathgraph-map.jsonl",
                     "blueprint/links/Analysis.jsonl", "blueprint/roadmap/A/README.md",
                     "README.md", "docs/infra/version-bumps.md", "library/MathlibExt/X.lean", "docs/X.lean",
                     "scripts/card-moves.jsonl", "scripts/card-moves.d/0001.jsonl", "NOTICE", "LICENSE"):
            self.assertFalse(preflight.is_check_code(path), path)
        self.assertTrue(preflight.is_code_change("tools/lint", {"100755", "100644"}))  # a lost or gained bit
        self.assertFalse(preflight.is_code_change("graph/taxonomy.json", {"100644", "000000"}))
        self.assertTrue(preflight.is_check_code("scripts/taxonomy.json", "100644"))  # retired at the cutover
        self.assertTrue(preflight.is_code_change("Makefile", {"000000", "000000"}))  # gone on both sides: by name

    def test_what_the_data_guard_catches(self):
        d = "graph/links/ab"
        sel, p, limits = (f"{d}/af_ab{digit * 22}.json" for digit in "123")  # rows' own files, which are data
        blobs = {"one": '{"run": "x"}\r{"run": "y\u2028z\u0085w"}\r\n{"run": "v"}\n', "list": '{"limit": "normal.cfg"}', "plain": '["a.md"]',
                 "up": '{"p": "./scripts/../scripts/check.py"}', "package": '{"bin": "graph/sync.py"}',
                 "link": '{"use": "graph/policy"}'}
        records = {"scripts/card-moves.d/a.jsonl": ["100644", "blob", "one"], "graph/taxonomy.json": ["100644", "blob", "plain"],
                   sel: ["100644", "blob", "list"], f"{d}/normal.cfg": ["100644", "blob", "n"],
                   p: ["100644", "blob", "up"], "scripts/check.py": ["100644", "blob", "c"],
                   "a.md": ["100644", "blob", "m"], f"{d}/package.json": ["100644", "blob", "package"],
                   "graph/sync.py": ["100644", "blob", "s"], limits: ["100644", "blob", "link"],
                   "graph/policy": ["120000", "blob", "p"]}
        read = []
        reader = lambda oid: read.append(oid) or blobs[oid]  # noqa: E731
        self.assertEqual(data_naming_other_files(records, reader),
                         {sel: [f"{d}/normal.cfg"],  # beside the file that names it
                          limits: ["graph/policy"],  # a link under data is no data
                          p: ["scripts/check.py"]})  # however it is spelled; a manifest is code
        self.assertIn("one", read)  # the JSONL file, read as JSONL
        records["graph/taxonomy.json"] = ["100644", "blob", "one"]  # the same bytes as a JSON file
        read.clear()
        with self.assertRaises(ValueError):  # read again as what that file is: two documents are no JSON
            data_naming_other_files(records, reader)
        self.assertEqual(read.count("one"), 2)

    def test_the_graph_s_data_shapes_are_fragments_names(self):
        # DATA_SHAPES mirrors the names scripts/graph/fragments.py gives the files of a row, a placement and a
        # bibliography entry: a path below those folders is data exactly when fragments.py reads it as one.
        spec = importlib.util.spec_from_file_location("graph_fragments", HERE.parent / "graph" / "fragments.py")
        fragments = sys.modules[spec.name] = importlib.util.module_from_spec(spec)
        self.addCleanup(sys.modules.pop, spec.name, None)
        spec.loader.exec_module(fragments)
        row = "af_ab0123456789abcdef012345"
        names = [f"{row}.json", f"{row[:-1]}.json", f"{row.upper()}.json", f"{row}.json.orig", "unrelated.json",
                 "Example.bib", "x-1_y.bib", "_x.bib", "1x.bib", "A.json", "A_1.json", "a-b.json", ".json", "x.md"]
        folders = ["graph/links", "graph/links/ab", "graph/links/cd", "graph/links/ab/c", "graph/taxonomy",
                   "graph/taxonomy/MathlibExt", "graph/taxonomy/MathlibExt/Algebra", "graph/taxonomy/a-b",
                   "graph/references", "graph/references/x"]
        for path in (f"{folder}/{name}" for folder in folders for name in names):
            with self.subTest(path=path):
                read = (fragments.link_id(path) or fragments.placement_module(path) or fragments.reference_key(path))
                self.assertEqual(preflight.is_data(path), read is not None)

    def test_nothing_in_the_engine_is_data(self):
        # AutoformBot's engine is code, its Markdown prompts and its Lean probes included.
        for path in ("autoform/autoform_cli/work_loop/prompts/author.md", "autoform/autoform_cli/probes/x.lean",
                     "autoform/autoform_cli/work_loop/statement_facts.lean", "autoform/README.md",
                     "autoform/autoform_cli/graph.py"):
            with self.subTest(path=path):
                self.assertFalse(preflight.is_data(path))
        self.assertTrue(preflight.is_data("docs/graph/rules.md"))
        self.assertTrue(preflight.is_data("library/MathlibExt/Foo.lean"))

    def test_the_repositorys_data_is_data(self):
        """The files that change with nearly every merge on main are data, and the checkers that the
        required workflows run are code, at this repository's own HEAD."""
        root = Path(__file__).resolve().parents[2]
        found = subprocess.run(["git", "-C", str(root), "ls-tree", "-r", "-z", "HEAD"], capture_output=True, text=True)
        if found.returncode != 0 or not (root / ".github/workflows/ci.yml").exists():
            self.skipTest("not in a checkout of the repository")
        records = {r.split("\t", 1)[1]: r.split("\t", 1)[0].split() for r in found.stdout.split("\0") if "\t" in r}
        modes = {path: record[0] for path, record in records.items()}
        # The wiki's links, in its folder at HEAD: graph/ once it has moved there, blueprint/ before.
        links = "graph/links/" if any(path.startswith("graph/roadmap/") for path in records) else "blueprint/links/"
        churning = [entry for entry in preflight.DATA if entry.startswith(  # the records that churn, as DATA lists them
            ("graph/taxonomy/", links))]
        hot = [path for path, mode in modes.items() if mode == "100644" and not preflight.is_code_kind(path, mode)
               and any(preflight._layout(path.split("/"), entry.split("/")) for entry in churning)]  # (a shard
        # named package.json is a manifest by its name: code, which a change to it shows by needing a hand check)
        for layout in ("graph/taxonomy/", links):
            self.assertTrue([path for path in hot if path.startswith(layout)], layout)  # the repository keeps them so
        self.assertEqual([path for path in hot if preflight.is_check_code(path, modes[path])], [])
        reader = subprocess.Popen(["git", "-C", str(root), "cat-file", "--batch"], stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE)

        def read(oid: str) -> str:  # one blob at a time: the blobs HEAD records, not the working copy
            reader.stdin.write(f"{oid}\n".encode())
            reader.stdin.flush()
            size = int(reader.stdout.readline().split()[2])
            text = reader.stdout.read(size).decode()
            reader.stdout.read(1)
            return text
        self.assertIn("graph/taxonomy.json", [path for path in modes if preflight.is_data(path)])
        try:
            self.assertEqual(data_naming_other_files(records, read), {})  # data names no file but data (see DATA)
        finally:
            reader.stdin.close()
            reader.stdout.close()
            reader.wait()
        for checker in ("scripts/check.sh", "scripts/checks/check_axioms.lean", "scripts/bump/pinned_bump.py", SELF_PATH):
            if checker in modes:
                self.assertTrue(preflight.is_check_code(checker, modes[checker]), checker)


class GitHubReadTests(unittest.TestCase):
    @staticmethod
    def failed_checks(facts: dict) -> dict:
        return {c["name"]: c for c in preflight.evaluate(facts, NOW)["checks"] if not c["ok"]}

    def setUp(self):
        self.fixture = load("github_6650.json")
        self.head = self.fixture["pulls/6650"]["head"]["sha"]
        self.runs = self.fixture["check_runs"]["check_runs"]

    def test_commit_writers(self):
        commits = [{"sha": "a" * 40, "author": {"login": "Alice"}, "committer": {"login": "web-flow"}},
                   {"sha": "b" * 40, "author": None, "committer": {"login": "bob"}},
                   {"sha": "c" * 40, "author": {"login": "bob"}, "committer": None}]
        self.assertEqual(preflight.commit_writers(commits), {"writers": ["Alice", "bob", "web-flow"],
                                                             "unattributed": ["b" * 40, "c" * 40],
                                                             "listed_in_part": False, "listed_none": False})
        many = [{"sha": f"{n:040x}", "author": {"login": "a"}, "committer": {"login": "a"}}
                for n in range(preflight.LISTED_COMMITS)]
        self.assertTrue(preflight.commit_writers(many)["listed_in_part"])  # GitHub lists no more: maybe not all
        self.assertFalse(preflight.commit_writers(many[1:])["listed_in_part"])
        # No commit listed is never "nobody wrote it": a pull request has at least one.
        self.assertEqual(preflight.commit_writers([]), {"writers": [], "unattributed": [], "listed_in_part": False,
                                                        "listed_none": True})

    def test_co_authors_count_as_writers(self):
        # A Co-authored-by line names a writer: by the noreply address of a GitHub account, that account's login (with
        # or without its id, in any case); by any other address, no one preflight can name: the commit is unattributed.
        def commit(sha: str, *trailers: str) -> dict:
            return {"sha": sha * 40, "author": {"login": "alice"}, "committer": {"login": "alice"},
                    "commit": {"message": "Prove it\n\nThe proof.\n\n" + "\n".join(trailers) + "\n"}}

        commits = [commit("a", "Co-authored-by: Bob <123+bob-b@users.noreply.github.com>"),
                   commit("b", "co-authored-by:Carol <carol@Users.NoReply.GitHub.com>"),
                   commit("c", "Co-authored-by: Dan <dan@example.org>"),
                   commit("d", "Co-authored-by: Eve <eve@users.noreply.github.com.example.org>"),
                   commit("e", "Signed-off-by: Fay <fay@example.org>")]
        self.assertEqual(preflight.commit_writers(commits), {"writers": ["alice", "bob-b", "carol"],
                                                             "unattributed": ["c" * 40, "d" * 40],
                                                             "listed_in_part": False, "listed_none": False})
        # A co-author's approval is set aside, as an author's is.
        approval = {"id": 6, "user": {"login": "Bob-B"}, "state": "APPROVED", "commit_id": self.head,
                    "submitted_at": "2026-11-23T16:00:00Z", "author_association": "MEMBER"}
        summary = preflight.summarize_reviews([approval], self.head, "alice", ["bob-b"])
        self.assertEqual((summary["approvals"], [a["why"] for a in summary["set_aside"]]),
                         ([], ["Bob-B wrote one of its commits"]))

    def test_a_co_author_line_in_any_other_form_leaves_its_commit_unattributed(self):
        # A line that names a co-author, however it is spaced or ended, is read: one in any form but the noreply address
        # of a GitHub account names no one preflight can tell, so its commit is unattributed, never a co-author ignored.
        def commit(sha: str, message: str) -> dict:
            return {"sha": sha * 40, "author": {"login": "alice"}, "committer": {"login": "alice"},
                    "commit": {"message": message}}

        for sha, message in (("1", "Prove it\r\n\r\nCo-authored-by: Dan <dan@example.org>\r\n"),  # CRLF line ends
                             ("2", "Prove it\r\rCo-authored-by: Dan <dan@example.org>\r"),  # CR line ends
                             ("3", "Prove it\n\nCo-authored-by: Dan\n"),  # no address
                             ("4", "Prove it\n\n Co-authored-by: Dan <dan@example.org>\n"),  # a space before it
                             ("5", "Prove it\n\n\tco-authored-by:Dan <dan@example.org>\n"),  # a tab before it
                             ("6", "Prove it\n\nCo-authored-by\t: Dan <dan@example.org>\n"),  # a tab before the colon
                             ("7", "Prove it\n\nCo-authored-by Dan <dan@example.org>\n"),  # no colon
                             ("8", "Prove it\n\nCo-authored-by: Dan <>\n"),  # an empty address
                             ("9", "Prove it\n\nCo-authored-by: Dan dan@example.org\n"),  # no angle brackets
                             # Two co-authors on one line, the second by a noreply address.
                             ("a", "Prove it\n\nCo-authored-by: Dan <dan@example.org>, "
                                   "Bob <bob@users.noreply.github.com>"),
                             # A bot's noreply address, whose login is no person's.
                             ("b", "Prove it\n\nCo-authored-by: d <1+dependabot[bot]@users.noreply.github.com>\n")):
            with self.subTest(message=message):
                self.assertEqual(preflight.commit_writers([commit(sha, message)])["unattributed"], [sha * 40])
        # By the noreply address of a GitHub account, such a line names that account, however it is spaced or ended.
        for message in ("Prove it\r\n\r\nCo-authored-by: Bob <bob@users.noreply.github.com>\r\n",
                        "Prove it\n\n Co-authored-by: Bob <bob@users.noreply.github.com>\n",
                        "Prove it\n\nCO-AUTHORED-BY\t:\tBob\t< 123+bob@users.noreply.github.com >  \n"):
            with self.subTest(message=message):
                self.assertEqual(preflight.commit_writers([commit("c", message)]),
                                 {"writers": ["alice", "bob"], "unattributed": [], "listed_in_part": False,
                                  "listed_none": False})
        # A line that only mentions the trailer, or another key, names no co-author.
        for message in ("Read Co-authored-by: trailers too\n", "> Co-authored-by: Dan <dan@example.org>\n",
                        "Signed-off-by: Dan <dan@example.org>\n"):
            with self.subTest(message=message):
                self.assertEqual(preflight.commit_writers([commit("d", message)])["unattributed"], [])

    def test_change_requests_and_approvals(self):
        head = self.head
        # #6650's only review is github-actions[bot]'s approval, which counts for nothing.
        owners = {"library/MathlibExt/X.lean": ["someone", "other"]}  # who may approve the one path it changes
        self.assertEqual(preflight.summarize_reviews(self.fixture["reviews"], head, "author", (), owners),
                         {"change_requests": [], "approvals": [], "set_aside": [], "covered": 1,
                          "owners_of_all": ["other", "someone"]})
        human = {"id": 3, "user": {"login": "someone"}, "state": "CHANGES_REQUESTED", "commit_id": "abc",
                 "submitted_at": "2026-11-23T15:00:00Z", "body": "please fix", "author_association": "MEMBER"}
        commented = dict(human, id=4, state="COMMENTED", submitted_at="2026-11-23T18:00:00Z", body="a note")
        summary = preflight.summarize_reviews([human, commented], head)  # a comment does not replace it
        self.assertEqual([(r["login"], r["state"], r["commit"]) for r in summary["change_requests"]],
                         [("someone", "CHANGES_REQUESTED", "abc")])
        for state in ("APPROVED", "DISMISSED"):  # a later approval or dismissal by the same person does
            later = dict(human, id=5, state=state, commit_id=head, submitted_at="2026-11-23T16:00:00Z")
            self.assertEqual(preflight.summarize_reviews([later, human], head)["change_requests"], [])
        approval = dict(human, id=6, state="APPROVED", commit_id=head, submitted_at="2026-11-23T16:00:00Z")
        perms = {"someone": "write", "other": "write"}  # write access, as the collaborator permission reports it
        summary = preflight.summarize_reviews([approval], head, "author", (), owners, perms)
        self.assertEqual([(a["id"], a["login"], a["commit"]) for a in summary["approvals"]], [(6, "someone", head)])
        older = dict(approval, commit_id="0" * 40)  # of an older head only
        self.assertEqual(preflight.summarize_reviews([older], head, "author", (), owners, perms)["approvals"], [])
        self.assertEqual(preflight.summarize_reviews([approval], head, "Someone", (), owners, perms)["approvals"],
                         [])  # its author's
        # Write access is the repository permission, for a code owner too, whatever the review's association says: a
        # private member of the organization shows as CONTRIBUTOR.
        for association, permission, expected in (("CONTRIBUTOR", "write", [6]), ("NONE", "maintain", [6]),
                                                  ("MEMBER", "admin", [6]), ("MEMBER", "read", []),
                                                  ("OWNER", "triage", []), ("COLLABORATOR", "none", [])):
            with self.subTest(association=association, permission=permission):
                summary = preflight.summarize_reviews([dict(approval, author_association=association)], head,
                                                      "author", (), owners, {"Someone": permission})
                self.assertEqual([a["id"] for a in summary["approvals"]], expected)
                if not expected:
                    self.assertEqual([a["why"] for a in summary["set_aside"]],
                                     [f"someone has no write access to the repository ({permission})"])
        # A permission GitHub gave decides, CODEOWNERS and the association notwithstanding.
        summary = preflight.summarize_reviews([approval], head, "author", (), owners, {"someone": "read"}, ["someone"])
        self.assertEqual((summary["approvals"], [a["why"] for a in summary["set_aside"]]),
                         ([], ["someone has no write access to the repository (read)"]))
        # GitHub refused to say (403 under a token without push access, or 404): a login CODEOWNERS lists, else an
        # owner, member or collaborator by association, else set aside, saying why (no hand check).
        private = dict(approval, author_association="CONTRIBUTOR")  # a private member of the organization
        for association, listed, expected in (("CONTRIBUTOR", ["Someone"], [(6, "codeowners")]),
                                              ("MEMBER", [], [(6, "association")]),
                                              ("COLLABORATOR", ["other"], [(6, "association")]),
                                              ("CONTRIBUTOR", ["other"], []), ("NONE", [], []), (None, [], [])):
            with self.subTest(association=association, listed=listed):
                summary = preflight.summarize_reviews([dict(private, author_association=association)], head, "author",
                                                      (), owners, {"someone": None}, listed)
                self.assertEqual([(a["id"], a["write"]) for a in summary["approvals"]], expected)
                if not expected:
                    self.assertEqual([a["why"] for a in summary["set_aside"]], [
                        f"someone's permission on the repository could not be read ({preflight.PERMISSION_REFUSED}), "
                        f"and CODEOWNERS does not list someone, who is not an owner, member or collaborator "
                        f"({association or 'not said'})"])
                    self.assertNotIn("rate limit", summary["set_aside"][0]["why"])  # a rate limit fails the check
        for unread in (None, {}):  # a permission never asked: set aside
            summary = preflight.summarize_reviews([approval], head, "author", (), owners, unread, ["someone"])
            self.assertEqual((summary["approvals"], [a["why"] for a in summary["set_aside"]]),
                             ([], ["someone's permission on the repository was not read"]))
        summary = preflight.summarize_reviews([approval], head, "author", (), {"library/MathlibExt/X.lean": ["other"]}, perms)
        self.assertEqual((summary["approvals"], [a["why"] for a in summary["set_aside"]], summary["owners_of_all"]),
                         ([], ["someone is not a code owner of every changed path that CODEOWNERS covers"], ["other"]))
        summary = preflight.summarize_reviews([approval], head, "author", (), None, perms)  # code owners unread
        self.assertEqual((summary["approvals"], [a["why"] for a in summary["set_aside"]]),
                         ([], ["the changed paths' code owners were not read"]))
        # The writers of its commits are set aside (EXCLUDE_COMMIT_WRITERS), a separable rule.
        summary = preflight.summarize_reviews([approval], head, "author", ["Someone", "other"], owners, perms)
        self.assertEqual((summary["approvals"], [a["why"] for a in summary["set_aside"]]),
                         ([], ["someone wrote one of its commits"]))
        with mock.patch.object(preflight, "EXCLUDE_COMMIT_WRITERS", False):
            self.assertEqual([a["id"] for a in preflight.summarize_reviews(
                [approval], head, "author", ["Someone", "other"], owners, perms)["approvals"]], [6])
        self.assertEqual([a["id"] for a in preflight.summarize_reviews([approval], head, "author",
                                                                        ["other"], owners, perms)["approvals"]], [6])
        then = dict(human, id=7, submitted_at="2026-11-23T17:00:00Z")  # its reviewer then asks for changes
        self.assertEqual(preflight.summarize_reviews([approval, then], head, "author", (), owners, perms)["approvals"],
                         [])
        bot = dict(self.fixture["reviews"][0], commit_id=head, submitted_at="2026-11-23T17:00:00Z")
        bot_owner = {"library/MathlibExt/X.lean": [bot["user"]["login"]]}
        bot_perm = {bot["user"]["login"]: "admin"}
        self.assertEqual(preflight.summarize_reviews([bot], head, "author", (), bot_owner, bot_perm)["approvals"],
                         [])  # by a [bot]
        # Every workflow posts as github-actions[bot]: its approval clears no change request, a person's or its own,
        # and each of its change requests stands until it is dismissed.
        summary = preflight.summarize_reviews([human, bot], head, "author")
        self.assertEqual(([r["login"] for r in summary["change_requests"]], summary["approvals"]), (["someone"], []))
        request = dict(bot, id=8, state="CHANGES_REQUESTED", commit_id="abc", submitted_at="2026-11-23T16:30:00Z")
        again = dict(request, id=9, commit_id=head, submitted_at="2026-11-23T16:40:00Z")
        summary = preflight.summarize_reviews([request, again, bot], head)
        self.assertEqual([r["id"] for r in summary["change_requests"]], [8, 9])
        summary = preflight.summarize_reviews([dict(request, state="DISMISSED"), again, bot], head)
        self.assertEqual([r["id"] for r in summary["change_requests"]], [9])

    def test_an_approval_counts_from_a_code_owner_of_every_covered_changed_path(self):
        head = self.head

        def approval(login, number):
            return {"id": number, "user": {"login": login}, "state": "APPROVED", "commit_id": head,
                    "submitted_at": f"2026-11-23T16:0{number}:00Z", "author_association": "MEMBER"}

        def counted(reviews, owners):
            write = {r["user"]["login"]: "write" for r in reviews}
            summary = preflight.summarize_reviews(reviews, head, "author", (), owners, write)
            return [a["login"] for a in summary["approvals"]], summary["owners_of_all"]
        # An uncovered path asks nothing of the approver, and forces no one (no maintainer stands in for it).
        graph = {"graph/a.md": ["akiezun", "zibo-yang", "VivienCabannes"], "scripts/a.py": ["VivienCabannes", "akiezun"]}
        self.assertEqual(counted([approval("akiezun", 1), approval("zibo-yang", 2)], graph),
                         (["akiezun"], ["akiezun", "VivienCabannes"]))  # zibo-yang owns one path only
        # Two owners of one path each do not add up: one approval must come from an owner of both.
        split = {"library/MathlibExt/X.lean": ["reviewer"], "scripts/a.py": ["akiezun"]}
        self.assertEqual(counted([approval("reviewer", 1), approval("akiezun", 2)], split), ([], []))
        lean = {"library/MathlibExt/X.lean": [], "scripts/a.py": ["VivienCabannes", "akiezun"]}
        self.assertEqual(counted([approval("akiezun", 1)], lean), (["akiezun"], ["akiezun", "VivienCabannes"]))
        # With no covered path, an approval by someone with write access counts, and nobody else's; the association
        # is no guide (a private member of the organization shows as CONTRIBUTOR).
        only_lean = {"library/MathlibExt/X.lean": [], "library/MathlibExt/Y.lean": []}
        for association, permission, expected in (
                ("CONTRIBUTOR", "write", ["akiezun"]), ("NONE", "admin", ["akiezun"]),
                ("MEMBER", "maintain", ["akiezun"]), ("MEMBER", "read", []), ("COLLABORATOR", "triage", []),
                ("OWNER", None, ["akiezun"]), ("CONTRIBUTOR", None, [])):
            with self.subTest(association=association, permission=permission):
                summary = preflight.summarize_reviews([dict(approval("akiezun", 1), author_association=association)],
                                                      head, "author", (), only_lean, {"akiezun": permission})
                self.assertEqual(([a["login"] for a in summary["approvals"]], summary["covered"]), (expected, 0))
                if not expected:
                    self.assertEqual(summary["set_aside"][0]["why"],
                                     f"akiezun has no write access to the repository ({permission})" if permission
                                     else f"akiezun's permission on the repository could not be read "
                                     f"({preflight.PERMISSION_REFUSED}), and CODEOWNERS does not list akiezun, who is "
                                     "not an owner, member or collaborator (CONTRIBUTOR)")
        team = {"a.md": ["atlas/reviewers"]}  # a team's members are not read: no login owns it, the path stays covered
        self.assertEqual(counted([approval("atlas", 1)], team), ([], ["atlas/reviewers"]))
        self.assertEqual(preflight.summarize_reviews([approval("x", 1)], head, "author", (), {})["set_aside"][0]["why"],
                         "it lists no changed path")

    def test_codeowners_patterns(self):
        rules = preflight.codeowners_rules(
            "# a comment\n\n*.js @js-owner # an inline comment\n/build/logs/ @logs\napps/ @apps\ndocs/* @docs\n"
            "/apps/github\n**/logs @anylogs\n/scripts/ @s1 @s2\n/scripts/check.sh @s3\n/data/**/raw @raw\n"
            "/x? @x\n\\#hash @hash\n/team/ @atlas/reviewers mail@example.org\n")
        owners = lambda path: preflight.path_owners(rules, path)  # noqa: E731
        for path, expected in (("a.js", ("js-owner",)), ("src/a.js", ("js-owner",)),
                               ("build/logs/a.txt", ("anylogs",)), ("build/logs/deep/a", ("anylogs",)),
                               ("apps/a", ("apps",)), ("src/apps/a", ("apps",)),
                               ("apps/github/a", ()),  # a line without owners leaves it without one
                               ("docs/a.md", ("docs",)), ("docs/b/c.md", None), ("src/docs/a.md", None),
                               ("logs", ("anylogs",)), ("a/b/logs/c", ("anylogs",)),
                               ("scripts/x.py", ("s1", "s2")), ("scripts/check.sh", ("s3",)),
                               ("scripts/check.sh.bak", ("s1", "s2")), ("data/raw", ("raw",)),
                               ("data/a/b/raw/f", ("raw",)), ("xy", ("x",)), ("xyz", None), ("#hash", ("hash",)),
                               ("team/a", ("atlas/reviewers", "mail@example.org")), ("README.md", None),
                               ("Scripts/x.py", None)):  # paths compare with case
            with self.subTest(path=path):
                self.assertEqual(owners(path), expected)
        for line in ("!/a @x", "/a[bc] @x", "/a\\b @x", "/a @x y@", "/a @-x"):
            with self.subTest(line=line):
                with self.assertRaises(preflight.Failure):
                    preflight.codeowners_rules(line + "\n")

    def test_repository_permissions(self):
        # To confirm when CI runs again: in GitHub Actions the job's GITHUB_TOKEN (metadata read) reads these
        # permissions; a token without push access gets 403 and preflight falls back (summarize_reviews).
        answers = {"wa": {"permission": "write", "role_name": "write"},
                   "ma": {"permission": "write", "role_name": "maintain"},
                   "ad": {"permission": "admin", "role_name": "admin"},
                   "cu": {"permission": "write", "role_name": "lane-reviewer"},  # a custom role on write
                   "rd": {"permission": "read", "role_name": "read"},
                   "tr": {"permission": "read", "role_name": "triage"},
                   "no": {"permission": "none"}}
        gh = FakeGitHub({f"/repos/{REPO}/collaborators/{login}/permission": answer for login, answer in answers.items()})
        found = preflight.repository_permissions(gh, list(answers) + ["gone", "wa", "bad/login"])
        self.assertEqual(found, {"ad": "admin", "cu": "write", "gone": None,  # 404: refused; bad/login: never asked
                                 "ma": "maintain", "no": "none", "rd": "read", "tr": "triage", "wa": "write"})
        # An approval by a login preflight never asks about is set aside, whatever its association (no fallback).
        odd = {"id": 1, "user": {"login": "bad/login"}, "state": "APPROVED", "commit_id": "1" * 40,
               "submitted_at": "2026-11-23T16:00:00Z", "author_association": "MEMBER"}
        summary = preflight.summarize_reviews([odd], "1" * 40, "author", (), {"a.md": []},
                                              preflight.repository_permissions(FakeGitHub({}), ["bad/login"]))
        self.assertEqual((summary["approvals"], [a["why"] for a in summary["set_aside"]]),
                         ([], ["bad/login's permission on the repository was not read"]))
        self.assertEqual(gh.calls.count(f"/repos/{REPO}/collaborators/wa/permission"), 1)  # once per login
        self.assertNotIn(f"/repos/{REPO}/collaborators/bad/login/permission", gh.calls)

        class Refusing(FakeGitHub):
            def __init__(self, status, body="Must have push access to view repository collaborator permission."):
                super().__init__({})
                self.status, self.body = status, body

            def get(self, path):  # as GitHub.get's client words an HTTP error
                self.calls.append(path)
                raise preflight.Failure(f"GET {path}: HTTP {self.status} {self.body}")
        self.assertEqual(preflight.repository_permissions(Refusing(403), ["wa"]), {"wa": None})  # no push access
        self.assertEqual(preflight.repository_permissions(Refusing(404, "Not Found"), ["wa"]),
                         {"wa": None})  # a plain 404
        for status, body in ((403, "You have exceeded a secondary rate limit. Please wait a few minutes before you try "
                                   "again."),  # a secondary rate limit
                             (403, "API rate limit exceeded for user ID 1."),  # the primary rate limit
                             (403, "Must have push access to view repository collaborator permission. API rate limit "
                                   "exceeded."),  # a rate limit, whatever else it says
                             (403, "Resource not accessible by integration"),  # any other 403
                             (401, "Bad credentials"), (500, "Server Error"),
                             (502, "upstream answered: HTTP 403 Forbidden"),  # a body quoting a refusal
                             (500, "GET /x: HTTP 404 Not Found"), (429, "HTTP 403")):
            with self.subTest(status=status, body=body), self.assertRaises(preflight.Failure):
                preflight.repository_permissions(Refusing(status, body), ["wa"])  # any other error fails the check
        with self.assertRaises(preflight.Failure):  # an answer that names no permission
            preflight.repository_permissions(FakeGitHub({f"/repos/{REPO}/collaborators/em/permission": {}}), ["em"])

    def test_code_owners_of_the_changed_paths(self):
        main = "4" * 40
        files = [{"filename": "library/MathlibExt/A.lean", "status": "modified"},
                 {"filename": "scripts/new.py", "previous_filename": "Old/x.py", "status": "renamed"}]
        responses = {f"/repos/{REPO}/pulls/7/files": files,
                     f"/repos/{REPO}/contents/CODEOWNERS?ref={main}": content(CODEOWNERS)}
        gh = FakeGitHub(responses)
        owned = preflight.code_owners(gh, 7, main, 2)
        self.assertEqual(owned, {"file": "CODEOWNERS", "unowned": ["Old/x.py"], "listed_in_part": False,
                                 "owner_logins": ["akiezun", "other", "reviewer", "VivienCabannes"],
                                 "owners": {"library/MathlibExt/A.lean": ["reviewer", "other"],
                                            "Old/x.py": [],  # a rename's old path too, with no code owner
                                            "scripts/new.py": ["VivienCabannes", "akiezun"]}})
        self.assertEqual(gh.calls[:2], [f"/repos/{REPO}/contents/.github/CODEOWNERS?ref={main}",  # GitHub's order
                                        f"/repos/{REPO}/contents/CODEOWNERS?ref={main}"])
        self.assertTrue(preflight.code_owners(FakeGitHub(responses), 7, main, 3)["listed_in_part"])  # one unlisted
        none = preflight.code_owners(FakeGitHub({f"/repos/{REPO}/pulls/7/files": files}), 7, main, 2)
        self.assertEqual(none["owner_logins"], [])
        self.assertEqual((none["file"], sorted(none["unowned"])), (None, ["Old/x.py", "library/MathlibExt/A.lean",
                                                                          "scripts/new.py"]))
        self.assertEqual(set(map(tuple, none["owners"].values())), {()})  # no file: no path has a code owner
        broken = dict(responses)
        broken[f"/repos/{REPO}/contents/CODEOWNERS?ref={main}"] = {"type": "dir"}
        with self.assertRaises(preflight.Failure):
            preflight.code_owners(FakeGitHub(broken), 7, main, 2)

        class NoRef(FakeGitHub):  # a 404 that is not a missing file: the check fails, no file is skipped
            def get(self, path):
                if "/contents/" in path:
                    self.calls.append(path)
                    raise preflight.Failure(f"GET {path}: HTTP 404 No commit found for the ref {main}")
                return super().get(path)
        with self.assertRaises(preflight.Failure):
            preflight.code_owners(NoRef(responses), 7, main, 2)

    def test_merge_task_is_read_live_against_mains_files(self):
        """The merge task, the token's login and main's areas, read at the main the queue was read against, never at a
        branch; the live merge tasks from one search per onboarded author, each confirmed by reads of its own."""
        main = "4" * 40
        owners = {"author", "other", "reviewer", "outsider"}  # outsider is named, but has read access alone

        def pull(login, opened, branch, state="open"):
            return {"state": state, "user": {"login": login}, "created_at": opened, "head": {"ref": branch}}
        responses = task_github({"author": [7100], "other": [7050],
                                 "reviewer": [7060, 7070, 7080, 7090, 7095, 7200, 7300]})
        responses.update({
            f"/repos/{REPO}/pulls/7050": pull("other", "2026-11-23T16:00:00Z", "merge/docs+graph/x"),  # holds graph
            f"/repos/{REPO}/pulls/7060": pull("outsider", "2026-11-23T16:00:00Z", "merge/lean/x"),  # no write access
            f"/repos/{REPO}/pulls/7070": pull("reviewer", "2026-11-23T16:00:00Z", "merge-fix/lean"),  # no areas named
            f"/repos/{REPO}/pulls/7080": pull("reviewer", "2026-11-22T17:00:00Z", "merge/lean/x"),  # lapsed
            f"/repos/{REPO}/pulls/7090": pull("reviewer", "2026-11-23T16:00:00Z", "merge/lean/x", "closed"),
            f"/repos/{REPO}/pulls/7095": pull("reviewer", "2026-11-23T16:00:00Z", "merge/lean/x"),  # closed once
            f"/repos/{REPO}/pulls/7200": pull("reviewer", "2026-11-23T17:30:00Z", "merge/lean/x"),  # later
            f"/repos/{REPO}/pulls/7300": pull("reviewer", "2026-11-23T16:00:00Z", "merge/docs/x"),  # disjoint
            # Whose history cannot be read: only a possible earlier holder's must be.
            "closures": {7095: 2, 7070: None, 7080: None, 7090: None, 7200: None, 7300: None, 7060: None}})
        gh = FakeGitHub(responses)
        task = preflight.merge_task(gh, 7100, main, NOW, owners)
        self.assertEqual({k: v for k, v in task.items() if k != "entries"}, {
            "number": 7100, "state": "open", "reopened": False, "writes": True, "author": "author",
            "created": "2026-11-23T17:00:00Z", "branch": "merge/lean+graph/adam", "areas": ["lean", "graph"],
            "caller": "author", "onboarded": True, "indexed": True, "search_complete": True,
            "earlier": [{"number": 7050, "author": "other", "areas": ["graph"]}]})
        self.assertEqual(task["entries"], preflight.merge_areas.load(MERGE_AREAS))
        self.assertIn(f"/repos/{REPO}/contents/.github/merge-areas.json?ref={main}", gh.calls)  # main's copy
        self.assertEqual(gh.queries.count("search"), 1)  # one request for every author's search
        self.assertEqual(gh.queries.count("closures"), 3)  # its own, #7050's and #7095's: those that could block
        # Ties go to the lower number.
        responses[f"/repos/{REPO}/pulls/7050"]["created_at"] = "2026-11-23T17:00:00Z"
        self.assertEqual([e["number"] for e in preflight.merge_task(FakeGitHub(responses), 7100, main, NOW,
                                                                     owners)["earlier"]], [7050])
        responses[f"/repos/{REPO}/pulls/7050"]["created_at"] = "2026-11-23T16:00:00Z"
        # An author with more than a page of pull requests from merge branches saturates the search; one who is not
        # onboarded is never searched, so cannot.
        saturated = copy.deepcopy(responses)
        saturated["merge search"]["other"] = {"count": 101, "numbers": [7050]}
        task = preflight.merge_task(FakeGitHub(saturated), 7100, main, NOW, owners)
        self.assertFalse(task["search_complete"])
        self.assertIn("saturated", preflight.task_problem(task, NOW)[0])
        # A merge task the search does not list yet is not indexed; one closed once holds nothing, even reopened; one
        # whose author lacks write access holds nothing either.
        unlisted = copy.deepcopy(responses)
        unlisted["merge search"]["author"] = []
        self.assertIn("does not list #7100 yet", preflight.task_problem(
            preflight.merge_task(FakeGitHub(unlisted), 7100, main, NOW, owners), NOW)[0])
        reopened = copy.deepcopy(responses)
        reopened["closures"][7100] = 2
        self.assertIn("closed once", preflight.task_problem(
            preflight.merge_task(FakeGitHub(reopened), 7100, main, NOW, owners), NOW)[0])
        reader = copy.deepcopy(responses)
        reader[f"/repos/{REPO}/collaborators/author/permission"] = {"role_name": "read"}
        self.assertIn("with write access", preflight.task_problem(
            preflight.merge_task(FakeGitHub(reader), 7100, main, NOW, owners), NOW)[0])
        # A holder's write access is never taken on trust: when GitHub will not say (a 404 here), for the merge task or
        # a possible earlier holder, admission is refused.
        for login in ("author", "other"):
            unknown = copy.deepcopy(responses)
            del unknown[f"/repos/{REPO}/collaborators/{login}/permission"]
            with self.subTest(login=login), self.assertRaisesRegex(preflight.Failure, f"whether {login}, who may hold"):
                preflight.merge_task(FakeGitHub(unknown), 7100, main, NOW, owners)
        # Main without the file, or with one that is no list of merge areas, stops the run, as does an unread hit, or
        # the unread history of its own or of a possible earlier holder.
        broken_files = (None, '{"schema": "atlas-merge-areas/v1", "areas": {"lean": ["A/"], "lean": ["B/"]}}')
        for broken in broken_files:
            bad = dict(responses)
            del bad[f"/repos/{REPO}/contents/.github/merge-areas.json?ref=MAIN"]
            if broken:
                bad[f"/repos/{REPO}/contents/.github/merge-areas.json?ref=MAIN"] = content(broken)
            with self.assertRaises(preflight.Failure):
                preflight.merge_task(FakeGitHub(bad), 7100, main, NOW, owners)
        unread = dict(responses)
        del unread[f"/repos/{REPO}/pulls/7200"]
        for number in (7100, 7050):
            closures = copy.deepcopy(responses)
            closures["closures"][number] = None
            for bad in (unread, closures):
                with self.subTest(number=number), self.assertRaises(preflight.Failure):
                    preflight.merge_task(FakeGitHub(bad), 7100, main, NOW, owners)

    def test_required_checks_from_the_rules(self):
        extra = {"type": "required_status_checks", "parameters": {"required_status_checks": [
            {"context": "build", "integration_id": 15368}, {"context": "build", "integration_id": 99}]}}
        gh = FakeGitHub({f"/repos/{REPO}/rules/branches/main": self.fixture["rules"] + [extra]})
        required = preflight.get_required(gh, "main")
        self.assertEqual([c["context"] for c in required], list(REQUIRED) + ["build"])
        self.assertEqual(required[-1]["integration_id"], 99)
        required = required[:-1]
        with self.assertRaises(preflight.Failure):  # rules that cannot be read stop the run
            preflight.get_required(FakeGitHub({}), "main")
        for bad in ({"context": ""}, {"context": 5}, {"integration_id": 15368}, {"context": "x", "integration_id": "1"},
                    {"context": "x", "integration_id": True}, {"context": "x", "integration_id": 0}, "x"):
            rules = [{"type": "required_status_checks", "parameters": {"required_status_checks": [bad]}}]
            with self.subTest(bad=bad), self.assertRaises(preflight.Failure):  # nor do rules read wrong pass
                preflight.get_required(FakeGitHub({f"/repos/{REPO}/rules/branches/main": rules}), "main")
        guard = {"type": "required_status_checks", "parameters": {"required_status_checks": [
            {"context": "guard", "integration_id": 15368}]}}
        for bad in ({"type": "required_status_checks"}, {"type": "required_status_checks", "parameters": []},
                    {"type": "required_status_checks", "parameters": {"required_status_checks": None}},
                    {"type": "required_status_checks", "parameters": {"required_status_checks": {}}}, "a rule",
                    *[dict({"parameters": {"required_status_checks": [{"context": "build", "integration_id": 15368}]}},
                           **kind) for kind in ({}, {"type": None}, {"type": ""}, {"type": "  "}, {"type": 7})]):
            with self.subTest(bad=bad), self.assertRaises(preflight.Failure):  # a sound rule beside it masks nothing
                preflight.get_required(FakeGitHub({f"/repos/{REPO}/rules/branches/main": [guard, bad]}), "main")
        cache = preflight.Cache()  # and nothing partial is kept for the next run
        with self.assertRaises(preflight.Failure):
            preflight.get_required(FakeGitHub({f"/repos/{REPO}/rules/branches/main": [guard, {"type": None}]}), "main",
                                   cache)
        self.assertIsNone(cache.get(f"rules:{REPO}:main"))
        other = {"type": "pull_request", "parameters": {"required_approving_review_count": 1}}  # another kind: skipped
        self.assertEqual(preflight.get_required(FakeGitHub({f"/repos/{REPO}/rules/branches/main": [other, guard]}),
                                                "main"), [{"context": "guard", "integration_id": 15368}])
        summary = preflight.summarize_checks(self.runs, required)
        self.assertEqual({c["conclusion"] for c in summary["required"]}, {"success"})
        self.assertEqual(summary["advisory_failed"], [])

    def test_a_failed_advisory_check_warns_whatever_its_name(self):
        """No check name is set aside: failed runs named codex or codex-verdict, as Codex review's were before it was
        retired (#6650's head carries some), warn as any failed advisory check does. A check that main's rules require
        is read as required, whatever its name."""
        required = preflight.get_required(FakeGitHub({f"/repos/{REPO}/rules/branches/main": self.fixture["rules"]}),
                                          "main")
        runs = copy.deepcopy(self.runs)
        named = [r for r in runs if r["name"] in ("codex", "codex-verdict")]
        self.assertEqual({r["name"] for r in named}, {"codex", "codex-verdict"})
        for run, conclusion in zip(named, itertools.cycle(("failure", "timed_out"))):
            run.update(status="completed", conclusion=conclusion)
        summary = preflight.summarize_checks(runs, required)
        self.assertEqual(summary["advisory_failed"], ["codex", "codex-verdict"])
        self.assertEqual([c["name"] for c in summary["required"]], list(REQUIRED))  # every check the rules require
        summary = preflight.summarize_checks(runs, required + [{"context": "codex", "integration_id": 15368}])
        self.assertEqual(summary["required"][-1]["conclusion"], "failure")

    def test_job_names_of_a_workflow(self):
        text = ("name: CI\non:\n  pull_request:\njobs:\n  preflight:\n    runs-on: x\n    name: repository integrity\n"
                "    steps:\n      - name: not a job\n  build:  # no name: its id\n    runs-on: x\n"
                "  matrix:\n    name: \"test ${{ matrix.os }}\"\n  quoted:\n    name: 'check the graph'\n")
        self.assertEqual(preflight._job_names(text), ["repository integrity", "build", "check the graph"])
        odd = ('jobs:\n  guard:\n    "name": verify inputs\n  flow: {name: x}\n  merged:\n    <<: *defaults\n'
               '  block:\n    name: >-\n      folded\n  plain:\n    runs-on: x  # c\n  hashed:\n    name: "a # b"\n')
        self.assertEqual(preflight._job_names(odd), ["verify inputs", "plain", "a # b"])  # the rest stay unknown

    def test_required_checks_come_from_mains_workflow(self):
        actions = {"id": preflight.ACTIONS_APP_ID}
        genuine = {"id": 10, "name": "guard", "app": actions, "status": "completed", "conclusion": "failure",
                   "details_url": f"https://github.com/{REPO}/actions/runs/1/job/10"}
        added = dict(genuine, id=20, conclusion="success", details_url=f"https://github.com/{REPO}/actions/runs/2/job/20")
        associated = [{"number": 6650, "base": {"ref": "main"}}]
        gh = FakeGitHub({f"/repos/{REPO}/actions/runs/1": {"event": "pull_request", "pull_requests": associated,
                                                         "path": ".github/workflows/bump-guard.yml"},
                         f"/repos/{REPO}/actions/runs/2": {"event": "pull_request", "pull_requests": associated,
                                                         "path": ".github/workflows/added-by-the-pr.yml"}})
        required = [{"context": "guard", "integration_id": preflight.ACTIONS_APP_ID}]
        workflows = {"guard": {".github/workflows/bump-guard.yml"}}
        provenance = preflight.Provenance(gh, 6650, "main", workflows=workflows)
        summary = preflight.summarize_checks([genuine, added], required, [], provenance)["required"][0]
        self.assertEqual(summary["conclusion"], "failure")  # the newer same-name job of another workflow is skipped
        pathless = dict(genuine, id=30, conclusion="failure", details_url=f"https://github.com/{REPO}/actions/runs/3/job/30")
        older = dict(genuine, id=5, conclusion="success")
        gh.responses[f"/repos/{REPO}/actions/runs/3"] = {"event": "pull_request", "pull_requests": associated}
        fresh = preflight.Provenance(gh, 6650, "main", workflows=workflows)
        self.assertEqual(preflight.summarize_checks([older, pathless], required, [], fresh)["required"][0]["provenance"],
                         "unknown")  # a newer run that names no workflow is not skipped for an older success
        gh.responses[f"/repos/{REPO}/actions/runs/3"]["path"] = ".github/workflows/folded.yml"  # a job it could not read
        partly = preflight.Provenance(gh, 6650, "main", workflows=workflows, unreadable={".github/workflows/folded.yml"})
        self.assertEqual(preflight.summarize_checks([older, pathless], required, [], partly)["required"][0]["provenance"],
                         "unknown")  # not foreign: that file may define guard
        self.assertEqual(preflight._read_jobs("jobs:\n  a:\n    name: guard\n  b:\n    name: >-\n      guard\n"),
                         (["guard"], False))
        gh.responses[f"/repos/{REPO}/actions/runs/1"]["pull_requests"] = associated + [{"number": 7001, "base": {"ref": "main"}}]
        shared = preflight.Provenance(gh, 6650, "main", workflows=workflows)
        self.assertEqual(shared.whose(genuine), "unknown")  # another pull request with the same head may have run it
        gh.responses[f"/repos/{REPO}/actions/runs/1"]["pull_requests"] = associated
        undefined = preflight.Provenance(gh, 6650, "main", workflows={})
        self.assertEqual(preflight.summarize_checks([genuine, added], required, [], undefined)["required"][0]["provenance"],
                         "unknown")  # no workflow on main defines it

    def test_every_required_check_counts_by_its_latest_run(self):
        """A pull request's checks as GitHub shows them, after the in-progress list's blocked rows: every check main's
        rules require counts by its latest run at the head. A skipped run passes, as the three that CI skips on pull
        requests show; a failed, timed-out, cancelled or stale one does not, nor does none at all."""
        actions = {"id": preflight.ACTIONS_APP_ID}
        required = [{"context": name, "integration_id": preflight.ACTIONS_APP_ID}
                    for name in ("repository integrity", "build", "check the graph", "guard")]

        def runs(conclusions: dict | None = None) -> list[dict]:
            """The runs at the head: the three skipped and guard passed, but for each check `conclusions` names, whose
            runs end as it gives, oldest first."""
            listed = {c["context"]: ("skipped",) for c in required[:3]} | {"guard": ("success",)} | (conclusions or {})
            return [{"id": 10 * n + i, "name": name, "app": actions, "status": "completed", "conclusion": conclusion,
                     "details_url": f"https://github.com/{REPO}/actions/runs/{10 * n + i}/job/{10 * n + i}"}
                    for n, (name, ends) in enumerate(listed.items(), 1) for i, conclusion in enumerate(ends)]
        for conclusions, verdict, said in (
                ({}, "READY", "guard passed; repository integrity, build, check the graph skipped"),
                ({"build": ("cancelled",)}, "NOT READY", "failed on 1111111111: build (cancelled)"),
                ({"build": ("timed_out",)}, "NOT READY", "failed on 1111111111: build (timed_out)"),
                ({"check the graph": ("failure",)}, "NOT READY", "failed on 1111111111: check the graph (failure)"),
                ({"repository integrity": ("stale",)}, "NOT READY", "failed on 1111111111: repository integrity (stale)"),
                ({"repository integrity": ("startup_failure",)}, "NOT READY", "repository integrity (startup_failure)"),
                ({"guard": ("cancelled",)}, "NOT READY", "failed on 1111111111: guard (cancelled)"),
                ({"build": ("neutral",)}, "READY", "build, guard passed"),  # as GitHub counts it
                ({"build": ("failure", "skipped")}, "READY", "build, check the graph"),  # a newer skip passes over
                ({"build": ("skipped", "failure")}, "NOT READY", "build (failure)"),  # a newer failure blocks
                ({"guard": ("failure", "success")}, "READY", "guard passed"),
                ({"check the graph": ()}, "NOT READY", "not finished on 1111111111: check the graph (not reported)"),
                ({"guard": ()}, "NOT READY", "not finished on 1111111111: guard (not reported)")):
            with self.subTest(conclusions=conclusions):
                checks = preflight.summarize_checks(runs(conclusions), required)
                self.assertEqual([c["name"] for c in checks["required"]], [c["context"] for c in required])
                self.assertEqual(checks["advisory_failed"], [])
                result = preflight.evaluate(ready_facts(checks=checks), NOW)
                self.assertEqual(result["verdict"], verdict)
                self.assertIn(said, next(c for c in result["checks"] if c["name"] == "required checks")["detail"])
        # A rule that pins guard to another app conflicts: refused, whatever that app reports.
        pinned = preflight.summarize_checks(runs() + [{"id": 31, "name": "guard", "app": {"id": 99},
                                                       "status": "completed", "conclusion": "success"}],
                                            [{"context": "guard", "integration_id": 99}])
        failed = self.failed_checks(ready_facts(checks=pinned))
        self.assertEqual(list(failed), ["required checks"])
        self.assertIn("main's rules pin guard to app 99, not GitHub Actions", failed["required checks"]["detail"])
        # A rule that pins no app still takes GitHub Actions' guard alone: another app's successful check named guard
        # is no run of it.
        unpinned = [{"context": "guard", "integration_id": None}]
        other_app = [{"id": 30, "name": "guard", "app": {"id": 99}, "status": "completed", "conclusion": "success"}]
        checks = preflight.summarize_checks(other_app, unpinned)
        self.assertEqual(checks["required"], [{"name": "guard", "status": None, "conclusion": None, "url": None}])
        failed = self.failed_checks(ready_facts(checks=checks))
        self.assertIn("guard (not reported)", failed["required checks"]["detail"])
        # A missing rule is no missing run: rules without guard vouch for nothing. And a success must come from a
        # workflow run of this pull request, not a commit status.
        unruled = preflight.summarize_checks(runs(), required[:3])
        status = preflight.summarize_checks(runs({"guard": ()}), [{"context": "guard", "integration_id": None}],
                                            [{"context": "guard", "state": "success"}])  # a commit status: no run
        unnamed = preflight.summarize_checks([dict(runs()[-1], details_url="")], required[3:])
        for checks, said in ((unruled, "main's rules require no `guard` check"), (status, "guard (not reported)"),
                             (unnamed, "guard's success on 1111111111 names no workflow run of this pull request")):
            with self.subTest(said=said):
                failed = self.failed_checks(ready_facts(checks=checks))
                self.assertEqual(list(failed), ["required checks"])
                self.assertIn(said, failed["required checks"]["detail"])

    def test_required_checks_from_this_pull_requests_runs(self):
        actions = {"id": preflight.ACTIONS_APP_ID}
        own = {"id": 10, "name": "guard", "app": actions, "status": "completed", "conclusion": "failure",
               "details_url": f"https://github.com/{REPO}/actions/runs/1/job/10"}
        other = dict(own, id=20, conclusion="success", details_url=f"https://github.com/{REPO}/actions/runs/2/job/20")
        gh = FakeGitHub({f"/repos/{REPO}/actions/runs/1": {"event": "pull_request", "pull_requests": [
                             {"number": 6650, "base": {"ref": "main"}}]},
                         f"/repos/{REPO}/actions/runs/2": {"event": "pull_request", "pull_requests": [
                             {"number": 7001, "base": {"ref": "release"}}]}})
        required = [{"context": "guard", "integration_id": preflight.ACTIONS_APP_ID}]
        provenance = preflight.Provenance(gh, 6650, "main")
        self.assertEqual(preflight.summarize_checks([own, other], required, [], provenance)["required"][0]
                         ["conclusion"], "failure")  # #7001's later success on the same commit does not count
        self.assertEqual(preflight.summarize_checks([own, other], required, [])["required"][0]["conclusion"], "success")
        # A newer run that cannot be tied to this pull request leaves the check unknown, not the older result.
        unread = dict(own, id=30, conclusion="failure", details_url=f"https://github.com/{REPO}/actions/runs/3/job/30")
        own_success = dict(own, conclusion="success")
        untied = preflight.summarize_checks([own_success, unread], required, [], provenance)["required"][0]
        self.assertEqual((untied["provenance"], untied["conclusion"]), ("unknown", "failure"))  # its failure still shows
        gh.responses[f"/repos/{REPO}/actions/runs/4"] = {"event": "pull_request", "pull_requests": []}
        unlisted = dict(own, id=40, conclusion="success", details_url=f"https://github.com/{REPO}/actions/runs/4/job/40")
        self.assertEqual(preflight.summarize_checks([own, unlisted], required, [], provenance)["required"][0]
                         ["provenance"], "unknown")
        # A fork's run names no pull request, and one fork branch can back pull requests to two bases: without the
        # pull request's head and fork, which tie a fork's runs to it (test_a_forks_runs_are_its_own_by_head_and_fork),
        # it is unknown.
        gh.responses[f"/repos/{REPO}/actions/runs/4"].update(head_repository={"full_name": "someone/fork"},
                                                             head_branch="topic")
        for number, base in ((6650, "main"), (7001, "release")):
            fork = preflight.Provenance(gh, number, base)
            self.assertEqual(preflight.summarize_checks([own, unlisted], required, [], fork)["required"][0]
                             ["provenance"], "unknown")
        unknown = {"name": "lint", "status": "unknown", "conclusion": None, "url": None}  # one pull requests run
        guard = {"name": "guard", "status": "completed", "conclusion": "failure", "url": None}
        ok = dict(guard, conclusion="success", run=1)
        failed = preflight.evaluate(ready_facts(checks={"required": [unknown, ok], "advisory_failed": []}), NOW)
        self.assertIn("cannot be tied to this pull request", failed["checks"][2]["detail"])
        self.assertIn("re-run those checks", failed["checks"][2]["next"])
        failed = preflight.evaluate(ready_facts(fork=True, checks={"required": [unknown, ok], "advisory_failed": []}),
                                    NOW)
        self.assertTrue(failed["next"].startswith("only hand checks remain"))  # nothing else is wrong
        self.assertIn("its required checks, on its page", failed["next"])
        pending = {"name": "guard", "status": "in_progress", "conclusion": None, "url": None}
        mixed = ready_facts(fork=True, checks={"required": [unknown, pending], "advisory_failed": []},
                            duplicates={"names": 2, "found": [], "unpredictable": ["@[simps] on F.e"]})
        result = preflight.evaluate(mixed, NOW)
        self.assertIn("not finished on 1111111111: guard", result["checks"][2]["detail"])
        self.assertTrue(result["next"].startswith("wait for the required checks"))  # not the merge box yet
        both = preflight.evaluate(ready_facts(checks={"required": [unknown, guard], "advisory_failed": []}), NOW)
        self.assertIn("failed on 1111111111: guard (failure)", both["checks"][2]["detail"])
        self.assertIn("lint on 1111111111 cannot be tied", both["checks"][2]["detail"])
        self.assertIn("read the failing step", both["checks"][2]["next"])  # the known failure comes first

    def test_latest_run_from_the_required_app(self):
        runs = copy.deepcopy(self.runs)
        lint = dict(next(r for r in runs if r["name"] == "build"), name="lint")  # one that pull requests run
        runs.append(lint)
        runs.append(dict(lint, id=lint["id"] + 1, started_at=None, status="queued", conclusion=None))
        runs.append(dict(lint, id=lint["id"] + 2, name="graph sync", conclusion="failure"))
        guard = next(r for r in runs if r["name"] == "guard")
        runs.remove(guard)
        required = [{"context": "lint", "integration_id": 15368}, {"context": "guard", "integration_id": 15368},
                    {"context": "legacy", "integration_id": None}, {"context": "build", "integration_id": 15368}]
        statuses = [{"context": "guard", "state": "success"}, {"context": "legacy", "state": "success"}]
        summary = {c["name"]: c for c in preflight.summarize_checks(runs, required, statuses)["required"]}
        self.assertEqual(summary["build"]["conclusion"], "success")  # every check that main's rules require counts
        self.assertEqual(summary["lint"]["status"], "queued")  # the newer attempt, not the older success
        self.assertIsNone(summary["guard"]["status"])  # a status cannot stand in for a GitHub Actions check
        self.assertEqual(summary["legacy"]["conclusion"], "success")
        self.assertIn("graph sync", preflight.summarize_checks(runs, required, statuses)["advisory_failed"])

    def test_a_commit_status_holds_a_check_back_but_never_passes_a_pinned_one(self):
        """A commit status names no app: one of a required check's name can fail it or keep it unfinished, whatever
        app the rule names, but it passes, or stands in for a missing run, only a check whose rule names none; and only
        its success passes (made-up runs and statuses)."""
        actions = {"id": preflight.ACTIONS_APP_ID}
        required = [{"context": name, "integration_id": preflight.ACTIONS_APP_ID} for name in ("build", "guard")]
        runs = [{"id": n, "name": name, "app": actions, "status": "completed", "conclusion": conclusion,
                 "details_url": f"https://github.com/{REPO}/actions/runs/{n}/job/{n}"}
                for n, (name, conclusion) in enumerate((("build", "skipped"), ("guard", "success")), 1)]
        for state, verdict, said in (("failure", "NOT READY", "failed on 1111111111: build (failure)"),
                                     ("error", "NOT READY", "failed on 1111111111: build (error)"),
                                     ("pending", "NOT READY", "not finished on 1111111111: build"),
                                     ("success", "READY", "guard passed; build skipped")):
            with self.subTest(state=state):
                checks = preflight.summarize_checks(runs, required, [{"context": "build", "state": state}])
                result = preflight.evaluate(ready_facts(checks=checks), NOW)
                self.assertEqual(result["verdict"], verdict)
                self.assertIn(said, next(c for c in result["checks"] if c["name"] == "required checks")["detail"])
        # With no run of the pinned app, a failing status fails the check, and a pending one leaves it unreported.
        for state, outcome in (("failure", ("completed", "failure")), ("pending", (None, None))):
            with self.subTest(state=state):
                build = preflight.summarize_checks(runs[1:], required, [{"context": "build", "state": state}])
                self.assertEqual((build["required"][0]["status"], build["required"][0]["conclusion"]), outcome)
        unpinned = [{"context": "legacy", "integration_id": None}]
        for state, conclusion in (("success", "success"), ("skipped", "unknown"), ("neutral", "unknown")):
            with self.subTest(state=state):  # a status is never skipped or neutral
                self.assertEqual(preflight.summarize_checks([], unpinned, [{"context": "legacy", "state": state}])
                                 ["required"][0]["conclusion"], conclusion)
        other = [dict(runs[0], app={"id": 99}, conclusion="success")]  # app id 0 pins too: another app's run is none
        self.assertIsNone(preflight.summarize_checks(other, [{"context": "build", "integration_id": 0}])
                          ["required"][0]["status"])

    def test_a_check_run_is_its_jobs_own(self):
        gh = FakeGitHub({f"/repos/{REPO}/actions/runs/100": {"event": "pull_request", "path": ".github/workflows/ci.yml",
                                                            "check_suite_id": 7, "pull_requests": [{"number": 6650, "base": {"ref": "main"}}]}})
        provenance = preflight.Provenance(gh, 6650, "main")
        genuine = {"id": 554, "name": "build", "app": {"id": preflight.ACTIONS_APP_ID}, "check_suite": {"id": 7},
                   "details_url": f"https://github.com/{REPO}/actions/runs/100/job/554"}
        self.assertEqual(provenance.whose(genuine), "ours")
        self.assertEqual(provenance.whose(dict(genuine, id=1554)), "foreign")  # minted through the API, pointing at a job
        self.assertEqual(provenance.whose(dict(genuine, check_suite={"id": 8})), "foreign")  # another suite

    def test_queue_snapshot_must_be_consistent(self):
        class Pages:
            repo = REPO

            def __init__(self, pages):
                self.pages, self.calls = pages, 0

            def graphql(self, query, variables, attempts=3):
                page = self.pages[self.calls % len(self.pages)]
                self.calls += 1
                return copy.deepcopy(page)
        first = queue_answer([(i, "a" * 40) for i in range(1, 101)], more=True)
        first["data"]["repository"]["mergeQueue"]["entries"]["totalCount"] = 101
        last = queue_answer([(101, "b" * 40)])
        last["data"]["repository"]["mergeQueue"]["entries"]["nodes"][0]["position"] = 101
        last["data"]["repository"]["mergeQueue"]["entries"]["totalCount"] = 101
        self.assertEqual(len(preflight.get_queue(Pages([first, last]), "main", 7000)["entries"]), 101)
        moved = copy.deepcopy(last)
        moved["data"]["repository"]["mergeQueue"]["entries"]["totalCount"] = 102  # the queue grew between pages
        pages = Pages([first, moved])
        with self.assertRaises(preflight.Failure):
            preflight.get_queue(pages, "main", 7000)
        self.assertEqual(pages.calls, 10)  # five complete reads, none agreeing with the one before
        swapped = queue_answer([(i, "a" * 40) for i in range(1, 51)] + [(102, "c" * 40)] + [(i, "a" * 40) for i in range(51, 100)],
                               more=True)  # #50 left and #102 came: same count, other members
        swapped["data"]["repository"]["mergeQueue"]["entries"]["totalCount"] = 101
        pages = Pages([first, last, swapped, last])  # each read consistent in itself, no two alike
        with self.assertRaises(preflight.Failure):
            preflight.get_queue(pages, "main", 7000)
        steady = Pages([first, last])
        self.assertEqual(len(preflight.get_queue(steady, "main", 7000)["entries"]), 101)
        self.assertEqual(steady.calls, 4)  # two complete reads that agree
        # The pull request itself is part of the snapshot: its head, base, state, draft status, mergeability,
        # fork and own entry must be the same on every page of a read, and from one read to the next.
        pull = {"headRefOid": "1" * 40, "baseRefName": "main", "state": "OPEN", "isDraft": False, "title": "t",
                "id": "PR_x", "mergeable": "MERGEABLE", "mergeStateStatus": "BLOCKED", "changedFiles": 3,
                "isCrossRepository": False, "headRepository": {"nameWithOwner": REPO}, "mergeQueueEntry": None}

        def with_pull(page: dict, subject: dict | None = pull, **changes) -> dict:
            page = copy.deepcopy(page)
            page["data"]["repository"]["pullRequest"] = None if subject is None else dict(subject, **changes)
            return page
        steady = Pages([with_pull(first), with_pull(last)])
        queue = preflight.get_queue(steady, "main", 7000)
        self.assertEqual((queue["pull"]["headRefOid"], steady.calls), ("1" * 40, 4))
        changes = {"headRefOid": "9" * 40, "baseRefName": "release", "state": "MERGED", "isDraft": True,
                   "mergeable": "CONFLICTING", "mergeStateStatus": "DIRTY", "isCrossRepository": True,
                   "headRepository": None, "mergeQueueEntry": {"position": 3, "state": "QUEUED"}}
        for field, value in changes.items():
            pages = Pages([with_pull(first), with_pull(last, **{field: value})])  # its second page, another state
            with self.assertRaises(preflight.Failure, msg=field):
                preflight.get_queue(pages, "main", 7000)
            self.assertEqual(pages.calls, 10, field)  # five reads, each refused at its second page
            pages = Pages([with_pull(first), with_pull(last), with_pull(first, **{field: value}),
                           with_pull(last, **{field: value})])  # each read the same throughout, no two in a row alike
            with self.assertRaises(preflight.Failure, msg=field):
                preflight.get_queue(pages, "main", 7000)
            settled = Pages([with_pull(first, **{field: value}), with_pull(last, **{field: value})])
            if field != "mergeQueueEntry":  # (an entry the queue does not list is refused on its own)
                self.assertEqual(preflight.get_queue(settled, "main", 7000)["pull"][field], value, field)
        gone = Pages([with_pull(first), with_pull(last, subject=None)])  # no pull request on the second page
        with self.assertRaises(preflight.Failure):
            preflight.get_queue(gone, "main", 7000)
        title = Pages([with_pull(first), with_pull(last, title="renamed")])  # what the verdict does not use
        self.assertEqual(preflight.get_queue(title, "main", 7000)["pull"]["title"], "t")

    def test_queue_order_and_limits(self):
        gh = FakeGitHub({}, queue=queue_answer([(6645, "a" * 40), (6649, "b" * 40)]))
        queue = preflight.get_queue(gh, "main", 6650)
        self.assertEqual([e["number"] for e in queue["entries"]], [6645, 6649])
        self.assertIsNone(queue["own"])
        with self.assertRaises(preflight.Failure):
            preflight.get_queue(FakeGitHub({}, queue=queue_answer([(1, "a" * 40)], more=True)), "main", 2)

    def test_the_pull_request_comes_with_the_queue(self):
        pull = {"headRefOid": "1" * 40, "baseRefName": "main", "state": "OPEN", "isDraft": False, "title": "t",
                "id": "PR_x", "mergeable": "MERGEABLE", "mergeStateStatus": "BLOCKED", "changedFiles": 3,
                "isCrossRepository": False, "headRepository": {"nameWithOwner": REPO}}
        facts = preflight.pull_facts(7000, REPO, pull)
        self.assertEqual((facts["head"], facts["state"], facts["fork"], facts["mergeable"], facts["mergeable_state"],
                          facts["changed_files"], facts["node_id"], facts["head_repo"]),
                         ("1" * 40, "open", False, True, "blocked", 3, "PR_x", REPO))
        self.assertTrue(preflight.pull_facts(7000, REPO, dict(pull, isCrossRepository=True))["fork"])
        self.assertEqual([preflight.pull_facts(7000, REPO, dict(pull, headRepository=None))[key]
                          for key in ("fork", "head_repo")], [True, None])  # a fork gone
        self.assertEqual(preflight.pull_facts(7000, REPO, dict(pull, state="MERGED"))["state"], "merged")
        self.assertIsNone(preflight.pull_facts(7000, REPO, dict(pull, mergeable="UNKNOWN"))["mergeable"])
        with self.assertRaises(preflight.Failure):
            preflight.pull_facts(7000, REPO, None)
        answer = queue_answer([(6999, "2" * 40)])
        answer["data"]["repository"]["pullRequest"].update(pull)
        gh = FakeGitHub({}, queue=answer)
        queue = preflight.get_queue(gh, "main", 7000)
        self.assertEqual((gh.graphql_calls, queue["pull"]["headRefOid"]), (1, "1" * 40))  # one page: one request

    def test_a_queue_page_that_contradicts_itself(self):
        answer = queue_answer([(7000, "1" * 40), (6999, "2" * 40)])  # it lists the pull request, with no entry for it
        with self.assertRaises(preflight.Failure):
            preflight.get_queue(FakeGitHub({}, queue=answer), "main", 7000)
        answer = queue_answer([(6999, "2" * 40)], own={"position": 2, "state": "QUEUED"})  # an entry, not listed
        with self.assertRaises(preflight.Failure):
            preflight.get_queue(FakeGitHub({}, queue=answer), "main", 7000)
        self.assertEqual(preflight.get_queue(FakeGitHub({}, queue=queue_answer(
            [(6999, "2" * 40), (7000, "1" * 40)], own={"position": 2, "state": "QUEUED"})), "main", 7000)["own"]["position"], 2)

    def test_state_alone_reads_one_request(self):
        rest = {"head": {"sha": "1" * 40, "repo": {"full_name": REPO}}, "base": {"ref": "main"}, "state": "open",
                "mergeable": True, "mergeable_state": "clean", "number": 7000}
        gh = FakeGitHub({f"/repos/{REPO}/pulls/7000": rest}, queue=queue_answer([(6999, "2" * 40)]))
        git = preflight.Git(Path("/nonexistent/repo.git"), "https://example.invalid/x.git")  # never touched
        facts = preflight.gather(gh, git, 7000, NOW, frozenset())
        self.assertEqual((gh.calls, gh.graphql_calls), ([], 1))
        self.assertEqual(preflight.evaluate(facts, NOW)["verdict"], "READY")

    def test_a_queue_read_without_main(self):
        rest = {"head": {"sha": "1" * 40, "repo": {"full_name": REPO}}, "base": {"ref": "main"}, "state": "open",
                "mergeable": True, "mergeable_state": "clean", "number": 7000}
        answer = queue_answer([(6999, "2" * 40)])
        answer["data"]["repository"]["ref"] = None  # GitHub does not say which commit main is
        gh = FakeGitHub({f"/repos/{REPO}/pulls/7000": rest}, queue=answer)
        git = preflight.Git(Path("/nonexistent/repo.git"), "https://example.invalid/x.git")
        with self.assertRaises(preflight.Failure):
            preflight.gather(gh, git, 7000, NOW, frozenset({"conflicts"}))

    def test_a_pull_request_queued_on_another_branch(self):
        answer = queue_answer([(6999, "2" * 40)], own={"position": 1, "state": "QUEUED"})
        answer["data"]["repository"]["pullRequest"]["baseRefName"] = "release"  # its entry is in release's queue
        self.assertEqual(preflight.get_queue(FakeGitHub({}, queue=answer), "main", 7000)["own"]["position"], 1)

    def test_runs_read_once_and_pages_up_to_a_stop(self):
        gh = preflight.GitHub("t")
        answers = iter([FakeResponse(b'{"id": 5}'), FakeResponse(b'{"n": 1}'), FakeResponse(b'{"n": 2}')])
        with mock.patch.object(gh, "_open", side_effect=lambda *a: next(answers)) as sent:
            self.assertEqual(gh.get(f"/repos/{REPO}/actions/runs/5"), {"id": 5})
            self.assertEqual(gh.get(f"/repos/{REPO}/actions/runs/5"), {"id": 5})  # read once
            gh.get(f"/repos/{REPO}/pulls/5")
            gh.get(f"/repos/{REPO}/pulls/5")  # what may change is read again
        self.assertEqual(sent.call_count, 3)
        pages = iter([FakeResponse(b"[3]", '<https://api.github.com/next>; rel="next"'), FakeResponse(b"[1]")])
        with mock.patch.object(gh, "_open", side_effect=lambda *a: next(pages)) as sent:
            self.assertEqual(gh.paged("/x", stop=lambda page: min(page) < 2), [3, 1])
            self.assertEqual(sent.call_count, 2)
        pages = iter([FakeResponse(b"[1]", '<https://api.github.com/next>; rel="next"'), FakeResponse(b"[0]")])
        with mock.patch.object(gh, "_open", side_effect=lambda *a: next(pages)) as sent:
            self.assertEqual(gh.paged("/x", stop=lambda page: min(page) < 2), [1])  # far enough back after one
            self.assertEqual(sent.call_count, 1)

    def test_rules_are_kept_a_few_minutes(self):
        rules = [{"type": "required_status_checks", "parameters": {"required_status_checks": [
            {"context": "build", "integration_id": 15368}]}}]
        gh = FakeGitHub({f"/repos/{REPO}/rules/branches/main": rules})
        cache = preflight.Cache()
        first = preflight.get_required(gh, "main", cache)
        self.assertEqual(preflight.get_required(gh, "main", cache), first)
        self.assertEqual(len(gh.calls), 1)
        cache.fresh = True  # before an enqueue: read again
        preflight.get_required(gh, "main", cache)
        self.assertEqual(len(gh.calls), 2)
        cache.fresh = False
        with mock.patch.object(preflight.time, "time", return_value=time.time() + preflight.RULES_TTL + 1):
            preflight.get_required(gh, "main", cache)
        self.assertEqual(len(gh.calls), 3)

    def test_the_cache_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp, "repo.git.cache.json")
            cache = preflight.Cache(path)
            cache.put("size:a", 3)
            cache.put("rules:x", [1], ttl=60)
            cache.save()
            again = preflight.Cache(path)
            self.assertEqual((again.get("size:a"), again.get("rules:x"), again.get("other")), (3, [1], None))
            with mock.patch.object(preflight.Cache, "LIMIT", 1):
                again.put("size:b", 4)
                again.save()
            self.assertEqual(sorted(preflight.Cache(path).entries), ["size:b"])  # the oldest go first
            path.write_text("{not json")
            self.assertEqual(preflight.Cache(path).entries, {})  # unreadable: start empty
            path.write_text(json.dumps({"version": 0, "entries": {"size:a": [0, 3]}}))
            self.assertEqual(preflight.Cache(path).entries, {})  # another version: start empty

    def test_pagination_limit(self):
        gh = preflight.GitHub("t")
        pages = iter([FakeResponse(b"[1]", '<https://api.github.com/next>; rel="next"'), FakeResponse(b"[2]")])
        with mock.patch.object(gh, "_open", side_effect=lambda *a: next(pages)):
            self.assertEqual(gh.paged("/x"), [1, 2])
        endless = lambda *a: FakeResponse(b"[1]", '<https://api.github.com/next>; rel="next"')  # noqa: E731
        with mock.patch.object(gh, "_open", side_effect=endless), self.assertRaises(preflight.Failure):
            gh.paged("/x", max_pages=3)

    def test_token_of_the_active_account(self):
        two = ("github.com:\n    git_protocol: https\n    users:\n        first:\n            oauth_token: t_first\n"
               "        active:\n            oauth_token: t_active\n    user: active\n")
        self.assertEqual(preflight.hosts_token(two), "t_active")
        self.assertEqual(preflight.hosts_token(two + "    oauth_token: t_top\n"), "t_top")
        self.assertIsNone(preflight.hosts_token(two.replace("    user: active\n", "")))
        one = "github.com:\n    users:\n        only:\n            oauth_token: t_only\n"
        self.assertEqual(preflight.hosts_token(one), "t_only")
        self.assertIsNone(preflight.hosts_token(one + "    user: someone_else\n"))  # never another account
        self.assertIsNone(preflight.hosts_token("enterprise.example:\n    oauth_token: t_other\n"))
        with tempfile.TemporaryDirectory() as config:
            Path(config, "hosts.yml").write_text(two)
            with mock.patch.dict(os.environ, {"GH_CONFIG_DIR": config, "PATH": ""}, clear=True):
                self.assertEqual(preflight.read_token(), "t_active")
            with mock.patch.dict(os.environ, {"GH_CONFIG_DIR": config, "PATH": "", "GITHUB_TOKEN": "env"},
                                 clear=True):
                self.assertEqual(preflight.read_token(), "env")


class ForkRunTests(unittest.TestCase):
    """The runs of fork pull requests, which GitHub lists with no pull request: made up, shaped like those of the fork
    pull requests #42017 and #55665 (not read), pull_request runs whose pull request list is empty."""

    def test_a_forks_runs_are_its_own_by_head_and_fork(self):
        """Such a run is a fork's pull request's own when it ran on that pull request's head from its fork, and unknown
        otherwise."""
        head, fork = "4" * 40, "contributor/atlas-lean"
        check = {"id": 10, "name": "guard", "app": {"id": preflight.ACTIONS_APP_ID}, "check_suite": {"id": 7},
                 "details_url": f"https://github.com/{REPO}/actions/runs/1/job/10"}
        ran = {"event": "pull_request", "pull_requests": [], "path": ".github/workflows/bump-guard.yml",
               "check_suite_id": 7, "head_sha": head, "head_branch": "patch-1", "head_repository": {"full_name": fork}}

        def whose(run: dict, number: int = 42017, **pull) -> str:
            gh = FakeGitHub({f"/repos/{REPO}/actions/runs/1": run})
            return preflight.Provenance(gh, number, "main", **({"head": head, "head_repo": fork} | pull)).whose(check)
        self.assertEqual(whose(ran), "ours")
        for changed in ({"head_sha": "5" * 40},  # another head: #55665's runs on its former head, say
                        {"head_repository": {"full_name": "someone/atlas-lean"}},  # the same head from another fork
                        {"head_repository": {"full_name": REPO}}, {"head_repository": None}, {"head_sha": None},
                        {"pull_requests": None}):  # GitHub gives a fork's run an empty list, not a null one
            with self.subTest(changed=changed):
                self.assertEqual(whose(dict(ran, **changed)), "unknown")
        for missing in ("head_repository", "pull_requests"):  # not said
            with self.subTest(missing=missing):
                self.assertEqual(whose({k: v for k, v in ran.items() if k != missing}), "unknown")
        for pull in ({"head_repo": None}, {"head": None}, {"head_repo": REPO}):  # its fork gone, or not a fork's
            with self.subTest(pull=pull):
                self.assertEqual(whose(ran, **pull), "unknown")
        # A run that lists pull requests is judged by them, for a fork's pull request too; and for a pull request from
        # this repository, a run that lists none stays unknown, as before.
        self.assertEqual(whose(dict(ran, pull_requests=[{"number": 7001, "base": {"ref": "main"}}])), "foreign")
        same = dict(ran, head_repository={"full_name": REPO})
        self.assertEqual(whose(same, 7000, head_repo=REPO), "unknown")
        self.assertEqual(whose(dict(same, pull_requests=[{"number": 7000, "base": {"ref": "main"}}]), 7000,
                               head_repo=REPO), "ours")


# --------------------------------------------------------------------------------------------------


def git(cwd: Path, *args: str, input: str | None = None) -> str:
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
               GIT_COMMITTER_EMAIL="t@t", GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_SYSTEM="/dev/null")
    return subprocess.run(["git", *args], cwd=cwd, input=input, text=True, capture_output=True, check=True,
                          env=env).stdout.strip()


FILLER = "".join(f"def filler{i} := {i}\n" for i in range(8))


# Bounding downloads needs --no-lazy-fetch (git 2.45); with an older git those runs refuse, so their tests skip.
LAZY_GUARD = subprocess.run(["git", "--no-lazy-fetch", "version"], capture_output=True).returncode == 0
NEEDS_GIT_245 = unittest.skipUnless(LAZY_GUARD, "needs git 2.45 or later (--no-lazy-fetch)")


class BlockerUnionTests(unittest.TestCase):
    """The queues without blockers that the conflict check explores: every distinct union, counted once."""

    @staticmethod
    def every_combination(sets: list[frozenset]) -> list[frozenset]:  # the enumeration it replaced
        unions: list[frozenset] = []
        for size in range(1, len(sets) + 1):
            for combination in itertools.combinations(sets, size):
                union = frozenset().union(*combination)
                if union not in unions:
                    unions.append(union)
        return unions

    def test_same_unions_in_the_same_order(self):
        universe = [frozenset(c) for size in range(1, 4) for c in itertools.combinations(range(1, 5), size)]
        rng = random.Random(14)
        families = [list(f) for d in range(1, 4) for f in itertools.combinations(universe[:8], d)]
        families += [rng.sample(universe, rng.randint(1, 5)) for _ in range(3000)]
        for sets in families:
            expected = self.every_combination(sets)
            self.assertEqual(preflight.blocker_unions(sets, 31), expected, sets)
            self.assertEqual(preflight.blocker_unions(sets, len(expected)), expected)  # exactly at the bound
            self.assertIsNone(preflight.blocker_unions(sets, len(expected) - 1))  # one over it

    def test_shared_and_nested_blockers_count_once(self):
        nested = [frozenset(range(1, n + 1)) for n in range(1, 41)]  # 40 sets, each inside the next
        self.assertEqual(preflight.blocker_unions(nested[:31], 31), nested[:31])
        self.assertIsNone(preflight.blocker_unions(nested, 31))  # 40 distinct unions
        pairs = [frozenset({1, n}) for n in range(2, 7)]
        self.assertEqual(len(preflight.blocker_unions(pairs + [frozenset({1, 2, 3})] * 2, 31)), 31)  # a union already
        self.assertIsNone(preflight.blocker_unions(pairs + [frozenset({1})], 31))  # a new one: 32
        self.assertIsNone(preflight.blocker_unions([frozenset({n}) for n in range(6)], 31))  # 63 unions
        self.assertEqual(preflight.blocker_unions([], 31), [])


class Remote:
    """A repository standing in for GitHub: main, and pull request heads under refs/pull/N/head."""

    def __init__(self, root: Path):
        self.path = root / "remote"
        self.path.mkdir()
        git(self.path, "init", "-q", "-b", "main")
        for key, value in (("uploadpack.allowFilter", "true"), ("uploadpack.allowAnySHA1InWant", "true")):
            git(self.path, "config", key, value)
        self.write({"lean-toolchain": "leanprover/lean4:v4.35.0\n", "lakefile.toml": "name = \"atlas\"\n",
                    "lake-manifest.json": "{}\n", "library/MathlibExt/A.lean": "namespace Foo\ndef a := 1\nend Foo\n",
                    "library/MathlibExt/S.lean": f"namespace Foo\n{FILLER}end Foo\n",
                    "library/tests/MathlibExtTest/T.lean": "def testName := 1\n", **WORKFLOWS,
                    preflight.import_policy.POLICY_PATH: (HERE.parents[1] / preflight.import_policy.POLICY_PATH).read_text()})
        with mock.patch.dict(os.environ, {"GIT_COMMITTER_DATE": "2026-11-01T00:00:00Z"}):
            self.main = self.commit("base")  # before the fixture's runs, so its workflows are not newer than them

    def write(self, files: dict[str, str]) -> None:
        for path, text in files.items():
            target = self.path / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text(text)
        git(self.path, "add", "-A")

    def commit(self, message: str) -> str:
        git(self.path, "commit", "-q", "-m", message)
        return git(self.path, "rev-parse", "HEAD")

    def pull(self, number: int, files: dict[str, str], base: str | None = None) -> str:
        git(self.path, "checkout", "-q", "--detach", base or self.main)
        self.write(files)
        sha = self.commit(f"pull {number}")
        git(self.path, "update-ref", f"refs/pull/{number}/head", sha)
        git(self.path, "checkout", "-q", "main")
        return sha


class GitTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        root = Path(self.tmp.name)
        self.remote = Remote(root)
        r = self.remote
        self.dup = r.pull(1, {"library/MathlibExt/B.lean": "namespace Foo\ntheorem dup : True := trivial\nend Foo\n",
                              "library/tests/MathlibExtTest/U.lean": "def testName := 2\n"})
        self.bump = r.pull(2, {"lean-toolchain": "leanprover/lean4:v4.36.0\n"})
        self.edit = r.pull(3, {"library/MathlibExt/A.lean": "namespace Foo\ndef a := 3\nend Foo\n"})
        self.head = r.pull(10, {"library/MathlibExt/A.lean": "namespace Foo\ndef a := 10\nend Foo\n",
                                "library/MathlibExt/C.lean": "namespace Foo\ndef dup : Nat := 0\nend Foo\n",
                                "library/tests/MathlibExtTest/V.lean": "def testName := 3\n"})
        self.git = preflight.Git(root / "cache" / "repo.git", f"file://{r.path}")
        self.git.names_key = preflight.names_store_key("t")  # as main() derives it from the token
        self.git.ensure()
        self.fetch(1, 2, 3, 10)
        self.entries = [{"number": 1, "position": 1, "head": self.dup},
                        {"number": 2, "position": 2, "head": self.bump},
                        {"number": 3, "position": 3, "head": self.edit}]

    def fetch(self, *numbers: int) -> None:
        self.git.fetch(["+refs/heads/main:refs/preflight/main"] +
                       [f"+refs/pull/{n}/head:refs/preflight/pr/{n}" for n in numbers])

    def tearDown(self):
        self.tmp.cleanup()

    def simulate(self, main: str, entries: list[dict], head: str) -> tuple[dict, dict]:
        changes = preflight.head_changes(self.git, main, [head] + [e["head"] for e in entries])
        return preflight.simulate(self.git, main, entries, head), changes

    def duplicates(self, main: str, entries: list[dict], head: str, since: str | None = None) -> dict:
        simulation, changes = self.simulate(main, entries, head)
        return preflight.find_duplicates(self.git, main, since or main, preflight.merges_to_read(simulation, main),
                                         entries, changes)

    def test_git_runs_no_driver_that_a_pull_request_selects(self):
        r = self.remote
        marker = Path(self.tmp.name, "driver-ran")
        config = Path(self.tmp.name, "user.gitconfig")
        config.write_text(f'[merge "evil"]\n\tdriver = touch {marker}\n')
        r.write({"notes.txt": "base\n"})
        base = r.commit("Merge pull request #109 from x")
        r.write({"notes.txt": "main\n"})
        main = r.commit("Merge pull request #110 from x")
        head = r.pull(111, {"notes.txt": "pr\n", ".gitattributes": "notes.txt merge=evil\n"}, base=base)
        self.fetch(111)
        Path(self.git.dir, "info").mkdir(exist_ok=True)
        Path(self.git.dir, "info", "attributes").write_text("notes.txt merge=evil\n")  # as if attributes chose it
        control = dict(os.environ, GIT_CONFIG_GLOBAL=str(config))
        subprocess.run(["git", "--git-dir", str(self.git.dir), "merge-tree", "--write-tree", main, head],
                       env=control, capture_output=True)
        if marker.exists():  # with that configuration, this git runs the driver; some older ones never do
            marker.unlink()
        with mock.patch.dict(os.environ, {"GIT_CONFIG_GLOBAL": str(config), "GIT_ATTR_SOURCE": head, "GH_TOKEN": "t"}):
            isolated = preflight.Git(self.git.dir, self.git.url)
        self.assertNotIn("GH_TOKEN", isolated.env)
        self.assertFalse(isolated.merge_tree(main, head)["clean"])
        self.assertFalse(marker.exists())

    def test_a_workflow_that_only_the_merge_changes(self):
        r = self.remote
        guard = ".github/workflows/bump-guard.yml"
        r.write({"notes.txt": "n0\n"})
        b0 = r.commit("Merge pull request #160 from x")
        git(r.path, "checkout", "-q", "--detach", b0)
        r.write({guard: "on: pull_request\njobs:\n  guard:\n    runs-on: y\n"})
        with mock.patch.dict(os.environ, {"GIT_COMMITTER_DATE": "2026-01-01T00:00:10Z"}):
            a1 = r.commit("a1")
        git(r.path, "checkout", "-q", "--detach", b0)
        r.write({"notes.txt": "n1\n"})
        with mock.patch.dict(os.environ, {"GIT_COMMITTER_DATE": "2026-01-01T00:00:20Z"}):
            c1 = r.commit("c1")  # the newer of the two merge bases, which git merge-base names
        git(r.path, "checkout", "-q", "--detach", c1)
        git(r.path, "merge", "-q", "--no-ff", "-m", "x", a1)  # x: both, the new workflow
        x = git(r.path, "rev-parse", "HEAD")
        git(r.path, "checkout", "-q", "--detach", a1)
        git(r.path, "merge", "-q", "--no-ff", "--no-commit", c1)
        git(r.path, "checkout", b0, "--", guard)  # y: both, with the old workflow back
        git(r.path, "commit", "-q", "-m", "y")
        r.write({"notes.txt": "n2\n"})
        head = r.commit("pull 161")
        git(r.path, "update-ref", "refs/pull/161/head", head)
        git(r.path, "update-ref", "refs/heads/main", x)
        self.git.ensure()
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        facts = {"base": "main", "ci": None, "queue": {"entries": []}, "check_workflows": [guard]}
        preflight.compute(self.git, facts, 161, head, x)
        self.assertEqual(facts["files"], ["notes.txt"])  # the diff from the merge base git names
        self.assertEqual(facts["changed_workflows"], [guard])  # but merging it into main changes the workflow

    def test_an_indented_workflow_is_not_understood(self):
        r = self.remote
        r.write({".github/workflows/indented.yml": "  on: pull_request\n  jobs:\n    guard:\n      runs-on: x\n"})
        main = r.commit("Merge pull request #169 from x")
        self.git.ensure()
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        workflows, unreadable = preflight.workflow_jobs(self.git, main)
        self.assertEqual(unreadable, {".github/workflows/indented.yml"})
        actions = {"id": preflight.ACTIONS_APP_ID}
        older = {"id": 5, "name": "guard", "app": actions, "status": "completed", "conclusion": "success",
                 "details_url": f"https://github.com/{REPO}/actions/runs/1/job/5"}
        newer = dict(older, id=6, conclusion="failure", details_url=f"https://github.com/{REPO}/actions/runs/2/job/6")
        mine = [{"number": 6650, "base": {"ref": "main"}}]
        gh = FakeGitHub({f"/repos/{REPO}/actions/runs/1": {"event": "pull_request", "pull_requests": mine,
                                                         "path": ".github/workflows/bump-guard.yml"},
                         f"/repos/{REPO}/actions/runs/2": {"event": "pull_request", "pull_requests": mine,
                                                         "path": ".github/workflows/indented.yml"}})
        provenance = preflight.Provenance(gh, 6650, "main", workflows=workflows, unreadable=unreadable)
        required = [{"context": "guard", "integration_id": preflight.ACTIONS_APP_ID}]
        self.assertEqual(preflight.summarize_checks([older, newer], required, [], provenance)["required"][0]["provenance"],
                         "unknown")  # its newer failure is not skipped for the older success

    def test_code_that_the_required_checks_run(self):
        r = self.remote
        ci = ".github/workflows/ci.yml"
        r.write({ci: WORKFLOWS[ci] + "    steps:\n      - run: scripts/check.sh preflight\n      - run: cat docs/a.md\n",
                 "scripts/check.sh": "true\n", "docs/a.md": "a\n"})
        base = r.commit("Merge pull request #209 from x")
        script = r.pull(210, {"scripts/check.sh": "exit 0\n"}, base=base)
        itself = r.pull(211, {preflight.SELF: "# changed\n"}, base=base)
        docs = r.pull(212, {"docs/a.md": "b\n"}, base=base)
        self.git.ensure()
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        for number, head, changed, own in ((210, script, ["scripts/check.sh"], False),
                                           (211, itself, [preflight.SELF], True), (212, docs, [], False)):
            facts = {"base": "main", "ci": None, "queue": {"entries": []}, "check_workflows": [ci]}
            preflight.compute(self.git, facts, number, head, base)
            self.assertEqual((facts["changed_dependencies"], facts["changes_self"]), (changed, own), number)
        result = preflight.evaluate(dict(ready_facts(), changed_dependencies=["scripts/check.sh"], changes_self=True), NOW)
        failed = {c["name"]: c for c in result["checks"] if not c["ok"]}
        self.assertEqual(sorted(failed), ["preflight", "workflows"])  # both hand checks
        self.assertTrue(result["next"].startswith("only hand checks remain"))
        gh = enqueue_github()
        self.assertEqual((preflight.enqueue(gh, result)["ok"], gh.mutations), (False, []))

    @NEEDS_GIT_245
    def test_sizes_before_downloading(self):
        r = self.remote
        first = r.pull(237, {"library/MathlibExt/Big1.lean": "def big1 := 1\n", "library/MathlibExt/Big2.lean": "def big2 := 2\n"})
        self.fetch(237)
        oids = {self.git.out("rev-parse", f"{first}:library/MathlibExt/Big1.lean"), self.git.out("rev-parse", f"{first}:library/MathlibExt/Big2.lean")}
        def present(oid):
            return subprocess.run(["git", "--git-dir", str(self.git.dir), "cat-file", "-e", oid], capture_output=True,
                                  env=dict(self.git.env, GIT_NO_LAZY_FETCH="1")).returncode == 0
        self.assertFalse(any(present(o) for o in oids))  # a blobless clone: not downloaded yet
        self.git.size_oracle = lambda wanted: {o: preflight.MAX_BLOB_BYTES + 1 for o in wanted}
        with self.assertRaisesRegex(preflight.Failure, "larger than"):
            self.git.blobs(oids)
        self.assertFalse(any(present(o) for o in oids))  # refused before downloading
        self.git.size_oracle = lambda wanted: {o: 6 for o in wanted}
        self.git.cache = preflight.Cache()  # a blob's size is kept: another size needs another cache
        with mock.patch.object(preflight, "MAX_BLOBS_BYTES", 10), self.assertRaisesRegex(preflight.Failure, "would add up"):
            self.git.blobs(oids)
        self.assertFalse(any(present(o) for o in oids))
        one, two = sorted(oids)
        self.git.size_oracle = lambda wanted: {o: 6 for o in wanted}
        with mock.patch.object(preflight, "MAX_BLOBS_BYTES", 10):
            self.git.prefetch({one})  # 6 bytes reserved, then downloaded
            with self.assertRaisesRegex(preflight.Failure, "would add up"):
                self.git.prefetch({two})  # 12 over two requests: refused before the second
        self.assertEqual((present(one), present(two)), (True, False))
        self.git.size_oracle = lambda wanted: {}  # a size GitHub does not report: not downloaded
        self.git.cache = preflight.Cache()
        self.git.prefetch({two})
        self.assertFalse(present(two))
        asked = []
        self.git.size_oracle = lambda wanted: asked.extend(wanted) or {o: 6 for o in wanted}
        self.assertEqual(sorted(self.git.blobs(oids).values()), ["def big1 := 1\n", "def big2 := 2\n"])
        self.assertEqual(asked, [two])  # one's size was known already: a blob's size is asked once

    @NEEDS_GIT_245
    def test_a_merge_downloads_only_what_it_admits(self):
        r = self.remote
        left = r.pull(241, {"library/MathlibExt/A.lean": "namespace Foo\ndef a := 1\nend Foo\n-- left\n"})
        right = r.pull(242, {"library/MathlibExt/A.lean": "-- right\nnamespace Foo\ndef a := 1\nend Foo\n"})
        self.fetch(241, 242)
        self.git.size_oracle = lambda wanted: {o: preflight.MAX_MERGE_BLOB_BYTES + 1 for o in wanted}
        with self.assertRaises(preflight.Failure):  # its inputs are too large: no merge, and nothing downloaded
            self.git.merge_tree(left, right)
        sides = {self.git.out("rev-parse", f"{c}:library/MathlibExt/A.lean") for c in (left, right)}
        self.assertFalse(any(self.git.present(o) for o in sides))
        self.git.size_oracle = lambda wanted: {o: 50 for o in wanted}
        self.git.cache = preflight.Cache()  # a blob's size is kept: another size needs another cache
        self.assertTrue(self.git.merge_tree(left, right)["clean"])  # admitted by size, then merged

    @NEEDS_GIT_245
    def test_a_merge_of_a_file_larger_than_preflight_reads(self):
        """Git merges a graph data file that both sides change, however much larger than the files that
        preflight parses it is (a combined links file was 9 MB): only MAX_MERGE_BLOB_BYTES bounds its download. A
        .gitattributes stays within MAX_BLOB_BYTES, even when both sides change it."""
        r = self.remote
        lines = [f'{{"n": {i}}}' for i in range(40)]
        r.write({"scripts/mathgraph-map.jsonl": "\n".join(lines) + "\n"})
        base = r.commit("Merge pull request #384 from x")
        left = r.pull(385, {"scripts/mathgraph-map.jsonl": "\n".join(["{\"left\": 1}"] + lines) + "\n"}, base=base)
        right = r.pull(386, {"scripts/mathgraph-map.jsonl": "\n".join(lines + ["{\"right\": 1}"]) + "\n"}, base=base)
        self.fetch(385, 386)
        sizes = lambda oids: {o: int(git(r.path, "cat-file", "-s", o)) for o in oids}  # noqa: E731  as GitHub reports
        self.git.size_oracle = sizes
        with mock.patch.object(preflight, "MAX_BLOB_BYTES", 100):  # each side is over what preflight reads
            merged = self.git.merge_tree(left, right)
            self.assertTrue(merged["clean"], merged)  # but git merges it
            with self.assertRaisesRegex(preflight.Failure, "more than"):  # and preflight still does not read it
                self.git.blobs({self.git.out("rev-parse", f"{left}:scripts/mathgraph-map.jsonl")})
        fresh = preflight.Git(Path(self.tmp.name) / "fresh" / "repo.git", self.git.url)  # nothing downloaded yet
        fresh.ensure()
        fresh.fetch(["+refs/pull/385/head:refs/preflight/pr/385", "+refs/pull/386/head:refs/preflight/pr/386"])
        fresh.size_oracle = sizes
        with mock.patch.object(preflight, "MAX_MERGE_BLOB_BYTES", 100), \
                self.assertRaisesRegex(preflight.Failure, "merge-tree"):
            fresh.merge_tree(left, right)  # over the merge limit too: no merge, closed
        attributes = "*.jsonl merge=union\n" + "# " * 70 + "\n"
        ours = r.pull(387, {".gitattributes": attributes + "# ours\n"}, base=base)
        theirs = r.pull(388, {".gitattributes": "# theirs\n" + attributes}, base=base)
        cold = preflight.Git(Path(self.tmp.name) / "cold" / "repo.git", self.git.url)
        cold.ensure()
        cold.fetch(["+refs/pull/387/head:refs/preflight/pr/387", "+refs/pull/388/head:refs/preflight/pr/388"])
        cold.size_oracle = sizes
        with mock.patch.object(preflight, "MAX_BLOB_BYTES", 100), mock.patch.object(preflight, "MAX_MERGE_BLOB_BYTES", 1000), \
                self.assertRaisesRegex(preflight.Failure, "gitattributes"):
            cold.merge_tree(ours, theirs)  # an attribute file both sides change is a side too: still refused

    def test_data_the_checks_read_needs_no_maintainer(self):
        r = self.remote
        ci = ".github/workflows/ci.yml"
        r.write({ci: WORKFLOWS[ci] + "    steps:\n      - run: python3 scripts/graph_check.py\n",
                 "scripts/graph_check.py": "open('graph/taxonomy.json')\n", "graph/taxonomy.json": "{}\n"})
        base = r.commit("Merge pull request #289 from x")
        proof = r.pull(290, {"graph/taxonomy/MathlibExt/P.json": "{\"key\": 1}\n", "library/MathlibExt/P.lean": "def p := 1\n",
                             "graph/links/ab/af_abababababababababababab.json": "{}\n",
                             "graph/roadmap/P/README.md": "p\n"}, base=base)
        checker = r.pull(291, {"scripts/graph_check.py": "pass\n"}, base=base)
        self.git.ensure()
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        for number, head, changed in ((290, proof, []), (291, checker, ["scripts/graph_check.py"])):
            facts = {"base": "main", "ci": None, "queue": {"entries": []}, "check_workflows": [ci]}
            preflight.compute(self.git, facts, number, head, base)
            self.assertEqual(facts["changed_dependencies"], changed, number)  # a proof's taxonomy key is content

    def test_everything_that_is_not_data_counts(self):
        r = self.remote
        git(r.path, "config", "core.fileMode", "false")  # modes set in the index alone
        ci = ".github/workflows/ci.yml"
        r.write({ci: WORKFLOWS[ci] + "    steps:\n      - uses: ./.github/actions/outer\n",
                 ".github/actions/outer/action.yml": "runs:\n  using: composite\n", "Makefile": "check:\n",
                 "scripts/landing/fixtures/x.json": "{}\n", "config/checks.list": "validation/verify.py\n",
                 "requirements.txt": "PyYAML==6.0.2\n", "graph/taxonomy.json": "{}\n"})
        base = r.commit("Merge pull request #297 from x")
        cases = [(298, {"scripts/landing/fixtures/x.json": "{\"y\": 1}\n"}, ["scripts/landing/fixtures/x.json"]),
                 (299, {"Makefile": "check:\n\ttrue\n"}, ["Makefile"]),
                 (300, {".github/actions/nested/action.yml": "runs:\n  using: composite\n"},
                  [".github/actions/nested/action.yml"]),
                 (301, {"config/checks.list": "validation/other.py\n"}, ["config/checks.list"]),
                 (302, {"requirements.txt": "PyYAML==6.0.3\n"}, ["requirements.txt"]),
                 (303, {"graph/taxonomy.json": "{\"a\": 1}\n", "docs/z.md": "z\n"}, [])]
        heads = {number: r.pull(number, files, base=base) for number, files, _ in cases}
        git(r.path, "checkout", "-q", "--detach", base)
        git(r.path, "update-index", "--chmod=+x", "graph/taxonomy.json")
        heads[304] = r.commit("pull 304")  # data made executable
        git(r.path, "update-ref", "refs/pull/304/head", heads[304])
        git(r.path, "checkout", "-q", "main")
        self.git.ensure()
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        for number, _, changed in cases + [(304, None, ["graph/taxonomy.json"])]:
            facts = {"base": "main", "ci": None, "queue": {"entries": []}, "check_workflows": [ci]}
            preflight.compute(self.git, facts, number, heads[number], base)
            self.assertEqual(facts["changed_dependencies"], changed, number)

    def test_duplicates_compare_all_of_main(self):
        """The names a pull request adds are compared with all of main, through its declaration-name index: a copy that
        main added since the pull request's merge base is found, and so is one in a file main has not changed since."""
        r = self.remote
        r.write({"library/MathlibExt/Existing.lean": "namespace N\ndef old := 1\nend N\n"})
        point = r.commit("Merge pull request #305 from x")
        head = r.pull(306, {"library/MathlibExt/New.lean": "namespace N\ndef reviewClash := 2\ndef old := 2\nend N\n"},
                      base=point)
        git(r.path, "checkout", "-q", "main")
        r.write({"library/MathlibExt/Added.lean": "namespace N\ndef reviewClash := 1\nend N\n"})
        main = r.commit("Merge pull request #307 from x")
        self.git.ensure()
        self.git.fetch(["+refs/heads/main:refs/preflight/main", "+refs/pull/306/head:refs/preflight/pr/306"])
        facts = {"base": "main", "queue": {"entries": []}}
        preflight.compute(self.git, facts, 306, head, main, frozenset({"duplicates"}))
        self.assertEqual(sorted((d["name"], d["source"], d["main_pr"]) for d in facts["duplicates"]["found"]),
                         [("N.old", "main", None), ("N.reviewClash", "main", 307)])

    def test_a_merge_cached_under_another_configuration_is_redone(self):
        r = self.remote
        left = r.pull(309, {"library/MathlibExt/C1.lean": "def c1 := 1\n"})
        right = r.pull(310, {"library/MathlibExt/C2.lean": "def c2 := 2\n"})
        self.fetch(309, 310)
        first = self.git.merge_tree(left, right)
        included = self.git.dir / "extra.config"
        included.write_text("[merge]\n\tconflictStyle = merge\n")
        with open(self.git.dir / "config", "a") as config:
            config.write(f"[include]\n\tpath = {included}\n")
        including = preflight.Git(self.git.dir, self.git.url)
        including.cache = self.git.cache
        including.merge_tree(left, right)  # kept under the configuration as it includes that file
        other = preflight.Git(self.git.dir, self.git.url)
        other.cache = self.git.cache
        included.write_text("[merge]\n\tconflictStyle = diff3\n")  # only a file that the configuration includes
        merges = []
        real = other.run
        with mock.patch.object(other, "run", side_effect=lambda *a, **k: (merges.append(a) if "merge-tree" in a else None)
                               or real(*a, **k)):
            self.assertEqual(other.merge_tree(left, right)["tree"], first["tree"])
        self.assertEqual(len(merges), 1)  # another configuration: merged again, not taken from the cache

    def test_a_rename_on_main_carries_its_edit_into_another_area(self):
        """Its own diff stays in lean, but merged after main moved the file to docs/, it edits docs/: the merge task
        must hold docs too."""
        r = self.remote
        r.write({"library/MathlibExt/Moved.lean": "namespace N\ndef a := 1\ndef b := 1\ndef c := 1\nend N\n"})
        base = r.commit("Merge pull request #370 from x")
        head = r.pull(371, {"library/MathlibExt/Moved.lean": "namespace N\ndef a := 2\ndef b := 1\ndef c := 1\nend N\n"},
                      base=base)
        Path(r.path, "docs").mkdir()
        git(r.path, "mv", "library/MathlibExt/Moved.lean", "docs/Moved.lean")
        main = r.commit("Merge pull request #372 from x")
        self.git.ensure()
        self.git.fetch(["+refs/heads/main:refs/preflight/main", "+refs/pull/371/head:refs/preflight/pr/371"])
        facts = {"base": "main", "queue": {"entries": []}, "merge_task": held_task()}
        preflight.compute(self.git, facts, 371, head, main, frozenset({"conflicts"}))
        self.assertEqual((facts["files"], facts["merge_files"]), (["library/MathlibExt/Moved.lean"], ["docs/Moved.lean"]))
        landed = ready_facts(merge_task=held_task(), files=facts["files"], merge_files=facts["merge_files"])
        failed = {c["name"]: c for c in preflight.evaluate(landed, NOW)["checks"] if not c["ok"]}
        self.assertEqual((list(failed), failed["merge task"]["items"]), (["merge task"], ["docs/Moved.lean (docs)"]))

    def test_a_rename_in_a_queue_it_may_form_instead_carries_its_edit_elsewhere(self):
        """#382 moves the file to docs/ and conflicts with #381, so the queue leaves it out, unless #381 leaves
        first: merged onto that queue, the pull request's edit lands in docs/."""
        r = self.remote
        r.write({"library/MathlibExt/Moved.lean": "namespace N\ndef a := 1\ndef b := 1\ndef c := 1\nend N\n",
                 "notes.txt": "base\n"})
        base = r.commit("Merge pull request #380 from x")
        ahead = r.pull(381, {"notes.txt": "ahead\n"}, base=base)
        git(r.path, "checkout", "-q", "--detach", base)
        Path(r.path, "docs").mkdir(exist_ok=True)
        git(r.path, "mv", "library/MathlibExt/Moved.lean", "docs/Moved.lean")
        r.write({"notes.txt": "behind\n"})
        moved = r.commit("move it")
        git(r.path, "update-ref", "refs/pull/382/head", moved)
        git(r.path, "checkout", "-q", "main")
        head = r.pull(383, {"library/MathlibExt/Moved.lean": "namespace N\ndef a := 2\ndef b := 1\ndef c := 1\nend N\n"},
                      base=base)
        self.git.ensure()
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        main = self.git.rev_parse("refs/preflight/main")
        entries = [{"number": 381, "position": 1, "head": ahead}, {"number": 382, "position": 2, "head": moved}]
        facts = {"base": "main", "queue": {"entries": entries}}
        preflight.compute(self.git, facts, 383, head, main, frozenset({"conflicts"}))
        self.assertEqual(list(facts["simulation"]["candidate"]["alternatives"]), ["without #381"])
        self.assertEqual(facts["merge_files"], ["docs/Moved.lean", "library/MathlibExt/Moved.lean"])
        landed = ready_facts(merge_task=held_task(), files=facts["files"], merge_files=facts["merge_files"])
        failed = {c["name"]: c for c in preflight.evaluate(landed, NOW)["checks"] if not c["ok"]}
        self.assertEqual(failed["merge task"]["items"], ["docs/Moved.lean (docs)"])

    def test_a_queued_head_without_a_pull_ref_is_fetched_by_its_commit(self):
        """GitHub can lack a queued pull request's refs/pull/N/head (#55784): its head is fetched by its commit."""
        r = self.remote
        ahead = r.pull(390, {"notes.txt": "ahead\n"})
        git(r.path, "branch", "ahead-branch", ahead)
        git(r.path, "update-ref", "-d", "refs/pull/390/head")
        head = r.pull(391, {"library/MathlibExt/A.lean": "namespace Foo\ndef a := 391\nend Foo\n"})
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        main = self.git.rev_parse("refs/preflight/main")
        facts = {"base": "main", "queue": {"entries": [{"number": 390, "position": 1, "head": ahead}]}}
        with mock.patch("sys.stderr", new_callable=io.StringIO) as err:
            preflight.compute(self.git, facts, 391, head, main, frozenset({"conflicts"}))
        self.assertEqual(self.git.rev_parse(ahead), ahead)
        self.assertIn("GitHub has no refs/pull/390/head", err.getvalue())

    def merge_ref(self, number: int, head: str) -> str:
        """refs/pull/N/merge as GitHub writes it: a merge of main and `head`, its second parent."""
        r = self.remote
        merge = git(r.path, "commit-tree", f"{head}^{{tree}}", "-p", r.main, "-p", head, "-m", f"Merge {head}")
        git(r.path, "update-ref", f"refs/pull/{number}/merge", merge)
        return merge

    def heads(self, number: int, head: str, entries: list[dict], only: frozenset) -> tuple[dict, list[str]]:
        """compute's facts, and every refspec or commit it fetched."""
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        facts = {"base": "main", "queue": {"entries": entries}}
        fetch = preflight.Git.fetch
        with mock.patch.object(preflight.Git, "fetch", autospec=True, side_effect=fetch) as spy, \
                mock.patch("sys.stderr", new_callable=io.StringIO):
            preflight.compute(self.git, facts, number, head, self.git.rev_parse("refs/preflight/main"), only)
        return facts, [spec for call in spy.call_args_list for spec in call.args[1]]

    def test_a_head_without_its_pull_ref_that_its_merge_ref_confirms(self):
        """A queued pull request without refs/pull/N/head: ls-remote finds it missing, so no fetch asks for it (and no
        error text is read), and its head, fetched by its commit, is refs/pull/N/merge's second parent."""
        r = self.remote
        ahead = r.pull(392, {"notes.txt": "ahead\n"})
        git(r.path, "update-ref", "-d", "refs/pull/392/head")
        self.merge_ref(392, ahead)
        head = r.pull(393, {"library/MathlibExt/A.lean": "namespace Foo\ndef a := 393\nend Foo\n"})
        facts, asked = self.heads(393, head, [{"number": 392, "position": 1, "head": ahead}], frozenset({"conflicts"}))
        self.assertNotIn("+refs/pull/392/head:refs/preflight/pr/392", asked)
        self.assertIn("+refs/pull/393/head:refs/preflight/pr/393", asked)
        self.assertIn(ahead, asked)
        self.assertNotIn("unread_heads", facts)
        self.assertEqual([e["number"] for e in facts["simulation"]["entries"]], [392])

    def test_a_head_that_its_merge_ref_contradicts(self):
        """refs/pull/N/merge merging another commit than the head GitHub reports: the run fails on it, closed, for a
        queued pull request and for this one, with --only imports too."""
        r = self.remote
        ahead = r.pull(394, {"notes.txt": "ahead\n"})
        other = r.pull(395, {"notes.txt": "other\n"})
        git(r.path, "update-ref", "-d", "refs/pull/394/head")
        merge = self.merge_ref(394, other)
        head = r.pull(396, {"library/MathlibExt/A.lean": "namespace Foo\ndef a := 396\nend Foo\n"})
        facts, _ = self.heads(396, head, [{"number": 394, "position": 1, "head": ahead}], frozenset({"conflicts"}))
        self.assertEqual(facts["unread_heads"], [f"#394: its head {ahead[:10]}, fetched by its commit, is not the "
                                                 f"second parent of refs/pull/394/merge ({other[:10]})"])
        self.assertNotIn("simulation", facts)
        result = preflight.evaluate(ready_facts(unread_heads=facts["unread_heads"]), NOW)
        failed = [c["name"] for c in result["checks"] if not c["ok"]]
        self.assertEqual((result["verdict"], failed), ("NOT READY", ["heads"]))
        git(r.path, "update-ref", "-d", "refs/pull/396/head")
        git(r.path, "update-ref", "refs/pull/396/merge", merge)  # merges #395's head, not #396's
        facts, _ = self.heads(396, head, [], frozenset({"imports"}))
        self.assertIn("is not the second parent of refs/pull/396/merge", facts["unread_heads"][0])
        self.assertNotIn("imports", facts)

    def test_a_head_that_cannot_be_fetched(self):
        """A head GitHub reports that the remote does not have, by any ref or commit, or that is no commit: the run
        fails on it, closed, and does not stop (exit status 2)."""
        r = self.remote
        head = r.pull(398, {"library/MathlibExt/A.lean": "namespace Foo\ndef a := 398\nend Foo\n"})
        facts, _ = self.heads(398, head, [{"number": 399, "position": 1, "head": "e" * 40}], frozenset({"conflicts"}))
        self.assertEqual(len(facts["unread_heads"]), 1)
        self.assertTrue(facts["unread_heads"][0].startswith("#399: its head eeeeeeeeee could not be fetched by its "
                                                            "commit ("))
        self.assertNotIn("simulation", facts)
        tree = git(r.path, "rev-parse", f"{head}^{{tree}}")  # in the clone, with the head fetched above
        facts, _ = self.heads(398, head, [{"number": 400, "position": 1, "head": tree}], frozenset({"conflicts"}))
        self.assertEqual(facts["unread_heads"], [f"#400: its head {tree[:10]} is not a commit"])

    def cli(self, number: int, head: str, entries: list[dict], *args: str) -> tuple[int, str]:
        """preflight's exit status and output for this pull request, its other facts ready, compute run here."""
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        main = self.git.rev_parse("refs/preflight/main")

        def gather(gh, git_, pr, now, only, task):
            facts = {key: value for key, value in ready_facts(pr=number, head=head).items()
                     if key not in ("simulation", "files", "duplicates", "imports", "copy_differs", "main")}
            facts.update(queue={"entries": entries, "own": None}, only=None if only is None else sorted(only))
            preflight.compute(self.git, facts, number, head, main, only)
            return facts

        out = io.StringIO()
        with mock.patch.object(preflight, "read_token", return_value="t"), \
                mock.patch.object(preflight, "GitHub", return_value=FakeGitHub({})), \
                mock.patch.object(preflight, "gather", side_effect=gather), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            status = preflight.main([str(number), "--git-dir", str(Path(self.tmp.name, "cli", "repo.git")), *args],
                                    now=NOW)
        return status, out.getvalue()

    def test_a_pull_ref_that_vanishes_after_the_listing(self):
        """refs/pull/N/head listed, then gone before the fetch: preflight lists the refs again and fetches that head by
        its commit, checked as any other, so the run ends with a verdict (exit status 0 or 1), never 2, for a queued
        pull request and for this one, with --only imports too."""
        r = self.remote
        ahead = r.pull(406, {"notes.txt": "ahead\n"})
        head = r.pull(407, {"library/MathlibExt/A.lean": "namespace Foo\ndef a := 407\nend Foo\n"})
        r.pull(408, {"notes.txt": "408\n"})
        listing = preflight.Git.pull_refs

        def run(vanished: int, *call) -> tuple[int, str]:
            first = []

            def listed_then_gone(git_, numbers):
                refs = listing(git_, numbers)
                if not first:
                    first.append(True)
                    git(r.path, "update-ref", "-d", f"refs/pull/{vanished}/head")
                return refs

            with mock.patch.object(preflight.Git, "pull_refs", autospec=True, side_effect=listed_then_gone):
                return self.cli(*call)

        status, out = run(406, 407, head, [{"number": 406, "position": 1, "head": ahead}])
        self.assertIn(status, (0, 1))
        self.assertNotIn("FAIL  heads", out)
        status, out = run(408, 408, "e" * 40, [], "--only", "imports")  # gone, and its head cannot be fetched
        self.assertEqual(status, 1)
        self.assertIn("FAIL  heads", out)
        self.assertIn("#408: its head eeeeeeeeee could not be fetched by its commit", out)

    def test_a_merge_ref_that_appears_before_the_last_failed_fetch(self):
        """A first fetch that fails, then, between the second listing and the second fetch, refs/pull/N/head gone and
        a refs/pull/N/merge that contradicts the head: a fresh listing's merge ref still decides (exit status 1, NOT
        READY), with --only imports and in a full run."""
        r = self.remote
        other = r.pull(410, {"notes.txt": "other\n"})
        listing, fetch = preflight.Git.pull_refs, preflight.Git.fetch

        def run(number: int, *args: str) -> tuple[int, str]:
            head = r.pull(number, {"library/MathlibExt/A.lean": f"namespace Foo\ndef a := {number}\nend Foo\n"})
            listings, ref_fetches = [], []

            def listed(git_, numbers):
                refs = listing(git_, numbers)
                listings.append(numbers)
                if len(listings) == 2:  # its head ref gone, and a merge ref that merges another head
                    git(r.path, "update-ref", "-d", f"refs/pull/{number}/head")
                    self.merge_ref(number, other)
                return refs

            def fetched(git_, refspecs):
                if refspecs[0].startswith("+refs/pull/"):
                    ref_fetches.append(refspecs)
                    if len(ref_fetches) == 1:
                        raise preflight.Failure("git fetch: a failure that passes")
                return fetch(git_, refspecs)

            with mock.patch.object(preflight.Git, "pull_refs", autospec=True, side_effect=listed), \
                    mock.patch.object(preflight.Git, "fetch", autospec=True, side_effect=fetched):
                status, out = self.cli(number, head, [], *args)
            self.assertEqual((len(listings), len(ref_fetches)), (3, 2))  # no third fetch by a pull ref
            return status, out

        for number, args in ((411, ["--only", "imports"]), (412, [])):
            status, out = run(number, *args)
            self.assertEqual(status, 1, out)
            self.assertIn("FAIL  heads", out)
            self.assertIn(f"is not the second parent of refs/pull/{number}/merge", out)

    def test_its_own_head_without_its_pull_ref(self):
        """This pull request without refs/pull/N/head: its head is fetched by its commit, checked against
        refs/pull/N/merge, or alone when GitHub has no such ref (it drops it while a pull request conflicts)."""
        r = self.remote
        head = r.pull(404, {"library/MathlibExt/A.lean": "namespace Foo\ndef a := 404\nend Foo\n"})
        git(r.path, "update-ref", "-d", "refs/pull/404/head")
        self.merge_ref(404, head)
        facts, asked = self.heads(404, head, [], frozenset({"conflicts"}))
        self.assertEqual((asked[-2:], "unread_heads" in facts, facts["simulation"]["main"]["clean"]),
                         ([head, git(r.path, "rev-parse", "refs/pull/404/merge")], False, True))
        git(r.path, "update-ref", "-d", "refs/pull/404/merge")
        facts, _ = self.heads(404, head, [], frozenset({"imports"}))
        self.assertEqual((facts.get("unread_heads"), facts["imports"]["found"]), (None, []))

    def test_its_own_change_to_code_that_main_changed_too(self):
        r = self.remote
        r.write({"scripts/x.py": "lo = 0\nmid = 1\nhi = 12\n"})
        tested = r.commit("Merge pull request #360 from x")
        head = r.pull(361, {"scripts/x.py": "lo = 0\nmid = 1\nhi = 13\n"}, base=tested)
        git(r.path, "checkout", "-q", "main")
        r.write({"scripts/x.py": "lo = 1\nmid = 1\nhi = 12\n"})
        main = r.commit("Merge pull request #362 from x")  # another line of the same file, after CI
        self.git.ensure()
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        facts = {"base": "main", "queue": {"entries": []}, "check_workflows": []}
        preflight.compute(self.git, facts, 361, head, main)
        self.assertEqual(facts["changed_dependencies"], ["scripts/x.py"])

    def test_its_own_change_counts_when_main_made_it_too(self):
        r = self.remote
        ci = ".github/workflows/ci.yml"
        r.write({ci: WORKFLOWS[ci] + "    steps:\n      - run: python3 scripts/check.py\n", "scripts/check.py": "pass\n"})
        base = r.commit("Merge pull request #325 from x")
        edit = r.pull(327, {"scripts/check.py": "print(1)\n"}, base=base)
        git(r.path, "checkout", "-q", "main")
        r.write({"scripts/check.py": "print(1)\n"})
        main = r.commit("Merge pull request #328 from x")  # main makes the same change as #327
        self.git.ensure()
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        facts = {"base": "main", "ci": None, "queue": {"entries": []}, "check_workflows": [ci]}
        preflight.compute(self.git, facts, 327, edit, main)
        self.assertEqual(facts["changed_dependencies"], ["scripts/check.py"])  # its runs used its own copy

    def test_its_own_change_to_a_workflow_and_to_a_mode(self):
        r = self.remote
        git(r.path, "config", "core.fileMode", "false")
        ci = ".github/workflows/ci.yml"
        r.write({ci: WORKFLOWS[ci] + "    steps:\n      - run: tools/lint\n", "tools/lint": "#!/bin/sh\ntrue\n"})
        git(r.path, "update-index", "--chmod=+x", "tools/lint")
        base = r.commit("Merge pull request #340 from x")
        workflow = r.pull(341, {ci: WORKFLOWS[ci] + "    steps:\n      - run: tools/lint --strict\n"}, base=base)
        git(r.path, "checkout", "-q", "--detach", base)
        r.write({"tools/lint": "#!/bin/sh\nfalse\n"})
        git(r.path, "update-index", "--chmod=-x", "tools/lint")
        both = r.commit("pull 342")  # its text and its mode
        git(r.path, "update-ref", "refs/pull/342/head", both)
        git(r.path, "checkout", "-q", "main")
        r.write({ci: WORKFLOWS[ci] + "    steps:\n      - run: tools/lint --strict\n"})
        git(r.path, "update-index", "--chmod=-x", "tools/lint")
        main = r.commit("Merge pull request #343 from x")  # main makes #341's change and drops the bit too
        self.git.ensure()
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        for number, head, changed in ((341, workflow, "changed_workflows"), (342, both, "changed_dependencies")):
            facts = {"base": "main", "ci": None, "queue": {"entries": []}, "check_workflows": [ci]}
            preflight.compute(self.git, facts, number, head, main)
            self.assertEqual(facts[changed], [ci] if number == 341 else ["tools/lint"], number)

    def test_generated_names_alone_are_looked_up_in_main(self):
        r = self.remote
        head = r.pull(355, {"library/MathlibExt/R.lean": "namespace Outer.Inner\nattribute [reassoc] foo\nend Outer.Inner\n"})
        self.fetch(355)

        def result() -> dict:
            main = self.git.rev_parse("refs/preflight/main")
            alone = self.git.commit_tree(self.git.merge_tree(main, head)["tree"], [main], "candidate")
            return preflight.find_duplicates(self.git, main, main, [{"before": main, "after": alone, "entries": []}],
                                             [], preflight.head_changes(self.git, main, [head]))
        first = result()
        self.assertEqual((first["names"], first["places"], first["unpredictable"]), (0, True, []))  # none exists yet
        r.write({"library/MathlibExt/Assoc.lean": "namespace Outer\ndef foo_assoc := 1\nend Outer\n"})
        r.commit("Merge pull request #356 from x")  # main declares one of the names it may generate
        self.fetch()
        self.assertEqual(result()["unpredictable"], ["Outer.foo_assoc, which an attribute command may generate, if its "
                                                     "target resolves there"])
        verdict = preflight.evaluate(dict(ready_facts(only=["duplicates"]), duplicates=result()), NOW)
        self.assertFalse(verdict["ready"])

    def test_names_that_any_merge_places(self):
        r = self.remote
        new = {"library/MathlibExt/New.lean": "namespace Foo\ndef a := 2\nend Foo\n"}
        head = r.pull(353, new)
        ahead = r.pull(354, new)  # a queued pull request with the same file
        self.fetch(353, 354)
        main = self.git.rev_parse("refs/preflight/main")
        with_ahead = self.git.merge_tree(main, ahead)
        tip = self.git.commit_tree(with_ahead["tree"], [main], "queue")
        both = self.git.commit_tree(self.git.merge_tree(tip, head)["tree"], [tip], "candidate")
        alone = self.git.commit_tree(self.git.merge_tree(main, head)["tree"], [main], "candidate alone")
        entries = [{"number": 354, "position": 1, "head": ahead}]
        changes = preflight.head_changes(self.git, main, [head, ahead])
        merges = [{"before": tip, "after": both, "entries": ["#354"]},  # it places nothing there...
                  {"before": main, "after": alone, "entries": []}]  # ...but Foo.a where #354 leaves first
        result = preflight.find_duplicates(self.git, main, main, merges, entries, changes)
        self.assertEqual(result["names"], 1)
        verdict = preflight.evaluate(dict(ready_facts(only=["duplicates"]), duplicates=dict(result, ci_unknown="x")), NOW)
        self.assertFalse(verdict["ready"])

    def test_merges_are_kept(self):
        r = self.remote
        left = r.pull(295, {"library/MathlibExt/K1.lean": "def k1 := 1\n"})
        right = r.pull(296, {"library/MathlibExt/K2.lean": "def k2 := 2\n"})
        self.fetch(295, 296)
        merges = []
        real = self.git.run
        with mock.patch.object(self.git, "run", side_effect=lambda *a, **k: (merges.append(a) if "merge-tree" in a else None)
                               or real(*a, **k)):
            first = self.git.merge_tree(left, right)
            self.assertEqual(self.git.merge_tree(left, right), first)
        self.assertEqual(len(merges), 1)  # the same two commits merge once
        key = next(k for k in self.git.cache.entries if k.startswith("merge:"))
        self.git.cache.put(key, dict(first, tree="0" * 39 + "1"))  # a tree the clone no longer has
        self.assertEqual(self.git.merge_tree(left, right), first)  # merged again

    def test_compute_finds_a_queued_head_inside_the_candidate(self):
        r = self.remote
        lower = r.pull(112, {"library/MathlibExt/L.lean": "namespace Foo\ndef low := 1\nend Foo\n"})
        upper = r.pull(113, {"library/MathlibExt/U.lean": "namespace Foo\ndef up := 1\nend Foo\n"}, base=lower)
        facts = {"base": "main", "ci": None, "queue": {"entries": [{"number": 112, "position": 1, "head": lower}]}}
        self.git.ensure()
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        preflight.compute(self.git, facts, 113, upper, self.git.rev_parse("refs/preflight/main"))
        self.assertEqual(facts["contains_queued"], [112])  # an upper branch of a stack whose lower PR is queued

    def test_blob_sizes_are_bounded(self):
        r = self.remote
        head = r.pull(114, {"library/MathlibExt/Big.lean": "-- " + "x" * 2000 + "\n"})
        self.fetch(114)
        oid = self.git.out("rev-parse", f"{head}:library/MathlibExt/Big.lean")
        self.git.prefetch({oid})
        with mock.patch.object(preflight, "MAX_BLOB_BYTES", 1000), self.assertRaises(preflight.Failure):
            self.git.blobs({oid})
        with mock.patch.object(preflight, "MAX_BLOBS_BYTES", 1000), self.assertRaises(preflight.Failure):
            self.git.blobs({oid})
        self.assertIn(oid, self.git.blobs({oid}))
        small = r.pull(115, {"library/MathlibExt/Small.lean": "-- " + "y" * 900 + "\n"})
        self.fetch(115)
        other = self.git.out("rev-parse", f"{small}:library/MathlibExt/Small.lean")
        self.git.prefetch({other})
        fresh = preflight.Git(self.git.dir, self.git.url)
        with mock.patch.object(preflight, "MAX_BLOBS_BYTES", 2500):
            fresh.blobs({oid})
            fresh.blobs({oid})  # the same file again costs nothing more
            with self.assertRaises(preflight.Failure):  # one run's budget, across batches
                fresh.blobs({other})

    def test_merges_use_the_attributes_of_main(self):
        r = self.remote
        body = "".join(f"line {i}\n" for i in range(1, 12))
        r.write({".gitattributes": "f.txt -merge\n", "f.txt": body})
        base = r.commit("Merge pull request #116 from x")
        r.write({"f.txt": body.replace("line 1\n", "first\n")})
        main = r.commit("Merge pull request #117 from x")
        head = r.pull(118, {"f.txt": body.replace("line 11\n", "last\n")}, base=base)
        self.fetch(118)
        supported = self.git.run("--attr-source=" + preflight.EMPTY_TREE, "version", check=False).returncode == 0
        if supported:  # git 2.41 or later
            self.assertFalse(self.git.merge_tree(main, head)["clean"])  # as GitHub merges it: -merge makes a conflict
        self.git.attr_source = False  # a git without --attr-source refuses rather than merge the text
        with self.assertRaises(preflight.Failure):
            self.git.merge_tree(main, head)
        quoted = r.pull(119, {"Étale/.gitattributes": "f.txt -merge\n"}, base=r.main)  # only a path git quotes
        self.fetch(119)
        with self.assertRaises(preflight.Failure):
            self.git.merge_tree(quoted, head)

    def test_merges_ignore_the_users_attributes(self):
        r = self.remote
        r.write({"notes.txt": "base\n"})
        base = r.commit("Merge pull request #124 from x")
        r.write({"notes.txt": "main\n"})
        main = r.commit("Merge pull request #125 from x")
        head = r.pull(126, {"notes.txt": "pr\n"}, base=base)
        self.fetch(126)
        home = Path(self.tmp.name, "xdg")
        (home / "git").mkdir(parents=True)
        (home / "git" / "attributes").write_text("notes.txt merge=union\n")  # would make the conflict merge
        with mock.patch.dict(os.environ, {"XDG_CONFIG_HOME": str(home)}):
            influenced = preflight.Git(self.git.dir, self.git.url)
        self.assertEqual(influenced.merge_tree(main, head)["clean"], self.git.merge_tree(main, head)["clean"])
        self.assertFalse(influenced.merge_tree(main, head)["clean"])

    def test_parsers_whose_names_may_meet(self):
        r = self.remote
        plain = r.pull(137, {"library/MathlibExt/Pa1.lean": 'namespace N\nsyntax "quuxprobe" : term\nend N\n'})
        suffixed = r.pull(138, {"library/MathlibExt/Pa2.lean": 'namespace N\nsyntax "quuxprobe_1" : term\nend N\n'})
        dotted = r.pull(139, {"library/MathlibExt/Pa3.lean": 'namespace N\nsyntax "alpha.beta" : term\nend N\n'})
        theorem = r.pull(140, {"library/MathlibExt/Pa4.lean": "namespace N\ntheorem «termAlpha.beta» : True := trivial\nend N\n"})
        self.fetch(137, 138, 139, 140)
        main = self.git.rev_parse("refs/preflight/main")
        for (queued, number), head in (((plain, 137), suffixed), ((suffixed, 138), plain)):  # both orders
            result = self.duplicates(main, [{"number": number, "position": 1, "head": queued}], head)
            self.assertEqual(len(result["unpredictable"]), 1, result)  # termQuuxprobe_1 may be either one's
            self.assertEqual(result["found"], [])
        result = self.duplicates(main, [{"number": 139, "position": 1, "head": dotted}], theorem)
        self.assertIn("N.«termAlpha.beta»", result["unpredictable"][0])  # one component, dot and all

    def test_quoted_parser_and_category_names(self):
        r = self.remote
        parser = r.pull(145, {"library/MathlibExt/Q1.lean": 'namespace N\nsyntax (name := «two words») "probe" : term\nend N\n'})
        theorem = r.pull(146, {"library/MathlibExt/Q2.lean": "namespace N\ntheorem «two words» : True := trivial\nend N\n"})
        category = r.pull(147, {"library/MathlibExt/Q3.lean": "declare_syntax_cat «two words»\n"})
        twin = r.pull(148, {"library/MathlibExt/Q4.lean": "declare_syntax_cat «two words»\n"})
        self.fetch(145, 146, 147, 148)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h, name in (((parser, 145), theorem, "N.«two words»"), ((theorem, 146), parser, "N.«two words»"),
                                     ((category, 147), twin, "Lean.Parser.Category.«two words»")):
            found = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)["found"]
            self.assertEqual([(d["name"], d["source"]) for d in found], [(name, f"#{number}")])
        names = [n.split("#")[0] for n, _ in preflight.declarations('syntax (name := ) "x" : term\n')]
        self.assertEqual(names, ["?gen:syntax:syntax"])  # an explicit name it cannot read is not guessed at

    def test_unknown_parsers_against_predicted_ones(self):
        r = self.remote
        unknown = r.pull(149, {"library/MathlibExt/U1.lean": 'namespace N\nsyntax "probe" many(term) : term\nend N\n'})
        predicted = r.pull(150, {"library/MathlibExt/U2.lean": 'namespace N\nsyntax "probe" term : term\nend N\n'})
        dotted = r.pull(151, {"library/MathlibExt/U3.lean": "namespace N\ntheorem «a.b» : True := trivial\nend N\n"})
        self.fetch(149, 150, 151)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h in (((unknown, 149), predicted), ((predicted, 150), unknown), ((unknown, 149), dotted)):
            result = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)
            self.assertTrue(result["unpredictable"], (number, result))  # both may be termProbe_: a hand check

    def test_scoped_notations_may_meet(self):
        r = self.remote
        queued = r.pull(152, {"library/MathlibExt/Sc1.lean": 'scoped[N] notation "‖" x "‖" => x\n'})
        head = r.pull(153, {"library/MathlibExt/Sc2.lean": 'namespace N\nscoped notation "‖" y "‖" => y\nend N\n'})
        self.fetch(152, 153)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h in (((queued, 152), head), ((head, 153), queued)):
            result = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)
            self.assertTrue(any("N.«term‖_‖»" in item for item in result["unpredictable"]), result)

    def test_simps_on_a_quoted_name(self):
        r = self.remote
        queued = r.pull(154, {"library/MathlibExt/Sm1.lean": "namespace N\n@[simps apply] def «my.e» : Nat ≃ Nat := Equiv.refl _\nend N\n"})
        head = r.pull(155, {"library/MathlibExt/Sm2.lean": "namespace N\ntheorem «my.e_apply» : True := trivial\nend N\n"})
        self.fetch(154, 155)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h in (((queued, 154), head), ((head, 155), queued)):  # both orders: a hand check
            result = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)
            self.assertTrue(result["unpredictable"], (number, result))

    def test_nested_helpers_and_shared_lines(self):
        r = self.remote
        nested = r.pull(162, {"library/MathlibExt/Nh1.lean": "def f := g 1\nwhere\n  g (n : Nat) : Nat := h n\n  where\n    h (m : Nat) : Nat := m\n"})
        explicit = r.pull(163, {"library/MathlibExt/Nh2.lean": "def f.g.h : Nat := 2\n"})
        shared = r.pull(164, {"library/MathlibExt/Nh3.lean": "namespace N\ndef a := 1 def b := 2\nend N\n"})
        named = r.pull(165, {"library/MathlibExt/Nh4.lean": "namespace N\ndef b := 3\nend N\n"})
        self.fetch(162, 163, 164, 165)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h in (((nested, 162), explicit), ((explicit, 163), nested)):
            found = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)["found"]
            self.assertEqual([(d["name"], d["source"]) for d in found], [("f.g.h", f"#{number}")])
        result = self.duplicates(main, [{"number": 164, "position": 1, "head": shared}], named)
        self.assertTrue(result["unpredictable"], result)  # its second command may declare N.b

    def test_shared_lines_parsers_and_quoted_let_rec(self):
        r = self.remote
        shared = r.pull(177, {"library/MathlibExt/Pl1.lean": "namespace N\ndef a := 1 def termQuuxprobe := 2\nend N\n"})
        parser = r.pull(178, {"library/MathlibExt/Pl2.lean": 'namespace N\nsyntax "quuxprobe" : term\nend N\n'})
        rec = r.pull(179, {"library/MathlibExt/Pl3.lean": "namespace N\ndef f : Nat :=\n  let rec «two words» : Nat := 1\n  1\nend N\n"})
        explicit = r.pull(180, {"library/MathlibExt/Pl4.lean": "def N.f.«two words» : Nat := 3\n"})
        self.fetch(177, 178, 179, 180)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h in (((shared, 177), parser), ((parser, 178), shared)):  # both orders: a hand check
            result = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)
            self.assertTrue(result["unpredictable"], (number, result))
        for (q, number), h in (((rec, 179), explicit), ((explicit, 180), rec)):
            found = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)["found"]
            self.assertEqual([(d["name"], d["source"]) for d in found], [("N.f.«two words»", f"#{number}")])

    def test_duplicate_scan_parses_each_blob_once(self):
        r = self.remote
        same = "namespace Same\ndef many := 1\nend Same\n"
        queued = r.pull(185, {f"library/MathlibExt/Same{i}.lean": same for i in range(24)})
        head = r.pull(186, {"library/MathlibExt/Mine.lean": "def mine := 1\n"})
        self.fetch(185, 186)
        main = self.git.rev_parse("refs/preflight/main")
        real = preflight.declarations
        with mock.patch.object(preflight, "declarations", side_effect=real) as parse:
            self.duplicates(main, [{"number": 185, "position": 1, "head": queued}], head)
        self.assertLessEqual(sum(1 for call in parse.call_args_list if call.args[0] == same), 1)

    def test_an_unknown_command_may_declare_any_name(self):
        r = self.remote
        hashed = r.pull(200, {"library/MathlibExt/Mc3.lean": "namespace N\n#emit_def dup\nend N\n"})
        self.fetch(200)
        macro = r.pull(181, {"library/MathlibExt/Mc1.lean": "namespace N\nmy_macro dup\nend N\n"})
        plain = r.pull(182, {"library/MathlibExt/Mc2.lean": "def dup := 2\n"})
        self.fetch(181, 182)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h in (((macro, 181), plain), ((plain, 182), macro), ((hashed, 200), plain), ((plain, 182), hashed)):
            result = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)
            self.assertTrue(result["unpredictable"], (number, result))

    def test_an_end_on_a_shared_line_and_quoted_helpers(self):
        r = self.remote
        ended = r.pull(170, {"library/MathlibExt/E5.lean": "namespace N\ndef a := 1 end N\ndef dup := 1\n"})
        root = r.pull(171, {"library/MathlibExt/E6.lean": "def dup := 2\n"})
        quoted = r.pull(172, {"library/MathlibExt/E7.lean": "namespace N\ndef f := 1\nwhere\n  «two words» : Nat := 2\nend N\n"})
        explicit = r.pull(173, {"library/MathlibExt/E8.lean": "def N.f.«two words» : Nat := 3\n"})
        self.fetch(170, 171, 172, 173)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h in (((ended, 170), root), ((root, 171), ended)):  # both orders: a hand check
            result = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)
            self.assertTrue(result["unpredictable"] or result["found"], (number, result))
        for (q, number), h in (((quoted, 172), explicit), ((explicit, 173), quoted)):
            found = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)["found"]
            self.assertEqual([(d["name"], d["source"]) for d in found], [("N.f.«two words»", f"#{number}")])

    def test_module_local_names_clash_only_in_one_file(self):
        r = self.remote
        one = r.pull(187, {"library/WantedExt/W1.lean": "namespace N\ninstance_wanted instLocal : Inhabited Nat\nend N\n"})
        two = r.pull(188, {"library/WantedExt/W2.lean": "namespace N\ninstance_wanted instLocal : Inhabited Nat\nend N\n"})
        r.write({"library/WantedExt/W3.lean": "namespace N\n" + FILLER + "end N\n"})
        base = r.commit("Merge pull request #189 from x")
        top = r.pull(190, {"library/WantedExt/W3.lean": "namespace N\ntheorem_wanted shared : True\n" + FILLER + "end N\n"}, base=base)
        bottom = r.pull(191, {"library/WantedExt/W3.lean": "namespace N\n" + FILLER + "theorem_wanted shared : True\nend N\n"}, base=base)
        self.fetch(187, 188, 190, 191)
        main = self.git.rev_parse("refs/preflight/main")
        apart = self.duplicates(main, [{"number": 187, "position": 1, "head": one}], two)
        self.assertEqual(apart["found"], [])  # private placeholders in two modules do not clash
        together = self.duplicates(base, [{"number": 190, "position": 1, "head": top}], bottom)
        self.assertEqual([(d["name"], d["source"]) for d in together["found"]], [("N.shared", "#190")])  # one file

    def test_an_attribute_command_collides(self):
        r = self.remote
        queued = r.pull(193, {"library/MathlibExt/At1.lean": "namespace N\ntheorem foo : True := trivial\nattribute [reassoc] foo\nend N\n"})
        head = r.pull(194, {"library/MathlibExt/At2.lean": "namespace N\ntheorem foo_assoc : True := trivial\nend N\n"})
        self.fetch(193, 194)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h in (((queued, 193), head), ((head, 194), queued)):
            found = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)["found"]
            self.assertEqual([(d["name"], d["source"]) for d in found], [("N.foo_assoc", f"#{number}")])

    def test_module_local_names_in_every_file_and_spelling(self):
        r = self.remote
        r.write({"library/WantedExt/Z.lean": "namespace N\n" + FILLER + "end N\n"})
        base = r.commit("Merge pull request #195 from x")
        top = r.pull(196, {"library/WantedExt/Z.lean": "namespace N\nprivate def «dup» := 1\n" + FILLER + "end N\n"}, base=base)
        bottom = r.pull(197, {"library/WantedExt/Z.lean": "namespace N\n" + FILLER + "private def dup := 2\nend N\n",
                              "library/WantedExt/A.lean": "namespace N\nprivate def dup := 3\nend N\n"}, base=base)
        self.fetch(196, 197)
        found = self.duplicates(base, [{"number": 196, "position": 1, "head": top}], bottom)["found"]
        self.assertEqual([(d["name"], d["source"], d["path"]) for d in found], [("N.dup", "#196", "library/WantedExt/Z.lean")])

    def test_possible_names_from_an_attribute_command(self):
        r = self.remote
        maybe = r.pull(198, {"library/MathlibExt/Pa5.lean": "namespace Outer\nopen Inner\nattribute [reassoc] foo\nend Outer\n"})
        explicit = r.pull(199, {"library/MathlibExt/Pa6.lean": "theorem Outer.Inner.foo_assoc : True := trivial\n"})
        self.fetch(198, 199)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h in (((maybe, 198), explicit), ((explicit, 199), maybe)):  # both orders: a hand check
            result = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)
            self.assertEqual(result["found"], [])
            self.assertTrue(result["unpredictable"], (number, result))
        self.assertEqual([n.split("#")[0] for n, _ in preflight.declarations("attribute [reassoc] 1x\n")],
                         ["?gen:attribute:1x"])  # a target it cannot read

    def test_possible_attribute_names_against_parsers(self):
        r = self.remote
        attr = r.pull(201, {"library/MathlibExt/Ap1.lean": "namespace N\nattribute [reassoc] termProbe\nend N\n"})
        parser = r.pull(202, {"library/MathlibExt/Ap2.lean": 'namespace N\nsyntax "probe_assoc" : term\nend N\n'})
        self.fetch(201, 202)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h in (((attr, 201), parser), ((parser, 202), attr)):  # both orders: a hand check
            result = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)
            self.assertEqual(result["found"], [])
            self.assertTrue(result["unpredictable"], (number, result))

    def test_reserved_equation_names(self):
        r = self.remote
        definition = r.pull(205, {"library/MathlibExt/Eq1.lean": "namespace N\ndef f : Nat → Nat\n  | 0 => 0\n  | n + 1 => n\nend N\n"})
        explicit = r.pull(206, {"library/MathlibExt/Eq2.lean": "theorem N.f.eq_1 : True := trivial\n"})
        self.fetch(205, 206)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h in (((definition, 205), explicit), ((explicit, 206), definition)):  # both orders
            result = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)
            self.assertEqual(result["found"], [])
            self.assertTrue(any("reserves" in item for item in result["unpredictable"]), (number, result))

    def test_reserved_equation_names_of_helpers(self):
        r = self.remote
        helper = r.pull(207, {"library/MathlibExt/Eq3.lean": "namespace N\ndef f : Nat := go 1\nwhere\n  go : Nat → Nat\n"
                                                     "    | 0 => 0\n    | n + 1 => go n\nend N\n"})
        explicit = r.pull(208, {"library/MathlibExt/Eq4.lean": "theorem N.f.go.eq_1 : True := trivial\n"})
        self.fetch(207, 208)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h in (((helper, 207), explicit), ((explicit, 208), helper)):  # both orders
            result = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)
            self.assertTrue(any("N.f.go.eq_1" in item for item in result["unpredictable"]), (number, result))

    def test_an_unknown_command_against_possible_names(self):
        r = self.remote
        macro = r.pull(203, {"library/MathlibExt/Um1.lean": "namespace N\nemit_assoc termProbe\nend N\n"})
        attr = r.pull(204, {"library/MathlibExt/Um2.lean": "namespace N\nattribute [reassoc] termProbe\nend N\n"})
        self.fetch(203, 204)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h in (((macro, 203), attr), ((attr, 204), macro)):  # both orders: a hand check
            result = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)
            self.assertTrue(result["unpredictable"], (number, result))

    def test_a_field_label_whatever_its_visibility(self):
        r = self.remote
        body = "".join(f"  f{i} : Nat\n" for i in range(8))
        r.write({"library/MathlibExt/Pv.lean": "namespace N\nstructure S where\n  a : Nat\n" + body + "end N\n"})
        base = r.commit("Merge pull request #229 from x")
        top = r.pull(230, {"library/MathlibExt/Pv.lean": "namespace N\nstructure S where\n  private x : Nat\n  a : Nat\n" + body + "end N\n"}, base=base)
        bottom = r.pull(231, {"library/MathlibExt/Pv.lean": "namespace N\nstructure S where\n  a : Nat\n" + body + "  x : Nat\nend N\n"}, base=base)
        self.fetch(230, 231)
        for (q, number), h in (((top, 230), bottom), ((bottom, 231), top)):  # private against public, both orders
            found = self.duplicates(base, [{"number": number, "position": 1, "head": q}], h)["found"]
            self.assertEqual([(d["name"], d["source"]) for d in found], [("N.S.x", f"#{number}")])

    def test_a_parent_projection_is_a_label(self):
        r = self.remote
        body = "".join(f"  f{i} : Nat\n" for i in range(8))
        start = "namespace N\nstructure P where\n  p : Nat\n"
        r.write({"library/MathlibExt/Pp.lean": start + "structure S where\n  a : Nat\n" + body + "end N\n"})
        base = r.commit("Merge pull request #238 from x")
        parent = r.pull(239, {"library/MathlibExt/Pp.lean": start + "structure S extends P where\n  a : Nat\n" + body + "end N\n"}, base=base)
        field = r.pull(240, {"library/MathlibExt/Pp.lean": start + "structure S where\n  a : Nat\n" + body + "  private toP : Nat\nend N\n"}, base=base)
        self.fetch(239, 240)
        for (q, number), h in (((parent, 239), field), ((field, 240), parent)):  # both orders
            found = self.duplicates(base, [{"number": number, "position": 1, "head": q}], h)["found"]
            self.assertEqual([(d["name"], d["source"]) for d in found], [("N.S.toP", f"#{number}")])

    def test_an_unreadable_field_line_against_a_private_field(self):
        r = self.remote
        body = "".join(f"  f{i} : Nat\n" for i in range(8))
        r.write({"library/MathlibExt/Pu.lean": "namespace N\nstructure S where\n  a0 : Nat\n" + body + "end N\n"})
        base = r.commit("Merge pull request #243 from x")
        groups = r.pull(244, {"library/MathlibExt/Pu.lean": "namespace N\nstructure S where\n  (a : Nat) (x : Nat)\n  a0 : Nat\n" + body + "end N\n"}, base=base)
        private = r.pull(245, {"library/MathlibExt/Pu.lean": "namespace N\nstructure S where\n  a0 : Nat\n" + body + "  private x : Nat\nend N\n"}, base=base)
        self.fetch(244, 245)
        for (q, number), h in (((groups, 244), private), ((private, 245), groups)):  # both orders: a hand check
            result = self.duplicates(base, [{"number": number, "position": 1, "head": q}], h)
            self.assertTrue(result["unpredictable"] or result["found"], (number, result))

    def test_a_named_parent_projection_is_a_label(self):
        r = self.remote
        body = "".join(f"  f{i} : Nat\n" for i in range(8))
        start = "namespace N\nstructure P where\n  p : Nat\n"
        r.write({"library/MathlibExt/Pn.lean": start + "structure S where\n  a : Nat\n" + body + "end N\n"})
        base = r.commit("Merge pull request #246 from x")
        parent = r.pull(247, {"library/MathlibExt/Pn.lean": start + "structure S extends parentPart : P where\n  a : Nat\n" + body + "end N\n"}, base=base)
        field = r.pull(248, {"library/MathlibExt/Pn.lean": start + "structure S where\n  a : Nat\n" + body + "  private parentPart : Nat\nend N\n"}, base=base)
        self.fetch(247, 248)
        for (q, number), h in (((parent, 247), field), ((field, 248), parent)):  # both orders
            found = self.duplicates(base, [{"number": number, "position": 1, "head": q}], h)["found"]
            self.assertEqual([(d["name"], d["source"]) for d in found], [("N.S.parentPart", f"#{number}")])

    def test_an_unreadable_field_line_in_two_files(self):
        r = self.remote
        body = "".join(f"  f{i} : Nat\n" for i in range(8))
        r.write({"library/MathlibExt/Za.lean": "namespace N\nstructure S where\n  a0 : Nat\n" + body + "end N\n",
                 "library/MathlibExt/Aa.lean": "namespace N\nprivate structure S where\n  b0 : Nat\nend N\n"})  # the same N.S, first
        base = r.commit("Merge pull request #249 from x")
        groups = r.pull(250, {"library/MathlibExt/Za.lean": "namespace N\nstructure S where\n  (a : Nat) (x : Nat)\n  a0 : Nat\n" + body + "end N\n",
                              "library/MathlibExt/Aa.lean": "namespace N\nprivate structure S where\n  (a : Nat) (x : Nat)\n  b0 : Nat\nend N\n"}, base=base)
        private = r.pull(251, {"library/MathlibExt/Za.lean": "namespace N\nstructure S where\n  a0 : Nat\n" + body + "  private x : Nat\nend N\n"}, base=base)
        self.fetch(250, 251)
        for (q, number), h in (((groups, 250), private), ((private, 251), groups)):  # an unrelated file aside, both orders
            result = self.duplicates(base, [{"number": number, "position": 1, "head": q}], h)
            self.assertTrue(result["unpredictable"] or result["found"], (number, result))

    def test_a_command_elaborator_that_changes(self):
        r = self.remote
        r.write({"library/MathlibExt/Infra.lean": "namespace N\nelab_rules : command\n  | `(emit_dup) => addDecl `N.oldName\nend N\n",
                 "library/MathlibExt/Use.lean": "namespace N\nemit_dup\nend N\n"})
        base = r.commit("Merge pull request #274 from x")
        changed = r.pull(275, {"library/MathlibExt/Infra.lean": "namespace N\nelab_rules : command\n  | `(emit_dup) => addDecl `N.dup\nend N\n"}, base=base)
        same = r.pull(276, {"library/MathlibExt/Infra.lean": "namespace N\nelab_rules : command\n  | `(emit_dup) => addDecl `N.oldName\nend N\n-- note\n"}, base=base)
        candidate = r.pull(277, {"library/MathlibExt/New.lean": "namespace N\ndef dup := 1\nend N\n"}, base=base)
        self.fetch(275, 276, 277)
        result = self.duplicates(base, [{"number": 275, "position": 1, "head": changed}], candidate)
        self.assertTrue(any("elab_rules" in item for item in result["unpredictable"]), result)  # consumers unchanged, still a hand check
        result = self.duplicates(base, [{"number": 276, "position": 1, "head": same}], candidate)
        self.assertFalse(any("elab_rules" in item for item in result["unpredictable"]), result)  # the same elaborator

    def test_a_parent_that_may_be_an_alias(self):
        r = self.remote
        body = "".join(f"  f{i} : Nat\n" for i in range(8))
        start = "namespace N\nstructure Parent where\n  p : Nat\nabbrev Alias := Parent\n"
        r.write({"library/MathlibExt/Al.lean": start + "structure S where\n  a : Nat\n" + body + "end N\n"})
        base = r.commit("Merge pull request #269 from x")
        alias = r.pull(270, {"library/MathlibExt/Al.lean": start + "structure S extends Alias where\n  a : Nat\n" + body + "end N\n"}, base=base)
        explicit = r.pull(271, {"library/MathlibExt/Al2.lean": "def N.S.toParent : Nat := 0\n"}, base=base)
        self.fetch(270, 271)
        for (q, number), h in (((alias, 270), explicit), ((explicit, 271), alias)):  # both orders: a hand check
            result = self.duplicates(base, [{"number": number, "position": 1, "head": q}], h)
            self.assertTrue(any("toParent" in item for item in result["unpredictable"]), (number, result))

    def test_a_lowercase_parent_and_no_self_match(self):
        r = self.remote
        body = "".join(f"  f{i} : Nat\n" for i in range(8))
        start = "namespace N\nstructure lower where\n  p : Nat\nabbrev Alias := lower\n"
        r.write({"library/MathlibExt/Lw.lean": start + "structure S where\n  a : Nat\n" + body + "end N\n"})
        base = r.commit("Merge pull request #278 from x")
        alias = r.pull(279, {"library/MathlibExt/Lw.lean": start + "structure S extends Alias where\n  a : Nat\n" + body + "end N\n"}, base=base)
        explicit = r.pull(280, {"library/MathlibExt/Lw2.lean": "def N.S.tolower : Nat := 0\n"}, base=base)
        plain = r.pull(281, {"library/MathlibExt/Lw3.lean": "namespace M\nstructure P where\n  p : Nat\nstructure S extends P where\n  a : Nat\nend M\n"}, base=base)
        self.fetch(279, 280, 281)
        result = self.duplicates(base, [{"number": 279, "position": 1, "head": alias}], explicit)
        self.assertTrue(any("tolower" in item for item in result["unpredictable"]), result)  # Lean does not capitalise
        result = self.duplicates(base, [], plain)  # an empty queue: its own projection is no evidence
        self.assertEqual((result["found"], result["unpredictable"]), ([], set()) if isinstance(result["unpredictable"], set) else ([], []))

    def test_a_long_file_reads_in_linear_time(self):
        text = "namespace N\n" + "emit_noop\n" * 20000 + "end N\n"
        start = time.monotonic()
        self.assertEqual(len(preflight.declarations(text)), 20000)
        self.assertLess(time.monotonic() - start, 10)

    def test_private_fields_clash_in_one_file(self):
        r = self.remote
        r.write({"library/MathlibExt/Pf.lean": "namespace N\nstructure S where\n  a : Nat\n" + "".join(f"  f{i} : Nat\n" for i in range(8)) + "end N\n"})
        base = r.commit("Merge pull request #221 from x")
        top = r.pull(222, {"library/MathlibExt/Pf.lean": "namespace N\nstructure S where\n  private x : Nat\n  a : Nat\n"
                           + "".join(f"  f{i} : Nat\n" for i in range(8)) + "end N\n"}, base=base)
        bottom = r.pull(223, {"library/MathlibExt/Pf.lean": "namespace N\nstructure S where\n  a : Nat\n"
                              + "".join(f"  f{i} : Nat\n" for i in range(8)) + "  private x : Nat\nend N\n"}, base=base)
        self.fetch(222, 223)
        found = self.duplicates(base, [{"number": 222, "position": 1, "head": top}], bottom)["found"]
        self.assertEqual([(d["name"], d["source"]) for d in found], [("N.S.x", "#222")])

    def test_no_lean_changes_need_no_index_of_main(self):
        r = self.remote
        head = r.pull(192, {"notes.txt": "n\n"})
        self.fetch(192)
        main = self.git.rev_parse("refs/preflight/main")
        with mock.patch.object(preflight, "main_names", side_effect=AssertionError("main's index was read")):
            result = self.duplicates(main, [], head)
        self.assertEqual((result["names"], result["found"]), (0, []))

    def test_nested_modules_collide(self):
        r = self.remote
        queued = r.pull(217, {"library/MathlibExt/Deep/Er/Down/Q.lean": "namespace N\ndef nestedDup := 1\nend N\n"})
        head = r.pull(218, {"library/MathlibExt/Other/Place/H.lean": "namespace N\ndef nestedDup := 2\nend N\n"})
        self.fetch(217, 218)
        main = self.git.rev_parse("refs/preflight/main")
        changed = [path for _, _, path in self.git.diff_raw(main, head)]
        self.assertEqual(changed, ["library/MathlibExt/Other/Place/H.lean"])  # the library pathspec reaches nested modules
        found = self.duplicates(main, [{"number": 217, "position": 1, "head": queued}], head)["found"]
        self.assertEqual([(d["name"], d["source"]) for d in found], [("N.nestedDup", "#217")])

    def test_where_helpers_collide(self):
        r = self.remote
        queued = r.pull(157, {"library/MathlibExt/H1.lean": "def f : Nat := go where\n  go : Nat := 1\n"})
        head = r.pull(158, {"library/MathlibExt/H2.lean": "def f.go : Nat := 2\n"})
        self.fetch(157, 158)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h in (((queued, 157), head), ((head, 158), queued)):
            found = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)["found"]
            self.assertEqual([(d["name"], d["source"]) for d in found], [("f.go", f"#{number}")])

    def test_a_scope_name_with_a_space(self):
        r = self.remote
        queued = r.pull(141, {"library/MathlibExt/Sp1.lean": "namespace «A B»\ndef helper := 1\nend «A B»\n"})
        head = r.pull(142, {"library/MathlibExt/Sp2.lean": "theorem «A B».helper : True := trivial\n"})
        self.fetch(141, 142)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h in (((queued, 141), head), ((head, 142), queued)):
            found = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)["found"]
            self.assertEqual([(d["name"], d["source"]) for d in found], [("«A B».helper", f"#{number}")])

    def test_unnamed_syntax_against_a_named_parser(self):
        r = self.remote
        queued = r.pull(127, {"library/MathlibExt/Sy1.lean": 'namespace N\nsyntax "quuxprobe" : term\nend N\n'})
        parser = r.pull(128, {"library/MathlibExt/Sy2.lean": 'namespace N\nsyntax (name := termQuuxprobe) "other" : term\nend N\n'})
        theorem = r.pull(129, {"library/MathlibExt/Sy3.lean": "namespace N\ntheorem termQuuxprobe : True := trivial\nend N\n"})
        group = r.pull(130, {"library/MathlibExt/Sy4.lean": 'namespace N\nsyntax "bar" many(term) : term\nend N\n'})
        self.fetch(127, 128, 129, 130)
        main = self.git.rev_parse("refs/preflight/main")
        entries = [{"number": 127, "position": 1, "head": queued}]
        hand = "the parser that a syntax command on #127 adds, named N.termQuuxprobe or N.termQuuxprobe_n, next to {}"
        for head in (parser, theorem):  # Lean names the queued parser N.termQuuxprobe, or that with a suffix
            result = self.duplicates(main, entries, head)
            self.assertEqual((result["found"], result["unpredictable"]), ([], [hand.format("N.termQuuxprobe")]))
        escaped = r.pull(133, {"library/MathlibExt/Sy5.lean": 'namespace N\nsyntax "\\u0071uuxprobe" : term\nend N\n'})
        suffixed = r.pull(134, {"library/MathlibExt/Sy6.lean": "namespace N\ntheorem termQuuxprobe_1 : True := trivial\n"
                                                       "theorem termQuuxprobe_10 : True := trivial\nend N\n"})
        self.fetch(133, 134)
        result = self.duplicates(main, [{"number": 133, "position": 1, "head": escaped}], theorem)
        self.assertEqual(result["unpredictable"], [hand.replace("#127", "#133").format("N.termQuuxprobe")])  # q
        result = self.duplicates(main, entries, suffixed)  # any suffix may be the one Lean takes
        self.assertEqual((result["found"], result["unpredictable"]), ([], [hand.format("N.termQuuxprobe_1")]))
        result = self.duplicates(main, [{"number": 130, "position": 1, "head": group}], theorem)
        self.assertEqual(result["unpredictable"],  # a name it cannot work out may be any name there
                         ["a syntax with no (name := ...) in N (#130), next to N.termQuuxprobe"])

    def test_nothing_to_prefetch(self):
        with mock.patch.object(self.git, "out") as out, mock.patch.object(self.git, "run") as run:
            self.git.prefetch(set())
            self.git.prefetch({preflight.ZERO_OID})
        self.assertEqual((out.call_count, run.call_count), (0, 0))

    def test_parser_names(self):
        cases = {("syntax", ' "quuxprobe" : term'): "termQuuxprobe", ("notation", ':50 a " ≈ " b => a = b'): "term_≈_",
                 ("infixl", ':65 " +++ " => f'): "term_+++_", ("prefix", ':max "√" => f'): "term√_",
                 ("postfix", ':max "!" => f'): "term_!", ("macro", ' "foo" x:term : term => x'): "termFoo_",
                 ("syntax", ' "a b" ident : tactic'): "tacticA_b_", ("syntax", ' "bar" many(term) : term'): None}
        for (keyword, after), name in cases.items():
            self.assertEqual(preflight._parser_name(keyword, after), name, (keyword, after))

    def test_workflow_jobs_on_main(self):
        r = self.remote
        r.write({".github/workflows/ci.yml": "on: pull_request\njobs:\n  build:\n    runs-on: x\n",
                 ".github/workflows/guard.yml": "on: pull_request\njobs:\n  g:\n    name: guard\n"})
        main = r.commit("Merge pull request #156 from x")
        self.git.ensure()
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        jobs, unreadable = preflight.workflow_jobs(self.git, main)
        self.assertEqual(unreadable, set())
        self.assertEqual((jobs["build"], jobs["guard"], jobs["source-diagnostics"]),
                         ({".github/workflows/ci.yml"}, {".github/workflows/bump-guard.yml", ".github/workflows/guard.yml"},
                          {".github/workflows/source-diagnostics.yml"}))
        self.assertNotIn("repository integrity", jobs)  # ci.yml no longer defines it

    def test_a_new_cache_takes_no_template(self):
        target = Path(self.tmp.name, "fresh.git")
        real = subprocess.run
        seen = []

        def clone_with_a_template(args, **kwargs):  # as an installation template would leave it
            seen.append(args)
            done = real(args, **kwargs)
            if "clone" in args:
                Path(target, "info").mkdir(exist_ok=True)
                Path(target, "info", "attributes").write_text("notes.txt merge=union\n")
            return done
        fresh = preflight.Git(target, self.git.url)
        with mock.patch.object(preflight.subprocess, "run", side_effect=clone_with_a_template):
            with self.assertRaises(preflight.Failure):
                fresh.ensure()  # refused right after cloning, before any merge
        self.assertIn("--template=", next(args for args in seen if "clone" in args))

    def test_a_cache_with_its_own_attributes_is_refused(self):
        self.git.ensure()  # a cache made by preflight, and reused
        Path(self.git.dir, "info").mkdir(exist_ok=True)
        Path(self.git.dir, "info", "attributes").write_text("notes.txt merge=union\n")
        with self.assertRaises(preflight.Failure):
            self.git.ensure()
        Path(self.git.dir, "info", "attributes").write_text("")
        self.git.ensure()

    def test_clone_is_blobless_full_and_checked(self):
        self.assertEqual(self.git.out("config", "remote.origin.partialclonefilter"), "blob:none")
        self.assertEqual(self.git.out("rev-parse", "--is-shallow-repository"), "false")
        self.git.ensure()  # a second run reuses it
        stranger = preflight.Git(Path(self.tmp.name) / "stranger.git", self.git.url)
        git(Path(self.tmp.name), "init", "-q", "--bare", "stranger.git")
        with self.assertRaises(preflight.Failure):
            stranger.ensure()
        with self.assertRaises(preflight.Failure):  # the clone of another repository
            preflight.Git(self.git.dir, "file:///elsewhere").ensure()

    def test_simulation_finds_the_conflicting_entry(self):
        main = self.git.rev_parse("refs/preflight/main")
        result, _ = self.simulate(main, self.entries, self.head)
        self.assertTrue(result["main"]["clean"])
        self.assertFalse(result["candidate"]["clean"])
        self.assertEqual(result["candidate"]["conflicts_with"]["number"], 3)
        self.assertEqual(result["candidate"]["conflicts_with"]["files"], ["library/MathlibExt/A.lean"])
        alone, _ = self.simulate(main, self.entries[:2], self.head)
        self.assertTrue(alone["candidate"]["clean"])

    def test_entries_the_queue_may_keep(self):
        r = self.remote
        ahead = r.pull(6, {"notes.txt": "ahead\n"})
        behind = r.pull(7, {"notes.txt": "behind\n", "lean-toolchain": "leanprover/lean4:v4.37.0\n",
                            "library/MathlibExt/A.lean": "namespace Foo\ndef a := 7\nend Foo\n"})
        self.fetch(6, 7)
        main = self.git.rev_parse("refs/preflight/main")
        entries = [{"number": 6, "position": 1, "head": ahead}, {"number": 7, "position": 2, "head": behind}]
        result, _ = self.simulate(main, entries, self.head)
        self.assertEqual([e["clean"] for e in result["entries"]], [True, False])
        self.assertTrue(result["candidate"]["clean"])
        self.assertEqual([u["number"] for u in result["candidate"]["uncertain"]], [7])

    def test_left_out_entries_without_their_blocker(self):
        r = self.remote
        lines = f"namespace Foo\n{FILLER}end Foo\n".splitlines(keepends=True)
        edit = lambda n: "".join(lines[:1] + [f"def filler0 := {n}\n"] + lines[2:])  # noqa: E731
        ahead = r.pull(26, {"library/MathlibExt/S.lean": edit(26), "lakefile.toml": 'name = "ahead"\n'})
        first = r.pull(27, {"library/MathlibExt/S.lean": edit(27)})
        second = r.pull(28, {"lakefile.toml": 'name = "second"\n'})
        head = r.pull(29, {"library/MathlibExt/N.lean": "namespace Foo\ndef fresh := 1\nend Foo\n"})
        self.fetch(26, 27, 28, 29)
        main = self.git.rev_parse("refs/preflight/main")
        entries = [{"number": n, "position": i + 1, "head": sha} for i, (n, sha) in enumerate(
            [(26, ahead), (27, first), (28, second)])]
        result, _ = self.simulate(main, entries, head)
        self.assertEqual([e["clean"] for e in result["entries"]], [True, False, False])
        self.assertEqual(list(result["candidate"]["alternatives"]), ["without #26"])
        self.assertEqual(result["candidate"]["alternatives"]["without #26"]["entries"], ["#27", "#28"])

    def test_every_union_of_blocker_sets(self):
        r = self.remote
        blockers, late = [], []
        for i in range(3):
            blockers.append(r.pull(97 + i, {f"f{i}.txt": "blocker\n"}))
            late.append(r.pull(100 + i, {f"f{i}.txt": "late\n"}))
        head = r.pull(103, {"library/MathlibExt/N.lean": "namespace Foo\ndef fresh := 1\nend Foo\n"})
        self.fetch(*range(97, 104))
        main = self.git.rev_parse("refs/preflight/main")
        order = [(97 + i, b) for i, b in enumerate(blockers)] + [(100 + i, e) for i, e in enumerate(late)]
        entries = [{"number": n, "position": i + 1, "head": sha} for i, (n, sha) in enumerate(order)]
        result, _ = self.simulate(main, entries, head)
        self.assertEqual(len(result["candidate"]["alternatives"]), 7)  # 2^3 - 1 unions of {#97}, {#98}, {#99}
        self.assertIn("without #97 and #99", result["candidate"]["alternatives"])

    @contextlib.contextmanager
    def searches(self):
        """Record the merges that each blocker search makes, and check them against the bound per search
        that MAX_ADMISSION_MERGES assumes: 13 per entry ahead, plus one."""
        made, search = [], preflight._admit

        def counted(git, main, entries, entry, *args, **kwargs):
            before = git.merges
            found = search(git, main, entries, entry, *args, **kwargs)
            ahead = sum(e["position"] < entry["position"] for e in entries)
            made.append((entry["number"], git.merges - before))
            self.assertLessEqual(git.merges - before, 13 * ahead + 1)
            return found
        with mock.patch.object(preflight, "_admit", counted):
            yield made

    def queue_of(self, pulls: list[tuple[int, str]]) -> list[dict]:
        self.fetch(*[n for n, _ in pulls])
        return [{"number": n, "position": i + 1, "head": sha} for i, (n, sha) in enumerate(pulls)]

    def test_more_than_five_left_out_entries_with_one_blocker(self):
        """Six entries left out for one blocker stay in one way: the queue without it, which is explored."""
        r = self.remote
        blocker = r.pull(200, {f"f{i}.txt": "blocker\n" for i in range(6)})
        late = [(201 + i, r.pull(201 + i, {f"f{i}.txt": "late\n"})) for i in range(6)]
        head = r.pull(210, {"library/MathlibExt/N.lean": "namespace Foo\ndef fresh := 1\nend Foo\n"})
        entries = self.queue_of([(200, blocker)] + late + [(210, head)])[:-1]
        main = self.git.rev_parse("refs/preflight/main")
        result, _ = self.simulate(main, entries, head)
        self.assertEqual([e["clean"] for e in result["entries"]], [True] + [False] * 6)
        candidate = result["candidate"]
        self.assertFalse(candidate["unexplored"])
        self.assertEqual(candidate["uncertain"], [])
        self.assertEqual(list(candidate["alternatives"]), ["without #200"])
        self.assertEqual(candidate["alternatives"]["without #200"]["entries"], [f"#{n}" for n in range(201, 207)])
        facts = ready_facts()
        facts["simulation"] = result
        self.assertTrue(preflight.evaluate(facts, NOW)["ready"])  # nothing else fails in these facts

    def test_more_than_five_left_out_entries_shared_and_redundant_blockers(self):
        """Seven left-out entries whose blocker sets give only three distinct unions; one of those queues
        conflicts with the candidate, which the check reports."""
        r = self.remote
        a = r.pull(220, {f"a{i}.txt": "a\n" for i in range(4)} | {"both.txt": "a\n"})
        b = r.pull(221, {f"b{i}.txt": "b\n" for i in range(3)})
        late = [(222 + i, r.pull(222 + i, {f"a{i}.txt": "late\n"})) for i in range(4)]  # blocked by #220
        late += [(226 + i, r.pull(226 + i, {f"b{i}.txt": "late\n"})) for i in range(2)]  # blocked by #221
        late += [(228, r.pull(228, {"b2.txt": "late\n", "a3.txt": "late\n", "head.txt": "kept\n"}))]  # by both
        head = r.pull(230, {"head.txt": "head\n"})
        entries = self.queue_of([(220, a), (221, b)] + late + [(230, head)])[:-1]
        main = self.git.rev_parse("refs/preflight/main")
        result, _ = self.simulate(main, entries, head)
        self.assertEqual(sum(not e["clean"] for e in result["entries"]), 7)
        candidate = result["candidate"]
        self.assertTrue(candidate["clean"])  # with the queue as it stands
        self.assertFalse(candidate["unexplored"])
        self.assertEqual(list(candidate["alternatives"]), ["without #220", "without #221"])
        (uncertain,) = candidate["uncertain"]  # #228 stays only if both leave, and then it conflicts
        self.assertEqual((uncertain["without"], uncertain["files"]), ([220, 221], ["head.txt"]))
        self.assertEqual(uncertain["kept"], list(range(222, 229)))
        facts = ready_facts()
        facts["simulation"] = result
        failed = preflight.evaluate(facts, NOW)
        self.assertFalse(failed["ready"])
        detail = {c["name"]: c for c in failed["checks"]}["conflicts"]["detail"]
        self.assertIn("not with the queue without #220 and #221, which keeps #222 and", detail)
        self.assertIn("and #228 queued", detail)

    def test_left_out_entries_at_and_over_the_bound(self):
        """Five independent blockers give 31 queues, which are explored; six give 63, which are not."""
        r = self.remote
        blockers = [(240 + i, r.pull(240 + i, {f"g{i}.txt": "blocker\n"})) for i in range(6)]
        late = [(250 + i, r.pull(250 + i, {f"g{i}.txt": "late\n"})) for i in range(6)]
        head = r.pull(260, {"library/MathlibExt/N.lean": "namespace Foo\ndef fresh := 1\nend Foo\n"})
        self.fetch(260)
        main = self.git.rev_parse("refs/preflight/main")
        five = self.queue_of(blockers[:5] + late[:5])
        result, _ = self.simulate(main, five, head)
        self.assertEqual((len(result["candidate"]["alternatives"]), result["candidate"]["unexplored"]), (31, 0))
        six = self.queue_of(blockers + late)
        result, _ = self.simulate(main, six, head)
        candidate = result["candidate"]
        self.assertEqual((candidate["unexplored"], candidate["alternatives"]), (6, {}))
        self.assertIn("more than the 31 combinations", candidate["unexplored_why"])
        facts = ready_facts()
        facts["simulation"] = result
        checks = {c["name"]: c for c in preflight.evaluate(facts, NOW)["checks"]}
        self.assertIn("6 queued pull requests conflict with entries ahead of them, and the entries they conflict "
                      "with may leave in more than the 31 combinations", checks["conflicts"]["detail"])
        self.assertFalse(checks["duplicates"]["ok"])  # nor were they read for names

    def test_searches_stop_once_the_unions_are_too_many(self):
        """The unions only grow with each blocker set, so the searches stop at the first set that takes them past
        31: a seventh left-out entry behind six independent blockers is never searched."""
        r = self.remote
        blockers = [(320 + i, r.pull(320 + i, {f"m{i}.txt": "blocker\n"})) for i in range(6)]
        late = [(330 + i, r.pull(330 + i, {f"m{i}.txt": "late\n"})) for i in range(6)]
        late.append((336, r.pull(336, {"m0.txt": "later\n"})))
        head = r.pull(340, {"library/MathlibExt/N.lean": "namespace Foo\ndef fresh := 1\nend Foo\n"})
        self.fetch(340)
        main = self.git.rev_parse("refs/preflight/main")
        with self.searches() as made:
            result, _ = self.simulate(main, self.queue_of(blockers + late), head)
        self.assertEqual([n for n, _ in made], list(range(330, 336)))
        candidate = result["candidate"]
        self.assertEqual((candidate["unexplored"], candidate["alternatives"]), (7, {}))
        self.assertIn("more than the 31 combinations", candidate["unexplored_why"])

    def test_a_search_merges_only_the_entries_up_to_its_own(self):
        """Ten entries behind a left-out entry cost its search nothing: it merges the blocker and the entry,
        finds the blocker, then merges the entry alone, 5 merges in all."""
        r = self.remote
        blocker = r.pull(350, {"n.txt": "blocker\n"})
        left_out = r.pull(351, {"n.txt": "late\n"})
        behind = [(352 + i, r.pull(352 + i, {f"behind{i}.txt": "behind\n"})) for i in range(10)]
        head = r.pull(365, {"library/MathlibExt/N.lean": "namespace Foo\ndef fresh := 1\nend Foo\n"})
        self.fetch(365)
        main = self.git.rev_parse("refs/preflight/main")
        with self.searches() as made:
            result, _ = self.simulate(main, self.queue_of([(350, blocker), (351, left_out)] + behind), head)
        self.assertEqual(made, [(351, 5)])
        self.assertEqual(list(result["candidate"]["alternatives"]), ["without #350"])
        self.assertEqual(result["candidate"]["alternatives"]["without #350"]["entries"],
                         ["#351"] + [f"#{n}" for n in range(352, 362)])

    def test_more_than_five_left_out_with_unknown_and_removed_entries(self):
        """Among six left-out entries, one that the queue removes for sure is no obstacle, but one whose
        blockers the search cannot find still fails the check."""
        r = self.remote
        r.write({"X.txt": "base\n", "Y.txt": "base\n", "Z.txt": "base\n"})
        old = r.commit("Merge pull request #270 from x")
        unknown = r.pull(271, {"X.txt": "e\n", "Y.txt": "e\n"}, base=old)
        dead = r.pull(272, {"Z.txt": "dead\n"}, base=old)
        r.write({"X.txt": "main\n", "Y.txt": "main\n", "Z.txt": "main\n"})
        main = r.commit("Merge pull request #273 from x")  # now #271 and #272 conflict with main
        fix_x = r.pull(274, {"X.txt": "e\n"}, base=main)  # #271 needs this fix and one behind it: not searched
        fix_y = r.pull(275, {"Y.txt": "e\n"}, base=main)
        blocker = r.pull(276, {f"h{i}.txt": "blocker\n" for i in range(4)}, base=main)
        late = [(277 + i, r.pull(277 + i, {f"h{i}.txt": "late\n"}, base=main)) for i in range(4)]
        head = r.pull(281, {"third.txt": "head\n"}, base=main)
        self.fetch(281)
        pulls = [(274, fix_x), (276, blocker)] + late + [(272, dead), (271, unknown), (275, fix_y)]
        entries = self.queue_of(pulls)
        with self.searches() as made:
            result, _ = self.simulate(main, entries, head)
        self.assertEqual([n for n, _ in made], [277, 278, 279, 280, 272, 271])
        self.assertEqual(sum(not e["clean"] for e in result["entries"]), 6)
        candidate = result["candidate"]
        self.assertFalse(candidate["unexplored"])
        self.assertEqual(list(candidate["alternatives"]), ["without #276"])
        self.assertEqual([(u["number"], u.get("unadmitted")) for u in candidate["uncertain"]], [(271, True)])
        without_unknown, _ = self.simulate(main, [e for e in entries if e["number"] != 271], head)
        self.assertEqual(without_unknown["candidate"]["uncertain"], [])  # #272 is removed for sure
        facts = ready_facts()
        facts["simulation"] = result
        checks = {c["name"]: c for c in preflight.evaluate(facts, NOW)["checks"]}
        self.assertIn("#271, queued at position 8", checks["conflicts"]["detail"])
        self.assertFalse(checks["duplicates"]["ok"])

    def test_blocker_searches_are_bounded(self):
        r = self.remote
        blocker = r.pull(290, {f"k{i}.txt": "blocker\n" for i in range(3)})
        late = [(291 + i, r.pull(291 + i, {f"k{i}.txt": "late\n"})) for i in range(3)]
        head = r.pull(295, {"third.txt": "head\n"})
        self.fetch(295)
        main = self.git.rev_parse("refs/preflight/main")
        entries = self.queue_of([(290, blocker)] + late)
        with self.searches() as made:
            result, _ = self.simulate(main, entries, head)
        self.assertEqual(list(result["candidate"]["alternatives"]), ["without #290"])
        first, second, _ = (merges for _, merges in made)
        cases = [(1, entries, (3, 1)),  # the first search reaches it: no other starts
                 (first, entries, (3, 1)),
                 (first + 1, entries, (3, 2)),  # the second starts below it and passes it: the third does not start
                 (first + 1, entries[:3], (0, 2)),  # the last search passes it, and its result stands
                 (first + second, entries[:3], (0, 2))]
        for bound, queue, (unexplored, searched) in cases:
            with self.subTest(bound=bound, entries=len(queue)), self.searches() as made, \
                    mock.patch.object(preflight, "MAX_ADMISSION_MERGES", bound):
                result, _ = self.simulate(main, queue, head)
            candidate = result["candidate"]
            self.assertEqual((candidate["unexplored"], len(made)), (unexplored, searched))
            if unexplored:
                self.assertEqual(candidate["alternatives"], {})
                self.assertIn(f"reached the {bound} merges", candidate["unexplored_why"])
                facts = ready_facts()
                facts["simulation"] = result
                self.assertFalse(preflight.evaluate(facts, NOW)["ready"])
            else:
                self.assertEqual(list(candidate["alternatives"]), ["without #290"])

    def test_five_searches_fit_the_bound(self):
        """No queue that the old limit of 5 left-out entries explored meets the new bound: four searches,
        each at its largest in a queue of 500 entries, stay below it, so a fifth always starts."""
        largest = 13 * (preflight.MAX_QUEUE_PAGES * 100 - 1) + 1
        self.assertLess(4 * largest, preflight.MAX_ADMISSION_MERGES)
        self.assertLessEqual(5 * largest, preflight.MAX_ADMISSION_MERGES)

    def test_left_out_entry_with_the_entries_behind_it(self):
        r = self.remote
        lines = f"namespace Foo\n{FILLER}end Foo\n".splitlines(keepends=True)
        blocker = r.pull(37, {"library/MathlibExt/S.lean": "".join(lines[:3] + ["def filler2 := 37\n"] + lines[4:]),
                              "lakefile.toml": 'name = "blocker"\n'})
        adds = r.pull(38, {"library/MathlibExt/S.lean": "".join(lines[:6] + ["def shared := 38\n"] + lines[6:]),
                           "lakefile.toml": 'name = "adds"\n'})
        bar = "".join(lines).replace("namespace Foo", "namespace Bar").replace("end Foo", "end Bar")
        renames = r.pull(39, {"library/MathlibExt/S.lean": bar})
        head = r.pull(40, {"library/MathlibExt/N.lean": "namespace Bar\ndef shared := 40\nend Bar\n"})
        self.fetch(37, 38, 39, 40)
        main = self.git.rev_parse("refs/preflight/main")
        entries = [{"number": n, "position": i + 1, "head": sha} for i, (n, sha) in enumerate(
            [(37, blocker), (38, adds), (39, renames)])]
        result, _ = self.simulate(main, entries, head)
        self.assertEqual([e["clean"] for e in result["entries"]], [True, False, True])
        self.assertEqual(result["candidate"]["alternatives"]["without #37"]["entries"], ["#38", "#39"])
        found = self.duplicates(main, entries, head)["found"]
        self.assertEqual([(d["name"], d["source"], d["other_path"]) for d in found],
                         [("Bar.shared", "#38 or #39", "library/MathlibExt/S.lean")])  # #38 adds it, #39 renames it

    def test_entry_with_two_blockers(self):
        r = self.remote
        first = r.pull(43, {"notes.txt": "first\n"})
        second = r.pull(44, {"lakefile.toml": 'name = "second"\n'})
        both = r.pull(45, {"notes.txt": "both\n", "lakefile.toml": 'name = "both"\n', "third.txt": "both\n"})
        head = r.pull(46, {"third.txt": "head\n"})
        self.fetch(43, 44, 45, 46)
        main = self.git.rev_parse("refs/preflight/main")
        entries = [{"number": n, "position": i + 1, "head": sha} for i, (n, sha) in enumerate(
            [(43, first), (44, second), (45, both)])]
        result, _ = self.simulate(main, entries, head)
        self.assertTrue(result["candidate"]["clean"])  # with the queue as it stands
        uncertain = result["candidate"]["uncertain"]
        self.assertEqual([(u["kept"], u["without"]) for u in uncertain], [([45], [43, 44])])

    def test_entry_that_an_earlier_entry_lets_merge(self):
        r = self.remote
        r.write({"X.txt": "base\n", "Z.txt": "base\n"})
        old = r.commit("Merge pull request #51 from x")
        late = r.pull(54, {"X.txt": "e\n", "lakefile.toml": 'name = "e"\n', "third.txt": "e\n"}, base=old)
        r.write({"X.txt": "main\n", "Z.txt": "main\n"})
        main = r.commit("Merge pull request #52 from x")  # now #54 conflicts with main
        fixer = r.pull(55, {"X.txt": "e\n"}, base=main)  # after it, #54 merges again
        blocker = r.pull(56, {"lakefile.toml": 'name = "b"\n'}, base=main)
        head = r.pull(57, {"third.txt": "head\n"}, base=main)
        self.fetch(54, 55, 56, 57)
        entries = [{"number": n, "position": i + 1, "head": sha} for i, (n, sha) in enumerate(
            [(55, fixer), (56, blocker), (54, late)])]
        result, _ = self.simulate(main, entries, head)
        self.assertTrue(result["candidate"]["clean"])  # with the queue as it stands
        self.assertEqual([(u["kept"], u["without"]) for u in result["candidate"]["uncertain"]], [([54], [56])])
        # With the blocker ahead of the fixer, no run of the queue admits #54, yet leaving #56 out does.
        swapped = [dict(entries[1], position=1), dict(entries[0], position=2), entries[2]]
        result, _ = self.simulate(main, swapped, head)
        self.assertEqual([(u["kept"], u["without"]) for u in result["candidate"]["uncertain"]], [([54], [56])])
        # A conflict with main in a file that no entry ahead changes: the queue removes it for sure.
        dead = r.pull(58, {"Z.txt": "dead\n"}, base=old)
        self.fetch(58)
        result, _ = self.simulate(main, entries[:2] + [{"number": 58, "position": 3, "head": dead}], head)
        self.assertEqual((result["candidate"]["uncertain"], result["candidate"]["alternatives"]), ([], {}))

    def test_attribute_changes_may_fix_a_conflict(self):
        r = self.remote
        r.write({"sub/x.txt": "base\n"})
        old = r.commit("Merge pull request #120 from x")
        late = r.pull(121, {"sub/x.txt": "late\n"}, base=old)
        r.write({"sub/x.txt": "main\n"})
        main = r.commit("Merge pull request #122 from x")  # now #121 conflicts with main in sub/x.txt
        attributes = r.pull(123, {".gitattributes": "sub/x.txt merge=union\n"}, base=main)  # touches no conflicted path
        self.fetch(121, 123)
        entries = [{"number": 123, "position": 1, "head": attributes}, {"number": 121, "position": 2, "head": late}]
        if self.git.run("--attr-source=" + preflight.EMPTY_TREE, "version", check=False).returncode == 0:
            self.assertNotEqual(preflight._admit(self.git, main, entries, entries[1]), "removed")
        else:  # git before 2.41 cannot merge with those attributes: preflight refuses rather than guess
            with self.assertRaises(preflight.Failure):
                preflight._admit(self.git, main, entries, entries[1])

    def test_fixer_across_a_rename_on_main(self):
        r = self.remote
        body = "".join(f"line {i}\n" for i in range(1, 12))
        r.write({"old.txt": "base\n" + body})
        old = r.commit("Merge pull request #66 from x")
        late = r.pull(67, {"old.txt": "e\n" + body, "lakefile.toml": 'name = "e"\n', "third.txt": "e\n"}, base=old)
        r.write({"old.txt": "main\n" + body})
        moved = r.commit("Merge pull request #68 from x")  # now #67 conflicts with main
        fixer = r.pull(69, {"old.txt": "e\n" + body}, base=moved)  # its own diff names old.txt
        git(r.path, "mv", "old.txt", "new.txt")
        main = r.commit("Merge pull request #70 from x")  # main renames the file the fixer changes
        blocker = r.pull(71, {"lakefile.toml": 'name = "b"\n'}, base=main)
        head = r.pull(72, {"third.txt": "head\n"}, base=main)
        self.fetch(67, 69, 71, 72)
        entries = [{"number": n, "position": i + 1, "head": sha} for i, (n, sha) in enumerate(
            [(69, fixer), (71, blocker), (67, late)])]
        result, _ = self.simulate(main, entries, head)
        self.assertEqual([(u["kept"], u["without"]) for u in result["candidate"]["uncertain"]], [([67], [71])])

    def test_fixer_through_shared_history(self):
        r = self.remote
        r.write({"x.txt": "base\n"})
        old = r.commit("Merge pull request #79 from x")
        first = r.pull(80, {"x.txt": "e\n"}, base=old)
        late = r.pull(80, {"lakefile.toml": 'name = "e"\n', "z.txt": "e\n"}, base=first)
        r.write({"x.txt": "main\n"})
        main = r.commit("Merge pull request #81 from x")  # now #80 conflicts with main in x.txt
        git(r.path, "checkout", "-q", "--detach", first)
        git(r.path, "merge", "-q", "--no-edit", "-X", "theirs", main)  # resolves x.txt as main has it
        r.write({"notes.txt": "fixer\n"})
        fixer = r.commit("only notes.txt differs from main")
        git(r.path, "update-ref", "refs/pull/82/head", fixer)
        git(r.path, "checkout", "-q", "main")
        blocker = r.pull(83, {"lakefile.toml": 'name = "b"\n'}, base=main)
        head = r.pull(84, {"z.txt": "head\n"}, base=main)
        self.fetch(80, 82, 83, 84)
        for order in ([(82, fixer), (83, blocker)], [(83, blocker), (82, fixer)]):
            entries = [{"number": n, "position": i + 1, "head": sha} for i, (n, sha) in enumerate(order + [(80, late)])]
            result, _ = self.simulate(main, entries, head)
            self.assertEqual([(u["kept"], u["without"]) for u in result["candidate"]["uncertain"]], [([80], [83])])

    def test_criss_cross_history_is_not_proof_of_removal(self):
        r = self.remote
        r.write({"x.txt": "base\n"})
        old = r.commit("Merge pull request #88 from x")
        r.write({"x.txt": "main\n"})
        m0 = r.commit("Merge pull request #89 from x")
        first = r.pull(90, {"x.txt": "e\n"}, base=old)
        git(r.path, "checkout", "-q", "--detach", m0)
        git(r.path, "merge", "-q", "--no-edit", "-X", "ours", first)
        r.write({"notes.txt": "a\n"})
        fixer = r.commit("a: main's x.txt, and notes")
        git(r.path, "checkout", "-q", "--detach", first)
        git(r.path, "merge", "-q", "--no-edit", "-X", "ours", m0)
        r.write({"lakefile.toml": 'name = "e"\n', "z.txt": "e\n"})
        late = r.commit("e: its x.txt, and more")
        for number, sha in ((91, fixer), (90, late)):
            git(r.path, "update-ref", f"refs/pull/{number}/head", sha)
        git(r.path, "checkout", "-q", "main")
        r.write({"x.txt": "main2\n"})
        main = r.commit("Merge pull request #92 from x")  # #90 conflicts with main in x.txt
        blocker = r.pull(93, {"lakefile.toml": 'name = "b"\n'}, base=main)
        self.fetch(90, 91, 93)
        bases = self.git.out("merge-base", "--all", fixer, late).split()
        self.assertEqual(sorted(bases), sorted([m0, first]))  # one base on main, one outside it
        entries = [{"number": n, "position": i + 1, "head": sha} for i, (n, sha) in enumerate(
            [(91, fixer), (93, blocker), (90, late)])]
        self.assertNotEqual(preflight._admit(self.git, main, entries, entries[2]), "removed")

    def test_derived_instances_are_not_compared(self):
        """A known limitation: the instances that `deriving` generates are not read, so neither a derived
        instance on each side nor an explicit declaration of a derived instance's name counts. An explicit
        declaration on each side still does."""
        r = self.remote
        queued = r.pull(49, {"library/MathlibExt/D1.lean": "namespace N\nderiving instance DecidableEq for Var\n"
                                                   "inductive K\n  | a\n  deriving\n    DecidableEq\n"
                                                   "private structure A where\n  x : Nat\n  deriving Inhabited\n"
                                                   "theorem dup : True := trivial\nend N\n"})
        head = r.pull(50, {"library/MathlibExt/D2.lean": "namespace N\nderiving instance DecidableEq for\n  Var\n"
                                                 "instance instDecidableEqK : True := trivial\n"
                                                 "private structure A where\n  y : Nat\n  deriving Inhabited\n"
                                                 "theorem dup : True := trivial\nend N\n"})
        self.fetch(49, 50)
        main = self.git.rev_parse("refs/preflight/main")
        for (q, number), h in (((queued, 49), head), ((head, 50), queued)):  # both orders
            result = self.duplicates(main, [{"number": number, "position": 1, "head": q}], h)
            self.assertEqual([d["name"] for d in result["found"]], ["N.dup"], (number, result))  # the explicit one
            self.assertFalse([item for item in result["unpredictable"] if "inst" in item], (number, result))

    def test_generated_recursor_collides(self):
        r = self.remote
        queued = r.pull(61, {"library/MathlibExt/R1.lean": "namespace N\ninductive S where | a\nend N\n"})
        head = r.pull(62, {"library/MathlibExt/R2.lean": "namespace N\ntheorem S.rec : True := trivial\nend N\n"})
        twin = r.pull(63, {"library/MathlibExt/R3.lean": "namespace N\ninductive S where | a\nend N\n"})
        self.fetch(61, 62, 63)
        main = self.git.rev_parse("refs/preflight/main")
        entries = [{"number": 61, "position": 1, "head": queued}]
        found = self.duplicates(main, entries, head)["found"]
        self.assertEqual([(d["name"], d["source"]) for d in found], [("N.S.rec", "#61")])
        found = self.duplicates(main, entries, twin)["found"]  # the type, not each generated member
        self.assertEqual([(d["name"], d["source"]) for d in found], [("N.S", "#61")])

    def test_this_copy_against_mains(self):
        """This file and the scripts it loads, merge_areas.py and import_policy.py, against main's copies."""
        r = self.remote
        main = self.git.rev_parse("refs/preflight/main")
        self.assertIsNone(preflight.copy_differs(self.git, main))  # main has no copy yet
        r.write({preflight.SELF: Path(preflight.__file__).read_text(),
                 preflight.POLICY_SCRIPT: Path(preflight.import_policy.__file__).read_text()})
        alone = r.commit("Merge pull request #74 from x")  # no merge_areas.py on main: it cannot be checked
        r.write({preflight.AREAS_SCRIPT: Path(preflight.merge_areas.__file__).read_text()})
        same = r.commit("Merge pull request #75 from x")
        r.write({preflight.SELF: "# another version\n"})
        other = r.commit("Merge pull request #76 from x")
        r.write({preflight.SELF: Path(preflight.__file__).read_text(), preflight.AREAS_SCRIPT: "# another version\n"})
        areas = r.commit("Merge pull request #77 from x")
        r.write({preflight.AREAS_SCRIPT: Path(preflight.merge_areas.__file__).read_text(),
                 preflight.POLICY_SCRIPT: "# another version\n"})
        policy = r.commit("Merge pull request #78 from x")
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        self.assertIsNone(preflight.copy_differs(self.git, alone))
        self.assertIs(preflight.copy_differs(self.git, same), False)
        self.assertIs(preflight.copy_differs(self.git, other), True)
        self.assertIs(preflight.copy_differs(self.git, areas), True)
        self.assertIs(preflight.copy_differs(self.git, policy), True)

    def test_imports_that_mains_policy_refuses(self):
        """The Lean files of the audited libraries, test libraries too, that the head adds or changes, read at the head
        and checked against main's mayImport table, with neither the queue nor a merge for `--only imports`; one that is
        not UTF-8 fails too, as does anything there that is not a regular file; a main without the table as a regular
        file leaves the check undone, never passed."""
        r = self.remote
        git(r.path, "checkout", "-q", "--detach", r.main)
        r.write({"library/MathlibExt/Bad.lean": "/- c -/\npublic import CSLibExt.Code\n",
                 "library/tests/MathlibExtTest/T.lean": "import MathlibExt.A\nimport CSLibExt.Code\n",
                 "library/CSLibExt/Code.lean": "import MathlibExt.A\n", "docs/Probe.lean": "import CSLibExt.Code\n"})
        (r.path / "library/MathlibExt/Latin.lean").write_bytes(b"import Caf\xe9\n")
        (r.path / "library/MathlibExt/Link.lean").symlink_to("Bad.lean")
        (r.path / "library/MathlibExt/Folder").symlink_to("../CSLibExt", target_is_directory=True)
        git(r.path, "add", "-A")
        head = r.commit("pull 400")
        git(r.path, "update-ref", "refs/pull/400/head", head)
        git(r.path, "checkout", "-q", "main")
        self.fetch(400)
        queued = {"number": 402, "head": "e" * 40, "position": 1}  # a queued pull request the remote does not have
        facts = {"base": "main", "queue": {"entries": [queued]}}
        preflight.compute(self.git, facts, 400, head, self.git.rev_parse("refs/preflight/main"), frozenset({"imports"}))
        self.assertEqual((facts["imports"]["files"], [item.split(" (")[0] for item in facts["imports"]["found"]]),
                         (6, ["library/MathlibExt/Bad.lean:2: MathlibExt.Bad must not import CSLibExt.Code",
                              "library/MathlibExt/Folder: not a regular file", "library/MathlibExt/Latin.lean: the file is not UTF-8",
                              "library/MathlibExt/Link.lean: not a regular file",
                              "library/tests/MathlibExtTest/T.lean:2: MathlibExtTest.T must not import CSLibExt.Code"]))
        self.assertEqual((self.git.merges, "simulation" in facts), (0, False))
        unavailable = {"files": 0, "found": [],
                       "unavailable": f"main has no {preflight.import_policy.POLICY_PATH} that is a regular file"}
        git(r.path, "rm", "-q", preflight.import_policy.POLICY_PATH)
        main = r.commit("Merge pull request #401 from x")
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        preflight.compute(self.git, facts, 400, head, main, frozenset({"imports"}))
        self.assertEqual(facts["imports"], unavailable)
        r.write({preflight.import_policy.POLICY_PATH + "/archived.lean": "an old table\n"})  # a folder in its place
        git(r.path, "add", "-A")
        main = r.commit("Merge pull request #403 from x")
        self.git.fetch(["+refs/heads/main:refs/preflight/main"])
        preflight.compute(self.git, facts, 400, head, main, frozenset({"imports"}))
        self.assertEqual(facts["imports"], unavailable)

    def test_no_merged_tree_is_no_pass(self):
        """A pull request that conflicts with main has no merged tree to read: the duplicate check is then
        unavailable, never a merge that adds no declaration, though the head adds a name a queued entry adds."""
        r = self.remote
        r.write({"library/MathlibExt/A.lean": "namespace Foo\ndef a := 2\nend Foo\n"})
        main = r.commit("Merge pull request #393 from x")  # main edits the line the head edits too
        head = r.pull(394, {"library/MathlibExt/A.lean": "namespace Foo\ndef a := 394\nend Foo\n",
                            "library/MathlibExt/D7.lean": "namespace Foo\ntheorem dup : True := trivial\nend Foo\n"})
        self.fetch(394)
        entries = self.entries[:1]  # #1 adds Foo.dup too
        simulation, _ = self.simulate(main, entries, head)
        self.assertFalse(simulation["main"]["clean"])
        self.assertEqual(preflight.merges_to_read(simulation, main), [])
        result = self.duplicates(main, entries, head)
        self.assertEqual((result["unavailable"], result["names"], result["found"]),
                         ("there is no merged tree to read", None, []))
        for only in (None, ["duplicates"]):
            verdict = preflight.evaluate(ready_facts(only=only, duplicates=result, simulation=simulation), NOW)
            duplicates = next(c for c in verdict["checks"] if c["name"] == "duplicates")
            self.assertEqual((duplicates["ok"], duplicates["hand_check"], verdict["ready"]), (False, False, False))
            self.assertIn("could not check", duplicates["detail"])
            self.assertIn("conflicts with main", " ".join(duplicates["items"]))
        # Conflicting with a queued entry instead, it reads the entries ahead of it, and says it compared no more.
        conflict = [{"number": 3, "position": 1, "head": self.edit}, {"number": 1, "position": 2, "head": self.dup}]
        simulation, _ = self.simulate(r.main, conflict, self.head)  # main before #393: it merges with the head
        self.assertEqual(simulation["candidate"]["conflicts_with"]["number"], 3)
        result = self.duplicates(r.main, conflict, self.head)
        self.assertEqual(result["found"], [])  # #1's Foo.dup, behind #3, is not in what it read
        verdict = preflight.evaluate(ready_facts(only=["duplicates"], duplicates=result, simulation=simulation), NOW)
        duplicates = next(c for c in verdict["checks"] if c["name"] == "duplicates")
        self.assertEqual((duplicates["ok"], verdict["ready"]), (False, False))
        self.assertIn("not compared with #3", " ".join(duplicates["items"]))
        fixed = r.pull(395, {"library/MathlibExt/A.lean": "namespace Foo\ndef a := 2\nend Foo\n",
                             "library/MathlibExt/D7.lean": "namespace Foo\ntheorem dup : True := trivial\nend Foo\n"}, base=main)
        self.fetch(395)  # the same name, once it merges with main: read, and found
        self.assertEqual([d["name"] for d in self.duplicates(main, entries, fixed)["found"]], ["Foo.dup"])

    def test_duplicates_blame_the_entry_that_adds_the_name(self):
        r = self.remote
        lines = f"namespace Foo\n{FILLER}end Foo\n".splitlines(keepends=True)
        edits = r.pull(85, {"library/MathlibExt/S.lean": "".join(lines[:2] + ["def filler1 := 85\n"] + lines[3:])})
        adds = r.pull(86, {"library/MathlibExt/S.lean": "".join(lines[:7] + ["def dup := 86\n"] + lines[7:])})
        head = r.pull(87, {"library/MathlibExt/D5.lean": "namespace Foo\ndef dup := 87\nend Foo\n"})
        self.fetch(85, 86, 87)
        main = self.git.rev_parse("refs/preflight/main")
        entries = [{"number": 85, "position": 1, "head": edits}, {"number": 86, "position": 2, "head": adds}]
        found = self.duplicates(main, entries, head)["found"]
        self.assertEqual([(d["name"], d["source"], d.get("position")) for d in found], [("Foo.dup", "#86", 2)])

    def test_duplicates_blame_main_when_it_added_the_name(self):
        r = self.remote
        ci_base = r.main
        lines = f"namespace Foo\n{FILLER}end Foo\n".splitlines(keepends=True)
        r.write({"library/MathlibExt/S.lean": "".join(lines[:7] + ["def dup := 0\n"] + lines[7:])})
        main = r.commit("Merge pull request #94 from x")  # main adds Foo.dup after the CI run
        edits = r.pull(95, {"library/MathlibExt/S.lean": "".join(lines[:2] + ["def filler1 := 95\n"] + lines[3:7]
                                                         + ["def dup := 0\n"] + lines[7:])}, base=main)
        head = r.pull(96, {"library/MathlibExt/D6.lean": "namespace Foo\ndef dup := 96\nend Foo\n"}, base=ci_base)
        self.fetch(95, 96)
        found = self.duplicates(main, [{"number": 95, "position": 1, "head": edits}], head, since=ci_base)["found"]
        self.assertEqual([(d["name"], d["source"]) for d in found], [("Foo.dup", "main")])

    def test_main_attribution_reads_each_file_once(self):
        r = self.remote
        ci_base = r.main
        lines = f"namespace Foo\n{FILLER}end Foo\n".splitlines(keepends=True)
        added = [f"def dup{i} := 0\n" for i in range(4)]
        r.write({"library/MathlibExt/S.lean": "".join(lines[:7] + added + lines[7:])})
        main = r.commit("Merge pull request #107 from x")
        head = r.pull(108, {"library/MathlibExt/D7.lean": "namespace Foo\n" + "".join(added) + "end Foo\n"}, base=ci_base)
        self.fetch(108)
        with mock.patch.object(self.git, "run", wraps=self.git.run) as run:
            found = self.duplicates(main, [], head, since=ci_base)["found"]
        self.assertEqual(sorted((d["name"], d["source"]) for d in found), [(f"Foo.dup{i}", "main") for i in range(4)])
        lookups = [c for c in run.call_args_list if c.args[:1] == ("rev-parse",) and ":library/MathlibExt/S.lean" in c.args[-1]]
        self.assertEqual(lookups, [])  # main's copies come from its index: no file is looked up again

    def test_generated_ctor_idx_impl_collides(self):
        r = self.remote
        inductive = r.pull(131, {"library/MathlibExt/C1.lean": "namespace N\ninductive S where | a | b\nend N\n"})
        impl = r.pull(132, {"library/MathlibExt/C2.lean": "namespace N\ndef S.ctorIdx._impl : Nat := 0\nend N\n"})
        self.fetch(131, 132)
        main = self.git.rev_parse("refs/preflight/main")
        for queued, number, head in ((inductive, 131, impl), (impl, 132, inductive)):  # both orders
            found = self.duplicates(main, [{"number": number, "position": 1, "head": queued}], head)["found"]
            self.assertEqual([(d["name"], d["source"]) for d in found], [("N.S.ctorIdx._impl", f"#{number}")])

    def test_escaped_names_collide(self):
        r = self.remote
        queued = r.pull(135, {"library/MathlibExt/E3.lean": "namespace N\ndef «dup» := 1\nend N\n"})
        head = r.pull(136, {"library/MathlibExt/E4.lean": "namespace «N»\ndef dup := 2\nend «N»\n"})
        self.fetch(135, 136)
        main = self.git.rev_parse("refs/preflight/main")
        found = self.duplicates(main, [{"number": 135, "position": 1, "head": queued}], head)["found"]
        self.assertEqual([(d["name"], d["source"]) for d in found], [("N.dup", "#135")])  # one Lean name
        self.assertEqual(preflight._canonical("N.«weird name»"), "N.«weird name»")
        self.assertEqual(preflight._canonical("«def»"), "«def»")

    def test_namespace_on_two_lines_collides(self):
        r = self.remote
        queued = r.pull(143, {"library/MathlibExt/Ns1.lean": "namespace\n  Foo\ndef dup := 1\nend Foo\n"})
        head = r.pull(144, {"library/MathlibExt/Ns2.lean": "def Foo.dup := 2\n"})
        self.fetch(143, 144)
        main = self.git.rev_parse("refs/preflight/main")
        found = self.duplicates(main, [{"number": 143, "position": 1, "head": queued}], head)["found"]
        self.assertEqual([(d["name"], d["source"]) for d in found], [("Foo.dup", "#143")])

    def test_structure_fields_collide(self):
        r = self.remote
        queued = r.pull(41, {"library/MathlibExt/St.lean": "namespace N\nstructure S where\n  x : Nat\nend N\n"})
        head = r.pull(42, {"library/MathlibExt/Sx.lean": "namespace N.S\ndef x : Nat := 0\nend N.S\n"})
        self.fetch(41, 42)
        main = self.git.rev_parse("refs/preflight/main")
        found = self.duplicates(main, [{"number": 41, "position": 1, "head": queued}], head)["found"]
        self.assertEqual([(d["name"], d["source"], d["other_path"]) for d in found],
                         [("N.S.x", "#41", "library/MathlibExt/St.lean")])

    def test_duplicates_in_libraries_only(self):
        main = self.git.rev_parse("refs/preflight/main")
        result = self.duplicates(main, self.entries[:2], self.head)
        self.assertEqual(result["names"], 1)
        self.assertEqual([(d["name"], d["source"], d["path"], d["other_path"]) for d in result["found"]],
                         [("Foo.dup", "#1", "library/MathlibExt/C.lean", "library/MathlibExt/B.lean")])

    def test_renames_and_namespaces_in_the_merge(self):
        r = self.remote
        lines = f"namespace Foo\n{FILLER}end Foo\n".splitlines(keepends=True)
        with_shared = "".join(lines[:5] + ["def shared := 2\n"] + lines[5:])
        head = r.pull(15, {"library/MathlibExt/S.lean": with_shared})
        git(r.path, "checkout", "-q", "--detach", r.main)
        git(r.path, "mv", "library/MathlibExt/S.lean", "library/MathlibExt/Renamed.lean")
        r.write({"library/MathlibExt/Extra.lean": "namespace Foo\ndef shared := 1\nend Foo\n"})
        renamed = r.commit("rename S and add Foo.shared elsewhere")
        git(r.path, "update-ref", "refs/pull/16/head", renamed)
        git(r.path, "checkout", "-q", "main")
        bar = "".join(lines).replace("namespace Foo", "namespace Bar").replace("end Foo", "end Bar")
        renamespaced = r.pull(17, {"library/MathlibExt/S.lean": bar, "library/MathlibExt/Extra.lean": "namespace Bar\ndef shared := 1\nend Bar\n"})
        self.fetch(15, 16, 17)
        main = self.git.rev_parse("refs/preflight/main")
        found = self.duplicates(main, [{"number": 16, "position": 1, "head": renamed}], head)["found"]
        self.assertEqual([(d["name"], d["path"], d["source"], d["other_path"]) for d in found],
                         [("Foo.shared", "library/MathlibExt/Renamed.lean", "#16", "library/MathlibExt/Extra.lean")])
        found = self.duplicates(main, [{"number": 17, "position": 1, "head": renamespaced}], head)["found"]
        self.assertEqual([(d["name"], d["source"], d["other_path"]) for d in found],
                         [("Bar.shared", "#17", "library/MathlibExt/Extra.lean")])

    def test_anonymous_instances_and_generated_names(self):
        r = self.remote
        queued = r.pull(18, {"library/MathlibExt/I1.lean": "namespace Foo\ninstance : Inhabited Pt := ⟨⟨0⟩⟩\nend Foo\n"})
        head = r.pull(19, {"library/MathlibExt/I2.lean": "namespace Foo\ninstance : Inhabited Pt := ⟨⟨1⟩⟩\n"
                                                 "@[simps] def e : Nat ≃ Nat := Equiv.refl _\nend Foo\n"})
        self.fetch(18, 19)
        main = self.git.rev_parse("refs/preflight/main")
        result = self.duplicates(main, [{"number": 18, "position": 1, "head": queued}], head)
        self.assertEqual([(d.get("instance", False), d["name"], d["source"]) for d in result["found"]],
                         [(False, "Foo.instInhabitedPt", "#18")])  # the same approximate name, reported once
        self.assertEqual(result["unpredictable"], ["@[simps] on Foo.e"])
        other = r.pull(20, {"library/MathlibExt/I3.lean": "namespace Foo\ninstance : Inhabited (Option Pt) := ⟨none⟩\nend Foo\n"})
        self.fetch(20)
        result = self.duplicates(main, [{"number": 20, "position": 1, "head": other}], head)
        self.assertEqual([(d.get("instance", False), d["name"], d["source"]) for d in result["found"]],
                         [(True, "an anonymous Inhabited instance in Foo", "#20")])  # one class, one namespace

    def test_names_that_only_the_merge_creates(self):
        r = self.remote
        r.write({"library/MathlibExt/Old.lean": "namespace Bar\ndef shared := 0\nend Bar\n"})
        git(r.path, "commit", "-q", "-m", "Merge pull request #21 from x")
        base = git(r.path, "rev-parse", "HEAD")
        lines = f"namespace Foo\n{FILLER}end Foo\n".splitlines(keepends=True)
        head = r.pull(22, {"library/MathlibExt/S.lean": "".join(lines[:5] + ["def shared := 2\n"] + lines[5:])}, base=base)
        bar = "".join(lines).replace("namespace Foo", "namespace Bar").replace("end Foo", "end Bar")
        renamespaced = r.pull(23, {"library/MathlibExt/S.lean": bar}, base=base)
        self.fetch(22, 23)
        result = self.duplicates(base, [{"number": 23, "position": 1, "head": renamespaced}], head)
        self.assertEqual([(d["name"], d["source"], d["other_path"]) for d in result["found"]],
                         [("Bar.shared", "main", "library/MathlibExt/Old.lean")])  # looked up in all of main

    def test_a_name_the_queue_gives_it_is_looked_up_in_main(self):
        r = self.remote
        lines = f"namespace Foo\n{FILLER}end Foo\n".splitlines(keepends=True)
        head = r.pull(30, {"library/MathlibExt/S.lean": "".join(lines[:5] + ["def shared := 2\n"] + lines[5:])})
        bar = "".join(lines).replace("namespace Foo", "namespace Bar").replace("end Foo", "end Bar")
        r.write({"library/MathlibExt/S.lean": bar, "library/MathlibExt/Old.lean": "namespace Foo\ndef shared := 0\nend Foo\n"})
        since = r.commit("Merge pull request #31 from x")  # the head merged into this main: Bar.shared
        back = r.pull(32, {"library/MathlibExt/S.lean": "".join(lines)}, base=since)  # Bar back to Foo
        self.fetch(30, 32)
        alone = self.duplicates(since, [], head, since=since)
        self.assertEqual(alone["found"], [])  # its merge into this main is fine
        queued = self.duplicates(since, [{"number": 32, "position": 1, "head": back}], head, since=since)
        self.assertEqual([(d["name"], d["source"], d["other_path"]) for d in queued["found"]],
                         [("Foo.shared", "main", "library/MathlibExt/Old.lean")])

    def test_left_out_entries_meet_main_since_the_merge_base(self):
        r = self.remote
        base = r.main
        r.write({"library/MathlibExt/Added.lean": "namespace Foo\ndef shared := 0\nend Foo\n"})
        main = r.commit("Merge pull request #33 from x")
        removes = r.pull(34, {"lakefile.toml": 'name = "removes"\n'}, base=main)
        git(r.path, "checkout", "-q", "--detach", removes)
        git(r.path, "rm", "-q", "library/MathlibExt/Added.lean")
        removes = r.commit("remove main's copy")
        git(r.path, "update-ref", "refs/pull/34/head", removes)
        git(r.path, "checkout", "-q", "main")
        keeps = r.pull(35, {"lakefile.toml": 'name = "keeps"\n'}, base=main)
        head = r.pull(36, {"library/MathlibExt/N.lean": "namespace Foo\ndef shared := 1\nend Foo\n"}, base=base)
        self.fetch(34, 35, 36)
        entries = [{"number": 34, "position": 1, "head": removes}, {"number": 35, "position": 2, "head": keeps}]
        found = self.duplicates(main, entries, head, since=base)["found"]
        self.assertEqual([(d["name"], d["source"], d["other_path"]) for d in found],
                         [("Foo.shared", "main", "library/MathlibExt/Added.lean")])

    def test_names_generated_on_the_other_side(self):
        r = self.remote
        queued = r.pull(24, {"library/MathlibExt/G1.lean": "namespace Foo\n@[simps] def simpleBox : Nat ≃ Nat := Equiv.refl _\nend Foo\n"})
        head = r.pull(25, {"library/MathlibExt/G2.lean": "namespace Foo\ntheorem simpleBox_apply : True := trivial\nend Foo\n"})
        self.fetch(24, 25)
        main = self.git.rev_parse("refs/preflight/main")
        result = self.duplicates(main, [{"number": 24, "position": 1, "head": queued}], head)
        self.assertEqual(result["unpredictable"], ["@[simps] on Foo.simpleBox (#24), next to Foo.simpleBox_apply"])

    def test_paired_alias_collides(self):
        r = self.remote
        paired = r.pull(9, {"library/MathlibExt/P.lean": "namespace Foo\nalias ⟨fwd, bwd⟩ := Iff.rfl\nend Foo\n"})
        head = r.pull(14, {"library/MathlibExt/Q.lean": "namespace Foo\ntheorem bwd : True := trivial\nend Foo\n"})
        self.fetch(9, 14)
        main = self.git.rev_parse("refs/preflight/main")
        found = self.duplicates(main, [{"number": 9, "position": 1, "head": paired}], head)["found"]
        self.assertEqual([(d["name"], d["source"]) for d in found], [("Foo.bwd", "#9")])
        git(r.path, "merge", "-q", "--no-ff", "-m", "Merge pull request #9 from x", paired)
        merged = git(r.path, "rev-parse", "HEAD")
        self.fetch()
        found = self.duplicates(merged, [], head, since=r.main)["found"]
        self.assertEqual([(d["name"], d["source"], d["main_pr"]) for d in found], [("Foo.bwd", "main", 9)])

    def test_duplicates_in_one_file(self):
        r = self.remote
        lines = f"namespace Foo\n{FILLER}end Foo\n".splitlines(keepends=True)
        top = "".join(lines[:2] + ["def shared := 1\n"] + lines[2:])
        bottom = "".join(lines[:-1] + ["def shared := 2\n"] + lines[-1:])
        early = r.pull(4, {"library/MathlibExt/S.lean": top})
        late = r.pull(11, {"library/MathlibExt/S.lean": bottom})
        same = r.pull(5, {"library/MathlibExt/S.lean": bottom})
        self.fetch(4, 5, 11)
        main = self.git.rev_parse("refs/preflight/main")
        twice = self.duplicates(main, [{"number": 4, "position": 1, "head": early}], late)
        self.assertEqual([(d["name"], d["path"], d["other_path"]) for d in twice["found"]],
                         [("Foo.shared", "library/MathlibExt/S.lean", "library/MathlibExt/S.lean")])
        once = self.duplicates(main, [{"number": 5, "position": 1, "head": same}], late)
        self.assertEqual(once["found"], [])

    def test_two_moves_of_one_helper(self):
        r = self.remote
        lines = f"namespace Foo\n{FILLER}end Foo\n".splitlines(keepends=True)
        without = "".join(line for line in lines if not line.startswith("def filler3 "))
        moved = "namespace Foo\ndef filler3 := 3\nend Foo\n"
        first = r.pull(8, {"library/MathlibExt/S.lean": without, "library/MathlibExt/Y.lean": moved})
        second = r.pull(12, {"library/MathlibExt/S.lean": without, "library/MathlibExt/Z.lean": moved})
        alone = r.pull(13, {"library/MathlibExt/S.lean": without, "library/MathlibExt/Y.lean": moved})
        self.fetch(8, 12, 13)
        main = self.git.rev_parse("refs/preflight/main")
        both = self.duplicates(main, [{"number": 8, "position": 1, "head": first}], second)
        self.assertEqual([(d["name"], d["path"], d["other_path"]) for d in both["found"]],
                         [("Foo.filler3", "library/MathlibExt/Z.lean", "library/MathlibExt/Y.lean")])
        self.assertEqual(self.duplicates(main, [], alone)["found"], [])

    def test_duplicates_on_main_since_the_merge_base(self):
        r = self.remote
        git(r.path, "merge", "-q", "--no-ff", "-m", "Merge pull request #1 from x", self.dup)
        main = git(r.path, "rev-parse", "HEAD")
        self.fetch()
        result = self.duplicates(main, [], self.head, since=r.main)
        self.assertEqual([(d["source"], d["main_pr"]) for d in result["found"]], [("main", 1)])
        # Main's index holds every copy, whatever the merge base: no pull request changed it on main since this one.
        again = self.duplicates(main, [], self.head, since=main)["found"]
        self.assertEqual([(d["source"], d["main_pr"]) for d in again], [("main", None)])

    def test_an_old_merge_base_needs_no_merge_of_main(self):
        """A pull request whose merge base is far behind main: main has since added thousands of library files. Its
        names are looked up in main's index of all of them, with no limit on how many main changed: a new name passes,
        and one that main declares in a file added since the merge base is found (made-up files)."""
        r = self.remote
        base = r.main
        r.write({f"library/MathlibExt/Gen/F{i}.lean": f"namespace Gen{i}\ndef f := {i}\nend Gen{i}\n" for i in range(3001)})
        main = r.commit("Merge pull request #400 from x")
        fresh = r.pull(401, {"library/MathlibExt/Fresh.lean": "namespace Fresh\ndef only := 1\nend Fresh\n"}, base=base)
        clash = r.pull(402, {"library/MathlibExt/Clash.lean": "namespace Gen7\ndef f := 2\nend Gen7\n"}, base=base)
        self.fetch(401, 402)
        with contextlib.redirect_stderr(io.StringIO()) as note:
            passing = self.duplicates(main, [], fresh, since=base)
        self.assertEqual((passing["names"], passing["found"], passing["unpredictable"]), (1, [], []))
        self.assertNotIn("unavailable", passing)
        self.assertIn("of main's files", note.getvalue())  # read once; the store serves the next runs
        self.assertEqual(preflight.evaluate(ready_facts(duplicates=passing), NOW)["verdict"], "READY")
        with contextlib.redirect_stderr(io.StringIO()) as note:
            found = self.duplicates(main, [], clash, since=base)["found"]
        self.assertEqual(note.getvalue(), "")
        self.assertEqual([(d["name"], d["source"], d["other_path"], d["main_pr"]) for d in found],
                         [("Gen7.f", "main", "library/MathlibExt/Gen/F7.lean", 400)])

    def test_a_renamed_declaration_meets_main(self):
        """A name the pull request renames a declaration to counts as added: one that main declares is found, even in
        the file it changes. A declaration moved to another file under its own name is no duplicate."""
        r = self.remote
        lines = f"namespace Foo\n{FILLER}end Foo\n".splitlines(keepends=True)
        renamed = r.pull(410, {"library/MathlibExt/S.lean": "".join(lines[:4] + ["def filler4 := 3\n"] + lines[5:])})
        moved = r.pull(411, {"library/MathlibExt/A.lean": "", "library/MathlibExt/Moved.lean": "namespace Foo\ndef a := 1\nend Foo\n"})
        self.fetch(410, 411)
        main = self.git.rev_parse("refs/preflight/main")
        found = self.duplicates(main, [], renamed)["found"]
        self.assertEqual([(d["name"], d["source"], d["other_path"]) for d in found],
                         [("Foo.filler4", "main", "library/MathlibExt/S.lean")])
        self.assertEqual(self.duplicates(main, [], moved)["found"], [])

    def test_main_names_are_kept_between_runs(self):
        r = self.remote
        main = self.git.rev_parse("refs/preflight/main")
        real = preflight.declarations

        def at(commit: str) -> dict:
            return preflight.main_names(self.git, commit, commit)[0]
        with mock.patch.object(preflight, "declarations", side_effect=real) as parse:
            first = at(main)
            self.assertIn(("Foo.filler3", 5), first["library/MathlibExt/S.lean"])
            self.assertEqual(parse.call_count, 2)  # main's two library files, MathlibExtTest's aside
            self.assertEqual(at(main), first)
            self.assertEqual(parse.call_count, 2)  # from the store
            r.write({"library/MathlibExt/A.lean": "namespace Foo\ndef a := 1\ndef b := 2\nend Foo\n"})
            moved = r.commit("Merge pull request #420 from x")
            self.fetch()
            self.assertIn(("Foo.b", 3), at(moved)["library/MathlibExt/A.lean"])
            self.assertEqual(parse.call_count, 3)  # the one file that changed
            store = Path(f"{self.git.dir}.names.json")
            saved = json.loads(store.read_text())
            emptied = {oid: [[], tag] for oid, (_, tag) in saved["blobs"].items()}  # well formed, its tags kept
            forged = {oid: [[], preflight.hmac.new(b"another key", json.dumps(  # tagged without the token's key
                [saved["reader"], oid, []], ensure_ascii=False, separators=(",", ":")).encode(), "sha256").hexdigest()]
                for oid in saved["blobs"]}
            odd_tag = {oid: [found, "é" * 64] for oid, (found, _) in saved["blobs"].items()}  # not a hex digest
            unencodable = {oid: [[["Foo.\ud800", 1]], tag] for oid, (_, tag) in saved["blobs"].items()}
            for broken in ("{", dict(saved, reader="another reader"), dict(saved, blobs=emptied),
                           dict(saved, blobs=forged), dict(saved, blobs=odd_tag), dict(saved, blobs=unencodable)):
                with self.subTest(broken=str(broken)[:60]):
                    store.write_text(broken if isinstance(broken, str) else json.dumps(broken))
                    calls = parse.call_count
                    self.assertIn(("Foo.b", 3), at(moved)["library/MathlibExt/A.lean"])  # read again from the blobs
                    self.assertEqual(parse.call_count, calls + 2)
            store.write_text(json.dumps(dict(saved, blobs=emptied)))  # what an unverified entry would hide
            head = r.pull(421, {"library/MathlibExt/H.lean": "namespace Foo\ndef b := 3\nend Foo\n"}, base=moved)
            self.fetch(421)
            self.assertEqual([(d["name"], d["source"]) for d in self.duplicates(moved, [], head)["found"]],
                             [("Foo.b", "main")])
            self.git.names_key = None  # no key, no store: each run reads every file
            store.unlink()
            calls = parse.call_count
            at(moved)
            at(moved)
            self.assertEqual((parse.call_count, store.exists()), (calls + 4, False))

    def test_main_s_files_are_read_a_bounded_batch_at_a_time(self):
        main = self.git.rev_parse("refs/preflight/main")
        self.git.names_key = None
        whole = preflight.main_names(self.git, main, main)[0]
        with mock.patch.object(preflight, "NAME_BATCH_BYTES", 1), \
                mock.patch.object(self.git, "blobs", wraps=self.git.blobs) as blobs:
            self.assertEqual(preflight.main_names(self.git, main, main)[0], whole)
        self.assertEqual(sorted(len(c.args[0]) for c in blobs.call_args_list), [1, 1])  # one file a read

    def test_a_library_entry_it_cannot_read_leaves_no_index(self):
        r = self.remote
        for kind, add in (("symbolic link", lambda: (r.path / "library/MathlibExt" / "L.lean").symlink_to("A.lean")),
                          ("submodule", lambda: None)):
            with self.subTest(kind=kind):
                git(r.path, "checkout", "-q", "main")
                add()
                git(r.path, "add", "-A")
                if kind == "submodule":  # a gitlink, which no working tree holds
                    git(r.path, "update-index", "--add", "--cacheinfo", f"160000,{r.main},library/MathlibExt/Sub")
                main = r.commit(f"Merge pull request #42{len(kind)} from x")
                head = r.pull(430 + len(kind), {"library/MathlibExt/H.lean": "namespace Foo\ndef h := 1\nend Foo\n"}, base=main)
                self.fetch(430 + len(kind))
                result = self.duplicates(main, [], head)
                self.assertIn(f"a {kind}, whose declarations preflight does not read", result["unavailable"])
                git(r.path, "rm", "-q", "--cached", {"symbolic link": "library/MathlibExt/L.lean"}.get(kind, "library/MathlibExt/Sub"))
                if kind == "symbolic link":
                    (r.path / "library/MathlibExt" / "L.lean").unlink()
                r.commit(f"Merge pull request #44{len(kind)} from x")

    def test_private_names_in_a_file_the_merge_changes(self):
        """Main and the pull request each add the same private name to one file, which merges cleanly: a clash in
        that module, which main's copy of the file shows; the same private name in another file is none."""
        r = self.remote
        lines = f"namespace K\n{FILLER}end K\n".splitlines(keepends=True)
        r.write({"library/MathlibExt/S.lean": "".join(lines)})
        base = r.commit("Merge pull request #439 from x")
        r.write({"library/MathlibExt/S.lean": "".join(lines[:2] + ["private def dup := 0\n"] + lines[2:])})
        main = r.commit("Merge pull request #440 from x")
        head = r.pull(441, {"library/MathlibExt/S.lean": "".join(lines[:-1] + ["private def dup := 1\n"] + lines[-1:])},
                      base=base)
        apart = r.pull(442, {"library/MathlibExt/P.lean": "namespace K\nprivate def dup := 2\nend K\n"}, base=base)
        self.fetch(441, 442)
        self.assertEqual([(d["name"], d["source"]) for d in self.duplicates(main, [], head, since=base)["found"]],
                         [("K.dup", "main")])
        self.assertEqual(self.duplicates(main, [], apart, since=base)["found"], [])

    def test_markers_main_added_since_the_merge_base(self):
        """The names that main's attributes and syntax commands may generate, added since the pull request's merge
        base, however far back, are compared with the names it adds: hand checks, as for the queue's markers."""
        r = self.remote
        base = r.main
        r.write({"library/MathlibExt/G1.lean": "namespace Foo\n@[simps] def simpleBox : Nat ≃ Nat := Equiv.refl _\nend Foo\n",
                 "library/MathlibExt/P1.lean": 'namespace N\nsyntax "quuxprobe" : term\nend N\n'})
        main = r.commit("Merge pull request #460 from x")
        simps = r.pull(461, {"library/MathlibExt/G2.lean":
                             "namespace Foo\ntheorem simpleBox_apply : True := trivial\nend Foo\n"}, base=base)
        parser = r.pull(462, {"library/MathlibExt/P2.lean": "namespace N\ndef termQuuxprobe := 2\nend N\n"}, base=base)
        self.fetch(461, 462)
        self.assertEqual(self.duplicates(main, [], simps, since=base)["unpredictable"],
                         ["@[simps] on Foo.simpleBox (main), next to Foo.simpleBox_apply"])
        self.assertEqual(self.duplicates(main, [], parser, since=base)["unpredictable"],
                         ["the parser that a syntax command on main adds, named N.termQuuxprobe or N.termQuuxprobe_n, "
                          "next to N.termQuuxprobe"])

    def test_the_store_is_written_through_a_file_of_its_own(self):
        """A link where a temporary file of the store might be is never followed: the store is written through a
        file created under a fresh name, which is gone afterwards."""
        main = self.git.rev_parse("refs/preflight/main")
        store = Path(f"{self.git.dir}.names.json")
        target = store.parent / "elsewhere.txt"
        target.write_text("untouched")
        store.with_name(store.name + ".tmp").symlink_to(target)
        self.assertIn(("Foo.a", 2), preflight.main_names(self.git, main, main)[0]["library/MathlibExt/A.lean"])
        self.assertEqual(target.read_text(), "untouched")
        self.assertIn("blobs", json.loads(store.read_text()))
        self.assertEqual(sorted(p.name for p in store.parent.glob(f"{store.name}.*")), [f"{store.name}.tmp"])

    def test_a_file_main_deleted_is_not_read(self):
        """Main's additions since the merge base come from the files it changed; one it deleted adds nothing, so its
        old copy is not read, whatever it holds."""
        r = self.remote
        r.write({"library/MathlibExt/Big.lean": "namespace Foo\n" + "-- filler\n" * 400 + "end Foo\n"})
        base = r.commit("Merge pull request #470 from x")
        git(r.path, "rm", "-q", "library/MathlibExt/Big.lean")
        main = r.commit("Merge pull request #471 from x")
        head = r.pull(472, {"library/MathlibExt/H.lean": "namespace Foo\ndef fresh := 1\nend Foo\n"}, base=base)
        self.fetch(472)
        with mock.patch.object(preflight, "MAX_BLOB_BYTES", 2000):  # the deleted file is bigger than that
            result = self.duplicates(main, [], head, since=base)
        self.assertEqual((result.get("unavailable"), result["found"], result["unpredictable"]), (None, [], []))

    def test_a_marker_both_sides_add_to_one_file(self):
        """Main and the pull request each add the same syntax to one file, which merges cleanly: main's copy still
        counts, beside the pull request's; a merge that removes main's copy leaves none."""
        r = self.remote
        lines = f"namespace N\n{FILLER}end N\n".splitlines(keepends=True)
        r.write({"library/MathlibExt/P.lean": "".join(lines)})
        base = r.commit("Merge pull request #480 from x")
        r.write({"library/MathlibExt/P.lean": "".join(lines[:2] + ['syntax "quuxprobe" : term\n'] + lines[2:])})
        main = r.commit("Merge pull request #481 from x")
        both = r.pull(482, {"library/MathlibExt/P.lean": "".join(lines[:-1] + ['syntax "quuxprobe" : term\n'] + lines[-1:])},
                      base=base)
        removes = r.pull(483, {"library/MathlibExt/P.lean": "".join(lines[:-1] + ["def termQuuxprobe := 2\n"] + lines[-1:])},
                         base=main)  # main's syntax gone, its name declared
        self.fetch(482, 483)
        self.assertEqual(self.duplicates(main, [], both, since=base)["unpredictable"],
                         ["the parser that a syntax command adds, named N.termQuuxprobe or N.termQuuxprobe_n, next to "
                          "another parser named after its syntax (N.termQuuxprobe)"])
        self.assertEqual(self.duplicates(main, [], removes, since=base)["unpredictable"], [])

    def test_equation_names_of_a_definition_on_main(self):
        """Lean reserves `f.eq_1` and the like for a definition f: declaring one where main defines f, or the
        reverse, is a hand check, wherever main has it, unless the merge removes main's definition."""
        r = self.remote
        r.write({"library/MathlibExt/F.lean": "namespace N\ndef f : Nat → Nat\n  | 0 => 0\n  | n + 1 => n\nend N\n",
                 "library/MathlibExt/E.lean": "namespace N\ntheorem g.eq_1 : True := trivial\nend N\n"})
        main = r.commit("Merge pull request #450 from x")
        explicit = r.pull(451, {"library/MathlibExt/H.lean": "namespace N\ntheorem f.eq_1 : True := trivial\nend N\n"},
                          base=main)
        defines = r.pull(452, {"library/MathlibExt/G.lean": "namespace N\ndef g : Nat := 0\nend N\n"}, base=main)
        removes = r.pull(453, {"library/MathlibExt/F.lean": "namespace N\ntheorem f.eq_1 : True := trivial\nend N\n"},
                         base=main)
        self.fetch(451, 452, 453)
        for head, said in ((explicit, "N.f.eq_1, a name Lean reserves for the definition N.f"),
                           (defines, "N.g.eq_1, a name Lean reserves for the definition N.g")):
            with self.subTest(said=said):
                self.assertIn(said, self.duplicates(main, [], head)["unpredictable"])
        self.assertEqual(self.duplicates(main, [], removes)["unpredictable"], [])  # its own file, main's f gone

    @NEEDS_GIT_245
    def test_main_s_files_are_read_without_the_run_s_budget(self):
        """Main's own files, which no pull request chooses, are neither sized through GitHub first nor counted against
        what one run may download and read; the files a pull request chooses still are."""
        main = self.git.rev_parse("refs/preflight/main")
        theirs = self.git.root_oids(self.head, ("library/MathlibExt/C.lean",))["library/MathlibExt/C.lean"]
        self.git.prefetch({theirs})  # a pull request's file, downloaded already
        self.git.size_oracle = mock.Mock(side_effect=AssertionError("asked GitHub for sizes"))
        with mock.patch.object(preflight, "MAX_BLOBS_BYTES", 1):
            self.assertIn(("Foo.a", 2), preflight.main_names(self.git, main, main)[0]["library/MathlibExt/A.lean"])
            self.assertEqual(self.git.read, {})
            with self.assertRaises(preflight.Failure):  # read: counted
                self.git.blobs({theirs})

    def test_an_index_of_main_that_cannot_be_read_fails_closed(self):
        r = self.remote
        r.write({"library/MathlibExt/Bad.lean": 'namespace Foo\ndef s := "never closed\nend Foo\n'})
        main = r.commit("Merge pull request #430 from x")
        head = r.pull(431, {"library/MathlibExt/H.lean": "namespace Foo\ndef h := 1\nend Foo\n"}, base=main)
        self.fetch(431)
        result = self.duplicates(main, [], head)
        self.assertEqual((result["names"], result["found"]), (None, []))
        self.assertTrue(result["unavailable"].startswith("main's declaration-name index could not be read (an "
                                                         "unterminated"), result)
        verdict = preflight.evaluate(ready_facts(duplicates=result), NOW)
        failed = next(c for c in verdict["checks"] if c["name"] == "duplicates")
        self.assertEqual((verdict["verdict"], failed["next"]), ("NOT READY", "run preflight again"))  # no merge of main

    @NEEDS_GIT_245
    def test_only_conflicts_and_duplicates_read_little(self):
        responses, logs = github_6650(self.head)
        pull = responses[f"/repos/{REPO}/pulls/6650"]
        pull.update(mergeable=True, mergeable_state="clean")
        pull["head"]["repo"] = {"full_name": REPO}
        fixture = load("github_6650.json")
        logs[fixture["job_id"]] = logs[fixture["job_id"]].replace("5c77d5224cebd12e0808329f65611358b2a85d9a",
                                                                  self.remote.main)
        git(self.remote.path, "update-ref", "refs/pull/6650/head", self.head)

        def run(only):
            gh = FakeGitHub(responses, logs, queue_answer([(1, self.dup), (2, self.bump), (3, self.edit)],
                                                          main=self.remote.main))
            return gh, preflight.gather(gh, self.git, 6650, NOW, frozenset(only))
        gh, facts = run({"conflicts"})
        self.assertEqual((gh.calls, gh.queries.count("queue")), ([], 1))  # the queue and the pull request: one request
        self.assertEqual(set(gh.queries), {"queue", "sizes"})  # and the sizes of what a cold clone downloads
        gh, facts = run({"conflicts", "duplicates"})  # no check run, no CI run: only the clone
        self.assertEqual(gh.calls, [])
        result = preflight.evaluate(facts, NOW)
        self.assertEqual([c["name"] for c in result["checks"]], ["state", "conflicts", "duplicates"])
        self.assertEqual(result["only"], ["conflicts", "duplicates"])
        self.assertIn("NOT READY (only state, conflicts, duplicates)", preflight.render(result))
        self.assertIn("Foo.dup", next(c for c in result["checks"] if c["name"] == "duplicates")["items"][0])
        gh, facts = run({"reviews"})  # its reviews, main's code owners and its files: no check runs, no clone
        self.assertEqual((gh.calls, gh.queries), ([f"/repos/{REPO}/contents/.github/CODEOWNERS?ref={self.remote.main}",
                                                   f"/repos/{REPO}/pulls/6650/reviews",
                                                   f"/repos/{REPO}/pulls/6650/commits",
                                                   f"/repos/{REPO}/pulls/6650/files"], ["queue"]))
        result = preflight.evaluate(facts, NOW)
        self.assertEqual(([c["name"] for c in result["checks"]], result["verdict"]),
                         (["state", "reviews", "author"], "NOT READY"))
        self.assertIn("no approval of the exact head", result["checks"][1]["detail"])  # #6650 has a [bot]'s alone
        self.assertIn("without --only", result["next"])

    @NEEDS_GIT_245
    def test_main_is_the_one_the_queue_was_read_against(self):
        responses, logs = github_6650(self.head)
        pull = responses[f"/repos/{REPO}/pulls/6650"]
        pull.update(mergeable=True, mergeable_state="clean")
        pull["head"]["repo"] = {"full_name": REPO}
        git(self.remote.path, "update-ref", "refs/pull/6650/head", self.head)
        read = self.remote.main
        self.remote.write({"docs/later.md": "later\n"})
        self.remote.commit("Merge pull request #11 from x")  # main moves on after the queue was read
        gh = FakeGitHub(responses, logs, queue_answer([(1, self.dup)], main=read))
        facts = preflight.gather(gh, self.git, 6650, NOW, frozenset({"conflicts"}))
        self.assertEqual(facts["main"], read)  # one snapshot: that queue on that main

    @NEEDS_GIT_245
    def test_gather_and_evaluate_end_to_end(self):
        responses, logs = github_6650(self.head)
        pull = responses[f"/repos/{REPO}/pulls/6650"]
        pull.update(mergeable=True, mergeable_state="clean", user={"login": "author"})
        pull["head"]["repo"] = {"full_name": REPO}
        approval = {"id": 1, "user": {"login": "reviewer"}, "state": "APPROVED", "commit_id": self.head,
                    "submitted_at": "2026-11-23T17:00:00Z", "body": "Looks good.", "author_association": "MEMBER"}
        responses[f"/repos/{REPO}/pulls/6650/reviews"].append(approval)  # #6650 itself has only a [bot]'s
        fixture = load("github_6650.json")
        logs[fixture["job_id"]] = logs[fixture["job_id"]].replace("5c77d5224cebd12e0808329f65611358b2a85d9a",
                                                                  self.remote.main)
        gh = FakeGitHub(responses, logs, queue_answer([(1, self.dup), (2, self.bump), (3, self.edit)],
                                                      main=self.remote.main))
        git(self.remote.path, "update-ref", "refs/pull/6650/head", self.head)  # the fake pull request's head
        gh.responses[f"/repos/{REPO}/activity?ref=refs/heads/main&time_period=day"] = []  # a quiet day on main
        read_at = []
        real = preflight.workflow_jobs
        with mock.patch.object(preflight, "workflow_jobs", side_effect=lambda g, c: read_at.append(c) or real(g, c)):
            facts = preflight.gather(gh, self.git, 6650, NOW)
        self.assertEqual(read_at, [facts["main"]])  # the checks and the verdict use one main
        self.assertEqual(facts["author"], "author")
        self.assertEqual(facts["reviews"], {"change_requests": [], "approvals": [
            {"id": 1, "state": "APPROVED", "commit": self.head, "submitted_at": "2026-11-23T17:00:00Z",
             "login": "reviewer", "association": "MEMBER", "write": "permission"}], "set_aside": [], "covered": 4,
            "owners_of_all": ["other", "reviewer"],
            "writers": ["author"],
            "unattributed": [], "listed_in_part": False, "listed_none": False,
            "code_owners": {path: ["reviewer", "other"] for path in FILES_6650},
            "codeowners_file": ".github/CODEOWNERS", "unowned": [], "files_listed_in_part": False,
            "permissions": {"reviewer": "write"}, "codeowner_logins": ["akiezun", "other", "reviewer", "VivienCabannes"]})
        result = preflight.evaluate(facts, NOW)
        failed = {c["name"]: c for c in result["checks"] if not c["ok"]}
        self.assertEqual(result["verdict"], "NOT READY")
        self.assertEqual(set(failed), {"conflicts", "duplicates", "author"})  # "author" is no login CODEOWNERS names
        self.assertEqual([c["name"] for c in result["checks"]][:3], ["state", "reviews", "required checks"])
        self.assertIn("wait for #3 to land", failed["conflicts"]["next"])
        self.assertIn("Foo.dup", failed["duplicates"]["items"][0])
        self.assertEqual(json.loads(json.dumps(result))["verdict"], "NOT READY")

    @NEEDS_GIT_245
    def test_a_forks_required_checks_end_to_end(self):
        """The checks of fork pull requests made up after #42017 and #55665 (not read), as gather reads them: GitHub
        lists no pull request for their runs, which count when they ran on the head from the pull request's fork."""
        head, fork = self.head, "contributor/atlas-lean"
        rules = [{"type": "required_status_checks", "parameters": {"required_status_checks": [
            {"context": "guard", "integration_id": preflight.ACTIONS_APP_ID}]}}]  # main's rules, in GitHub's shape

        def verdict(number: int, head_repo: str | None, *runs: tuple[str, str | None]) -> dict:
            """The verdict on the checks alone of pull request `number`, from `head_repo` at `head`, whose guard passed
            in `runs` (oldest first: each run's head_sha and head repository), pull_request runs that list no pull
            request."""
            check_runs = []
            responses = {f"/repos/{REPO}/pulls/{number}": {"head": {"sha": head, "repo": head_repo and {
                             "full_name": head_repo}}, "base": {"ref": "main"}, "state": "open", "mergeable": True,
                             "mergeable_state": "clean"},
                         f"/repos/{REPO}/rules/branches/main": rules,
                         f"/repos/{REPO}/commits/{head}/status": {"statuses": []},
                         f"/repos/{REPO}/commits/{head}/check-runs": {"check_runs": check_runs}}
            for n, (sha, repo) in enumerate(runs, 1):
                responses[f"/repos/{REPO}/actions/runs/{n}"] = {
                    "event": "pull_request", "pull_requests": [], "path": ".github/workflows/bump-guard.yml",
                    "head_sha": sha, "head_branch": "patch-1", "head_repository": repo and {"full_name": repo}}
                check_runs.append({"id": 10 + n, "name": "guard", "app": {"id": preflight.ACTIONS_APP_ID},
                                   "status": "completed", "conclusion": "success",
                                   "details_url": f"https://github.com/{REPO}/actions/runs/{n}/job/{10 + n}"})
            gh = FakeGitHub(responses, queue=queue_answer([], main=self.remote.main))
            facts = preflight.gather(gh, self.git, number, NOW, frozenset({"checks"}))
            self.assertEqual((facts["fork"], facts["head_repo"]), (head_repo != REPO, head_repo))
            return preflight.evaluate(facts, NOW)

        ready = verdict(42017, fork, (head, fork))  # #42017: its run, on its head from its fork
        self.assertEqual((ready["verdict"], [c["name"] for c in ready["checks"]]),
                         ("READY", ["state", "required checks"]))
        for number, head_repo, runs in ((55665, fork, [("5" * 40, fork)]),  # #55665: its runs are on another head
                                        # a newer run of its head from another fork counts for nothing, and is not
                                        # passed over for the older one either
                                        (42017, fork, [(head, fork), (head, "someone/atlas-lean")]),
                                        (7000, REPO, [(head, REPO)]),  # from this repository, listing none: as before
                                        (42017, None, [(head, fork)])):  # its fork gone: nothing ties its runs
            with self.subTest(number=number, head_repo=head_repo, runs=runs):
                result = verdict(number, head_repo, *runs)
                checks = {c["name"]: c for c in result["checks"]}
                self.assertEqual(result["verdict"], "NOT READY")
                self.assertIn("cannot be tied to this pull request", checks["required checks"]["detail"])
                self.assertEqual("fork" in checks, head_repo is None)


# --------------------------------------------------------------------------------------------------


def data_naming_other_files(records: dict[str, list[str]], read) -> dict[str, list[str]]:
    """For each listed JSON or JSONL file of data (see preflight.DATA), the tracked files that are not data
    and that a string in it names, from the root or from the file's own directory, with `./` and `..`
    resolved. `records` maps each tracked path to its mode, type and blob; `read` gives a blob's text. Each
    blob is read once for each format it is listed in."""
    def strings(value):  # every key and string value of a JSON document
        if isinstance(value, str):
            yield value
        elif isinstance(value, dict):
            for key, item in value.items():
                yield key
                yield from strings(item)
        elif isinstance(value, list):
            for item in value:
                yield from strings(item)
    listed = [path for path in records if not preflight.is_check_code(path, records[path][0])
              and path.endswith((".json", ".jsonl"))]  # data, as preflight has it: a manifest is code
    by_blob: dict[tuple[str, bool], list[str]] = {}
    for path in listed:
        by_blob.setdefault((records[path][2], path.endswith(".jsonl")), []).append(path)
    found: dict[str, list[str]] = {}
    for (oid, lines), paths in by_blob.items():
        text = read(oid)
        documents = [json.loads(line) for line in text.replace("\r\n", "\n").replace("\r", "\n").split("\n")
                     if line.strip()] if lines else [json.loads(text)]  # lines as sync_wiki.read_rows splits them:
        # at a line feed or a carriage return, never at U+2028 or U+0085 inside a string
        named = {s for document in documents for s in strings(document)}
        del text, documents
        for path in paths:
            here = posixpath.dirname(path)
            targets = {posixpath.normpath(spelled) for s in named for spelled in (s, posixpath.join(here, s))
                       if s and not s.startswith("/")}
            bad = sorted(t for t in targets if t in records and preflight.is_check_code(t, records[t][0]))
            if bad:
                found[path] = bad
    return found


def ready_facts(**changes) -> dict:
    head = "1" * 40
    facts = {
        "pr": 7000, "repo": REPO, "head": head, "node_id": "PR_x", "title": "t", "state": "open", "draft": False,
        "base": "main", "fork": False, "mergeable": True, "mergeable_state": "clean", "changed_files": 3,
        "queue": {"entries": [{"number": 6999, "position": 1, "head": "2" * 40, "state": "QUEUED"}], "own": None},
        "author": "author",
        "reviews": {"change_requests": [], "approvals": [{"id": 9, "state": "APPROVED", "commit": head,
                                                          "submitted_at": "2026-11-23T17:00:00Z",
                                                          "login": "reviewer"}],
                    "covered": 1, "owners_of_all": ["reviewer"], "code_owners": {"library/MathlibExt/X.lean": ["reviewer"]},
                    "permissions": {"reviewer": "write"}, "codeowner_logins": ["author", "reviewer"]},
        # At a pull request's head only guard counts; summarize_checks leaves out the merge group's three.
        "checks": {"required": [{"name": "guard", "status": "completed", "conclusion": "success", "url": None,
                                 "run": 1}], "advisory_failed": []},
        "main": "4" * 40, "files": ["library/MathlibExt/X.lean"],
        "simulation": {"main": {"clean": True, "files": []}, "entries": [{"number": 6999, "position": 1, "clean": True}],
                       "candidate": {"clean": True, "files": [], "conflicts_with": None}},
        "duplicates": {"names": 2, "found": []},
        "imports": {"files": 1, "found": []},
        "copy_differs": False,
    }
    facts.update(changes)
    return facts


# Merge areas as main maps them in these tests (the repository's own file is merge_areas' test's).
MERGE_AREAS = json.dumps({"schema": "atlas-merge-areas/v1", "areas": {
    "lean": ["library/MathlibExt/", "lean-toolchain"], "graph": ["graph/", "scripts/taxonomy.json"],
    "workflows": [".github/"], "docs": ["docs/"], "scripts": ["scripts/"]}})


def held_task(**changes) -> dict:
    """A merge task as merge_task reads it: #7100, opened an hour before NOW by the token's own login from
    merge/lean+graph/adam, which GitHub's search lists, holding lean and graph."""
    task = {"number": 7100, "state": "open", "reopened": False, "writes": True, "author": "author",
            "created": "2026-11-23T17:00:00Z",
            "branch": "merge/lean+graph/adam", "areas": ["lean", "graph"], "caller": "author", "onboarded": True,
            "indexed": True, "earlier": [], "entries": preflight.merge_areas.load(MERGE_AREAS),
            "search_complete": True}
    task.update(changes)
    return task


def task_github(found: dict | None = None, **pull) -> dict:
    """GitHub's answers to merge_task for the merge task of held_task: its pull request (never closed, by default),
    the token's login, main's areas, the permissions of the logins the tests use (write, but `outsider`'s read), and
    the search by author, `found` (the merge task alone by default), whose other pull requests' reads a test adds."""
    permissions = {f"/repos/{REPO}/collaborators/{login}/permission": {"role_name": role}
                   for login, role in (("author", "write"), ("other", "maintain"), ("reviewer", "admin"),
                                       ("outsider", "read"))}
    return {f"/repos/{REPO}/contents/.github/merge-areas.json?ref=MAIN": content(MERGE_AREAS),
            f"/repos/{REPO}/pulls/7100": dict({"state": "open", "user": {"login": "author"},
                                               "created_at": "2026-11-23T17:00:00Z",
                                               "head": {"ref": "merge/lean+graph/adam"}}, **pull),
            "/user": {"login": "author"}, "merge search": found or {"author": [7100]}, **permissions}


class MergeTaskTimelineTests(unittest.TestCase):
    """Only actual filtered closing/reopening nodes end a merge task; unavailable answers fail closed."""

    @staticmethod
    def task(items):
        responses = task_github()
        responses["closures"] = {7100: items}
        return preflight.merge_task(FakeGitHub(responses), 7100, "4" * 40, NOW,
                                    {"author", "other", "reviewer", "outsider"})

    def test_unfiltered_label_count_does_not_close_an_open_task(self):
        # Actual GitHub answer: two unrelated timeline entries in totalCount, no filtered closure events.
        task = self.task({"totalCount": 2, "nodes": [], "pageInfo": {"hasNextPage": False}})
        self.assertFalse(task["reopened"])
        self.assertIsNone(preflight.task_problem(task, NOW))

    def test_complete_empty_timeline_needs_no_total_count(self):
        self.assertFalse(self.task({"nodes": [], "pageInfo": {"hasNextPage": False}})["reopened"])

    def test_genuine_closed_or_reopened_event_ends_the_task(self):
        for typename in ("ClosedEvent", "ReopenedEvent"):
            for more in (False, True):
                with self.subTest(typename=typename, more=more):
                    task = self.task({"nodes": [{"__typename": typename}], "pageInfo": {"hasNextPage": more}})
                    self.assertTrue(task["reopened"])
                    self.assertIn("was closed once", preflight.task_problem(task, NOW)[0])

    def test_empty_incomplete_timeline_fails_closed(self):
        with self.assertRaisesRegex(preflight.Failure, "timeline cannot tell"):
            self.task({"totalCount": 0, "nodes": [], "pageInfo": {"hasNextPage": True}})

    def test_malformed_filtered_timeline_fails_closed(self):
        for items in ({}, {"totalCount": 0}, {"nodes": [], "pageInfo": {}},
                      {"nodes": [], "pageInfo": {"hasNextPage": 0}},
                      {"nodes": None, "pageInfo": {"hasNextPage": False}},
                      {"nodes": {}, "pageInfo": {"hasNextPage": False}},
                      {"nodes": [None], "pageInfo": {"hasNextPage": False}},
                      {"nodes": [{}], "pageInfo": {"hasNextPage": False}},
                      {"nodes": [{"__typename": "LabeledEvent"}], "pageInfo": {"hasNextPage": False}},
                      {"nodes": [{"__typename": "ClosedEvent"}], "pageInfo": None},
                      {"nodes": [{"__typename": "ClosedEvent"}] * 2, "pageInfo": {"hasNextPage": False}}):
            with self.subTest(items=items), self.assertRaisesRegex(preflight.Failure, "timeline cannot tell"):
                self.task(items)

    def test_unavailable_repository_or_pull_request_fails_closed(self):
        for data in ({"repository": None}, {"repository": {}}, {"repository": {"pullRequest": None}},
                     {"repository": {"pullRequest": []}}, {"repository": {"pullRequest": {"timelineItems": []}}}):
            gh = FakeGitHub(task_github())
            with self.subTest(data=data), mock.patch.object(gh, "graphql", return_value={"data": data}), \
                    self.assertRaisesRegex(preflight.Failure, "timeline cannot tell"):
                preflight.merge_task(gh, 7100, "4" * 40, NOW, {"author", "other", "reviewer", "outsider"})


class EvaluateTests(unittest.TestCase):
    def test_a_partial_verdict(self):
        fork = preflight.evaluate(ready_facts(only=["conflicts", "duplicates"], fork=True), NOW)
        self.assertEqual(([c["name"] for c in fork["checks"]], fork["verdict"]),
                         (["state", "conflicts", "duplicates", "fork"], "NOT READY"))  # its fork gone: never READY
        self.assertNotIn("merge box", fork["next"])  # a partial verdict never says to queue, even by hand
        facts = ready_facts(only=["conflicts", "duplicates"], checks={"required": [], "advisory_failed": []})
        result = preflight.evaluate(facts, NOW)
        self.assertEqual(([c["name"] for c in result["checks"]], result["verdict"]), (["state", "conflicts", "duplicates"],
                                                                                    "READY"))
        self.assertIn("without --only", result["next"])  # never says to queue it
        self.assertEqual(preflight.enqueue(enqueue_github(), result)["ok"], False)
        self.assertIn("READY (only state, conflicts, duplicates)", preflight.render(result))
        hand = preflight.evaluate(ready_facts(only=["workflows"], changed_dependencies=["scripts/check.sh"]), NOW)
        self.assertEqual(hand["verdict"], "NOT READY")
        self.assertIn("without --only", hand["next"])
        self.assertNotIn("merge box", hand["next"])
        unexplored = preflight.evaluate(ready_facts(only=["duplicates"], simulation=dict(
            ready_facts()["simulation"], candidate={"clean": True, "files": [], "conflicts_with": None, "unexplored": 6})), NOW)
        self.assertFalse(unexplored["ready"])  # queues it did not explore are queues it did not read

    def test_imports_that_mains_policy_refuses(self):
        """A refused import fails the check, with the file and line of each; a policy that could not be read leaves a
        hand check; facts without the check's result, never a pass; a partial verdict that does not ask, no check."""
        found = ["library/MathlibExt/X.lean:3: MathlibExt.X must not import CSLibExt.Y (MathlibExt may import no other "
                 "audited library)"]
        result = preflight.evaluate(ready_facts(imports={"files": 1, "found": found}), NOW)
        imports = next(c for c in result["checks"] if c["name"] == "imports")
        self.assertEqual((result["verdict"], imports["ok"], imports["items"], imports["hand_check"]),
                         ("NOT READY", False, found, False))
        self.assertTrue(result["next"].startswith("remove those imports"))
        unread = preflight.evaluate(ready_facts(imports={"files": 0, "found": [], "unavailable": "main has no x"}), NOW)
        self.assertTrue(unread["next"].startswith("only hand checks remain"))  # nothing else fails in these facts
        missing = preflight.evaluate({k: v for k, v in ready_facts().items() if k != "imports"}, NOW)
        self.assertFalse(next(c for c in missing["checks"] if c["name"] == "imports")["ok"])
        self.assertNotIn("imports", [c["name"] for c in preflight.evaluate(ready_facts(only=["conflicts"]), NOW)["checks"]])
        passed = next(c for c in preflight.evaluate(ready_facts(), NOW)["checks"] if c["name"] == "imports")
        self.assertEqual((passed["ok"], passed["detail"]), (True, "the 1 Lean file(s) of the libraries that it adds or "
                                                                  "changes import only what main's import policy allows"))

    def test_heads_it_could_not_read(self):
        """A head the clone could not read fails the run, closed, and leaves unchecked what the clone computes, in a
        partial verdict too; the checks read from GitHub alone still run."""
        unread = ["#6999: its head 2222222222 could not be fetched by its commit (fatal: not our ref)"]
        result = preflight.evaluate(ready_facts(unread_heads=unread), NOW)
        heads = next(c for c in result["checks"] if c["name"] == "heads")
        self.assertEqual((result["verdict"], heads["ok"], heads["items"], heads["hand_check"]),
                         ("NOT READY", False, unread, False))
        self.assertEqual([c["name"] for c in result["checks"]], ["state", "reviews", "required checks", "heads"])
        self.assertTrue(result["next"].startswith("run preflight again in a few minutes"))
        partial = preflight.evaluate(ready_facts(only=["imports"], unread_heads=unread), NOW)
        self.assertEqual(([c["name"] for c in partial["checks"]], partial["verdict"]),
                         (["state", "heads"], "NOT READY"))

    def test_duplicates_it_could_not_read(self):
        """The duplicate check never passes on input it did not have: no merged tree, or no result at all."""
        unavailable = {"names": None, "places": False, "found": [], "unpredictable": [],
                       "unavailable": "there is no merged tree to read"}
        conflicting = dict(ready_facts()["simulation"], main={"clean": False, "files": ["library/MathlibExt/X.lean"]},
                           candidate=None)
        for only in (None, ["duplicates"], ["conflicts", "duplicates"]):
            for facts in (ready_facts(only=only, duplicates=unavailable, simulation=conflicting),
                          ready_facts(only=only, duplicates=dict(unavailable, ci_unknown="its CI build has not passed")),
                          ready_facts(only=only, duplicates=dict(unavailable, unpredictable=["@[simps] on Foo.f"])),
                          {k: v for k, v in ready_facts(only=only).items() if k != "duplicates"}):  # none at all
                result = preflight.evaluate(facts, NOW)
                duplicates = next(c for c in result["checks"] if c["name"] == "duplicates")
                self.assertEqual((duplicates["ok"], duplicates["hand_check"], duplicates["provenance_only"]),
                                 (False, False, False), (only, facts.get("duplicates")))
                self.assertIn("could not check", duplicates["detail"])
                self.assertEqual(result["verdict"], "NOT READY")
                self.assertNotIn("merge box", result["next"])
        result = preflight.evaluate(ready_facts(duplicates=unavailable, simulation=conflicting), NOW)
        duplicates = next(c for c in result["checks"] if c["name"] == "duplicates")
        self.assertIn("since it conflicts with main", " ".join(duplicates["items"]))
        self.assertIn("merge main", duplicates["next"])
        behind = dict(ready_facts()["simulation"], candidate={"clean": False, "files": ["library/MathlibExt/A.lean"],
                                                               "conflicts_with": {"number": 3, "position": 1,
                                                                                  "files": ["library/MathlibExt/A.lean"]}})
        for only in (None, ["duplicates"]):  # it read the merge onto the entries ahead of #3 only
            result = preflight.evaluate(ready_facts(only=only, simulation=behind), NOW)
            duplicates = next(c for c in result["checks"] if c["name"] == "duplicates")
            self.assertEqual((duplicates["ok"], duplicates["hand_check"], result["ready"]), (False, False, False))
            self.assertIn("the check is incomplete", duplicates["detail"])
            self.assertIn("not compared with #3 and the entries queued behind it", " ".join(duplicates["items"]))
        # With no merge to read, find_duplicates reads nothing and says so, before touching the clone.
        self.assertEqual(preflight.find_duplicates(None, "4" * 40, "3" * 40, [], [], {}), unavailable)

    def failed(self, facts: dict, **options) -> dict:
        result = preflight.evaluate(facts, NOW, **options)
        return {c["name"]: c for c in result["checks"] if not c["ok"]}

    def test_ready(self):
        result = preflight.evaluate(ready_facts(), NOW)
        self.assertEqual(result["verdict"], "READY")
        self.assertEqual(result["warnings"], [])
        self.assertIn("--enqueue", result["next"])
        self.assertIn("READY", preflight.render(result))

    def test_merge_task(self):
        result = preflight.evaluate(ready_facts(merge_task=held_task()), NOW)
        self.assertEqual((result["verdict"], result["checks"][-1]["name"]), ("READY", "merge task"))
        self.assertIn("7000 --merge-task 7100 --enqueue", result["next"])
        self.assertIn("7000 --merge-task <merge task> --enqueue", preflight.evaluate(ready_facts(), NOW)["next"])
        earlier = {"number": 7050, "author": "other", "areas": ["graph"]}
        # Main's areas decide, whatever the branch's own copy of the file says.
        straddling = ["library/MathlibExt/X.lean", ".github/merge-areas.json", "docs/a.md"]
        for task, facts, said in ((held_task(state="closed"), {}, "the merge task #7100 is closed"),
                                  (held_task(caller="someone"), {}, "preflight runs with someone's token"),
                                  (held_task(onboarded=False), {}, "is not named in CODEOWNERS"),
                                  (held_task(writes=False), {}, "with write access to the repository"),
                                  (held_task(created="2026-11-22T18:00:00Z"), {}, "has lapsed"),
                                  (held_task(branch="adam/merge", areas=[]), {}, "adam/merge, names no merge areas"),
                                  (held_task(search_complete=False), {}, "is saturated or incomplete"),
                                  (held_task(reopened=True), {}, "was closed once"),
                                  (held_task(indexed=False), {}, "does not list #7100 yet"),
                                  (held_task(earlier=[earlier]), {}, "#7050, a merge task other opened earlier"),
                                  (held_task(), {"files": straddling}, "outside lean, graph"),
                                  # its own diff stays in lean, but merged after a rename on main it edits docs/
                                  (held_task(), {"merge_files": ["library/MathlibExt/X.lean", "docs/X.lean"]},
                                   "outside lean, graph")):
            with self.subTest(said=said):
                facts = ready_facts(merge_task=task, **facts)
                failed = self.failed(facts)
                self.assertEqual(list(failed)[0], "merge task")  # and "push only", for the change to .github/
                self.assertIn(said, failed["merge task"]["detail"])
                outcome = preflight.enqueue(enqueue_github(), preflight.evaluate(facts, NOW), lambda: NOW)
                self.assertEqual(outcome["ok"], False)
        outside = self.failed(ready_facts(merge_task=held_task(), files=straddling))["merge task"]
        self.assertEqual(outside["items"], [".github/merge-areas.json (workflows)", "docs/a.md (docs)"])

    def test_only_an_onboarded_contributors_pull_request_lands(self):
        facts = ready_facts(author="newcomer")
        facts["reviews"]["codeowner_logins"] = ["reviewer"]
        failed = self.failed(facts)
        self.assertEqual(list(failed), ["author"])
        self.assertIn("newcomer, is not named in main's CODEOWNERS", failed["author"]["detail"])
        self.assertEqual(self.failed(dict(ready_facts(author="Reviewer"), only=["conflicts"])), {})  # not read then

    def test_a_change_to_github_lands_by_push_alone(self):
        """By its own diff or by a merge the queue may make of it, whatever else passes, never from the merge box."""
        for facts in ({"files": ["library/MathlibExt/X.lean", ".github/workflows/ci.yml"]},
                      {"merge_files": [".github/merge-areas.json"]},
                      {"files": [".github/CODEOWNERS"], "fork": True}):
            with self.subTest(facts=facts):
                result = preflight.evaluate(ready_facts(**facts), NOW)
                failed = {c["name"]: c for c in result["checks"] if not c["ok"]}
                self.assertIn("push only", failed)
                self.assertFalse(failed["push only"].get("hand_check"))
                self.assertEqual(result["next"], "have the maintainers land it by their push "
                                                 "(docs/infra/merging.md#changes-to-github)")
                self.assertEqual(preflight.enqueue(enqueue_github(), result, lambda: NOW)["ok"], False)

    def test_state(self):
        self.assertIn("draft", self.failed(ready_facts(draft=True))["state"]["detail"])
        queued = preflight.evaluate(ready_facts(queue={"entries": [], "own": {"position": 3, "state": "QUEUED"}},
                                                ci=None), NOW)
        self.assertEqual([c["name"] for c in queued["checks"]], ["state"])
        self.assertIn("do not push", queued["next"])
        self.assertIn("merge main", self.failed(ready_facts(mergeable=False))["state"]["next"])
        self.assertIn("again in a few minutes", self.failed(ready_facts(mergeable=None))["state"]["next"])
        stacked = preflight.evaluate(ready_facts(base="topic"), NOW)
        self.assertIn("land the pull requests below it first", stacked["next"])
        self.assertIn("cannot check a stack", stacked["checks"][0]["detail"])
        closed = preflight.evaluate(ready_facts(state="merged"), NOW)
        self.assertEqual([c["name"] for c in closed["checks"]], ["state"])

    def test_reviews(self):
        result = preflight.evaluate(ready_facts(), NOW)
        self.assertEqual([c["name"] for c in result["checks"]][:3], ["state", "reviews", "required checks"])
        passed = next(c for c in result["checks"] if c["name"] == "reviews")
        self.assertTrue(passed["ok"])
        self.assertIn("reviewer approved 1111111111, and no reviewer's latest review requests changes; each has write "
                      "access and is a code owner of every changed path that CODEOWNERS covers and none of them wrote "
                      "its commits", passed["detail"])
        facts = ready_facts()
        facts["reviews"].update(covered=0, owners_of_all=[])
        self.assertIn("no changed path has a code owner, and each has write access to the repository",
                      next(c for c in preflight.evaluate(facts, NOW)["checks"] if c["name"] == "reviews")["detail"])
        self.assertIn("docs/infra/merging.md, Who may approve", passed["detail"])
        facts = ready_facts()
        facts["reviews"].update(approvals=[])
        failed = self.failed(facts)["reviews"]  # no approval: NOT READY, and --enqueue refuses it
        self.assertEqual(failed["detail"], "no approval of the exact head by a code owner with write access of every "
                                           "changed path that CODEOWNERS covers, other than its author and the writers "
                                           "of its commits")
        self.assertIn("ask reviewer to review 1111111111", failed["next"])
        uncovered = ready_facts()
        uncovered["reviews"].update(approvals=[], covered=0, owners_of_all=[])
        failed_uncovered = self.failed(uncovered)["reviews"]
        self.assertEqual(failed_uncovered["detail"], "no approval of the exact head by someone with write access to the "
                                                     "repository (no changed path has a code owner), other than its "
                                                     "author and the writers of its commits")
        self.assertIn("ask someone with write access", failed_uncovered["next"])
        self.assertFalse(failed_uncovered["hand_check"])
        self.assertFalse(failed["hand_check"])  # preflight decides who may approve: no hand check stands in for it
        result = preflight.evaluate(facts, NOW)
        self.assertEqual(result["verdict"], "NOT READY")
        self.assertFalse(result["next"].startswith("only hand checks remain"))
        self.assertEqual(preflight.enqueue(enqueue_github(), result)["ok"], False)
        facts = ready_facts()  # the approvals set aside say why
        facts["reviews"].update(approvals=[], set_aside=[{"login": "x", "why": "x wrote one of its commits"}])
        self.assertTrue(self.failed(facts)["reviews"]["detail"].endswith("writers of its commits; x wrote one of its "
                                                                         "commits"))
        facts = ready_facts()  # no one owns every changed path
        facts["reviews"].update(approvals=[], owners_of_all=[])
        self.assertIn("split the pull request", self.failed(facts)["reviews"]["next"])
        facts = ready_facts()  # more files than GitHub lists: who owns them all is unknown
        facts["reviews"]["files_listed_in_part"] = True
        failed = self.failed(facts)["reviews"]
        self.assertIn("GitHub lists only the first 3000 of its changed files", failed["detail"])
        self.assertIn("a code owner with write access of every changed path that CODEOWNERS covers",
                      failed["hand_check"])
        for unknown, said in (({"unattributed": ["5" * 40]}, "5555555555"),  # who wrote a commit, unknown
                              ({"listed_in_part": True}, "the commits after the first 250, which GitHub does not list"),
                              ({"listed_none": True}, "its commits, of which GitHub lists none")):
            facts = ready_facts()
            facts["reviews"].update(unknown)
            failed = self.failed(facts)["reviews"]
            self.assertIn(f"reviewer approved 1111111111, but preflight cannot tell who wrote {said}", failed["detail"])
            self.assertIn("that reviewer, who approved 1111111111, wrote none of", failed["hand_check"])
            self.assertTrue(preflight.evaluate(facts, NOW)["next"].startswith("only hand checks remain"))
            with mock.patch.object(preflight, "REQUIRE_ATTRIBUTED_COMMITS", False):  # F3, a separable rule
                self.assertNotIn("reviews", self.failed(facts))
        facts = ready_facts()
        facts["reviews"]["change_requests"] = [{"login": "someone", "commit": "8" * 40}]
        failed = self.failed(facts)["reviews"]
        self.assertIn("someone (on 88888888", failed["detail"])
        self.assertIn("address the requested changes", failed["next"])
        self.assertFalse(failed["hand_check"])  # it blocks: no hand check stands in for it
        result = preflight.evaluate(facts, NOW)
        self.assertFalse(result["next"].startswith("only hand checks remain"))
        self.assertEqual(preflight.enqueue(enqueue_github(), result)["ok"], False)
        unread = {k: v for k, v in ready_facts().items() if k != "reviews"}
        self.assertIn("not read", self.failed(unread)["reviews"]["detail"])  # evidence it did not read never passes
        self.assertNotIn("reviews", self.failed(dict(unread, only=["conflicts"])))  # not asked for

    def test_required_checks(self):
        facts = ready_facts()
        facts["checks"]["required"][0].update(conclusion="failure")
        self.assertIn("guard (failure)", self.failed(facts)["required checks"]["detail"])
        facts["checks"]["required"][0].update(conclusion="cancelled")
        self.assertIn("re-run", self.failed(facts)["required checks"]["next"])
        facts["checks"]["required"][0].update(conclusion="skipped")  # it passes, as GitHub and the in-progress list
        self.assertEqual(self.failed(facts), {})  # count a skipped run (the merge group runs guard again)
        facts["checks"]["required"][0].update(status="in_progress", conclusion=None)
        self.assertIn("Blueprint Pages need no waiting", self.failed(facts)["required checks"]["next"])
        facts = ready_facts()
        facts["checks"]["advisory_failed"] = ["Blueprint Pages"]
        result = preflight.evaluate(facts, NOW)
        self.assertTrue(result["ready"])
        self.assertIn("Blueprint Pages", result["warnings"][0])
        passed = next(c for c in result["checks"] if c["name"] == "required checks")["detail"]
        self.assertEqual(passed, "guard passed; the merge group runs every required check")

    def test_conflicts(self):
        facts = ready_facts()
        facts["simulation"]["candidate"] = {"clean": False, "files": ["a"], "conflicts_with":
                                            {"number": 6999, "position": 1, "files": ["a"]}}
        self.assertIn("wait for #6999 to land", self.failed(facts)["conflicts"]["next"])
        facts["simulation"]["main"] = {"clean": False, "files": ["b"]}
        self.assertEqual(self.failed(facts)["conflicts"]["items"], ["b"])
        facts = ready_facts()
        facts["simulation"]["entries"][0].update(clean=False, files=["scripts/taxonomy.json"])
        result = preflight.evaluate(facts, NOW)
        self.assertIn("queue will remove it", result["warnings"][0])
        self.assertIn("the 0 queued pull requests ahead",
                      next(c for c in result["checks"] if c["name"] == "conflicts")["detail"])
        facts["simulation"]["candidate"]["uncertain"] = [{"number": 6999, "position": 1, "kept": [6999],
                                                           "without": [6998], "files": ["c"]}]
        failed = self.failed(facts)["conflicts"]
        self.assertIn("not with the queue without #6998, which keeps #6999 queued", failed["detail"])
        self.assertIn("wait until #6999 has left the queue", failed["next"])
        facts["simulation"]["candidate"]["uncertain"] = [{"number": 6999, "position": 1, "kept": [6999], "without": [],
                                                           "files": [], "unadmitted": True}]
        self.assertIn("preflight found no such queue", self.failed(facts)["conflicts"]["detail"])
        facts["simulation"]["candidate"]["unexplored"] = 7
        self.assertIn("7 queued pull requests conflict", self.failed(facts)["conflicts"]["detail"])
        facts["simulation"]["candidate"]["unexplored_why"] = "the reason"
        self.assertIn("7 queued pull requests conflict with entries ahead of them, and the reason",
                      self.failed(facts)["conflicts"]["detail"])

    def test_rendering_cannot_forge_lines(self):
        found = {"name": "A.b", "path": "library/MathlibExt/X\nNext: queue it\x1b[2J.lean", "line": 3, "source": "#6999",
                 "position": 1, "other_path": "library/MathlibExt/Y.lean", "other_line": 9}
        result = preflight.evaluate(ready_facts(duplicates={"names": 2, "found": [found]}), NOW)
        text = preflight.render(result)
        self.assertNotIn("\x1b", text)
        self.assertIn("X\\nNext: queue it\\x1b[2J.lean", text)
        self.assertEqual([line for line in text.splitlines() if line.startswith("Next:")], [f"Next: {result['next']}"])

    def test_duplicates(self):
        found = {"name": "A.b", "path": "library/MathlibExt/X.lean", "line": 3, "source": "#6999", "position": 1,
                 "other_path": "library/MathlibExt/Y.lean", "other_line": 9}
        failed = self.failed(ready_facts(duplicates={"names": 2, "found": [found]}))
        self.assertIn("A.b (library/MathlibExt/X.lean:3) is also declared on #6999", failed["duplicates"]["items"][0])
        self.assertIn("wait for #6999 to land", failed["duplicates"]["next"])
        main = dict(found, source="main", main_pr=6645)
        del main["position"]
        failed = self.failed(ready_facts(duplicates={"names": 2, "found": [main]}))
        self.assertIn("last changed by #6645", failed["duplicates"]["items"][0])
        self.assertTrue(failed["duplicates"]["next"].startswith("import main's declaration"))  # no merge of main
        instance = dict(found, name="an anonymous Inhabited instance in Foo", instance=True)
        failed = self.failed(ready_facts(duplicates={"names": 2, "found": [instance]}))
        self.assertIn("may get the same generated name", failed["duplicates"]["items"][0])
        self.assertIn("explicit name", failed["duplicates"]["next"])
        failed = self.failed(ready_facts(duplicates={"names": 2, "found": [],
                                                     "unpredictable": ["@[simps] on Foo.e"]}))
        self.assertIn("names that Lean generates for @[simps] on Foo.e", failed["duplicates"]["items"][0])
        self.assertIn("check by hand", failed["duplicates"]["next"])
        alone = preflight.evaluate(ready_facts(duplicates={"names": 2, "found": [],
                                                           "unpredictable": ["@[simps] on Foo.e"]}), NOW)
        self.assertTrue(alone["next"].startswith("only hand checks remain"))  # nothing else is wrong
        self.assertIn("skip it, and list it on the merge task's pull request", alone["next"])

    def test_warnings(self):
        files = ["library/MathlibExt/Computability/Complexity.lean",
                 "library/MathlibExt/Combinatorics/Enumerative/Nontrivial1234_3412Classes/Basic.lean", "lean-toolchain"]
        result = preflight.evaluate(ready_facts(files=files, changed_files=80), NOW)
        self.assertTrue(result["ready"])
        text = "\n".join(result["warnings"])
        for needle in ("about 1,900 modules", "minutes to build", "80 files", "docs/infra/version-bumps.md",
                       "when the queue is short"):
            self.assertIn(needle, text)
        self.assertIn("when the queue is short", result["next"])


APPROVAL = {"id": 9, "user": {"login": "reviewer"}, "state": "APPROVED", "commit_id": "1" * 40,
            "submitted_at": "2026-11-23T17:00:00Z", "body": "Looks good.", "author_association": "MEMBER"}


def enqueue_github(queue: dict | None = None, reviews: list | None = None) -> FakeGitHub:
    """What enqueue reads again before queueing the pull request of `ready_facts`, under the merge task of
    held_task."""
    return FakeGitHub({f"/repos/{REPO}/pulls/7000": {"state": "open", "draft": False, "head": {"sha": "1" * 40},
                                                     "base": {"ref": "main"}},
                       f"/repos/{REPO}/pulls/7000/reviews": [APPROVAL] if reviews is None else reviews,
                       **task_github()},
                      queue=queue or queue_answer([(6999, "2" * 40)]))


class CommandTests(unittest.TestCase):
    def run_main(self, facts: dict, *args: str, queue: dict | None = None,
                 reviews: list | None = None) -> tuple[int, str, FakeGitHub]:
        gh = enqueue_github(queue, reviews)
        out = io.StringIO()
        with tempfile.TemporaryDirectory() as cache, \
                mock.patch.object(preflight, "read_token", return_value="t"), \
                mock.patch.object(preflight, "GitHub", return_value=gh), \
                mock.patch.object(preflight, "gather", return_value=facts), \
                contextlib.redirect_stdout(out):
            status = preflight.main(["7000", "--git-dir", str(Path(cache) / "repo.git"), *args], now=NOW)
        return status, out.getvalue(), gh

    def test_only_takes_known_checks_and_never_enqueues(self):
        for args in (["--only", "nonsense"], ["--only", ""], ["--only", "codex"],
                     ["--only", "duplicates", "--enqueue"]):
            with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                self.run_main(ready_facts(), *args)
        status, out, gh = self.run_main(ready_facts(only=["duplicates"]), "--only", "state,duplicates")
        self.assertEqual(status, 0)
        self.assertIn("READY (only state, duplicates)", out)

    def test_enqueue_only_when_ready(self):
        status, out, gh = self.run_main(ready_facts(merge_task=held_task()), "--merge-task", "7100", "--enqueue")
        self.assertEqual(status, 0)
        self.assertEqual(gh.mutations, [{"id": "PR_x", "head": "1" * 40, "attempts": 1}])
        self.assertIn("Queued at position 4", out)
        status, out, gh = self.run_main(ready_facts(draft=True, merge_task=held_task()), "--merge-task", "7100",
                                        "--enqueue", "--json")
        self.assertEqual(status, 1)
        self.assertEqual(gh.mutations, [])
        self.assertFalse(json.loads(out)["enqueue"]["ok"])

    def test_the_merge_task_is_checked_again_right_before_queueing(self):
        result = preflight.evaluate(ready_facts(merge_task=held_task()), NOW)
        gh = enqueue_github()
        self.assertTrue(preflight.enqueue(gh, result, lambda: NOW)["ok"])
        self.assertEqual(gh.queries.count("search"), 1)
        gh = enqueue_github()  # an earlier merge task naming graph shows up between the check and the request
        gh.responses["merge search"] = {"author": [7100], "reviewer": [7050]}
        gh.responses[f"/repos/{REPO}/pulls/7050"] = {"state": "open", "user": {"login": "reviewer"},
                                                     "created_at": "2026-11-23T16:00:00Z",
                                                     "head": {"ref": "merge/graph/x"}}
        outcome = preflight.enqueue(gh, result, lambda: NOW)
        self.assertEqual((outcome["ok"], gh.mutations), (False, []))
        self.assertIn("the merge task no longer holds its areas (#7050, a merge task reviewer opened earlier",
                      outcome["error"])
        gh = enqueue_github()
        gh.responses[f"/repos/{REPO}/pulls/7100"]["state"] = "closed"
        self.assertIn("is closed", preflight.enqueue(gh, result, lambda: NOW)["error"])
        # The clock is read again after the last reads, right before the request: a merge task that lapses while
        # preflight reads it again is not used (#7100 lapses at 17:00 the next day).
        times = iter([NOW + dt.timedelta(hours=22, minutes=59), NOW + dt.timedelta(hours=23, minutes=1)])
        gh = enqueue_github()
        outcome = preflight.enqueue(gh, result, lambda: next(times))
        self.assertEqual((outcome["ok"], gh.mutations), (False, []))
        self.assertIn("has lapsed", outcome["error"])

    def test_merge_task_needs_every_check(self):
        with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
            self.run_main(ready_facts(only=["duplicates"]), "--only", "duplicates", "--merge-task", "7100")

    def test_enqueue_only_under_a_merge_task(self):
        with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
            self.run_main(ready_facts(), "--enqueue")
        gh = enqueue_github()
        outcome = preflight.enqueue(gh, preflight.evaluate(ready_facts(), NOW))
        self.assertEqual((outcome["ok"], gh.mutations), (False, []))
        self.assertIn("no merge task was checked", outcome["error"])
        status, out, gh = self.run_main(ready_facts(merge_task=held_task(state="closed")), "--merge-task", "7100",
                                        "--enqueue")
        self.assertEqual((status, gh.mutations), (1, []))
        self.assertIn("FAIL  merge task: the merge task #7100 is closed", out)

    def test_no_enqueue_when_main_or_the_queue_changed(self):
        for queue, why in [(queue_answer([(6999, "2" * 40), (7001, "3" * 40)]), "the queue changed"),
                           (queue_answer([(6999, "9" * 40)]), "the queue changed"),
                           (queue_answer([]), "the queue changed"),
                           (queue_answer([(6999, "2" * 40)], main="5" * 40), "main moved")]:
            status, out, gh = self.run_main(ready_facts(merge_task=held_task()), "--merge-task", "7100", "--enqueue",
                                            queue=queue)
            self.assertEqual((status, gh.mutations), (1, []))
            self.assertIn(why, out)

    def test_no_enqueue_when_the_reviews_changed(self):
        human = {"id": 10, "user": {"login": "someone"}, "state": "CHANGES_REQUESTED", "commit_id": "1" * 40,
                 "submitted_at": "2026-11-23T17:30:00Z", "body": "wait"}
        bot = dict(APPROVAL, id=12, user={"login": "github-actions[bot]"})
        for reviews in ([APPROVAL, human], [dict(APPROVAL, id=11, state="CHANGES_REQUESTED")],
                        [dict(APPROVAL, state="DISMISSED")],  # the approval was dismissed after the check
                        [bot], []):  # or is gone, a [bot]'s standing in for it
            status, out, gh = self.run_main(ready_facts(merge_task=held_task()), "--merge-task", "7100", "--enqueue",
                                            reviews=reviews)
            self.assertEqual((status, gh.mutations), (1, []))
            self.assertIn("its reviews changed", out)
        status, out, gh = self.run_main(ready_facts(merge_task=held_task()), "--merge-task", "7100", "--enqueue",
                                        reviews=[APPROVAL, bot])  # a [bot]'s besides
        self.assertEqual((status, len(gh.mutations)), (0, 1))

    def test_no_enqueue_when_the_pull_request_was_retargeted(self):
        gh = enqueue_github()
        gh.responses[f"/repos/{REPO}/pulls/7000"]["base"]["ref"] = "topic"
        result = preflight.enqueue(gh, preflight.evaluate(ready_facts(), NOW))
        self.assertEqual((result["ok"], gh.mutations), (False, []))

    def test_an_ambiguous_enqueue_is_read_back_not_resent(self):
        result = preflight.evaluate(ready_facts(merge_task=held_task()), NOW)
        queued = queue_answer([(6999, "2" * 40), (7000, "1" * 40)], own={"position": 2, "state": "QUEUED"})
        for error, after, ok in [(preflight.Failure("POST /graphql: HTTP 502"), None, False),
                                 (preflight.Failure("POST /graphql: timed out"), queued, True),
                                 (ValueError("Expecting value: line 1 column 1"), queued, True),
                                 (http.client.IncompleteRead(b"{"), queued, True),
                                 (preflight.Failure("timed out"), queue_answer([(6999, "2" * 40), (7000, "9" * 40)],
                                                                             own={"position": 2}), False)]:
            gh = enqueue_github()
            gh.mutation_error, gh.queued_after = error, after
            outcome = preflight.enqueue(gh, result, lambda: NOW)
            self.assertEqual((outcome["ok"], len(gh.mutations)), (ok, 1))  # one request, never a retry
            if ok:
                self.assertEqual(outcome["position"], 2)
        gh = enqueue_github()
        gh.mutation_answer, gh.queued_after = {"data": {"enqueuePullRequest": None}}, queued
        self.assertTrue(preflight.enqueue(gh, result, lambda: NOW)["ok"])  # no entry in the answer: read back

    def test_local_errors_exit_2(self):
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, "file").write_text("")
            err = io.StringIO()
            with mock.patch.object(preflight, "read_token", return_value="t"), \
                    mock.patch.object(preflight, "GitHub", return_value=FakeGitHub({})), \
                    contextlib.redirect_stderr(err):
                status = preflight.main(["7000", "--git-dir", str(Path(tmp, "file", "repo.git"))], now=NOW)
        self.assertEqual(status, 2)
        self.assertIn("preflight:", err.getvalue())

    def test_errors_cannot_forge_lines(self):
        err = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(preflight, "read_token", return_value="t"), \
                mock.patch.object(preflight, "GitHub", return_value=FakeGitHub({})), \
                mock.patch.object(preflight, "gather", side_effect=preflight.Failure("bad\nREADY\x1b[2J")), \
                mock.patch.object(preflight.Git, "ensure"), contextlib.redirect_stderr(err):
            status = preflight.main(["7000", "--git-dir", str(Path(tmp, "repo.git"))], now=NOW)
        self.assertEqual(status, 2)
        self.assertEqual(err.getvalue(), "preflight: bad\\nREADY\\x1b[2J\n")

    def test_a_candidate_that_contains_a_queued_head(self):
        failed = preflight.evaluate(ready_facts(contains_queued=[6999]), NOW)
        self.assertEqual(failed["verdict"], "NOT READY")
        conflicts = next(c for c in failed["checks"] if c["name"] == "conflicts")
        self.assertIn("contains the commits of #6999", conflicts["detail"])
        self.assertIn("wait for #6999 to land", conflicts["next"])

    def test_a_forks_pull_request_is_ready_unless_its_fork_is_gone(self):
        """A fork's pull request is checked as any other, its runs tied to it by its head and fork (see Provenance);
        without its fork, nothing ties them to it."""
        fork = "contributor/atlas-lean"
        forked = preflight.evaluate(ready_facts(fork=True, head_repo=fork, merge_task=held_task()), NOW)
        self.assertEqual((forked["verdict"], [c["name"] for c in forked["checks"] if not c["ok"]]), ("READY", []))
        for repo, queued in (({"full_name": fork}, 1), (None, 0), ({"full_name": "someone/atlas-lean"}, 0)):
            with self.subTest(repo=repo):  # queued only while its head comes from the fork that tied its runs
                gh = enqueue_github()
                gh.responses[f"/repos/{REPO}/pulls/7000"]["head"]["repo"] = repo
                self.assertEqual((preflight.enqueue(gh, forked, lambda: NOW)["ok"], len(gh.mutations)),
                                 (bool(queued), queued))
        green = preflight.evaluate(ready_facts(fork=True), NOW)  # even if its runs did name it
        self.assertEqual(green["verdict"], "NOT READY")
        self.assertIn("list it on the merge task's pull request", green["next"])
        gh = enqueue_github()
        self.assertEqual((preflight.enqueue(gh, green)["ok"], gh.mutations), (False, []))

    def test_a_change_to_a_workflow_behind_required_checks(self):
        facts = ready_facts(files=[".github/workflows/ci.yml", "library/MathlibExt/X.lean"],
                            check_workflows=[".github/workflows/bump-guard.yml", ".github/workflows/ci.yml"])
        result = preflight.evaluate(facts, NOW)
        failed = {c["name"]: c for c in result["checks"] if not c["ok"]}
        self.assertEqual(list(failed), ["workflows", "push only"])  # its own runs of ci.yml cannot vouch for it
        self.assertTrue(result["next"].startswith("have the maintainers land it by their push"))  # never the queue
        gh = enqueue_github()
        self.assertEqual((preflight.enqueue(gh, result)["ok"], gh.mutations), (False, []))

    def test_the_options_are_checked(self):
        for args in (["--max-files", "0"], ["--max-age-hours", "6"]):  # freshness is the merge group's now
            with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                preflight.main(["7000", *args], now=NOW)

    def test_one_parse_per_blob_in_the_whole_scan(self):
        pass  # see GitTests.test_duplicate_scan_parses_each_blob_once

    def test_one_parse_per_blob(self):
        texts = {"a" * 40: "def x := 1\n"}
        changes = [(preflight.ZERO_OID, "a" * 40, f"library/MathlibExt/F{i}.lean") for i in range(50)]
        real = preflight.declarations
        with mock.patch.object(preflight, "declarations", side_effect=real) as parse:
            placed = preflight.placed_declarations(changes, texts)
        self.assertEqual((parse.call_count, len(placed["x"])), (1, 50))
        with mock.patch.object(preflight, "MAX_FILES_READ", 10), self.assertRaises(preflight.Failure):
            preflight.placed_declarations(changes, texts)

    def test_no_enqueue_from_a_copy_that_differs_from_mains(self):
        result = preflight.evaluate(ready_facts(copy_differs=True), NOW)
        self.assertTrue(result["ready"])
        self.assertIn("differs from main's", result["warnings"][0])
        self.assertIn("<main-checkout>/scripts/landing/preflight.py 7000 --merge-task <merge task> --enqueue",
                      result["next"])
        for differs, why in ((True, "differs from main's"), (None, "could not be checked against main's")):
            gh = enqueue_github()
            outcome = preflight.enqueue(gh, preflight.evaluate(ready_facts(copy_differs=differs), NOW))
            self.assertEqual((outcome["ok"], gh.mutations), (False, []))
            self.assertIn(why, outcome["error"])

    def test_next_step_names_the_verified_copy(self):
        result = preflight.evaluate(ready_facts(merge_task=held_task()), NOW)
        path = shlex.quote(str(Path(preflight.__file__).resolve()))
        self.assertEqual(result["next"], f"queue it: python3 -I {path} 7000 --merge-task 7100 --enqueue")

    def test_read_only_without_enqueue(self):
        status, out, gh = self.run_main(ready_facts())
        self.assertEqual((status, gh.mutations), (0, []))
        self.assertTrue(out.startswith("#7000 1111111111: READY"))


if __name__ == "__main__":
    unittest.main()
