/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.ConjunctiveQueriesWithInequalities

/-!
# Tests for conjunctive queries with inequalities

Concrete checks for `conjunctiveQueryWithInequalities` over a binary-edge schema and the empty
schema:
* Every field of `conjunctiveQueryWithInequalities S` unfolds definitionally to its specification.
* The empty schema admits no query, while still supporting `conjunctiveQueryWithInequalities`.
* Admissibility accepts empty inequality lists, body-variable inequalities and constant right-hand
  sides, and rejects inequalities mentioning variables absent from body atoms.
* Answer sets enforce inequalities against both variables and constants (including constants
  absent from the database's active domain), and self-inequalities yield empty answers.
* Query containment holds from `Edge(x, y), x ≠ y` to `Edge(x, y)` and fails in the reverse
  direction on a single-loop database.
* Union containment holds from `Edge(x, y)` to `Edge(x, x) ∪ (Edge(x, y), x ≠ y)` even though
  `Edge(x, y)` is contained in neither disjunct.
-/

namespace CSLibExtTest.Databases.ConjunctiveQueriesWithInequalitiesTests

open Cslib.Databases.ConjunctiveQueries (DB)
open Cslib.Databases.ConjunctiveQueries.WithConstants

private def emptySchema : Schema := ⟨∅, fun _ => 0⟩

private def graphSchema : Schema := ⟨{0}, fun _ => 2⟩

private def edgeQ : InequalityQuery :=
  (⟨[], [(0, [.var 0, .var 1])]⟩, [])

private def loopQ : InequalityQuery :=
  (⟨[], [(0, [.var 0, .var 0])]⟩, [])

private def nonLoopQ : InequalityQuery :=
  (⟨[], [(0, [.var 0, .var 1])]⟩, [(0, .var 1)])

private def nonLoopHeadQ : InequalityQuery :=
  (⟨[.var 0, .var 1], [(0, [.var 0, .var 1])]⟩, [(0, .var 1)])

private def neqConstQ (c : ℕ) : InequalityQuery :=
  (⟨[.var 0], [(0, [.var 0, .var 1])]⟩, [(0, .const c)])

private def selfNeqQ : InequalityQuery :=
  (⟨[.var 0], [(0, [.var 0, .var 1])]⟩, [(0, .var 0)])

private def badLeftQ : InequalityQuery :=
  (⟨[], [(0, [.var 0, .var 1])]⟩, [(2, .var 0)])

private def badRightQ : InequalityQuery :=
  (⟨[], [(0, [.var 0, .var 1])]⟩, [(0, .var 2)])

private def loopDB : DB := fun r => if r = 0 then {[1, 1]} else ∅

private def nonLoopDB : DB := fun r => if r = 0 then {[1, 2]} else ∅

private def mixedDB : DB := fun r => if r = 0 then {[1, 1], [1, 2]} else ∅

-- Package fields unfold definitionally to their specifications.
example (S : Schema) :
    (conjunctiveQueryWithInequalities S).queries = {q | q.Admissible S} := rfl

example (S : Schema) :
    (conjunctiveQueryWithInequalities S).queryAnswers = InequalityQuery.answers := rfl

example (S : Schema) :
    (conjunctiveQueryWithInequalities S).unionAnswers = InequalityUnion.answers S := rfl

example (S : Schema) :
    (conjunctiveQueryWithInequalities S).queryContained = InequalityQuery.Contained S := rfl

example (S : Schema) :
    (conjunctiveQueryWithInequalities S).unionContained = InequalityUnion.Contained S := rfl

-- Empty schema: query class is empty.
example : (conjunctiveQueryWithInequalities emptySchema).queries = ∅ := by
  ext q
  simp only [conjunctiveQueryWithInequalities, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false]
  intro hq
  cases hb : q.1.body with
  | nil => exact hq.1.body_ne_nil hb
  | cons a rest =>
    have hrel := (hq.1.body_typed a (by simp [hb])).1
    simp [emptySchema] at hrel

-- Positive admissibility witnesses.
private theorem edgeQ_adm : edgeQ.Admissible graphSchema := by
  refine ⟨⟨by decide, by simp [edgeQ], by simp [edgeQ], ?_⟩, by simp [edgeQ]⟩
  simp [edgeQ, graphSchema]

private theorem loopQ_adm : loopQ.Admissible graphSchema := by
  refine ⟨⟨by decide, by simp [loopQ], by simp [loopQ], ?_⟩, by simp [loopQ]⟩
  simp [loopQ, graphSchema]

private theorem nonLoopQ_adm : nonLoopQ.Admissible graphSchema := by
  refine ⟨⟨by decide, by simp [nonLoopQ], by simp [nonLoopQ], ?_⟩, ?_⟩
  · simp [nonLoopQ, graphSchema]
  · simp [nonLoopQ, Query.bodyVars, Term.vars]

example : nonLoopHeadQ ∈ (conjunctiveQueryWithInequalities graphSchema).queries := by
  refine ⟨⟨by decide, ?_, ?_, ?_⟩, ?_⟩
  · simp [nonLoopHeadQ, Term.isVar]
  · simp [nonLoopHeadQ]
  · simp [nonLoopHeadQ, graphSchema]
  · simp [nonLoopHeadQ, Query.bodyVars, Term.vars]

example (c : ℕ) : neqConstQ c ∈ (conjunctiveQueryWithInequalities graphSchema).queries := by
  refine ⟨⟨by simp [neqConstQ], ?_, ?_, ?_⟩, ?_⟩
  · simp [neqConstQ, Term.isVar]
  · simp [neqConstQ]
  · simp [neqConstQ, graphSchema]
  · simp [neqConstQ, Query.bodyVars, Term.vars]

example : selfNeqQ ∈ (conjunctiveQueryWithInequalities graphSchema).queries := by
  refine ⟨⟨by decide, ?_, ?_, ?_⟩, ?_⟩
  · simp [selfNeqQ, Term.isVar]
  · simp [selfNeqQ]
  · simp [selfNeqQ, graphSchema]
  · simp [selfNeqQ, Query.bodyVars, Term.vars]

-- Negative admissibility checks: variables outside body atoms are rejected.
example : badLeftQ ∉ (conjunctiveQueryWithInequalities graphSchema).queries := by
  intro h
  have hmem := (h.2 (2, .var 0) (by simp [badLeftQ])).1
  simp [badLeftQ, Query.bodyVars, Term.vars] at hmem

example : badRightQ ∉ (conjunctiveQueryWithInequalities graphSchema).queries := by
  intro h
  have hmem := (h.2 (0, .var 2) (by simp [badRightQ])).2 2 (by simp [Term.vars])
  simp [badRightQ, Query.bodyVars, Term.vars] at hmem

-- Evaluation on loopDB, nonLoopDB and mixedDB.
private theorem mem_answers_edgeQ_loopDB :
    [] ∈ (conjunctiveQueryWithInequalities graphSchema).queryAnswers loopDB edgeQ := by
  refine ⟨fun _ => 1, ?_, ?_, by simp [edgeQ], rfl⟩
  · intro v _
    exact ⟨0, [1, 1], by simp [loopDB], by simp⟩
  · simp [Satisfies, edgeQ, loopDB, Term.eval]

private theorem not_mem_answers_nonLoopQ_loopDB :
    [] ∉ (conjunctiveQueryWithInequalities graphSchema).queryAnswers loopDB nonLoopQ := by
  rintro ⟨σ, _, hsat, hineq, _⟩
  have hfact := hsat (0, [.var 0, .var 1]) (by simp [nonLoopQ])
  have h11 : σ 0 = 1 ∧ σ 1 = 1 := by simpa [loopDB, Term.eval] using hfact
  have hne : σ 0 ≠ σ 1 := hineq (0, .var 1) (by simp [nonLoopQ])
  exact hne (h11.1.trans h11.2.symm)

private theorem mem_answers_edgeQ_nonLoopDB :
    [] ∈ (conjunctiveQueryWithInequalities graphSchema).queryAnswers nonLoopDB edgeQ := by
  refine ⟨fun v => if v = 0 then 1 else 2, ?_, ?_, by simp [edgeQ], rfl⟩
  · intro v hv
    have hv' : v = 0 ∨ v = 1 := by
      simpa [edgeQ, Query.varOrder, Query.headVars, Query.bodyVars, Term.vars] using hv
    rcases hv' with rfl | rfl
    · exact ⟨0, [1, 2], by simp [nonLoopDB], by simp⟩
    · exact ⟨0, [1, 2], by simp [nonLoopDB], by simp⟩
  · simp [Satisfies, edgeQ, nonLoopDB, Term.eval]

private theorem not_mem_answers_loopQ_nonLoopDB :
    [] ∉ (conjunctiveQueryWithInequalities graphSchema).queryAnswers nonLoopDB loopQ := by
  rintro ⟨σ, _, hsat, _, _⟩
  have hfact := hsat (0, [.var 0, .var 0]) (by simp [loopQ])
  have h12 : σ 0 = 1 ∧ σ 0 = 2 := by simpa [nonLoopDB, Term.eval] using hfact
  omega

example :
    [1, 2] ∈ (conjunctiveQueryWithInequalities graphSchema).queryAnswers mixedDB nonLoopHeadQ ∧
    [1, 1] ∉ (conjunctiveQueryWithInequalities graphSchema).queryAnswers mixedDB nonLoopHeadQ := by
  constructor
  · refine ⟨fun v => if v = 0 then 1 else 2, ?_, ?_, ?_, by simp [nonLoopHeadQ, Term.eval]⟩
    · intro v hv
      have hv' : v = 0 ∨ v = 1 := by
        simpa [nonLoopHeadQ, Query.varOrder, Query.headVars, Query.bodyVars, Term.vars] using hv
      rcases hv' with rfl | rfl
      · exact ⟨0, [1, 2], by simp [mixedDB], by simp⟩
      · exact ⟨0, [1, 2], by simp [mixedDB], by simp⟩
    · simp [Satisfies, nonLoopHeadQ, mixedDB, Term.eval]
    · simp [nonLoopHeadQ, Term.eval]
  · rintro ⟨σ, _, _, hineq, hhead⟩
    have h11 : σ 0 = 1 ∧ σ 1 = 1 := by simpa [nonLoopHeadQ, Term.eval] using hhead
    have hne : σ 0 ≠ σ 1 := hineq (0, .var 1) (by simp [nonLoopHeadQ])
    exact hne (h11.1.trans h11.2.symm)

-- Constant on the right-hand side: allowed outside database active domain, enforced when equal.
example :
    [1] ∈ (conjunctiveQueryWithInequalities graphSchema).queryAnswers loopDB (neqConstQ 99) ∧
    [1] ∉ (conjunctiveQueryWithInequalities graphSchema).queryAnswers loopDB (neqConstQ 1) := by
  constructor
  · refine ⟨fun _ => 1, ?_, ?_, ?_, rfl⟩
    · intro v _
      exact ⟨0, [1, 1], by simp [loopDB], by simp⟩
    · simp [Satisfies, neqConstQ, loopDB, Term.eval]
    · simp [neqConstQ, Term.eval]
  · rintro ⟨σ, _, _, hineq, hhead⟩
    have h1 : σ 0 = 1 := by simpa [neqConstQ, Term.eval] using hhead
    have hne : σ 0 ≠ 1 := hineq (0, .const 1) (by simp [neqConstQ])
    exact hne h1

-- Self-inequality is admissible and has no answers on any database.
example (D : DB) :
    (conjunctiveQueryWithInequalities graphSchema).queryAnswers D selfNeqQ = ∅ := by
  ext t
  simp only [conjunctiveQueryWithInequalities, InequalityQuery.answers, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨σ, _, _, hineq, _⟩
  exact hineq (0, .var 0) (by simp [selfNeqQ]) rfl

-- Query containment: nonLoopQ ⊆ edgeQ, while edgeQ ⊈ nonLoopQ and edgeQ ⊈ loopQ.
example :
    (conjunctiveQueryWithInequalities graphSchema).queryContained
      ⟨nonLoopQ, nonLoopQ_adm⟩ ⟨edgeQ, edgeQ_adm⟩ := by
  intro D t ⟨σ, hdom, hsat, _, hhead⟩
  exact ⟨σ, hdom, hsat, by simp [edgeQ], hhead⟩

example :
    ¬ (conjunctiveQueryWithInequalities graphSchema).queryContained
      ⟨edgeQ, edgeQ_adm⟩ ⟨nonLoopQ, nonLoopQ_adm⟩ := by
  intro hC
  exact not_mem_answers_nonLoopQ_loopDB (hC loopDB mem_answers_edgeQ_loopDB)

example :
    ¬ (conjunctiveQueryWithInequalities graphSchema).queryContained
      ⟨edgeQ, edgeQ_adm⟩ ⟨loopQ, loopQ_adm⟩ := by
  intro hC
  exact not_mem_answers_loopQ_nonLoopDB (hC nonLoopDB mem_answers_edgeQ_nonLoopDB)

-- Union answers and union containment: edgeQ ⊆ loopQ ∪ nonLoopQ without disjunctwise containment.
private def uEdge : InequalityUnion graphSchema [] :=
  ⟨[⟨edgeQ, edgeQ_adm⟩], by decide, by simp [edgeQ]⟩

private def uSplit : InequalityUnion graphSchema [] :=
  ⟨[⟨loopQ, loopQ_adm⟩, ⟨nonLoopQ, nonLoopQ_adm⟩], by decide, by simp [loopQ, nonLoopQ]⟩

example :
    [] ∈ (conjunctiveQueryWithInequalities graphSchema).unionAnswers [] loopDB uSplit ∧
    [] ∈ (conjunctiveQueryWithInequalities graphSchema).unionAnswers [] nonLoopDB uSplit := by
  constructor
  · refine ⟨⟨loopQ, loopQ_adm⟩, by simp [uSplit], fun _ => 1, ?_, ?_, by simp [loopQ], rfl⟩
    · intro v _
      exact ⟨0, [1, 1], by simp [loopDB], by simp⟩
    · simp [Satisfies, loopQ, loopDB, Term.eval]
  · refine ⟨⟨nonLoopQ, nonLoopQ_adm⟩, by simp [uSplit], fun v => if v = 0 then 1 else 2, ?_, ?_,
      ?_, rfl⟩
    · intro v hv
      have hv' : v = 0 ∨ v = 1 := by
        simpa [nonLoopQ, Query.varOrder, Query.headVars, Query.bodyVars, Term.vars] using hv
      rcases hv' with rfl | rfl
      · exact ⟨0, [1, 2], by simp [nonLoopDB], by simp⟩
      · exact ⟨0, [1, 2], by simp [nonLoopDB], by simp⟩
    · simp [Satisfies, nonLoopQ, nonLoopDB, Term.eval]
    · simp [nonLoopQ, Term.eval]

example :
    (conjunctiveQueryWithInequalities graphSchema).unionContained [] [] uEdge uSplit := by
  intro D t ⟨q, hq, σ, hdom, hsat, _, hhead⟩
  have hqeq : q = ⟨edgeQ, edgeQ_adm⟩ := by simpa [uEdge] using hq
  subst hqeq
  have hfact : [σ 0, σ 1] ∈ D 0 := by
    simpa [Satisfies, edgeQ, Term.eval] using hsat (0, [.var 0, .var 1]) (by simp [edgeQ])
  by_cases heq : σ 0 = σ 1
  · refine ⟨⟨loopQ, loopQ_adm⟩, by simp [uSplit], σ, ?_, ?_, by simp [loopQ], hhead⟩
    · intro v hv
      have hv0 : v = 0 := by
        simpa [loopQ, Query.varOrder, Query.headVars, Query.bodyVars, Term.vars] using hv
      subst hv0
      exact ⟨0, [σ 0, σ 1], hfact, by simp⟩
    · simp only [Satisfies, loopQ, List.mem_singleton, forall_eq, List.map_cons, List.map_nil,
        Term.eval]
      simpa [heq] using hfact
  · refine ⟨⟨nonLoopQ, nonLoopQ_adm⟩, by simp [uSplit], σ, hdom, hsat, ?_, hhead⟩
    simp [nonLoopQ, Term.eval, heq]

end CSLibExtTest.Databases.ConjunctiveQueriesWithInequalitiesTests
