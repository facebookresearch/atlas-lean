/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFourHardness
import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour.Numbering

/-! # Empty formulas, unsatisfied empty clauses and malformed inputs -/

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetBipartitePlanarMaxDegreeFour
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet (FeedbackVertexSetFeasible)

-- Check the positive bound and the upper bound independently on a single isolated vertex.
example : ¬WellFormed (1, [], 0) ∧ ¬WellFormed (1, [], 2) := by
  exact ⟨fun h => Nat.lt_irrefl 0 h.2.2.1, fun h => (by decide : ¬2 ≤ 1) h.2.2.2⟩

-- The two different roles of []: no clauses, or one clause with no literals.
open Cslib.CookLevin in
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    feedbackVertexSetBipartitePlanarMaxDegreeFourDec (f (encodeCNF [])) = true ∧
    feedbackVertexSetBipartitePlanarMaxDegreeFourDec (f (encodeCNF [[]])) = false ∧
    feedbackVertexSetBipartitePlanarMaxDegreeFourDec (f [true, true]) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_feedbackVertexSetBipartitePlanarMaxDegreeFour
  refine ⟨f, hf, ?_⟩
  have sat : encodeCNF [] ∈ SATLang := ⟨[], rfl, fun _ => false, by simp⟩
  have unsat : encodeCNF [[]] ∉ SATLang := by
    rintro ⟨p, hp, hs⟩
    have : p = [[]] := encodeCNF_injective hp
    subst p
    simp [CNFSat] at hs
  have bad : [true, true] ∉ SATLang := by
    rintro ⟨p, hp, _⟩
    have h := (decodeCNF_eq_some_iff _ p).mpr hp.symm
    change none = some p at h
    contradiction
  rw [← he, ← he, ← he]
  simp [satDec, sat, unsat, bad]

-- A single positive slot versus a single absent slot in the actual intermediate encoding.
example :
    FeedbackVertexSetFeasible (Cell.instanceOf 1 1 [true, false]) ∧
      ¬FeedbackVertexSetFeasible (Cell.instanceOf 1 1 [false, false]) := by
  have h (b : Option Bool) := Cell.correct (φ := [[b]]) (n := 1)
    (by simp) (by simp) (by decide)
  refine ⟨(h (some true)).2.mpr ⟨[true], ?_⟩, fun e => ?_⟩
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨0, true, rfl, rfl⟩
  · obtain ⟨a, ha⟩ := (h none).2.mp e
    obtain ⟨j, _, hj, _⟩ := ha [none] (by simp)
    cases j <;> simp at hj
