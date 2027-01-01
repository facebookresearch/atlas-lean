/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NagenawaNPComplete

namespace MetaMathlibExt.Complexity.NPComplete.Nagenawa

/-- The two conclusions refer to the same language on raw bitstrings. -/
example : nagenawaDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
    ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
      L ∈ MetaMathlibExt.ComplexityTheory.NP → Cslib.CookLevin.PolyManyOneRed L nagenawaDec :=
  nagenawa_npComplete

/-- A horizontal and a vertical rectangle can meet at a cell without sharing an edge or corner. -/
example : Compatible (1, 0, 2, 3) (0, 1, 3, 2) ∧
    Crosses (1, 0, 2, 3) 1 1 ∧ Crosses (0, 1, 3, 2) 1 1 := by
  refine ⟨fun r c => ?_, ?_⟩
  · simp only [IsCorner, HasHorizontalEdge, HasVerticalEdge]
    omega
  · unfold Crosses
    decide

/-- A common corner alone already rules out compatibility. -/
example : ¬ Compatible (0, 0, 1, 1) (1, 1, 2, 2) := by
  intro h
  exact (h 1 1).1 ⟨⟨.inr rfl, .inr rfl⟩, .inl rfl, .inl rfl⟩

end MetaMathlibExt.Complexity.NPComplete.Nagenawa
