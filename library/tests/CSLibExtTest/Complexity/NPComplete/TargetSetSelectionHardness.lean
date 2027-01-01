/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TargetSetSelectionHardness
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect

/-! # INDEPENDENT SET reduces to TARGET SET SELECTION: preserved answers and NP-hardness -/

namespace CSLibExtTest.Complexity.NPComplete.TargetSetSelectionHardness

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.TargetSetSelection

-- The graph with no vertex has an independent set of no vertex, so the reduction gives a
-- yes-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    targetSetSelectionDec (f (encodeKG 0 0 [])) = true := by
  obtain ⟨f, hf, h⟩ := indSetDec_polyManyOneRed_targetSetSelection
  refine ⟨f, hf, (h _).symm.trans ?_⟩
  rw [indSetDec, kgDec_encodeKG_eq_true]
  exact ⟨rfl, ∅, ⟨by simp [SimpleGraph.IsIndepSet], rfl⟩⟩

-- It has no independent set of one vertex, so the reduction gives a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    targetSetSelectionDec (f (encodeKG 1 0 [])) = false := by
  obtain ⟨f, hf, h⟩ := indSetDec_polyManyOneRed_targetSetSelection
  refine ⟨f, hf, (h _).symm.trans ?_⟩
  refine Bool.eq_false_iff.mpr fun hx => ?_
  rw [indSetDec, kgDec_encodeKG_eq_true] at hx
  obtain ⟨-, s, hs⟩ := hx
  have := hs.card_eq
  have := s.card_le_univ
  simp_all

-- Malformed input: the empty bit string encodes no graph instance and goes to a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧ targetSetSelectionDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := indSetDec_polyManyOneRed_targetSetSelection
  exact ⟨f, hf, (h _).symm.trans (kgDec_of_decodeKG_eq_none rfl)⟩

-- TARGET SET SELECTION is NP-hard.
example : NPHard targetSetSelectionDec :=
  fun A hA => (indSetDec_npHard A hA).trans indSetDec_polyManyOneRed_targetSetSelection

end CSLibExtTest.Complexity.NPComplete.TargetSetSelectionHardness
