/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeightsHardness

namespace MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights

open Cslib.CookLevin Cslib.Complexity.Karp

-- The empty formula, an empty clause, a satisfiable clause wider than three, and a truncated code.
example : ∃ r : List Bool → List Bool, ComplexityTheory.IsPolyTime r ∧
    multipleChoiceBranchingStronglyConnectedEqualWeightsDec (r (encodeCNF [])) = true ∧
    multipleChoiceBranchingStronglyConnectedEqualWeightsDec (r (encodeCNF [[]])) = false ∧
    multipleChoiceBranchingStronglyConnectedEqualWeightsDec
      (r (encodeCNF [[(0, true), (1, true), (2, true), (3, true)]])) = false ∧
    multipleChoiceBranchingStronglyConnectedEqualWeightsDec (r [true]) = false := by
  obtain ⟨r, hr, h⟩ := sat3Dec_polyManyOneRed_multipleChoiceBranchingStronglyConnectedEqualWeights
  refine ⟨r, hr, ?_, ?_, ?_, ?_⟩
  all_goals rw [← h]; simp only [sat3Dec, decide_eq_false_iff_not, decide_eq_true_eq]
  · exact ⟨[], rfl, rfl, fun _ => false, by simp⟩
  · rintro ⟨φ, he, _, v, hv⟩
    obtain rfl := encodeCNF_injective he
    obtain ⟨_, _, hm, _⟩ := hv [] (by simp)
    exact List.not_mem_nil hm
  · rintro ⟨φ, he, hw, _⟩
    obtain rfl := encodeCNF_injective he
    contradiction
  · rintro ⟨φ, he, _⟩
    have bad : decodeCNF [true] = none := rfl
    rw [← he, decodeCNF_encodeCNF] at bad
    contradiction

end MetaMathlibExt.Complexity.NPComplete.MultipleChoiceBranchingStronglyConnectedEqualWeights
