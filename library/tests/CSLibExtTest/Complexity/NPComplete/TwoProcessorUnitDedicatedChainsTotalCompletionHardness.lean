/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletionHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to `P2|chains;p_i=1;fix_i|ΣC_i`

The reduction must accept the images of satisfiable formulas and reject the images of
unsatisfiable formulas and of undecodable inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletionHardness

open MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletion
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example :
    Cslib.Complexity.PolyManyOneRed satDec twoProcessorUnitDedicatedChainsTotalCompletionDec :=
  satDec_polyManyOneRed_twoProcessorUnitDedicatedChainsTotalCompletion

-- The empty conjunction and `x₀ ∨ ¬x₁` are satisfiable. The empty clause and `x₀ ∧ ¬x₀` are not,
-- and the empty input decodes to no formula.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    twoProcessorUnitDedicatedChainsTotalCompletionDec (f (encodeCNF [])) = true ∧
    twoProcessorUnitDedicatedChainsTotalCompletionDec (f (encodeCNF [[(0, true), (1, false)]])) =
      true ∧
    twoProcessorUnitDedicatedChainsTotalCompletionDec (f (encodeCNF [[]])) = false ∧
    twoProcessorUnitDedicatedChainsTotalCompletionDec (f (encodeCNF [[(0, true)], [(0, false)]])) =
      false ∧
    twoProcessorUnitDedicatedChainsTotalCompletionDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_twoProcessorUnitDedicatedChainsTotalCompletion
  refine ⟨f, hf, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletionHardness
