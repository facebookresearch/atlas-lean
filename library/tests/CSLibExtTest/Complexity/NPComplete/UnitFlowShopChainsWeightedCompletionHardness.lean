/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletionHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Unit flow-shop reduction tests
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion

open Cslib.CookLevin Cslib.Complexity

-- A single reduction must handle positive, negative and malformed SAT inputs together.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    unitFlowShopChainsWeightedCompletionDec (f (encodeCNF [])) = true ∧
    unitFlowShopChainsWeightedCompletionDec (f (encodeCNF [[]])) = false ∧
    unitFlowShopChainsWeightedCompletionDec (f [true, true]) = false := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_unitFlowShopChainsWeightedCompletion
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← h, DenseSAT.ToBinary.satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, DenseSAT.ToBinary.satDec_encodeCNF]
    rintro ⟨_, hsat⟩
    obtain ⟨_, _, hmem, _⟩ := hsat [] (by simp)
    cases hmem
  · rw [← h]
    exact DenseSAT.ToBinary.satDec_of_decodeCNF_eq_none (by decide)

-- One zero-capacity bin still has four padded chains, each of length three.
example : (toLag 0 0 [0, 0, 0, 0]).1.length = 25 := by decide
example : (toLag 0 0 [0, 0, 0, 0]).2.1.length = 20 := by decide
example : (12, 13) ∉ (toLag 0 0 [0, 0, 0, 0]).2.1 := by decide
example : (13, 14) ∈ (toLag 0 0 [0, 0, 0, 0]).2.1 := by decide

-- The two adjacent bins use opposite parities and the frame changes lane at the join.
example : (slot 3 0 3, slot 3 1 0, standard 1 3 3, standard 1 3 4) = (7, 8, 6, 9) := by
  decide

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion
