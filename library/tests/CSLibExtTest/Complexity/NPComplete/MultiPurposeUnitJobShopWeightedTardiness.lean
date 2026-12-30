/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardiness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardiness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardiness

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    multiPurposeUnitJobShopWeightedTardinessDec (f (encodeCNF [[(0, true)]])) = true ∧
    multiPurposeUnitJobShopWeightedTardinessDec (f (encodeCNF [[(0, true)], [(0, false)]])) =
      false ∧
    multiPurposeUnitJobShopWeightedTardinessDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multiPurposeUnitJobShopWeightedTardiness
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => true, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    simp [CNFSat]
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.MultiPurposeUnitJobShopWeightedTardiness
