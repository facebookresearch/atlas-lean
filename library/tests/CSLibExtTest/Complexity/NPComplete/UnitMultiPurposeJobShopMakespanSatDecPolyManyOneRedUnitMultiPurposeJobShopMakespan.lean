/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespanSatDecPolyManyOneRedUnitMultiPurposeJobShopMakespan
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to unit-time multi-purpose job shops
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespan.Test

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)

/-- With one polynomial-time map, the job shop accepts the image of the empty conjunction
and rejects the images of a formula containing an empty clause and a truncated encoding. -/
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    unitMultiPurposeJobShopMakespanDec (f (encodeCNF [])) = true ∧
    unitMultiPurposeJobShopMakespanDec (f (encodeCNF [[]])) = false ∧
    unitMultiPurposeJobShopMakespanDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_unitMultiPurposeJobShopMakespan
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end MetaMathlibExt.Complexity.NPComplete.UnitMultiPurposeJobShopMakespan.Test
