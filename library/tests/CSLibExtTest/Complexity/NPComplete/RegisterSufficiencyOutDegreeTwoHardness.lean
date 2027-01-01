/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwoHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwoHardness

open MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwo
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- One polynomial-time map must distinguish an empty formula from a formula containing
-- an empty clause, and must reject an incomplete encoding.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    registerSufficiencyOutDegreeTwoDec (f (encodeCNF [])) = true ∧
    registerSufficiencyOutDegreeTwoDec (f (encodeCNF [[]])) = false ∧
    registerSufficiencyOutDegreeTwoDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_registerSufficiencyOutDegreeTwo
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, hv⟩
    specialize hv [] (by simp)
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwoHardness
