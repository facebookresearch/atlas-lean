/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ThreeColorabilityC4FreeHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4Free

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The empty conjunction, a single empty clause and a truncated input have different semantics.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    threeColorabilityC4FreeDec (f (encodeCNF [])) = true ∧
    threeColorabilityC4FreeDec (f (encodeCNF [[]])) = false ∧
    threeColorabilityC4FreeDec (f [true]) = false := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_threeColorabilityC4Free
  refine ⟨f, hp, ?_, ?_, ?_⟩ <;> rw [← h]
  · exact (satDec_encodeCNF _).mpr ⟨fun _ => false, by simp⟩
  · rw [Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simpa using hv [] (by simp)
  · exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC4Free
