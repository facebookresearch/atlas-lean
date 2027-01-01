/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLatenessSatDecPolyManyOneRedMultipurposeOpenShopOutTreeLateness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

/-- One polynomial-time map accepts the empty conjunction and rejects both an empty clause
and an undecodable input. -/
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    multipurposeOpenShopOutTreeLatenessDec (f (encodeCNF [])) = true ∧
    multipurposeOpenShopOutTreeLatenessDec (f (encodeCNF [[]])) = false ∧
    multipurposeOpenShopOutTreeLatenessDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multipurposeOpenShopOutTreeLateness
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hs
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeLateness
