/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespanHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespan

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The same map handles a tautology, an empty conjunction, an empty clause and an invalid code.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    multipurposeOpenShopOutTreeReleaseMakespanDec (f (encodeCNF [[(7, true), (7, false)]])) =
      true ∧
    multipurposeOpenShopOutTreeReleaseMakespanDec (f (encodeCNF [])) = true ∧
    multipurposeOpenShopOutTreeReleaseMakespanDec (f (encodeCNF [[]])) = false ∧
    multipurposeOpenShopOutTreeReleaseMakespanDec (f []) = false := by
  obtain ⟨f, hf, he⟩ := satDec_polyManyOneRed_multipurposeOpenShopOutTreeReleaseMakespan
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, Bool.eq_false_iff]
    intro h
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp h
    simpa using hv [] (by simp)
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none rfl

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopOutTreeReleaseMakespan
