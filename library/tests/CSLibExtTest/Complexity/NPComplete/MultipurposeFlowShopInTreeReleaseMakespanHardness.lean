/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespanHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
The polarity test adapts the unit-clause cases in
`CSLibExtTest.Complexity.NPComplete.CoupledTaskSchedulingHardness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespan

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- Two occurrences of the same variable give a single pair to test. The answer
-- changes with its polarity, and the same reduction must reject a missing header.
example : ∃ f : List Bool → List Bool, ComplexityTheory.IsPolyTime f ∧
    multipurposeFlowShopInTreeReleaseMakespanDec (f []) = false ∧
    ∀ b : Bool, multipurposeFlowShopInTreeReleaseMakespanDec
      (f (encodeCNF [[(0, true)], [(0, b)]])) = b := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_multipurposeFlowShopInTreeReleaseMakespan
  refine ⟨f, hf, by rw [← h]; exact satDec_of_decodeCNF_eq_none rfl, fun b => ?_⟩
  rw [← h, Bool.eq_iff_iff, satDec_encodeCNF]
  constructor
  · rintro ⟨v, hv⟩
    have ht := hv [(0, true)] (by simp)
    have hb := hv [(0, b)] (by simp)
    simp at ht hb
    exact hb.symm.trans ht
  · rintro rfl
    exact ⟨fun _ => true, by simp⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopInTreeReleaseMakespan
