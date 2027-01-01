/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespanSatDecPolyManyOneRedUnitFlowShopPrecedenceMakespan
import CSLibExt.Computability.Complexity.DenseToBinary

namespace CSLibExtTest.Complexity.NPComplete
namespace UnitFlowShopPrecedenceMakespanSatDecPolyManyOneRedUnitFlowShopPrecedenceMakespan

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan

-- The two unit clauses conflict exactly when they name the same variable.
example : ∃ f : List Bool → List Bool, MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    unitFlowShopPrecedenceMakespanDec (f [true, true]) = false ∧
    ∀ i j : ℕ, unitFlowShopPrecedenceMakespanDec
      (f (encodeCNF [[(i, true)], [(j, false)]])) = decide (i ≠ j) := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_unitFlowShopPrecedenceMakespan
  refine ⟨f, hp, ?_, fun i j => ?_⟩
  · rw [← hf]
    exact satDec_of_decodeCNF_eq_none (by rfl)
  · rw [← hf, Bool.eq_iff_iff, satDec_encodeCNF, decide_eq_true_eq]
    constructor
    · rintro ⟨v, h⟩ hij
      subst j
      have h₁ := h [(i, true)] (by simp)
      have h₂ := h [(i, false)] (by simp)
      simp at h₁ h₂
      simp [h₁] at h₂
    · intro h
      exact ⟨fun a => decide (a = i), by simp [Ne.symm h]⟩

end UnitFlowShopPrecedenceMakespanSatDecPolyManyOneRedUnitFlowShopPrecedenceMakespan
end CSLibExtTest.Complexity.NPComplete
