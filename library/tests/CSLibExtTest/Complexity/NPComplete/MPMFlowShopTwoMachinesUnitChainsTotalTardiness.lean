/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardiness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # A single reduction separates satisfiable, contradictory and truncated inputs -/

namespace CSLibExtTest.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardiness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardiness

example :
    ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
      mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec
        (f (encodeCNF [[(2, true), (5, false)], [(2, false)]])) = true ∧
      mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec
        (f (encodeCNF [[(2, true)], [(2, false)]])) = false ∧
      mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_mpmFlowShopTwoMachinesUnitChainsTotalTardiness
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    refine ⟨fun _ => false, ?_⟩
    simp
  · rw [← h, Bool.eq_false_iff, Ne, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    have ht := hv [(2, true)] (by simp)
    have hf' := hv [(2, false)] (by simp)
    simp at ht hf'
    simp [ht] at hf'
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardiness
