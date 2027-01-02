/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardinessHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to the three-machine robot flow shop with total tardiness
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesTotalTardiness

-- The same polynomial map handles the empty conjunction, an empty clause and bad framing.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    robotFlowShopThreeMachinesTotalTardinessDec (f (encodeCNF [])) = true ∧
    robotFlowShopThreeMachinesTotalTardinessDec (f (encodeCNF [[]])) = false ∧
    robotFlowShopThreeMachinesTotalTardinessDec (f [true]) = false := by
  obtain ⟨f, hf, correct⟩ := satDec_polyManyOneRed_robotFlowShopThreeMachinesTotalTardiness
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← correct, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← correct, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨_, _, h, _⟩ := hv [] (by simp)
    exact List.not_mem_nil h
  · rw [← correct]
    exact satDec_of_decodeCNF_eq_none rfl
