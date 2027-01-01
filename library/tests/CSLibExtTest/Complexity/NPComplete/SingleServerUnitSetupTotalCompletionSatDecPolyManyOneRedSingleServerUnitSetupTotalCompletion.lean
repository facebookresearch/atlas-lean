/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletionSatDecPolyManyOneRedSingleServerUnitSetupTotalCompletion
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # One polynomial scheduling map for empty, contradictory and malformed inputs -/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion

example : ∃ r : List Bool → List Bool, Cslib.Complexity.IsPolyTime r ∧
    singleServerUnitSetupTotalCompletionDec (r (encodeCNF [])) = true ∧
    singleServerUnitSetupTotalCompletionDec (r (encodeCNF [[]])) = false ∧
    singleServerUnitSetupTotalCompletionDec (r [true]) = false := by
  obtain ⟨r, hr, h⟩ := satDec_polyManyOneRed_singleServerUnitSetupTotalCompletion
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, hs⟩
    simpa using hs [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none rfl
