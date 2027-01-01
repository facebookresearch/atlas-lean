/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimesHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Boundary cases for the reduction to total completion time with release times -/

open MetaMathlibExt.Complexity.NPComplete.TotalCompletionTimeWithReleaseTimes
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- One polynomial map must distinguish an empty conjunction from an empty clause
-- and reject a truncated encoding as well.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    totalCompletionTimeWithReleaseTimesDec (f (encodeCNF [])) = true ∧
    totalCompletionTimeWithReleaseTimesDec (f (encodeCNF [[]])) = false ∧
    totalCompletionTimeWithReleaseTimesDec (f [true]) = false := by
  obtain ⟨f, h, he⟩ := satDec_polyManyOneRed_totalCompletionTimeWithReleaseTimes
  refine ⟨f, h, ?_, ?_, ?_⟩
  · rw [← he, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← he, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, hs⟩
    obtain ⟨_, _, hm, _⟩ := hs [] (by simp)
    exact List.not_mem_nil hm
  · rw [← he]
    exact satDec_of_decodeCNF_eq_none rfl
