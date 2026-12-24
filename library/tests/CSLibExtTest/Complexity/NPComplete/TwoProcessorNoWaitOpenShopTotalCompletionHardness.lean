/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletionHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Tests for the reduction to two-machine no-wait open shop -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletion

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary

-- A single polynomial map handles the empty conjunction, an empty clause, and bad input.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    twoProcessorNoWaitOpenShopTotalCompletionDec (f (encodeCNF [])) = true ∧
    twoProcessorNoWaitOpenShopTotalCompletionDec (f (encodeCNF [[]])) = false ∧
    twoProcessorNoWaitOpenShopTotalCompletionDec (f []) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_twoProcessorNoWaitOpenShopTotalCompletion
  refine ⟨f, hp, ?_, ?_, ?_⟩
  · rw [← hf, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← hf, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨_, _, h, _⟩ := hv [] (by simp)
    simp at h
  · rw [← hf]
    exact satDec_of_decodeCNF_eq_none (by decide)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletion
