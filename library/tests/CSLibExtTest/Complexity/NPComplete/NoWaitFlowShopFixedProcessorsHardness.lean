/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessorsHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-! # Boundary and padded instances of the fixed-processor reduction -/

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessors

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    noWaitFlowShopFixedProcessorsDec 4 (f (encodeCNF [])) = true ∧
    noWaitFlowShopFixedProcessorsDec 4 (f (encodeCNF [[]])) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_noWaitFlowShopFixedProcessors 4 le_rfl
  refine ⟨f, hp, ?_, ?_⟩
  · rw [← hf, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← hf, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, h⟩
    simpa using h [] (by simp)

example (k : ℕ) : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    noWaitFlowShopFixedProcessorsDec (5 + k) (f []) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_noWaitFlowShopFixedProcessors (5 + k) (by omega)
  exact ⟨f, hp, (hf []).symm.trans (satDec_of_decodeCNF_eq_none (by decide))⟩

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopFixedProcessors
