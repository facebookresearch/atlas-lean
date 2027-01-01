/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChainGraphCompletion
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to CHAIN GRAPH COMPLETION
-/

open MetaMathlibExt.Complexity.NPComplete.ChainGraphCompletion
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- One map must handle the empty conjunction, an empty clause, and a malformed encoding.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    chainGraphCompletionDec (f (encodeCNF [])) = true ∧
    chainGraphCompletionDec (f (encodeCNF [[]])) = false ∧
    chainGraphCompletionDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_chainGraphCompletion
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨_, hs⟩
    have := hs [] (by simp)
    simp at this
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)
