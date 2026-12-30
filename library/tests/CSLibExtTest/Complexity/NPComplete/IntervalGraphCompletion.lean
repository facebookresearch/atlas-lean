/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IntervalGraphCompletion
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction to INTERVAL GRAPH COMPLETION
-/

namespace CSLibExtTest.Complexity.NPComplete.IntervalGraphCompletion

open MetaMathlibExt.Complexity.NPComplete.IntervalGraphCompletion
open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary

-- The empty conjunction, an empty clause, and a failed decode use the same map.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    intervalGraphCompletionDec (f (encodeCNF [])) = true ∧
    intervalGraphCompletionDec (f (encodeCNF [[]])) = false ∧
    intervalGraphCompletionDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_intervalGraphCompletion
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, Bool.eq_false_iff]
    intro hs
    obtain ⟨v, hv⟩ := (satDec_encodeCNF _).mp hs
    simpa using hv [] (by simp)
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)

end CSLibExtTest.Complexity.NPComplete.IntervalGraphCompletion
