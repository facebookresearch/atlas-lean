/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletionSatDecPolyManyOneRedTwoProcessorTaskSizeWeightedCompletion
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the weighted two-processor scheduling reduction

One polynomial-time witness must preserve acceptance, rejection of a contradictory formula,
and rejection of any string that fails SAT decoding.
-/

namespace CSLibExtTest.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletion

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary (satDec_encodeCNF satDec_of_decodeCNF_eq_none)
open MetaMathlibExt.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletion

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    twoProcessorTaskSizeWeightedCompletionDec (f (encodeCNF [[(1, true)], [(2, false)]])) = true ∧
    twoProcessorTaskSizeWeightedCompletionDec (f (encodeCNF [[(1, true)], [(1, false)]])) = false ∧
    ∀ x, decodeCNF x = none → twoProcessorTaskSizeWeightedCompletionDec (f x) = false := by
  obtain ⟨f, hPoly, hPreserves⟩ := satDec_polyManyOneRed_twoProcessorTaskSizeWeightedCompletion
  refine ⟨f, hPoly, ?_, ?_, fun x hx => (hPreserves x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← hPreserves, satDec_encodeCNF]
    exact ⟨fun x => x == 1, by simp⟩
  · rw [← hPreserves, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
    rintro ⟨assign, hSat⟩
    have hTrue : assign 1 = true := by simpa using hSat [(1, true)] (by simp)
    have hFalse : assign 1 = false := by simpa using hSat [(1, false)] (by simp)
    exact Bool.false_ne_true (hFalse.symm.trans hTrue)

end CSLibExtTest.Complexity.NPComplete.TwoProcessorTaskSizeWeightedCompletion
