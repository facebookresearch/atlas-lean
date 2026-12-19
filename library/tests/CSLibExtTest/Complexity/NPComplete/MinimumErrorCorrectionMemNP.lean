/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumErrorCorrectionMemNP

/-!
# Tests for MINIMUM ERROR CORRECTION

Holes do not cost a flip. Three distinct complete rows can be covered by two haplotypes
with one flip. Empty matrices need no flips, even when the encoded width is large.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumErrorCorrection

open MetaMathlibExt.Complexity.NPComplete.MinimumErrorCorrection
open MetaMathlibExt.BitstringEncoding

example : mismatches [2, 1, 0] (fun _ : Fin 3 => true) = 1 := by decide

example : minimumErrorCorrectionDec (bitEncode (2, [[0, 0], [1, 1], [0, 1]], 1)) = true := by
  classical
  simp only [minimumErrorCorrectionDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, fun _ => false, fun _ => true, fun r => decide (r.val = 1), ?_⟩
  · simp [WellFormed]
  · decide

example (m : ℕ) : minimumErrorCorrectionDec
    (bitEncode (m, ([] : List (List ℕ)), 0)) = true := by
  classical
  simp only [minimumErrorCorrectionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], fun _ => false, fun _ => false, fun _ => false, by simp⟩

example : minimumErrorCorrectionDec (bitEncode (0, ([[], []] : List (List ℕ)), 0)) = true := by
  classical
  simp only [minimumErrorCorrectionDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], fun _ => false, fun _ => false, fun _ => false, by decide⟩

example : minimumErrorCorrectionDec [true] = false := rfl

example : minimumErrorCorrectionDec (bitEncode (2, [[0], [0, 1]], 10)) = false := by
  classical
  simp [minimumErrorCorrectionDec, WellFormed]

example : minimumErrorCorrectionDec (bitEncode (1, [[3]], 10)) = false := by
  classical
  simp [minimumErrorCorrectionDec, WellFormed]

example : minimumErrorCorrectionDec ∈ Cslib.Complexity.NP := minimumErrorCorrection_mem_NP

end CSLibExtTest.Complexity.NPComplete.MinimumErrorCorrection
