/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumCutLinearArrangementMemNP
import Mathlib.Tactic.IntervalCases

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement

open MetaMathlibExt.BitstringEncoding

example : minimumCutLinearArrangementDec ∈ Cslib.Complexity.NP :=
  minimumCutLinearArrangement_mem_NP

-- No certificate rows are needed, even when the binary vertex count is large.
example (n : ℕ) : minimumCutLinearArrangementDec
    (bitEncode ((n, [], 1) : MinimumCutLinearArrangementInstance)) = true := by
  simp only [minimumCutLinearArrangementDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], List.range n, .refl _, fun _ _ => by simp⟩

-- Both orientations, with an isolated vertex inside a crossing interval.
example : minimumCutLinearArrangementDec
    (bitEncode ((5, [(2, 0), (3, 4)], 1) : MinimumCutLinearArrangementInstance)) = true := by
  simp only [minimumCutLinearArrangementDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], List.range 5, .refl _, fun j hj => ?_⟩
  change j + 1 < 5 at hj
  have : j < 4 := by omega
  interval_cases j <;> decide

-- Opposite orientations of one edge are not a simple edge list.
example : minimumCutLinearArrangementDec
    (bitEncode ((2, [(0, 1), (1, 0)], 2) : MinimumCutLinearArrangementInstance)) = false := by
  simp [minimumCutLinearArrangementDec, bitDecode_bitEncode, WellFormed]

example : minimumCutLinearArrangementDec
    (bitEncode ((0, [], 0) : MinimumCutLinearArrangementInstance)) = false := by
  simp [minimumCutLinearArrangementDec, bitDecode_bitEncode, WellFormed]

example : minimumCutLinearArrangementDec [] = false := by rfl

end MetaMathlibExt.Complexity.NPComplete.MinimumCutLinearArrangement
