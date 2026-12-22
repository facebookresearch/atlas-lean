/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ShisenShoMemNP
import Mathlib.Tactic.IntervalCases

/-! # Tests for the Shisen-Sho verifier -/

namespace CSLibExtTest.Complexity.NPComplete.ShisenShoMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ShisenSho

private abbrev row : ShisenShoInstance := [[2, 2, 2, 2]]

-- The outside route removes the two ends first, then the adjacent middle tiles.
private theorem clear_row : shisenShoDec (bitEncode row) = true := by
  simp only [shisenShoDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, [((0, 0), (0, 3)), ((0, 1), (0, 2))], by decide, ?_⟩
  intro t ht
  simp only [List.length_cons, List.length_nil] at ht
  interval_cases t
  · refine ⟨rfl, (-100, 0), (-100, 3), Or.inr rfl, Or.inl rfl, Or.inr rfl, ?_⟩
    rintro ⟨r, c⟩ h ha hb ⟨hc, _⟩
    obtain ⟨u, v, hu, _, he⟩ := mem_cells.mp hc
    simp [row, loc] at he hu
    simp [OnSegment, Prod.ext_iff] at h ha hb
    omega
  · refine ⟨rfl, (0, 1), (0, 2), Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_⟩
    rintro ⟨r, c⟩ h ha hb _
    simp [OnSegment, Prod.ext_iff] at h ha hb
    omega

-- The verifier may use a different path; the one-cell margin still suffices.
example : ∃ w, accepts (row, w) := by
  have h := clear_row
  simp only [shisenShoDec, bitDecode_bitEncode, decide_eq_true_eq] at h
  obtain ⟨w, _, hw⟩ := complete (bitDecode_bitEncode row) h.1 h.2
  exact ⟨w, hw⟩

-- A missing high bit on one label does not split the group of four.
example : labelsRaw (delimit (delimit [false] ++ bitEncode ([2, 2, 2] : List ℕ))) =
    bitEncode row.flatten := by
  apply labelsRaw_eq (i := row)
  decide

-- Two occurrences of one label, or an unterminated frame, cannot pass.
example : shisenShoDec (bitEncode ([[1, 1]] : ShisenShoInstance)) = false := by
  simp only [shisenShoDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => (by unfold WellFormed; decide : ¬ WellFormed [[1, 1]]) h.1

example : shisenShoDec [true] = false := by
  rw [shisenShoDec, show bitDecode (α := ShisenShoInstance) [true] = none by decide]

end CSLibExtTest.Complexity.NPComplete.ShisenShoMemNP
