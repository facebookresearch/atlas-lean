/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.AchromaticNumberHardness
import Mathlib.Tactic.IntervalCases

/-! # Tests for ACHROMATIC NUMBER -/

open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber
open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec achromaticNumberDec :=
  satDec_polyManyOneRed_achromaticNumber

example : achromaticNumberDec [] = false := rfl

-- Reversing an existing edge does not give a second legal edge.
example : achromaticNumberDec (bitEncode ((2, [(0, 1), (1, 0)], 2) : AchromaticNumberInstance)) =
    false := by
  simp only [achromaticNumberDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => (h.1.2 (0, 1) (by simp)).2.2.2 (by simp)

-- A path can realize three colors without a triangle. The endpoints repeat a color,
-- and the third pair of colors is witnessed in the reverse orientation.
example : AchromaticNumberFeasible (4, [(0, 1), (1, 2), (2, 3)], 3) := by
  refine ⟨3, le_rfl, [0, 1, 2, 0], rfl, ?_, ?_, ?_, ?_⟩
  · intro v hv
    change v < 4 at hv
    interval_cases v <;> decide
  · intro c hc
    exact ⟨c, show c < 4 by omega, by interval_cases c <;> decide⟩
  · simp
  · intro a ha b hb hne
    interval_cases a <;> interval_cases b <;> first | contradiction | simp
