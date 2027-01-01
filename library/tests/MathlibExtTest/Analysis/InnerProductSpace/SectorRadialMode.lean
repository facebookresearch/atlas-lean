/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.SectorRadialMode
import Mathlib.Tactic.FieldSimp

/-! # Tests for bounded radial modes in a sector -/

open MathlibExt.Analysis.InnerProductSpace Real Set

namespace MathlibExtTest.Analysis.InnerProductSpace.SectorRadialMode

-- The first mode at opening 2π has half-integral order. A negative singular coefficient
-- prevents a bound near the vertex even with a nonzero regular term.
example : ¬∃ C : ℝ, ∀ r ∈ Ioo 0 2, |sectorRadialMode (1 / 2) 3 (-1) r| ≤ C := by
  have h := (bounded_end_selection_sectorRadialMode 3 (-1) (n := 1)
    (mul_pos zero_lt_two pi_pos) zero_lt_two one_pos).1
  have hν : ((1 : ℕ) : ℝ) * π / (2 * π) = 1 / 2 := by
    simp only [Nat.cast_one, one_mul]
    field_simp [pi_ne_zero]
  simpa only [hν, neg_ne_zero.mpr one_ne_zero, imp_false] using h

-- A negative regular coefficient is compatible with the inner bound alone.
example : (∃ C : ℝ, ∀ r ∈ Ioo 0 1, |sectorRadialMode 1 (-2) 0 r| ≤ C) ∧
    ¬∃ C : ℝ, ∀ r ∈ Ioi 1, |sectorRadialMode 1 (-2) 0 r| ≤ C := by
  constructor
  · refine ⟨2, fun r hr => ?_⟩
    simp only [sectorRadialMode, rpow_one, zero_mul, add_zero, abs_mul, abs_neg,
      abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_pos hr.1]
    exact mul_le_of_le_one_right zero_le_two hr.2.le
  · have h := (bounded_end_selection_sectorRadialMode (-2) 0 (n := 1)
      pi_pos zero_lt_one one_pos).2
    simpa [div_self pi_ne_zero] using h

end MathlibExtTest.Analysis.InnerProductSpace.SectorRadialMode
