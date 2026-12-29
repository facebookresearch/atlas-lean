/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.ScaledNat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Tests for fixed-point arithmetic on natural numbers with scale `2 ^ 30` -/

open _root_.ScaledNat

namespace MathlibExtTest.Analysis.Numerical.ScaledNat

-- The scale stands for one, and multiplying by one loses nothing.
example : toReal scale = 1 ∧ mulUp scale scale = scale := ⟨toReal_scale, by decide +kernel⟩

-- `1 / 3` rounds up to `357913942` and down to `357913941`.
example : ratUp 1 3 = 357913942 ∧ ratDown 1 3 = 357913941 := by
  decide +kernel

-- So `1 / 3` lies between the two scaled values.
example : toReal 357913941 ≤ (1 : ℝ) / 3 ∧ (1 : ℝ) / 3 ≤ toReal 357913942 := by
  have h1 := toReal_ratDown_le_div 1 3
  have h2 := div_le_toReal_ratUp 1 3
  have e1 : ratDown 1 3 = 357913941 := by decide +kernel
  have e2 : ratUp 1 3 = 357913942 := by decide +kernel
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨by simpa using h1, by simpa using h2⟩

-- A natural-number check gives a real bound: `toReal 357913942 ≤ 1 / 2`.
example : toReal 357913942 ≤ (1 : ℝ) / 2 := by
  have := (toReal_le_div_iff (u := 357913942) (n := 1) (d := 2) (by norm_num)).2
    (by decide +kernel)
  simpa using this

-- Rounding up `(1 / 2) ^ 3` gives `1 / 8` exactly.
example : ((1 : ℝ) / 2) ^ 3 ≤ toReal (powUp (scale / 2) 3) ∧ powUp (scale / 2) 3 = scale / 8 := by
  have e : ratUp 1 2 = scale / 2 := by decide +kernel
  have h : (1 : ℝ) / 2 ≤ toReal (scale / 2) := by
    have := div_le_toReal_ratUp 1 2
    rw [e] at this
    simpa using this
  exact ⟨pow_le_toReal_powUp 3 (by norm_num) h, by decide +kernel⟩

-- The rounded-down operations: `1 - 1/3`, `(1/2) (1/3)` and `(1/2) / 3` from lower bounds.
example : toReal (subDown scale (ratUp 1 3)) ≤ 1 - (1 : ℝ) / 3 ∧
    toReal (mulDown (ratDown 1 2) (ratDown 1 3)) ≤ (1 : ℝ) / 2 * (1 / 3) ∧
    toReal (divDown (ratDown 1 2) (3 * scale)) ≤ (1 : ℝ) / 2 / 3 := by
  have h12 : toReal (ratDown 1 2) ≤ (1 : ℝ) / 2 := by simpa using toReal_ratDown_le_div 1 2
  have h13 : toReal (ratDown 1 3) ≤ (1 : ℝ) / 3 := by simpa using toReal_ratDown_le_div 1 3
  have h13u : (1 : ℝ) / 3 ≤ toReal (ratUp 1 3) := by simpa using div_le_toReal_ratUp 1 3
  have h3 : toReal (3 * scale) = 3 := by
    unfold toReal; push_cast; field_simp [ne_of_gt cast_scale_pos]
  refine ⟨toReal_subDown_le_sub (by rw [toReal_scale]) h13u (by norm_num),
    toReal_mulDown_le_mul h12 h13, toReal_divDown_le_div h12 (by norm_num) (by rw [h3])⟩

end MathlibExtTest.Analysis.Numerical.ScaledNat
