/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionAuxiliaryFloorUpper
import MathlibExt.Algebra.Polynomial.ArithmeticProgressionAuxiliaryRoot

open MetaMathlibExt

-- At m = a = 3 and d = 1, bound the root by 9/7 directly from the quintic.
-- This checks the floor bound at both the interior and endpoint exponents.
example (x : ℝ) (hx : 0 < x) (hG : 3 * x ^ 5 + 2 * x ^ 4 - 7 * x - 6 = 0) :
    ⌊3 * x⌋ < 4 ∧ ⌊3 * x ^ 2⌋ < 5 := by
  have hb : x < 9 / 7 := by
    by_contra! h
    have hpow : (9 / 7 : ℝ) ^ 4 ≤ x ^ 4 := by gcongr
    have hprod := mul_le_mul_of_nonneg_right hpow (show 0 ≤ 3 * x + 2 by positivity)
    norm_num at hprod
    rw [pow_succ] at hG
    nlinarith only [hprod, hG, h]
  constructor <;> apply Int.floor_lt.mpr <;> push_cast
  · linarith
  · have hsq : x ^ 2 ≤ (9 / 7 : ℝ) ^ 2 := by gcongr
    norm_num at hsq
    linarith

-- The public theorem applies to the positive root without choosing it explicitly.
example : ∃ x : ℝ, 0 < x ∧ 3 * x ^ 5 + 2 * x ^ 4 - 7 * x - 6 = 0 ∧
    ⌊3 * x⌋ < 4 ∧ ⌊3 * x ^ 2⌋ < 5 := by
  obtain ⟨⟨x, ⟨hx, hG⟩, _⟩, _⟩ :=
    arithProgPoly_eq3_existsUnique_pos (m := 3) (a := 3) (d := 1)
      (by decide) (by decide) (by decide)
  have h₁ := arithProgPoly_floor_lam_pow_lt (m := 3) (a := 3) (d := 1)
    (by decide) (by decide) (by decide) x hx hG 1 (by decide) (by decide)
  have h₂ := arithProgPoly_floor_lam_pow_lt (m := 3) (a := 3) (d := 1)
    (by decide) (by decide) (by decide) x hx hG 2 (by decide) (by decide)
  norm_num at hG h₁ h₂
  exact ⟨x, hx, hG, h₁, h₂⟩
