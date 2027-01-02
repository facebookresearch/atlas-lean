/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.OnApproximationOfReals
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Tests for Poëls' lower bound for the classical exponent

We apply `MathlibExt.NumberTheory.OnApproximationOfRealsWanted.OnApproximationOfReals.theorem_1_1`
to Liouville's number `∑ₖ 10 ^ (-k!)`, which is transcendental over `ℚ`, in degrees `2` and `5`,
and derive that the classical exponent is at least `(n + 1) / 2` for every `n ≥ 2` and every
transcendental real number.
-/

namespace MathlibExtTest.NumberTheory.OnApproximationOfReals

open MathlibExt.NumberTheory.OnApproximationOfRealsWanted.OnApproximationOfReals

/-- Liouville's number `∑ₖ 10 ^ (-k!)` is transcendental over `ℚ`. -/
theorem transcendental_liouvilleNumber_ten : Transcendental ℚ (liouvilleNumber 10) := by
  have : Algebra.IsAlgebraic ℤ ℚ :=
    IsLocalization.isAlgebraic (R := ℤ) (S := ℚ) (nonZeroDivisors ℤ)
  intro h
  exact transcendental_liouvilleNumber (by norm_num) (h.restrictScalars ℤ)

/-- Poëls' bound in degree `2` for Liouville's number. -/
example :
    (ω⋆ 2 (liouvilleNumber 10) : EReal) ≥ ((1 / (2 - Real.log 2) : ℝ) : EReal) * (2 : ℕ) :=
  theorem_1_1 2 le_rfl _ transcendental_liouvilleNumber_ten

/-- Poëls' bound in degree `5` for Liouville's number. -/
example :
    (ω⋆ 5 (liouvilleNumber 10) : EReal) ≥ ((1 / (2 - Real.log 2) : ℝ) : EReal) * (5 : ℕ) :=
  theorem_1_1 5 (by norm_num) _ transcendental_liouvilleNumber_ten

/-- For `n ≥ 2` the bound `n / (2 - log 2)` is at least `(n + 1) / 2`, so the classical exponent
of a transcendental real number is at least `(n + 1) / 2`. -/
theorem half_succ_le_classicalExponent (n : ℕ) (hn : 2 ≤ n) (ξ : ℝ)
    (hξ : Transcendental ℚ ξ) : (((n + 1) / 2 : ℝ) : EReal) ≤ (ω⋆ n ξ : EReal) := by
  refine le_trans ?_ (theorem_1_1 n hn ξ hξ)
  have hl := Real.log_two_gt_d9
  have hden : 0 < 2 - Real.log 2 := by linarith [Real.log_two_lt_d9]
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ((n : ℝ) + 1) / 2 ≤ 1 / (2 - Real.log 2) * n := by
    rw [one_div_mul_eq_div, le_div_iff₀ hden]
    nlinarith
  have hcast : ((n : ℕ) : EReal) = ((n : ℝ) : EReal) := rfl
  rw [hcast, ← EReal.coe_mul]
  exact EReal.coe_le_coe_iff.mpr key

/-- The corollary for Liouville's number in degree `3`: the classical exponent is at least `2`. -/
example : ((2 : ℝ) : EReal) ≤ (ω⋆ 3 (liouvilleNumber 10) : EReal) := by
  have h := half_succ_le_classicalExponent 3 (by norm_num) _ transcendental_liouvilleNumber_ten
  norm_num at h
  exact h

end MathlibExtTest.NumberTheory.OnApproximationOfReals
