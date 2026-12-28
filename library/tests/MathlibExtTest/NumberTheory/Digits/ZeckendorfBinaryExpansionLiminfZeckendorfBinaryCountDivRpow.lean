/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.ZeckendorfBinaryExpansionLiminfZeckendorfBinaryCountDivRpow

/-!
# Tests for the liminf of the binary count without adjacent ones

The liminf provides an eventual lower bound and is strictly below the limsup.
-/

namespace MathlibExtTest.NumberTheory.Digits.ZeckendorfBinaryExpansionLiminfZeckendorfBinaryCountDivRpow

private noncomputable def normalizedCount (x : ℝ) : ℝ :=
  ({n : ℕ | (n : ℝ) < x ∧ n &&& (n >>> 1) = 0}.ncard : ℝ) / x ^ Real.logb 2 Real.goldenRatio

example : ∀ᶠ x : ℝ in Filter.atTop, (4 / 5 : ℝ) < normalizedCount x := by
  apply Filter.eventually_lt_of_lt_liminf
  · change (4 / 5 : ℝ) < Filter.liminf _ Filter.atTop
    rw [show Filter.liminf normalizedCount Filter.atTop = _ from
      MetaMathlibExt.liminf_zeckendorfBinaryCount_div_rpow]
    linarith [Real.one_lt_goldenRatio]
  · apply Filter.isBoundedUnder_of_eventually_ge (a := 0)
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)

example :
    Filter.liminf normalizedCount Filter.atTop < Filter.limsup normalizedCount Filter.atTop := by
  rw [show Filter.liminf normalizedCount Filter.atTop = _ from
      MetaMathlibExt.liminf_zeckendorfBinaryCount_div_rpow,
    show Filter.limsup normalizedCount Filter.atTop = _ from
      MetaMathlibExt.limsup_zeckendorfBinaryCount_div_rpow]
  let γ := Real.logb 2 Real.goldenRatio
  have hγ : 0 < γ := Real.logb_pos (by norm_num) Real.one_lt_goldenRatio
  have hthree : Real.goldenRatio < (3 : ℝ) ^ γ := by
    rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      Real.goldenRatio_pos]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) hγ
  have hfactor : 0 < Real.goldenRatio + 2 := by linarith [Real.goldenRatio_pos]
  have h := mul_lt_mul_of_pos_right hthree hfactor
  apply div_lt_div_of_pos_right _ (by norm_num)
  nlinarith [Real.goldenRatio_sq]

end MathlibExtTest.NumberTheory.Digits.ZeckendorfBinaryExpansionLiminfZeckendorfBinaryCountDivRpow
