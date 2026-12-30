/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.BurkholderMajorization

/-! Tests for `MathlibExt.Probability.Martingale.BurkholderMajorization`. -/

set_option autoImplicit false

namespace MathlibExtTest.BurkholderMajorization

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Martingale.BurkholderBellman
open MathlibExt.Probability.Martingale.BurkholderMajorization
open MathlibExt.Analysis.BeurlingAhlfors (pstar)

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- The named property `BurkholderMajorizes` now holds for every `p > 1`. -/
example {p : ℝ} (hp : 1 < p) (x y : ℝ) :
    |y| ^ p - (pstar p - 1) ^ p * |x| ^ p ≤ burkholderU p x y :=
  burkholderMajorizes hp x y

/-- Instances on both sides of `p = 2`. -/
example : BurkholderMajorizes 3 := burkholderMajorizes (by norm_num)
example : BurkholderMajorizes (3 / 2) := burkholderMajorizes (by norm_num)

/-- Agrees with the closed form at `p = 2`. -/
example : BurkholderMajorizes 2 := burkholderMajorizes (by norm_num)

/-- `β_p` in each regime. -/
example : burkholderβ 3 = 2 := by rw [burkholderβ_of_two_le (by norm_num)]; norm_num
example : burkholderβ (3 / 2) = 2 := by
  rw [burkholderβ_of_le_two (by norm_num) (by norm_num)]; norm_num

/-- The sharp bound now rests on the zigzag property alone. -/
example [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 < p) (hZ : BurkholderZigzag p)
    {f g ε : ℕ → Ω → ℝ} (hT : IsContractiveTransform ℱ f g ε) (hf : Martingale f ℱ μ)
    (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (N : ℕ) :
    ∫ ω, |g N ω| ^ p ∂μ ≤ (pstar p - 1) ^ p * ∫ ω, |f N ω| ^ p ∂μ :=
  integral_rpow_le_burkholder_of_zigzag hp hZ hT hf hfp N

#print axioms burkholderMajorizes
#print axioms burkholderGap_nonneg
#print axioms single_crossing
#print axioms burkholderGap_one_nonneg_of_two_le
#print axioms burkholderGap_neg_nonneg_of_two_le
#print axioms burkholderGap_one_nonneg_of_le_two
#print axioms burkholderGap_neg_nonneg_of_le_two
#print axioms slope_zero_le_of_two_le
#print axioms slope_le_slope_zero_of_le_two
#print axioms slope_combo_le
#print axioms combo_le_slope
#print axioms hasDerivAt_burkholderGap
#print axioms burkholderα_eq
#print axioms integral_rpow_le_burkholder_of_zigzag

end MathlibExtTest.BurkholderMajorization
