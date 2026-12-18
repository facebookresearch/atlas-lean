/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.BetaPosteriorTail

/-! # Checks of the Bernoulli relative-entropy and horizon bounds for Beta tails -/

open ProbabilityTheory InformationTheory MeasureTheory Set

namespace MathlibExtTest.Probability.Distributions.BetaPosteriorTail

-- Zero successes is allowed; the cutoff is not rounded to a fictitious success.
example (f : ℕ) :
    let x : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
    let y : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
    (betaMeasure 1 ((f : ℝ) + 1)).real (Ioi (2 / 3 : ℝ)) ≤
      Real.exp (-((f + 1 : ℕ) : ℝ) * (binaryRelativeEntropy x y).toReal) := by
  dsimp only
  let x : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
  let y : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
  have hx : 0 < (x : ℝ) := by norm_num [x]
  have hxy : (x : ℝ) < y := by norm_num [x, y]
  have hy : (y : ℝ) < 1 := by norm_num [y]
  have hcut : ((0 : ℕ) : ℝ) ≤ ((0 + f + 1 : ℕ) : ℝ) * x := by
    simp only [Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hx.le
  simpa [x, y] using betaMeasure_nat_real_Ioi_le_exp_binaryRelativeEntropy 0 f hx hxy hy hcut

-- At zero successes the exact upper tail is (1/3)^(f+1), for every number of failures.
public theorem zero_success_tail (f : ℕ) :
    (betaMeasure 1 ((f : ℝ) + 1)).real (Ioi (2 / 3 : ℝ)) = (1 / 3 : ℝ) ^ (f + 1) := by
  let := isProbabilityMeasureBeta (α := 1) (β := (f : ℝ) + 1) zero_lt_one (by positivity)
  have hc := betaMeasure_nat_real_Iic 0 f (x := 2 / 3) (by constructor <;> norm_num)
  have hm := binomTail_eq_mass_add_of_le (k := 0) (Nat.zero_le (f + 1)) (2 / 3)
  rw [binomTail_zero] at hm
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  simp only [Nat.cast_zero, zero_add] at hc
  rw [hc]
  norm_num at hm ⊢
  linarith

-- With two failures (m = 3) the logarithmic cutoff holds at equality for T = 2.
-- The bound 1/2 is nontrivial, and the actual Beta(1,3) upper tail is 1/27.
example : (betaMeasure 1 3).real (Ioi (2 / 3 : ℝ)) = 1 / 27 ∧
    (betaMeasure 1 3).real (Ioi (2 / 3 : ℝ)) ≤ 1 / 2 := by
  let x : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
  let y : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
  have hx : 0 < (x : ℝ) := by norm_num [x]
  have hxy : (x : ℝ) < y := by norm_num [x, y]
  have hy : (y : ℝ) < 1 := by norm_num [y]
  have hd : 3 * (binaryRelativeEntropy x y).toReal = Real.log 2 := by
    rw [(binaryRelativeEntropy_spec x y).2.2.2.1 hx (hxy.trans hy) (hx.trans hxy) hy,
      EReal.toReal_coe]
    norm_num [x, y, Real.log_div]
    ring
  constructor
  · convert zero_success_tail 2 using 1 <;> norm_num
  · have H := betaMeasure_nat_real_Ioi_le_inv_horizon 0 2 2 (by decide) hx hxy hy
      (by norm_num [x]) (by norm_num only [Nat.cast_ofNat]; exact hd.ge)
    convert H using 1 <;> norm_num [y]

end MathlibExtTest.Probability.Distributions.BetaPosteriorTail
