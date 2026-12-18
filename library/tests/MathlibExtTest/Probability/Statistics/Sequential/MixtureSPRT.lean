/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.Statistics.Sequential.MixtureSPRT
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the paired Gaussian mixture SPRT

* The likelihood ratio of a pair is `1` at the null effect and `e` at a concrete pair, the
  likelihood ratio of three such pairs is `exp (3/2)`, and the ratio of the two Gaussian factors
  is the same for the common means `0` and `7`.
* On a path with `Λ₂ = 40` and `Λₛ = 0` otherwise, the running p-value is `1` at times `0` and
  `1`, is positive, does not increase from time `1` to time `7`, is at most `1/20` from time `2`
  on, and exceeds `1/20` at time `1`.
* With a point mass at the effect `2`, variance `2` and the pairs `(0, 2)`, the mixture
  likelihood ratio of six pairs is `exp 3 ≥ 20`, so the level-`1/20` mSPRT rejects by time `6`.
* With the arm variance `1/2` the standardization is the identity.
* The running p-value of the standardized contrasts at time `2` is a function of the first two
  pairs.
* Two arms with a common mean, variance `1/2`: with a point mass at the effect `1` (a single
  SPRT) and the common mean `0`, the running p-value is ever at most `1/20` with probability at
  most `1/20`, also at a time chosen from a future pair; with a standard normal mixing
  distribution and the common mean `3`, the mixture likelihood ratio after five pairs has
  expectation at most `1`, the mSPRT ever rejects at level `1/20` with probability at most
  `1/20`, the running p-value after ten pairs is valid, and the running p-value after three
  pairs is a function of those pairs.
-/

namespace MathlibExtTest.MixtureSPRT

open MeasureTheory ProbabilityTheory Real Finset
open MathlibExt.Probability.Statistics.MultipleTesting
open scoped NNReal

/-! ## The likelihood ratio of a pair -/

/-- At the null effect `θ = 0` the likelihood ratio of every pair is `1`. -/
theorem pairedContrastLR_one_zero (w : ℝ × ℝ) : pairedContrastLR 1 0 w = 1 := by
  rw [pairedContrastLR_eq_exp one_ne_zero]
  simp

theorem sqrt_two_mul_two : √(2 * ((2 : ℝ≥0) : ℝ)) = 2 := by
  rw [show (2 : ℝ) * ((2 : ℝ≥0) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- With variance `2` the standardizing factor is `√4 = 2`: the effect `2` and the pair
`(0, 3)` have standardized values `1` and `3/2`, and the likelihood ratio is
`exp (3/2 - 1/2) = e`. -/
theorem pairedContrastLR_two_two : pairedContrastLR 2 2 (0, 3) = exp 1 := by
  rw [pairedContrastLR_eq_exp two_ne_zero, sqrt_two_mul_two]
  norm_num

/-- With variance `2` and the effect `2`, three pairs `(0, 2)`, each of standardized difference
`1`, have likelihood ratio `exp (1 · 3 - 1² · 3 / 2) = exp (3/2)`. -/
theorem prod_pairedContrastLR_three :
    ∏ _i ∈ range 3, pairedContrastLR 2 2 ((0 : ℝ), (2 : ℝ)) = exp (3 / 2) := by
  rw [prod_pairedContrastLR (ω := fun _ ↦ ((0 : ℝ), (2 : ℝ))) two_ne_zero, sqrt_two_mul_two]
  norm_num

/-- The ratio of the two Gaussian factors is the same for the common means `0` and `7`. -/
theorem gaussian_ratio_zero_eq_seven (θ x y : ℝ) :
    gaussianPDFReal (0 - θ / 2) 1 x * gaussianPDFReal (0 + θ / 2) 1 y /
        (gaussianPDFReal 0 1 x * gaussianPDFReal 0 1 y) =
      gaussianPDFReal (7 - θ / 2) 1 x * gaussianPDFReal (7 + θ / 2) 1 y /
        (gaussianPDFReal 7 1 x * gaussianPDFReal 7 1 y) := by
  rw [gaussianPDFReal_mul_div_eq_pairedContrastLR one_ne_zero,
    gaussianPDFReal_mul_div_eq_pairedContrastLR one_ne_zero]

/-! ## The running p-value on a path -/

/-- A path whose only nonzero value is `Λ₂ = 40`. -/
noncomputable def spike : ℕ → Unit → ℝ := fun n _ ↦ if n = 2 then 40 else 0

/-- Before any round the running p-value is `1`. -/
theorem runningPValue_spike_zero : runningPValue spike 0 () = 1 := by
  simp [runningPValue]

/-- After the first round, where `Λ₁ = 0`, the running p-value is still `1`. -/
theorem runningPValue_spike_one : runningPValue spike 1 () = 1 := by
  simp [runningPValue, spike]

/-- The running p-value of the path is positive at time `5`. -/
theorem runningPValue_spike_pos : 0 < runningPValue spike 5 () :=
  runningPValue_pos spike 5 ()

/-- The running p-value of the path does not increase from time `1` to time `7`. -/
theorem runningPValue_spike_seven_le_one :
    runningPValue spike 7 () ≤ runningPValue spike 1 () :=
  runningPValue_antitone spike () (by norm_num : 1 ≤ 7)

/-- From time `2` on the running p-value is at most `1/20`: the level-`1/20` mSPRT stops at
time `2`, where `Λ₂ = 40 ≥ 20`. -/
theorem runningPValue_spike_le (n : ℕ) (hn : 2 ≤ n) : runningPValue spike n () ≤ 1 / 20 := by
  rw [runningPValue_le_iff spike n () (by norm_num) (by norm_num)]
  exact ⟨2, mem_Icc.2 ⟨by norm_num, hn⟩, by norm_num [spike]⟩

/-- At time `1` the level-`1/20` mSPRT has not stopped, and the running p-value exceeds
`1/20`. -/
theorem not_runningPValue_spike_one_le : ¬ runningPValue spike 1 () ≤ 1 / 20 := by
  rw [runningPValue_le_iff spike 1 () (by norm_num) (by norm_num)]
  rintro ⟨s, hs, h⟩
  obtain rfl : s = 1 := by
    have := mem_Icc.1 hs
    omega
  norm_num [spike] at h

/-! ## A rejection on a path with strong evidence -/

/-- With variance `2`, a point mass at the effect `2` and the pairs `(0, 2)`, whose standardized
difference is `1` under the standardized effect `1`, the mixture likelihood ratio of the first
`6` pairs is `exp 3`. -/
theorem pairedMixtureLR_dirac_six :
    pairedMixtureLR 2 (Measure.dirac 2) 6 (fun _ ↦ ((0 : ℝ), (2 : ℝ))) = exp 3 := by
  rw [pairedMixtureLR, integral_dirac, prod_pairedContrastLR two_ne_zero, sqrt_two_mul_two]
  norm_num

/-- On these pairs the level-`1/20` mSPRT has stopped by time `6`: `exp 3 ≥ 20`, so the running
p-value is at most `1/20`. -/
theorem runningPValue_dirac_six_le :
    runningPValue (pairedMixtureLR 2 (Measure.dirac 2)) 6 (fun _ ↦ ((0 : ℝ), (2 : ℝ))) ≤
      1 / 20 := by
  rw [runningPValue_le_iff _ 6 _ (by norm_num) (by norm_num)]
  refine ⟨6, mem_Icc.2 ⟨by norm_num, le_rfl⟩, ?_⟩
  rw [pairedMixtureLR_dirac_six]
  have he := exp_one_gt_d9
  have h3 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
  rw [h3]
  have h20 : (20 : ℝ) ≤ 2.7182818283 ^ 3 := by norm_num
  calc (1 / 20 : ℝ)⁻¹ = 20 := by norm_num
    _ ≤ 2.7182818283 ^ 3 := h20
    _ ≤ exp 1 ^ 3 := by gcongr

/-! ## Unit standardization -/

/-- With the arm variance `1/2` the standardizing factor `√(2 v)` is `1`: the mixture likelihood
ratio is the mixture, over `H` itself, of the exponential tilts `exp (d S_n - d² n / 2)` of the
plain sum `S_n` of the differences `y_i - x_i`. -/
theorem pairedMixtureLR_half (H : Measure ℝ) (n : ℕ) (ω : ℕ → ℝ × ℝ) :
    pairedMixtureLR (1 / 2) H n ω =
      ∫ d, exp (d * ∑ i ∈ range n, ((ω i).2 - (ω i).1) - d ^ 2 * n / 2) ∂H := by
  have h : √(2 * (((1 / 2 : ℝ≥0)) : ℝ)) = 1 := by norm_num
  rw [pairedMixtureLR_eq_integral_map (by norm_num), h]
  simp

/-! ## Adaptedness of a running p-value -/

/-- The running p-value of the standardized contrasts of the pairs, with variance `1`, at time
`2` is a measurable function of the first two pairs. -/
theorem measurable_runningPValue_standardizedPairedContrast :
    Measurable[observationFiltration (ℝ × ℝ) 2]
      (runningPValue (standardizedPairedContrast 1) 2) :=
  (stronglyAdapted_runningPValue (stronglyAdapted_standardizedPairedContrast 1) 2).measurable

/-! ## A single SPRT under the null with common mean `0` -/

/-- With a point mass at the effect `1` (a single sequential probability ratio test), variance
`1/2` and the common mean `0`, the running p-value is ever at most `1/20` with probability at
most `1/20`. -/
theorem measure_exists_runningPValue_dirac_le :
    pairedGaussianNullLaw 0 (1 / 2)
        {ω | ∃ n, runningPValue (pairedMixtureLR (1 / 2) (Measure.dirac 1)) n ω ≤ 1 / 20} ≤
      ENNReal.ofReal (1 / 20) :=
  measure_exists_runningPValue_le
    (isTestSupermartingale_pairedMixtureLR 0 (by norm_num) (Measure.dirac 1)).isEProcess (1 / 20)

/-- For the same test, at the time `2` if the tenth pair has `x ≤ y` and `5` otherwise, which is
not a stopping time, the running p-value is at most `1/20` with probability at most `1/20`. -/
theorem runningPValue_dirac_at_future_time :
    pairedGaussianNullLaw 0 (1 / 2)
        {ω | runningPValue (pairedMixtureLR (1 / 2) (Measure.dirac 1))
          (if (ω 9).1 ≤ (ω 9).2 then 2 else 5) ω ≤ 1 / 20} ≤ ENNReal.ofReal (1 / 20) :=
  isValidPValue_runningPValue_at
    (isTestSupermartingale_pairedMixtureLR 0 (by norm_num) (Measure.dirac 1)).isEProcess
    (fun ω ↦ if (ω 9).1 ≤ (ω 9).2 then 2 else 5) (1 / 20) ⟨by norm_num, by norm_num⟩

/-! ## The mSPRT under the null with common mean `3` -/

/-- For two arms with the common mean `3` and variance `1/2`, and a standard normal mixing
distribution, the mixture likelihood ratio of the first five pairs has expectation at most
`1`. -/
theorem lintegral_pairedMixtureLR_five_le_one :
    ∫⁻ ω, ENNReal.ofReal (pairedMixtureLR (1 / 2) (gaussianReal 0 1) 5 ω)
      ∂pairedGaussianNullLaw 3 (1 / 2) ≤ 1 :=
  ((isTestSupermartingale_pairedMixtureLR 3 (by norm_num) (gaussianReal 0 1)).isEProcess.isEValue
    5).lintegral_le_one

/-- For the same arms, the level-`1/20` mSPRT ever rejects with probability at most `1/20`. -/
theorem measure_exists_runningPValue_three_le :
    pairedGaussianNullLaw 3 (1 / 2)
        {ω | ∃ n, runningPValue (pairedMixtureLR (1 / 2) (gaussianReal 0 1)) n ω ≤ 1 / 20} ≤
      ENNReal.ofReal (1 / 20) :=
  measure_exists_runningPValue_pairedMixtureLR_le 3 (by norm_num) (gaussianReal 0 1) (1 / 20)

/-- The same bound, as a real probability. -/
theorem measureReal_exists_runningPValue_three_le :
    (pairedGaussianNullLaw 3 (1 / 2)).real
        {ω | ∃ n, runningPValue (pairedMixtureLR (1 / 2) (gaussianReal 0 1)) n ω ≤ 1 / 20} ≤
      1 / 20 :=
  measureReal_exists_runningPValue_pairedMixtureLR_le 3 (by norm_num) (gaussianReal 0 1)
    (by norm_num)

/-- For the same arms, the running p-value after ten pairs is at most `1/20` with probability at
most `1/20`. -/
theorem runningPValue_three_ten_le :
    pairedGaussianNullLaw 3 (1 / 2)
        {ω | runningPValue (pairedMixtureLR (1 / 2) (gaussianReal 0 1)) 10 ω ≤ 1 / 20} ≤
      ENNReal.ofReal (1 / 20) :=
  isValidPValue_runningPValue_pairedMixtureLR_at 3 (by norm_num) (gaussianReal 0 1) (fun _ ↦ 10)
    (1 / 20) ⟨by norm_num, by norm_num⟩

/-- For the same arms, the running p-value after three pairs is a measurable function of the
first three pairs. -/
theorem measurable_runningPValue_three :
    Measurable[observationFiltration (ℝ × ℝ) 3]
      (runningPValue (pairedMixtureLR (1 / 2) (gaussianReal 0 1)) 3) :=
  (stronglyAdapted_runningPValue_pairedMixtureLR (by norm_num) (gaussianReal 0 1) 3).measurable

/-- For the same arms, the running p-value after four pairs is at most `1`. -/
theorem runningPValue_three_le_one (ω : ℕ → ℝ × ℝ) :
    runningPValue (pairedMixtureLR (1 / 2) (gaussianReal 0 1)) 4 ω ≤ 1 :=
  runningPValue_le_one _ 4 ω

end MathlibExtTest.MixtureSPRT
