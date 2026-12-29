/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.SequentialMutantsIntegralExpNegApproxAmplitudeSucc

/-!
# Tests for the Laplace recursion of the approximate amplitudes

Closed forms of the Laplace transform of the amplitudes `V*_2` and `V*_3`, derived from
`WantedExt.Biology.CancerGenomics.SequentialMutantsWanted.integral_exp_neg_approxAmplitude_succ`
for rates with `α_1 = 2`, `β_1 = 1`, `ν_1 = 3` and `ν_2 = 5`, so that `V*_1` is exponential of
mean `2`. The type-`2` population grows slower than, as fast as and faster than the type-`1`
population in the three cases of the recursion, and a further step has two equally fit types.
-/

open MeasureTheory ProbabilityTheory Real
open Domains.Biology.CancerGenomics.SequentialMutants
open WantedExt.Biology.CancerGenomics.SequentialMutantsWanted

open scoped NNReal

namespace DomainsTest.Biology.CancerGenomics.SequentialMutantsIntegralExpNegApproxAmplitudeSucc

/-- Rates with `α_1 = 2`, `α_n = a` for `n ≠ 1`, `β_n = 1`, `ν_1 = 3` and `ν_n = 5` for `n ≠ 1`. -/
def rates (a : ℝ≥0) : Rates where
  α n := if n = 1 then 2 else a
  β _ := 1
  ν n := if n = 1 then 3 else 5

lemma rates_supercritical (a : ℝ≥0) : (rates a).β 1 < (rates a).α 1 := by
  simp [rates]

lemma rates_pos (a : ℝ≥0) (n i : ℕ) (_ : 1 ≤ i) (_ : i ≤ n) : 0 < (rates a).ν i := by
  simp only [rates]
  split_ifs <;> norm_num

lemma netRate_one (a : ℝ≥0) : netRate (rates a) 1 = 1 := by
  norm_num [netRate, rates]

lemma netRate_two (a : ℝ≥0) : netRate (rates a) 2 = a - 1 := by
  norm_num [netRate, rates]

lemma maxCount_one (a : ℝ≥0) : maxCount (rates a) 1 = 1 := by
  simp [maxCount, runMax_one, Finset.filter_singleton]

/-- The first amplitude is exponential of mean `2`. -/
lemma integral_first (a : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    ∫ ω, exp (-(x * approxAmplitude (rates a) 1 ω)) ∂approxMeasure (rates a) =
      (1 + 2 * x)⁻¹ := by
  have hr : netRate (rates a) 1 / (rates a).α 1 = (2 : ℝ)⁻¹ := by
    rw [netRate_one]
    simp [rates]
  have := isProbabilityMeasure_expMeasure (r := (2 : ℝ)⁻¹) (by norm_num)
  have h := (isMittagLeffler_expMeasure (ω := 2) (by norm_num)).2 x hx
  rw [mittagLefflerLaplace, rpow_one] at h
  rw [← h, approxMeasure, hr]
  simpa [approxAmplitude] using integral_fun_fst (μ := expMeasure (2 : ℝ)⁻¹)
    (ν := Measure.infinitePi fun n : ℕ => seedInputMeasure ((rates a).α (n + 1))
      ((rates a).β (n + 1))) fun y : ℝ => exp (-(x * y))

/-- A less fit second type (`λ_2 = 0 < 1 = λ_1`): `h_1(θ) = 3 θ`. -/
example {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ ω, exp (-(θ * approxAmplitude (rates 1) 2 ω)) ∂approxMeasure (rates 1) =
      (1 + 6 * θ)⁻¹ := by
  have hstep : laplaceStep (rates 1) 1 θ = 3 * θ := by
    norm_num [laplaceStep, runMax_one, netRate_one, netRate_two]
    simp [rates]
  rw [integral_exp_neg_approxAmplitude_succ (rates 1) (rates_supercritical 1) 1 le_rfl
    (rates_pos 1 1) hθ, hstep, integral_first 1 (by positivity)]
  ring_nf

/-- An equally fit second type (`λ_2 = λ_1 = 1`): `h_1(θ) = 3 θ`. -/
lemma integral_second {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ ω, exp (-(θ * approxAmplitude (rates 2) 2 ω)) ∂approxMeasure (rates 2) =
      (1 + 6 * θ)⁻¹ := by
  have hstep : laplaceStep (rates 2) 1 θ = 3 * θ := by
    norm_num [laplaceStep, runMax_one, netRate_one, netRate_two, maxCount_one]
    simp [rates]
  rw [integral_exp_neg_approxAmplitude_succ (rates 2) (rates_supercritical 2) 1 le_rfl
    (rates_pos 2 1) hθ, hstep, integral_first 2 (by positivity)]
  ring_nf

/-- Two applications with three equally fit types: `r_2 = 2`, so `h_2(θ) = 5 θ / 2`, and
`E e^{-θ V*_3} = (1 + 15 θ)⁻¹`. -/
example {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ ω, exp (-(θ * approxAmplitude (rates 2) 3 ω)) ∂approxMeasure (rates 2) =
      (1 + 15 * θ)⁻¹ := by
  have h12 : netRate (rates 2) 2 = runMax (rates 2) 1 := by
    norm_num [runMax_one, netRate_one, netRate_two]
  have hmax : runMax (rates 2) 2 = 1 := by
    rw [runMax_succ, runMax_one, netRate_one, netRate_two]
    norm_num
  have h3 : netRate (rates 2) 3 = 1 := by
    norm_num [netRate, rates]
  have hcount : maxCount (rates 2) 2 = 2 := by
    rw [maxCount_succ_of_eq _ h12, maxCount_one]
  have hstep : laplaceStep (rates 2) 2 θ = 5 * θ / 2 := by
    simp only [laplaceStep, h3, hmax, hcount, lt_irrefl, ↓reduceIte]
    simp [rates]
  rw [integral_exp_neg_approxAmplitude_succ (rates 2) (rates_supercritical 2) 2 (by norm_num)
    (rates_pos 2 2) hθ, hstep, integral_second (by positivity)]
  ring_nf

/-- `Φ(-x, 1, a) ≥ 0` for `x ≥ 0`. -/
lemma lerchPhi_nonneg {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : 0 ≤ lerchPhi (-x) 1 a := by
  rw [lerchPhi, Gamma_one, inv_one, one_mul]
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have h : 0 < 1 - -x * exp (-t) := by
    have := mul_nonneg hx (exp_pos (-t)).le
    linarith
  positivity

/-- A fitter second type (`λ_2 = 3 > 1 = λ_1`): `h_1(θ) = θ · Φ(-4 θ / 3, 1, 2 / 3)`. -/
example {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ ω, exp (-(θ * approxAmplitude (rates 4) 2 ω)) ∂approxMeasure (rates 4) =
      (1 + 2 * (θ * lerchPhi (-(4 * θ / 3)) 1 (2 / 3)))⁻¹ := by
  have hnet : netRate (rates 4) 2 = 3 := by
    rw [netRate_two]
    norm_num
  have hstep : laplaceStep (rates 4) 1 θ = θ * lerchPhi (-(4 * θ / 3)) 1 (2 / 3) := by
    have hν : (((rates 4).ν 1 : ℝ≥0) : ℝ) = 3 := by simp [rates]
    have hα : (((rates 4).α 2 : ℝ≥0) : ℝ) = 4 := by simp [rates]
    simp only [laplaceStep, runMax_one, netRate_one, maxCount_one, Nat.reduceAdd, hnet, hν, hα]
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), mul_comm θ 4,
      show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, pow_one]
    ring
  rw [integral_exp_neg_approxAmplitude_succ (rates 4) (rates_supercritical 4) 1 le_rfl
    (rates_pos 4 1) hθ, hstep,
    integral_first 4 (mul_nonneg hθ (lerchPhi_nonneg (by positivity) _))]

end DomainsTest.Biology.CancerGenomics.SequentialMutantsIntegralExpNegApproxAmplitudeSucc
