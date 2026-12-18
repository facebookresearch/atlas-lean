/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LogOneAddMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### The contraction behind the variance bounds -/

example : |Real.log (1 + 3) - Real.log (1 + 1)| ≤ |(3 : ℝ) - 1| :=
  Real.abs_log_one_add_sub_log_one_add_le (by norm_num) (by norm_num)

example : |Real.log (1 + 3) - Real.log (1 + 1)| < |(3 : ℝ) - 1| :=
  Real.abs_log_one_add_sub_log_one_add_lt (by norm_num) (by norm_num) (by norm_num)

/-! ### Poisson counts -/

-- For a Poisson count of mean `1`, the variance of `log (1 + N)` is positive and at most
-- `1 + log 2 ^ 2`.
example : 0 < Var[fun n : ℕ => Real.log (1 + n); poissonMeasure 1] :=
  variance_log_one_add_poissonMeasure_pos one_pos

example : Var[fun n : ℕ => Real.log (1 + n); poissonMeasure 1] ≤ 1 + Real.log 2 ^ 2 := by
  have := variance_log_one_add_poissonMeasure_le 1
  norm_num at this
  linarith

/-! ### Skewness: a two-point law, where the comparison is an equality -/

-- A fair coin on `Bool`, and `X` the indicator of `true`.
private noncomputable def coin : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma integral_coin (f : Bool → ℝ) : ∫ b, f b ∂coin = (f true + f false) / 2 := by
  have h1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  have h2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [coin, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private def X : Bool → ℝ := fun b => if b then 1 else 0

-- `X` and `log (1 + X)` are both symmetric two-point variables: both skewnesses are `0`.
example : skewness X coin = 0 := by
  simp only [skewness, centralMoment, Pi.sub_apply, Pi.pow_apply, integral_coin, X]
  norm_num

example : skewness (fun b => Real.log (1 + X b)) coin = 0 := by
  simp only [skewness, centralMoment, Pi.sub_apply, Pi.pow_apply, integral_coin, X]
  norm_num
  ring_nf
  simp

/-! ### Skewness: a three-point law, where the comparison is strict -/

-- A uniform law on three points; the identity `Fin 3 → ℝ` takes three values, so
-- `skewness_log_one_add_lt` applies.
private noncomputable def die : Measure (Fin 3) :=
  (3⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2)

private instance : IsProbabilityMeasure die := ⟨by
  simp only [die, smul_apply, add_apply, Measure.dirac_apply_of_mem,
    Set.mem_univ, smul_eq_mul]
  rw [show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

example : skewness (fun i : Fin 3 => Real.log (1 + ((i : ℕ) : ℝ))) die <
    skewness (fun i : Fin 3 => ((i : ℕ) : ℝ)) die := by
  refine skewness_log_one_add_lt MemLp.of_discrete
    (Filter.Eventually.of_forall fun i => Nat.cast_nonneg _) fun a b hab => ?_
  rw [ae_iff_of_countable] at hab
  have hpos (i : Fin 3) : die {i} ≠ 0 := by
    simp only [die, smul_apply, add_apply, smul_eq_mul]
    fin_cases i <;> simp
  have h0 := hab 0 (hpos 0)
  have h1 := hab 1 (hpos 1)
  have h2 := hab 2 (hpos 2)
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

/-! ### Skewness: an asymmetric two-point law, where the comparison is an equality -/

-- A Bernoulli law of parameter `1 / 4` on `Bool`, with `X` the indicator of `true` as above.
private noncomputable def bern : Measure Bool :=
  (3 / 4 : ℝ≥0∞) • Measure.dirac false + (1 / 4 : ℝ≥0∞) • Measure.dirac true

private lemma integral_bern (f : Bool → ℝ) : ∫ b, f b ∂bern = (3 * f false + f true) / 4 := by
  have h1 : Integrable f ((3 / 4 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.div_ne_top (by norm_num) (by norm_num))
  have h2 : Integrable f ((1 / 4 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [bern, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one, smul_eq_mul]
  ring

private lemma variance_bern (f : Bool → ℝ) :
    Var[f; bern] = (3 * (f false - (3 * f false + f true) / 4) ^ 2 +
      (f true - (3 * f false + f true) / 4) ^ 2) / 4 := by
  rw [variance_eq_integral (measurable_of_countable f).aemeasurable, integral_bern,
    integral_bern]

-- Skewness does not change when the variable is multiplied by a positive constant.
private lemma skewness_const_mul {Ω : Type*} {_ : MeasurableSpace Ω} (μ : Measure Ω)
    (Y : Ω → ℝ) {c : ℝ} (hc : 0 < c) :
    skewness (fun ω => c * Y ω) μ = skewness Y μ := by
  simp only [skewness, centralMoment, Pi.sub_apply, Pi.pow_apply, integral_const_mul]
  rw [show (fun ω => (c * Y ω - c * ∫ x, Y x ∂μ) ^ 3) =
      fun ω => c ^ 3 * (Y ω - ∫ x, Y x ∂μ) ^ 3 by
    funext ω
    ring]
  rw [integral_const_mul, variance_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
    mul_pow, mul_div_mul_left _ _ (pow_ne_zero 3 hc.ne')]

-- The skewness of a Bernoulli variable of parameter `1 / 4` is `2 / √3`.
private lemma skewness_X_bern : skewness X bern = 2 / √3 := by
  simp only [skewness, centralMoment, Pi.sub_apply, Pi.pow_apply, integral_bern, variance_bern,
    X]
  norm_num
  rw [show √(16 : ℝ) = 4 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)]
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  field_simp
  nlinarith [hr]

example : skewness X bern = 2 / √3 := skewness_X_bern

-- `log (1 + X) = log 2 * X`, so its skewness is also `2 / √3`: the two skewnesses are equal.
example : skewness (fun b => Real.log (1 + X b)) bern = 2 / √3 := by
  have hX : (fun b => Real.log (1 + X b)) = fun b => Real.log 2 * X b := by
    funext b
    cases b <;> norm_num [X]
  rw [hX, skewness_const_mul bern X (Real.log_pos (by norm_num)), skewness_X_bern]
