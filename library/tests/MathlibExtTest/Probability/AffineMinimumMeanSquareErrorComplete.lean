/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.Probability.AffineMinimumMeanSquareErrorComplete

/-!
# Tests for `MathlibExt.Probability.AffineMinimumMeanSquareErrorComplete`

Focused nonzero positive tests for `affineMinimumMeanSquareError` and
`gaussianSquareAffineCounterexample`, plus a genuinely checked negative boundary test where all
non-Gaussian hypotheses of `affineMinimumMeanSquareError` hold (`X = Y²`, `Y ~ N(0, 1)`) and the
conclusions genuinely fail.
-/

namespace WantedExt.Probability.AffineMinimumMeanSquareError.Test

open MeasureTheory ProbabilityTheory
open scoped Matrix
open MathlibExt.Probability.Statistics.LinearModel.AffineMMSE
open WantedExt.Probability.AffineMinimumMeanSquareError

private lemma crossCovariance_id_vec_posDef :
    (crossCovariance (gaussianReal 0 1)
      (fun y : ℝ => (fun _ : Fin 1 => y))
      (fun y : ℝ => (fun _ : Fin 1 => y))).PosDef := by
  have hmat : crossCovariance (gaussianReal 0 1)
      (fun y : ℝ => (fun _ : Fin 1 => y))
      (fun y : ℝ => (fun _ : Fin 1 => y)) = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    change cov[id, id; gaussianReal 0 1] = 1
    rw [covariance_self aemeasurable_id]
    simp [variance_id_gaussianReal]
  rw [hmat]
  exact Matrix.PosDef.one

/-- Positive nonzero test for `affineMinimumMeanSquareError` with `Y ~ N(0, 1)` and `X = 2 * Y`,
where the affine MMSE slope is `2 ≠ 0`. -/
example :
    let μ := gaussianReal 0 1
    let X : ℝ → Vec 1 := fun y _ => 2 * y
    let Y : ℝ → Vec 1 := fun y _ => y
    let K := MathlibExt.Probability.Statistics.LinearModel.AffineMMSE.slope μ X Y
    let b₀ := intercept μ X Y
    let R₀ := affineResidual X Y K b₀
    ((condExp (MeasurableSpace.comap Y inferInstance) μ X =ᵐ[μ]
        fun ω => K *ᵥ Y ω + b₀) ∧
      ∀ f : Vec 1 → Vec 1, Measurable f → MemLp (f ∘ Y) 2 μ →
        meanSquare μ R₀ ≤ meanSquare μ (fun ω => X ω - f (Y ω))) ∧
    K 0 0 = 2 ∧
    K 0 0 ≠ 0 := by
  let μ := gaussianReal 0 1
  let X : ℝ → Vec 1 := fun y _ => 2 * y
  let Y : ℝ → Vec 1 := fun y _ => y
  have hX : Measurable X := measurable_pi_iff.mpr fun _ => measurable_const.mul measurable_id
  have hY : Measurable Y := measurable_pi_iff.mpr fun _ => measurable_id
  have hid2 : MemLp (id : ℝ → ℝ) 2 μ := memLp_id_gaussianReal 2
  have hY2 : MemLp Y 2 μ := by
    have hL : ContinuousLinearMap.pi (fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ) ∘ id = Y := rfl
    rw [← hL]
    exact (ContinuousLinearMap.pi (fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ)).comp_memLp' hid2
  have hX2 : MemLp X 2 μ := by
    have hL : ContinuousLinearMap.pi (fun _ : Fin 1 => (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) ∘ id =
        X := by
      ext y i; simp [X]
    rw [← hL]
    exact (ContinuousLinearMap.pi
      (fun _ : Fin 1 => (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).comp_memLp' hid2
  have hGauss : HasGaussianLaw (fun ω => (X ω, Y ω)) μ := by
    have hId : HasGaussianLaw (id : ℝ → ℝ) μ := by
      have : IsGaussian (μ.map id) := by
        rw [Measure.map_id]
        infer_instance
      exact IsGaussian.hasGaussianLaw aemeasurable_id
    let L : ℝ →L[ℝ] Vec 1 × Vec 1 :=
      (ContinuousLinearMap.pi (fun _ : Fin 1 => (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)).prod
        (ContinuousLinearMap.pi (fun _ : Fin 1 => ContinuousLinearMap.id ℝ ℝ))
    have hL : L ∘ id = fun ω => (X ω, Y ω) := by
      ext y i <;> simp [L, X, Y]
    rw [← hL]
    exact hId.map L
  have hK : MathlibExt.Probability.Statistics.LinearModel.AffineMMSE.slope μ X Y 0 0 = 2 := by
    have hYY1 : crossCovariance μ Y Y = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      change cov[id, id; μ] = 1
      rw [covariance_self aemeasurable_id]
      simp [μ, variance_id_gaussianReal]
    have hXY2 : crossCovariance μ X Y 0 0 = 2 := by
      change cov[fun y : ℝ => 2 * id y, id; μ] = 2
      rw [covariance_const_mul_left, covariance_self aemeasurable_id]
      have hvar : Var[id; μ] = 1 := by simp [μ, variance_id_gaussianReal]
      rw [hvar, mul_one]
    change (crossCovariance μ X Y * (crossCovariance μ Y Y)⁻¹) 0 0 = 2
    rw [hYY1, inv_one, Matrix.mul_one, hXY2]
  refine ⟨affineMinimumMeanSquareError μ X Y hX hY hX2 hY2
    crossCovariance_id_vec_posDef hGauss, hK, by rw [hK]; norm_num⟩

/-- Positive nonzero test for `gaussianSquareAffineCounterexample`, evaluating the risk at
`(a, b) = (2, 3)` to `10 ≠ 0`. -/
example :
    let μ := gaussianReal 0 1
    let Y : ℝ → ℝ := id
    let X : ℝ → ℝ := fun y => y ^ 2
    (∫ y, (X y - (2 * Y y + 3)) ^ 2 ∂μ) = 10 ∧
    (∫ y, (X y - (2 * Y y + 3)) ^ 2 ∂μ) ≠ 0 ∧
    (condExp (MeasurableSpace.comap Y inferInstance) μ X =ᵐ[μ] X) ∧
    ¬ (X =ᵐ[μ] fun _ => (1 : ℝ)) := by
  obtain ⟨hquad, hcond, hne⟩ := gaussianSquareAffineCounterexample
  have h10 : (∫ y, (y ^ 2 - (2 * id y + 3)) ^ 2 ∂gaussianReal 0 1) = 10 := by
    rw [hquad 2 3]; norm_num
  exact ⟨h10, by rw [h10]; norm_num, hcond, hne⟩

/-- Negative boundary test for `affineMinimumMeanSquareError`: without the joint Gaussian
hypothesis (`Y ~ N(0, 1)`, `X = Y²`), the nonlinear predictor `f(y) = y²` achieves strictly smaller
mean squared error (`0 < 2`) than the best affine predictor `a * y + b` (whose minimum risk is `2`
at `a = 0, b = 1`). -/
example :
    let μ := gaussianReal 0 1
    (∫ y, (y ^ 2 - y ^ 2) ^ 2 ∂μ) <
      ∫ y, (y ^ 2 - (0 * id y + 1)) ^ 2 ∂μ := by
  dsimp only
  obtain ⟨hquad, _, _⟩ := gaussianSquareAffineCounterexample
  rw [hquad 0 1]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
  norm_num

end WantedExt.Probability.AffineMinimumMeanSquareError.Test
