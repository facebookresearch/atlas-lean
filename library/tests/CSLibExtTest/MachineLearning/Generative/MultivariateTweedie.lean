/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Generative.MultivariateTweedie
import Mathlib.Tactic.NormNum

/-!
# Multivariate Tweedie formula tests

Checks `multivariateTweedie` in dimension `d = 2` on a symmetric two-point prior at
`x₁ = (0, 0)` and `x₂ = (2, 0)` with `σ = 1`, verifying the isotropic identity (`C = I`), the
anisotropic identity for `C = diagonal ![1, 2]`, and the exact closed-form Bayes posterior mean
formula for this two-point prior.
-/

namespace WantedExt.ComputerScience

open Cslib.MachineLearning.ScoreDiffusion (logDensityScore)
open MetaMathlibExt (multivariateGaussianPDFReal)
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

private abbrev V2 := EuclideanSpace ℝ (Fin 2)
private abbrev Cov2 := Matrix (Fin 2) (Fin 2) ℝ

private def x1 : V2 := WithLp.toLp 2 ![0, 0]
private def x2 : V2 := WithLp.toLp 2 ![2, 0]

private noncomputable def twoPointPrior : Measure V2 :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac x1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac x2

private instance twoPointPrior_isProbabilityMeasure : IsProbabilityMeasure twoPointPrior := by
  refine ⟨?_⟩
  simp only [twoPointPrior, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  norm_num [ENNReal.inv_two_add_inv_two]

private lemma twoPointPrior_integrable : Integrable (fun x : V2 => x) twoPointPrior := by
  unfold twoPointPrior
  exact (integrable_dirac (by simp)).smul_measure (by simp)
    |>.add_measure ((integrable_dirac (by simp)).smul_measure (by simp))

private lemma twoPointPrior_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : V2 → E) :
    ∫ x, f x ∂twoPointPrior = (2⁻¹ : ℝ) • f x1 + (2⁻¹ : ℝ) • f x2 := by
  have hi1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac x1) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hi2 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac x2) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  unfold twoPointPrior
  rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

/-- Checks the isotropic Tweedie identity for the two-point prior at `σ = 1`. -/
example (y : V2) :
    let likelihood (C : Cov2) (x z : V2) : ℝ := multivariateGaussianPDFReal x (1 ^ 2 • C) z
    let marginal (C : Cov2) (z : V2) : ℝ := ∫ x, likelihood C x z ∂twoPointPrior
    let posteriorMean (C : Cov2) (z : V2) : V2 :=
      (marginal C z)⁻¹ • ∫ x, likelihood C x z • x ∂twoPointPrior
    posteriorMean 1 y = y + 1 ^ 2 • logDensityScore (marginal 1) y := by
  simpa using (multivariateTweedie (d := 2) (by decide) 1 one_pos twoPointPrior
    twoPointPrior_integrable).1.2 y

/-- Checks the anisotropic Tweedie identity for `C = diagonal ![1, 2]` and evaluates the
marginal and posterior mean explicitly on the two-point prior. -/
example (y : V2) :
    let C : Cov2 := Matrix.diagonal ![1, 2]
    let likelihood (x z : V2) : ℝ := multivariateGaussianPDFReal x (1 ^ 2 • C) z
    let marginal (z : V2) : ℝ := ∫ x, likelihood x z ∂twoPointPrior
    let posteriorMean (z : V2) : V2 :=
      (marginal z)⁻¹ • ∫ x, likelihood x z • x ∂twoPointPrior
    posteriorMean y = y + 1 ^ 2 • Matrix.toEuclideanLin C (logDensityScore marginal y) ∧
    posteriorMean y = (likelihood x1 y + likelihood x2 y)⁻¹ • (likelihood x2 y • x2) := by
  have hC : (Matrix.diagonal ![1, 2] : Cov2).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun i => by fin_cases i <;> norm_num
  refine ⟨?_, ?_⟩
  · simpa using ((multivariateTweedie (d := 2) (by decide) 1 one_pos twoPointPrior
      twoPointPrior_integrable).2 _ hC).2 y
  · simp only [twoPointPrior_integral]
    have hx1 : x1 = 0 := by
      ext i; fin_cases i <;> simp [x1]
    rw [hx1, smul_zero, smul_zero, zero_add, ← smul_add, smul_smul, smul_eq_mul]
    congr 1
    rw [mul_inv, inv_inv, mul_comm (2 : ℝ), mul_assoc, mul_inv_cancel₀ (by norm_num), mul_one]

end WantedExt.ComputerScience
