/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Concentration.SubgaussianSquareMoment
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Tests for the sub-Gaussian square exponential moment -/

open MeasureTheory ProbabilityTheory
open scoped NNReal

-- Check sharpness at s = 1/4 by integrating the standard normal density directly.
example : (∫ x : ℝ, Real.exp ((1 / 4 : ℝ) * x ^ 2) ∂gaussianReal 0 1) = Real.sqrt 2 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have heq (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp ((1 / 4 : ℝ) * x ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [heq]
  rw [integral_const_mul, integral_gaussian, show Real.pi / (1 / 4) = (2 * Real.pi) * 2 by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  have h : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]

-- At zero, no sub-Gaussian hypothesis is needed: the integrand is constant one.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → ℝ) :
    (∫ ω, Real.exp (0 * X ω ^ 2) ∂μ) = 1 := by simp

-- Client: the Gaussian MGF supplies the proxy, and the theorem gives the sharp upper bound.
example : (∫ x : ℝ, Real.exp ((1 / 4 : ℝ) * x ^ 2) ∂gaussianReal 0 1) ≤ Real.sqrt 2 := by
  have h : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) := by
    refine ⟨fun t ↦ integrable_exp_mul_gaussianReal t, fun t ↦ ?_⟩
    rw [mgf_id_gaussianReal]
    simp
  have key := (h.integral_exp_sq_le (s := 1 / 4) (by norm_num) (by norm_num)).2
  norm_num at key
  exact key

private noncomputable def fairBit : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

private instance : IsProbabilityMeasure fairBit := by
  unfold fairBit
  infer_instance

private def score (b : Bool) : ℝ := if b then 1 else 0

private noncomputable def Δ₂ (x : Fin 2 → Bool) : ℝ :=
  (∫ b, score b ∂fairBit) - (∑ i, score (x i)) / 2

private lemma integral_fairBit (g : Bool → ℝ) :
    (∫ b, g b ∂fairBit) = (g true + g false) / 2 := by
  rw [fairBit, integral_bernoulliMeasure]
  change (1 / 2 : ℝ) * g true + (1 - 1 / 2) * g false = _
  ring

private lemma integral_two_fairBits (g : (Fin 2 → Bool) → ℝ) :
    (∫ x, g x ∂(Measure.pi fun _ : Fin 2 ↦ fairBit)) =
      (g ![true, true] + g ![true, false] + g ![false, true] + g ![false, false]) / 4 := by
  let e : (Fin 2 → Bool) ≃ᵐ Bool × Bool := MeasurableEquiv.finTwoArrow
  have h := MeasurePreserving.symm e (measurePreserving_finTwoArrow fairBit)
  rw [← h.integral_comp' g, integral_prod _ Integrable.of_finite]
  simp only [integral_fairBit]
  change ((g ![true, true] + g ![true, false]) / 2 +
    (g ![false, true] + g ![false, false]) / 2) / 2 = _
  ring

private lemma deviation_values :
    Δ₂ ![true, true] = -(1 / 2) ∧ Δ₂ ![true, false] = 0 ∧
      Δ₂ ![false, true] = 0 ∧ Δ₂ ![false, false] = 1 / 2 := by
  simp only [Δ₂, integral_fairBit, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num [score]

-- The four equiprobable outcomes give an exact MGF of cosh(t/4)^2.
private lemma mgf_two_fairBits (t : ℝ) :
    mgf Δ₂ (Measure.pi fun _ : Fin 2 ↦ fairBit) t = Real.cosh (t / 4) ^ 2 := by
  obtain ⟨htt, htf, hft, hff⟩ := deviation_values
  rw [mgf, integral_two_fairBits]
  simp only [htt, htf, hft, hff, mul_zero, Real.exp_zero]
  have h := Real.cosh_two_mul (t / 4)
  rw [Real.cosh_eq] at h
  rw [show t * -(1 / 2 : ℝ) = -(2 * (t / 4)) by ring,
    show t * (1 / 2 : ℝ) = 2 * (t / 4) by ring]
  linarith only [h, Real.cosh_sq_sub_sinh_sq (t / 4)]

-- Independently check the proxy 1/8, without Hoeffding's lemma or the theorem under test.
example : HasSubgaussianMGF Δ₂ (1 / 8) (Measure.pi fun _ : Fin 2 ↦ fairBit) := by
  refine ⟨fun _ ↦ Integrable.of_finite, fun t ↦ ?_⟩
  rw [mgf_two_fairBits]
  calc
    _ ≤ Real.exp ((t / 4) ^ 2 / 2) ^ 2 :=
      pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) _
    _ = _ := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      push_cast
      ring

-- The square is 1/4 twice and zero twice; the moment at s = 2 is not one.
example : (∫ x, Real.exp (2 * Δ₂ x ^ 2) ∂(Measure.pi fun _ : Fin 2 ↦ fairBit)) =
    (1 + Real.exp (1 / 2)) / 2 := by
  obtain ⟨htt, htf, hft, hff⟩ := deviation_values
  rw [integral_two_fairBits]
  norm_num [htt, htf, hft, hff]
  ring

-- For a single observation the exponent is zero, even for a nonzero deviation.
example (δ : Bool → ℝ) : (∫ b, Real.exp (2 * ((1 : ℝ) - 1) * δ b ^ 2) ∂fairBit) = 1 := by
  simp only [sub_self, mul_zero, zero_mul, Real.exp_zero]
  exact integral_eq_const (ae_of_all _ fun _ ↦ rfl)

-- Client: the two coordinate draws are independent, with the same fair-bit law.
example : HasSubgaussianMGF Δ₂ (1 / 8) (Measure.pi fun _ : Fin 2 ↦ fairBit) ∧
    Integrable (fun x ↦ Real.exp (2 * Δ₂ x ^ 2)) (Measure.pi fun _ : Fin 2 ↦ fairBit) ∧
      (∫ x, Real.exp (2 * Δ₂ x ^ 2) ∂(Measure.pi fun _ : Fin 2 ↦ fairBit)) ≤ Real.sqrt 2 := by
  have hind : iIndepFun (fun (i : Fin 2) (x : Fin 2 → Bool) ↦ x i)
      (Measure.pi fun _ : Fin 2 ↦ fairBit) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  have key := subgaussian_empirical_mean_deviation (μ := Measure.pi fun _ : Fin 2 ↦ fairBit)
    (by decide : 0 < (2 : ℕ)) (fun i x ↦ x i) hind
    (fun i ↦ (measurePreserving_eval _ i).hasLaw)
    (f := score) (measurable_of_countable _) (fun b ↦ by cases b <;> simp [score])
  obtain ⟨hproxy, _, hbound⟩ := key
  have hparam : (1 / (4 * ((2 : ℕ) : ℝ≥0)) : ℝ≥0) = 1 / 8 := by norm_num
  have hdeviation : (fun x : Fin 2 → Bool ↦ (∫ b, score b ∂fairBit) -
      (∑ i, score (x i)) / ((2 : ℕ) : ℝ)) = Δ₂ := by
    funext x
    simp only [Δ₂, Nat.cast_ofNat]
  rw [hparam, hdeviation] at hproxy
  refine ⟨hproxy, Integrable.of_finite, ?_⟩
  simpa [Δ₂, show (2 : ℝ) - 1 = 1 by norm_num] using hbound
