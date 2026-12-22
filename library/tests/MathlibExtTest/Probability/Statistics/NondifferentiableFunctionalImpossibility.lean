/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.NondifferentiableFunctionalImpossibility

/-!
# Tests for the impossibility of unbiased or regular estimation of a nondifferentiable functional

* `iidSample 𝒴 P θ₀ h n` is the product of `n` copies of `P (θ₀ + h / √n)`: with `n = 4`, each
  observation has law `P (θ₀ + h / 2)`, and at `h = 0` the sample is drawn from `P θ₀`.
* For a linear functional `κ θ = c ⬝ᵥ θ`, the estimator that ignores the data and returns
  `κ θ₀` has the limit law `δ_{-(c ⬝ᵥ h)}` at the local parameter `h`, which depends on `h`.
* In a model whose law does not depend on the parameter, with score `0`, the Fisher information
  is singular, so Hirano and Porter's hypotheses fail, yet the general theorem applies: no
  estimator sequence of `|θ 0|` at `θ₀ = 0` in `ℝ¹` is regular, and none has limit laws with
  mean `0`.
-/

open MeasureTheory Filter Topology
open WantedExt.Economics.NondifferentiableFunctionalImpossibility

namespace MathlibExtTest.Probability.Statistics.NondifferentiableFunctionalImpossibility

example {𝒴 : Type*} [MeasurableSpace 𝒴] {k : ℕ}
    (P : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure 𝒴) (θ₀ h : EuclideanSpace ℝ (Fin k))
    (i : Fin 4) :
    (iidSample 𝒴 P θ₀ h 4 : Measure (Fin 4 → 𝒴)).map (fun ω => ω i) =
      P (θ₀ + (2 : ℝ)⁻¹ • h) := by
  have h4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [iidSample, ProbabilityMeasure.coe_mk, h4]
  exact (measurePreserving_eval _ i).map_eq

example {𝒴 : Type*} [MeasurableSpace 𝒴] {k : ℕ}
    (P : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure 𝒴) (θ₀ : EuclideanSpace ℝ (Fin k))
    (n : ℕ) :
    (iidSample 𝒴 P θ₀ 0 n : Measure (Fin n → 𝒴)) =
      Measure.pi fun _ : Fin n => (P θ₀ : Measure 𝒴) := by
  simp [iidSample]

-- `√n (κ θ₀ - κ (θ₀ + h / √n)) = -(c ⬝ᵥ h)` once `n ≥ 1`.
example {𝒴 : Type*} [MeasurableSpace 𝒴] {k : ℕ}
    (P : EuclideanSpace ℝ (Fin k) → ProbabilityMeasure 𝒴) (θ₀ c h : EuclideanSpace ℝ (Fin k)) :
    HasLimitLaw 𝒴 P θ₀ (fun θ => dotProduct c θ) (fun _ _ => dotProduct c θ₀) h
      ⟨Measure.dirac (-dotProduct c h), inferInstance⟩ := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  apply ProbabilityMeasure.toMeasure_injective
  simp [Measure.map_const, ← mul_assoc, mul_inv_cancel₀ hs]

section ConstantModel

variable {𝒴 : Type*} [MeasurableSpace 𝒴] (μ : ProbabilityMeasure 𝒴)

-- The score `0` of the constant model has singular Fisher information.
example : Matrix.det (fun i j : Fin 1 =>
    ∫ y, ((fun _ : 𝒴 => (0 : EuclideanSpace ℝ (Fin 1))) y) i *
      ((fun _ : 𝒴 => (0 : EuclideanSpace ℝ (Fin 1))) y) j ∂(μ : Measure 𝒴)) = 0 := by
  simp only [PiLp.zero_apply, mul_zero, integral_zero]
  exact Matrix.det_zero

-- The directional derivative of `|θ 0|` at `0` is `|h 0|`, which is not linear.
private theorem tendsto_abs_slope (h : EuclideanSpace ℝ (Fin 1)) :
    Tendsto (fun t : ℝ => (|(0 + t • h) 0| - |(0 : EuclideanSpace ℝ (Fin 1)) 0|) / t)
      (𝓝[>] 0) (𝓝 |h 0|) := by
  refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
  simp only [zero_add, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht, PiLp.zero_apply,
    abs_zero, sub_zero]
  field_simp

private theorem abs_coord_not_linear :
    ¬ ∃ c : EuclideanSpace ℝ (Fin 1), ∀ h : EuclideanSpace ℝ (Fin 1), |h 0| = dotProduct c h := by
  rintro ⟨c, hc⟩
  have h1 := hc (EuclideanSpace.single 0 1)
  have h2 := hc (EuclideanSpace.single 0 (-1))
  simp at h1 h2
  linarith

-- No estimator sequence of `|θ 0|` is regular.
example : ¬ ∃ (T : ∀ n, (Fin n → 𝒴) → ℝ) (L : ProbabilityMeasure ℝ),
    (∀ n, Measurable (T n)) ∧
      ∀ h, HasLimitLaw 𝒴 (fun _ : EuclideanSpace ℝ (Fin 1) => μ) 0 (fun θ => |θ 0|) T h L :=
  (no_unbiased_or_regular_estimator_of_nondifferentiable_of_dqm 𝒴 0
    (fun _ : EuclideanSpace ℝ (Fin 1) => μ) (fun _ => 0) measurable_const (by simp) (by simp)
    (fun θ => |θ 0|) (fun h => |h 0|) tendsto_abs_slope abs_coord_not_linear).2.1

-- No estimator sequence of `|θ 0|` has limit laws with mean `0`.
example : ¬ ∃ (T : ∀ n, (Fin n → 𝒴) → ℝ) (L : EuclideanSpace ℝ (Fin 1) → ProbabilityMeasure ℝ),
    (∀ n, Measurable (T n)) ∧
      (∀ h, HasLimitLaw 𝒴 (fun _ : EuclideanSpace ℝ (Fin 1) => μ) 0 (fun θ => |θ 0|) T h (L h)) ∧
      (∀ h, Integrable (fun x : ℝ => x) (L h : Measure ℝ)) ∧
      (∀ h, ∫ x, x ∂(L h : Measure ℝ) = 0) :=
  (no_unbiased_or_regular_estimator_of_nondifferentiable_of_dqm 𝒴 0
    (fun _ : EuclideanSpace ℝ (Fin 1) => μ) (fun _ => 0) measurable_const (by simp) (by simp)
    (fun θ => |θ 0|) (fun h => |h 0|) tendsto_abs_slope abs_coord_not_linear).1

end ConstantModel

end MathlibExtTest.Probability.Statistics.NondifferentiableFunctionalImpossibility
