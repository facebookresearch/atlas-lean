/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.ContinuousLWE
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

/-!
# Tests for continuous learning with errors
-/

set_option autoImplicit false

open MeasureTheory Set Cslib.Crypto.DiscreteGaussian Cslib.MachineLearning.ContinuousLWE
open scoped ENNReal RealInnerProductSpace

namespace CSLibExtTest.MachineLearning.ContinuousLWE

/-- The Gaussian weight `ρ` is `1` at the origin. -/
example : gaussianFunction 1 (0 : EuclideanSpace ℝ (Fin 3)) 0 = 1 := by
  simp [gaussianFunction]

/-- On `ℝ³` the Gaussian and the null distribution are probability measures. -/
example : IsProbabilityMeasure (gaussian (EuclideanSpace ℝ (Fin 3))) ∧
    IsProbabilityMeasure (nullDistribution (EuclideanSpace ℝ (Fin 3))) :=
  ⟨inferInstance, inferInstance⟩

/-- The uniform distribution on the unit sphere of `ℝ²` is a probability measure. -/
example : IsProbabilityMeasure (uniformSphere (EuclideanSpace ℝ (Fin 2))) := inferInstance

/-- The noise of width `1` is a probability measure. -/
example : IsProbabilityMeasure (noise 1) := isProbabilityMeasure_noise one_pos

/-- A CLWE label lies in `[0, 1)`: the distribution gives no mass to other labels. -/
example (w : EuclideanSpace ℝ (Fin 2)) (β γ : ℝ) :
    clweDistribution w β γ {p | p.2 ∉ Ico (0 : ℝ) 1} = 0 := by
  have hmeas : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      (p.1, Int.fract (γ * ⟪p.1, w⟫ + p.2)) := by
    refine measurable_fst.prodMk (measurable_fract.comp ?_)
    exact ((continuous_const.mul (continuous_fst.inner continuous_const)).add
      continuous_snd).measurable
  have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.2 ∉ Ico (0 : ℝ) 1} :=
    (measurableSet_Ico.preimage measurable_snd).compl
  rw [clweDistribution, Measure.map_apply hmeas hS]
  have : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ => (p.1, Int.fract (γ * ⟪p.1, w⟫ + p.2))) ⁻¹'
      {p | p.2 ∉ Ico (0 : ℝ) 1} = ∅ := by
    ext p
    simp [Int.fract_nonneg, Int.fract_lt_one]
  rw [this, measure_empty]

/-- The density vanishes at labels outside `[0, 1)`. -/
example (w y : EuclideanSpace ℝ (Fin 2)) (β γ : ℝ) : clweDensity w β γ (y, 2) = 0 := by
  simp [clweDensity]

/-- For a label in `[0, 1)` the density is `ρ(y)` times the periodized noise density. -/
example (w y : EuclideanSpace ℝ (Fin 2)) (β γ z : ℝ) (hz : z ∈ Ico (0 : ℝ) 1) :
    clweDensity w β γ (y, z) = ENNReal.ofReal (Real.exp (-Real.pi * ‖y‖ ^ 2)) *
      ∑' k : ℤ, ENNReal.ofReal (gaussianFunction β 0 (z + k - γ * ⟪y, w⟫) / β) := by
  simp [clweDensity, hz, gaussianFunction]

/-- Negating the points negates the hidden direction. -/
example (w : EuclideanSpace ℝ (Fin 2)) (β γ : ℝ) :
    (clweDistribution w β γ).map (Prod.map (LinearIsometryEquiv.neg ℝ) id) =
      clweDistribution (-w) β γ :=
  map_clweDistribution (LinearIsometryEquiv.neg ℝ) w β γ

/-- Negating the points leaves the null distribution unchanged. -/
example : (nullDistribution (EuclideanSpace ℝ (Fin 2))).map
    (Prod.map (LinearIsometryEquiv.neg ℝ) id) = nullDistribution (EuclideanSpace ℝ (Fin 2)) :=
  map_nullDistribution (LinearIsometryEquiv.neg ℝ)

/-- With one sample, the planted distribution averages the CLWE distribution over the sphere. -/
example (S : Set (Fin 1 → EuclideanSpace ℝ (Fin 2) × ℝ)) (hS : MeasurableSet S) :
    plantedSamples 1 1 1 S =
      ∫⁻ w, Measure.pi (fun _ : Fin 1 => clweDistribution w 1 1) S
        ∂(uniformSphere (EuclideanSpace ℝ (Fin 2))) :=
  plantedSamples_apply 1 one_pos 1 hS

/-- The uniform distribution on the sphere gives no mass off the unit sphere. -/
example : uniformSphere (EuclideanSpace ℝ (Fin 2)) (Metric.sphere 0 1)ᶜ = 0 :=
  uniformSphere_compl_sphere

/-- For `β ≤ 0` the density `ρ_β / β` of the noise is read as `0`, so the noise is the zero
measure. -/
theorem noise_eq_zero_of_nonpos {β : ℝ} (hβ : β ≤ 0) : noise β = 0 := by
  unfold noise
  have h : (fun x : ℝ => ENNReal.ofReal (gaussianFunction β 0 x / β)) = 0 := by
    funext x
    rw [Pi.zero_apply, ENNReal.ofReal_eq_zero]
    exact div_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hβ
  rw [h, withDensity_zero]

/-- For `β ≤ 0` the CLWE distribution is the zero measure. -/
example (w : EuclideanSpace ℝ (Fin 2)) {β : ℝ} (hβ : β ≤ 0) (γ : ℝ) :
    clweDistribution w β γ = 0 := by
  simp [clweDistribution, noise_eq_zero_of_nonpos hβ]

/-- For `β ≤ 0` the CLWE density is `0`. -/
example (w : EuclideanSpace ℝ (Fin 2)) {β : ℝ} (hβ : β ≤ 0) (γ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : clweDensity w β γ p = 0 := by
  unfold clweDensity
  have h : ∀ k : ℤ,
      ENNReal.ofReal (gaussianFunction β 0 (p.2 + k - γ * ⟪p.1, w⟫) / β) = 0 := fun k => by
    rw [ENNReal.ofReal_eq_zero]
    exact div_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hβ
  simp [indicator, h]

/-- For `β ≤ 0` the planted distribution of one or more samples is the zero measure. -/
example {β : ℝ} (hβ : β ≤ 0) (m : ℕ) (γ : ℝ) :
    plantedSamples (E := EuclideanSpace ℝ (Fin 2)) (m + 1) β γ = 0 := by
  have hpi : Measure.pi (fun _ : Fin (m + 1) => (0 : Measure (EuclideanSpace ℝ (Fin 2) × ℝ))) =
      0 := by
    rw [← Measure.measure_univ_eq_zero, ← pi_univ, Measure.pi_pi]
    simp
  simp [plantedSamples, noise_eq_zero_of_nonpos hβ, hpi]

/-- On the zero space the unit sphere is empty and the uniform distribution on it is the zero
measure. -/
example : uniformSphere (EuclideanSpace ℝ (Fin 0)) = 0 := by
  have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun a b => by ext i; exact i.elim0⟩
  have h : (volume : Measure (EuclideanSpace ℝ (Fin 0))).toSphere = 0 := by
    rw [Measure.toSphere_eq_zero_iff]
    infer_instance
  simp [uniformSphere, h]

/-- For `β > 0` the noise is Mathlib's Gaussian `gaussianReal 0 (β² / (2π))` of mean `0` and
variance `β² / (2π)`. -/
example {β : ℝ} (hβ : 0 < β) :
    noise β = ProbabilityTheory.gaussianReal 0 (β ^ 2 / (2 * Real.pi)).toNNReal := by
  have hpos : 0 < β ^ 2 / (2 * Real.pi) := by positivity
  have hv : (β ^ 2 / (2 * Real.pi)).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact hpos
  rw [noise, ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv,
    ProbabilityTheory.gaussianPDF_def]
  congr 1
  funext x
  congr 1
  rw [ProbabilityTheory.gaussianPDFReal, Real.coe_toNNReal _ hpos.le]
  simp only [gaussianFunction, sub_zero, Real.norm_eq_abs, sq_abs]
  have hs : Real.sqrt (2 * Real.pi * (β ^ 2 / (2 * Real.pi))) = β := by
    rw [show 2 * Real.pi * (β ^ 2 / (2 * Real.pi)) = β ^ 2 by field_simp]
    exact Real.sqrt_sq hβ.le
  rw [hs, div_eq_inv_mul]
  congr 2
  field_simp

/-- The Gaussian `D_E` is the image of Mathlib's standard Gaussian `stdGaussian E` under
`y ↦ y / √(2π)`. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : gaussian E =
    (ProbabilityTheory.stdGaussian E).map
      fun y => (Real.sqrt (2 * Real.pi))⁻¹ • y := by
  have : IsProbabilityMeasure ((ProbabilityTheory.stdGaussian E).map
      fun y => (Real.sqrt (2 * Real.pi))⁻¹ • y) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hmeas : Measurable fun y : E =>
      ENNReal.ofReal (gaussianFunction 1 0 y) := by
    unfold gaussianFunction
    fun_prop
  rw [charFun_map_smul, ProbabilityTheory.charFun_stdGaussian, charFun_apply, gaussian,
    integral_withDensity_eq_integral_toReal_smul hmeas (by simp)]
  have hint : ∀ y : E,
      (ENNReal.ofReal (gaussianFunction 1 0 y)).toReal • Complex.exp (⟪y, t⟫ * Complex.I) =
        Complex.exp (-(Real.pi : ℂ) * ‖y‖ ^ 2 + Complex.I * ⟪t, y⟫) := by
    intro y
    rw [gaussianFunction, ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul,
      Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm, sub_zero]
    congr 1
    push_cast
    ring
  simp_rw [hint]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by simpa using Real.pi_pos)]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [div_self hpi, Complex.one_cpow, one_mul]
  congr 1
  have hr : ‖(Real.sqrt (2 * Real.pi))⁻¹ • t‖ ^ 2 = ‖t‖ ^ 2 / (2 * Real.pi) := by
    rw [norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by positivity)]
    ring
  have hr' : ((‖(Real.sqrt (2 * Real.pi))⁻¹ • t‖ : ℝ) : ℂ) ^ 2 =
      ((‖t‖ ^ 2 / (2 * Real.pi) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, hr]
  rw [Complex.I_sq, hr']
  push_cast
  field_simp
  ring

end CSLibExtTest.MachineLearning.ContinuousLWE
