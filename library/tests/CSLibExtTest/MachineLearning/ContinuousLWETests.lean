/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.ContinuousLWE
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import MathlibExt.MeasureTheory.Measure.Lebesgue.SolidAngle
import all MathlibExt.Probability.FiniteKernelLearner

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
example : IsProbabilityMeasure (noise 1) := inferInstance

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
  plantedSamples_apply 1 1 1 hS

/-- The uniform distribution on the sphere gives no mass off the unit sphere. -/
example : uniformSphere (EuclideanSpace ℝ (Fin 2)) (Metric.sphere 0 1)ᶜ = 0 :=
  uniformSphere_compl_sphere

/-- For `β ≤ 0` the CLWE density is `0`. -/
example (w : EuclideanSpace ℝ (Fin 2)) {β : ℝ} (hβ : β ≤ 0) (γ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × ℝ) : clweDensity w β γ p = 0 := by
  unfold clweDensity
  have h : ∀ k : ℤ,
      ENNReal.ofReal (gaussianFunction β 0 (p.2 + k - γ * ⟪p.1, w⟫) / β) = 0 := fun k => by
    rw [ENNReal.ofReal_eq_zero]
    exact div_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hβ
  simp [indicator, h]

/-- On the zero space the unit sphere is empty and the uniform distribution on it is the zero
measure. -/
example : uniformSphere (EuclideanSpace ℝ (Fin 0)) = 0 := by
  have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := ⟨fun a b => by ext i; exact i.elim0⟩
  have h : (volume : Measure (EuclideanSpace ℝ (Fin 0))).toSphere = 0 := by
    rw [Measure.toSphere_eq_zero_iff]
    infer_instance
  simp [uniformSphere, h]

/-- The noise of width `1` has the density `ρ_1`. -/
example : noise 1 = volume.withDensity fun x => ENNReal.ofReal (gaussianFunction 1 0 x / 1) :=
  noise_eq_withDensity one_pos

/-- On `ℝ³` the Gaussian has the density `ρ`. -/
example : gaussian (EuclideanSpace ℝ (Fin 3)) =
    volume.withDensity fun y => ENNReal.ofReal (gaussianFunction 1 0 y) :=
  gaussian_eq_withDensity

/-- The noise of width `0` is the Dirac mass at `0`. -/
example : noise 0 = Measure.dirac 0 := by
  simp [noise]

/-- The widths `β` and `-β` give the same noise. -/
example (β : ℝ) : noise (-β) = noise β := by
  simp [noise]

/-- With width `0` the CLWE label is `γ ⟪y, w⟫ mod 1`: the noiseless CLWE distribution. -/
example (w : EuclideanSpace ℝ (Fin 2)) (γ : ℝ) :
    clweDistribution w 0 γ =
      (gaussian (EuclideanSpace ℝ (Fin 2))).map fun y => (y, Int.fract (γ * ⟪y, w⟫)) := by
  have hmeas : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ =>
      (p.1, Int.fract (γ * ⟪p.1, w⟫ + p.2)) := by
    refine measurable_fst.prodMk (measurable_fract.comp ?_)
    exact ((continuous_const.mul (continuous_fst.inner continuous_const)).add
      continuous_snd).measurable
  have h0 : noise 0 = Measure.dirac 0 := by simp [noise]
  rw [clweDistribution, h0, Measure.prod_dirac, Measure.map_map hmeas (by fun_prop)]
  congr 1
  funext y
  simp

/-- On `ℝ^d`, the uniform distribution on the sphere is `main`'s `sphereLaw d`, pushed from the
unit sphere to the space. -/
example (d : ℕ) : uniformSphere (EuclideanSpace ℝ (Fin d)) =
    (MathlibExt.Probability.FiniteKernelLearner.sphereLaw d).map Subtype.val := by
  rw [MathlibExt.Probability.FiniteKernelLearner.sphereLaw, Measure.map_smul]
  · rfl
  · exact measurable_subtype_coe.aemeasurable

/-- The mass that the uniform distribution on the sphere gives a measurable set is `main`'s
normalized solid angle of the set. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {D : Set E} (hD : MeasurableSet D) :
    (uniformSphere E D).toReal = MathlibExt.solidAngle D := by
  rw [uniformSphere, smul_apply, Measure.map_apply measurable_subtype_coe hD, smul_eq_mul,
    MathlibExt.solidAngle, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
  rfl

end CSLibExtTest.MachineLearning.ContinuousLWE
