/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.PlanarDiffusionCoalescence
public import MathlibExt.Probability.Distributions.GaussianShift
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Tests for the pairwise coalescence intensity under planar diffusion

The hypotheses of `pairwise_coalescence_planar_diffusion` hold for two lineages built from a pair
of independent standard Gaussian vectors `Z₁, Z₂` in the plane, `X t = x₀ + σ √t Z₁` and
`Y t = y₀ + σ √t Z₂`. Normalised indicators of discs are local kernels of mass `1`, and the
theorem then gives `P(‖X t - Y t‖ ≤ ε) / (π ε²) → p(0, t)` as `ε → 0⁺`. The intensity is also
evaluated at two points.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Metric

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.PlanarDiffusionCoalescence

open Domains.Biology.PopulationGenetics.Coalescent.PlanarDiffusionCoalescence

/-! ### Values of the intensity -/

-- Samples at distance `0`, `σ = 1`, `D_e ≡ 1`, `t = 1`: `ψ(1) = 1 / (8π)`.
example : planarCoalescenceIntensity 1 0 (fun _ => 1) 1 = (8 * Real.pi)⁻¹ := by
  norm_num [planarCoalescenceIntensity]
  ring

-- Samples at distance `2`, `σ = 1`, `D_e ≡ 1`, `t = 1`: `ψ(1) = e⁻¹ / (8π)`.
example : planarCoalescenceIntensity 1 2 (fun _ => 1) 1 = (8 * Real.pi)⁻¹ * Real.exp (-1) := by
  norm_num [planarCoalescenceIntensity]
  ring

/-! ### Two independent diffusing lineages -/

/-- The position after `t` generations of a lineage started at `x₀`, driven by `z`:
`x₀ + σ √t z`. -/
noncomputable def lineage (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x₀ + (σ * √t) • z

theorem hasLaw_lineage (σ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    HasLaw (lineage σ x₀ t) (multivariateGaussian x₀ ((σ ^ 2 * t) • 1))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  refine ⟨by unfold lineage; fun_prop, ?_⟩
  rw [show lineage σ x₀ t = fun z => x₀ + (σ * √t) • z from rfl, stdGaussian_map_const_add_smul,
    mul_pow, Real.sq_sqrt ht.le]

/-- The two lineages, driven by the two coordinates of a pair of independent standard Gaussian
vectors, satisfy the law and independence hypotheses of `pairwise_coalescence_planar_diffusion`
(its remaining hypothesis, `0 < σ`, is supplied where it is applied). -/
theorem hypotheses_lineage {σ : ℝ} (x₀ y₀ : EuclideanSpace ℝ (Fin 2)) :
    let P := (stdGaussian (EuclideanSpace ℝ (Fin 2))).prod (stdGaussian (EuclideanSpace ℝ (Fin 2)))
    (∀ t, 0 < t → HasLaw (fun ω => lineage σ x₀ t ω.1) (multivariateGaussian x₀ ((σ ^ 2 * t) • 1))
      P) ∧
    (∀ t, 0 < t → HasLaw (fun ω => lineage σ y₀ t ω.2) (multivariateGaussian y₀ ((σ ^ 2 * t) • 1))
      P) ∧
    ∀ t, 0 < t → IndepFun (fun ω => lineage σ x₀ t ω.1) (fun ω => lineage σ y₀ t ω.2) P := by
  refine ⟨fun t ht => (hasLaw_lineage σ x₀ ht).comp ⟨by fun_prop, measurePreserving_fst.map_eq⟩,
    fun t ht => (hasLaw_lineage σ y₀ ht).comp ⟨by fun_prop, measurePreserving_snd.map_eq⟩,
    fun t _ => indepFun_prod (by unfold lineage; fun_prop) (by unfold lineage; fun_prop)⟩

/-! ### Discs as local kernels -/

/-- The indicator of the closed disc of radius `ε` about the origin, divided by its area. -/
noncomputable def discKernel (ε : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.pi * ε ^ 2)⁻¹ * (closedBall (0 : EuclideanSpace ℝ (Fin 2)) ε).indicator 1 z

theorem integrable_discKernel (ε : ℝ) : Integrable (discKernel ε) :=
  ((integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const measure_closedBall_lt_top.ne)).const_mul _

theorem integral_discKernel {ε : ℝ} (hε : 0 < ε) : ∫ z, discKernel ε z = 1 := by
  simp only [discKernel]
  rw [integral_const_mul, integral_indicator_one measurableSet_closedBall, measureReal_def,
    EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hε.le, ENNReal.toReal_ofReal Real.pi_pos.le]
  field_simp

/-- For the two lineages above, `P(‖X t - Y t‖ ≤ ε) / (π ε²)` tends to the density
`p(0, t) = exp (-r² / (4 σ² t)) / (4π σ² t)` of `X t - Y t` at the origin as `ε → 0⁺`. -/
example {σ : ℝ} (hσ : 0 < σ) (x₀ y₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε => (Real.pi * ε ^ 2)⁻¹ *
        ((stdGaussian (EuclideanSpace ℝ (Fin 2))).prod (stdGaussian (EuclideanSpace ℝ (Fin 2)))).real
          {ω | ‖lineage σ x₀ t ω.1 - lineage σ y₀ t ω.2‖ ≤ ε}) (𝓝[>] 0)
      (𝓝 ((4 * Real.pi * σ ^ 2 * t)⁻¹ * Real.exp (-dist x₀ y₀ ^ 2 / (4 * σ ^ 2 * t)))) := by
  obtain ⟨hX, hY, hXY⟩ := hypotheses_lineage (σ := σ) x₀ y₀
  have h := ((pairwise_coalescence_planar_diffusion hσ hX hY hXY).1 t ht).2.2.1 1 discKernel
    (fun ε _ => integrable_discKernel ε)
    (fun ε hε z => mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) z))
    (fun ε _ z hz => by
      rw [discKernel, indicator_of_notMem (by simpa using hz), mul_zero])
    (fun ε hε => integral_discKernel hε)
  rw [one_mul] at h
  refine h.congr' (Eventually.of_forall fun ε => ?_)
  have hmeas : MeasurableSet {ω : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      ‖lineage σ x₀ t ω.1 - lineage σ y₀ t ω.2‖ ≤ ε} :=
    measurableSet_le (by unfold lineage; fun_prop) measurable_const
  simp only [discKernel]
  rw [integral_const_mul, ← integral_indicator_one hmeas]
  congr 2
  funext ω
  simp [indicator, mem_closedBall, dist_zero_right]

end DomainsTest.Biology.PopulationGenetics.Coalescent.PlanarDiffusionCoalescence
