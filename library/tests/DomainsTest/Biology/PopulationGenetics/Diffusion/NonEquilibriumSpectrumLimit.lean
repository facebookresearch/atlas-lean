/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrumLimit

/-!
# Tests for the limit theorem for the non-equilibrium allele frequency spectrum

The three parts of the theorem in cases where the limit has a simple form. Two test functions do
not vanish at `1`: `f(y) = y` for neutral evolution, and the indicator function of `{1}`, which
counts the fixed mutations. Then `f(y) = y (1 - y)` for every selection coefficient, and the
neutral spectrum at frequency `1 / 2`.
-/

open MeasureTheory Filter Set
open scoped NNReal Topology unitInterval

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrumLimit

open Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum
open MathlibExt.Biology.PopulationGenetics.Diffusion

private theorem isSpectrumTest_id : IsSpectrumTest fun y => y := by
  refine ⟨measurable_id, ⟨1, fun y hy => ?_⟩, rfl, ?_⟩
  · rw [abs_of_nonneg hy.1]
    exact hy.2
  · exact (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).congr_fun
      (fun y hy => (div_self hy.1.ne').symm) measurableSet_Ioc

private theorem isSpectrumTest_mul_one_sub : IsSpectrumTest fun y => y * (1 - y) := by
  refine ⟨by fun_prop, ⟨1, fun y hy => ?_⟩, by simp, ?_⟩
  · rw [abs_le]
    constructor <;> nlinarith [hy.1, hy.2]
  · exact ((by fun_prop : Continuous fun y : ℝ => 1 - y).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self).congr_fun (fun y hy => (mul_div_cancel_left₀ (1 - y) hy.1.ne').symm)
        measurableSet_Ioc

private theorem isSpectrumTest_indicator_one : IsSpectrumTest (indicator {1} fun _ => 1) := by
  refine ⟨measurable_const.indicator (measurableSet_singleton 1), ⟨1, fun y _ => ?_⟩, by simp, ?_⟩
  · by_cases h : y = 1 <;> simp [h]
  · refine integrableOn_zero.congr_fun_ae ?_
    filter_upwards [(Measure.ae_ne volume (1 : ℝ)).filter_mono ae_restrict_le] with y hy
    simp [hy]

-- Without selection, the mean of the sum of all derived frequencies tends to `ν t`. The integral
-- vanishes, and the whole limit comes from the term for `f 1 = 1`.
example (ν t : ℝ≥0) (ξ : ∀ M : ℕ, WrightFisherStart 0 (1 / M))
    (η : ∀ x : I, WrightFisherStart 0 x) :
    Tendsto (fun M : ℕ => expectedField M ν t (ξ M).μ (ξ M).X fun y => y) atTop
      (𝓝 (ν * t)) := by
  simpa [kimuraFixation_neutral, kimuraSlope] using
    (tendsto_expectedField_and_tendsto_spectrum ν ξ η).1 t _ isSpectrumTest_id

-- The mean number of mutations fixed by time `t` tends to the two terms with `f 1`, for `f 1 = 1`.
example {γ : ℝ} (ν t : ℝ≥0) (ξ : ∀ M : ℕ, WrightFisherStart γ (1 / M))
    (η : ∀ x : I, WrightFisherStart γ x) :
    Tendsto (fun M : ℕ => expectedField M ν t (ξ M).μ (ξ M).X (indicator {1} fun _ => 1)) atTop
      (𝓝 (ν * kimuraSlope γ * (t - ∫ y : I, kimuraFixation γ y *
        conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t * afsKernel γ y))) := by
  convert (tendsto_expectedField_and_tendsto_spectrum ν ξ η).1 t _ isSpectrumTest_indicator_one
    using 2
  have h : ∀ᵐ y : I, (indicator {1} (fun _ => 1) (y : ℝ) -
      indicator {1} (fun _ => 1) (1 : ℝ) * kimuraFixation γ y) *
        conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t * afsKernel γ y =
      -(kimuraFixation γ y * conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t * afsKernel γ y) := by
    filter_upwards [Measure.ae_ne volume (1 : I)] with y hy
    simp [show (y : ℝ) ≠ 1 from fun h => hy (Subtype.ext h)]
  rw [integral_congr_ae h, integral_neg]
  simp
  ring

-- For every selection coefficient, the mean of the sum of `y (1 - y)` tends to twice `ν` times the
-- mean probability of fixation by time `t`, from a uniform starting point.
example {γ : ℝ} (ν t : ℝ≥0) (ξ : ∀ M : ℕ, WrightFisherStart γ (1 / M))
    (η : ∀ x : I, WrightFisherStart γ x) :
    Tendsto (fun M : ℕ => expectedField M ν t (ξ M).μ (ξ M).X fun y => y * (1 - y)) atTop
      (𝓝 (ν * ∫ y : I, 2 * (η (σ y)).μ.real {ω | hittingAfter (η (σ y)).X {1} 0 ω ≤ t})) := by
  obtain ⟨h, h'⟩ := (tendsto_expectedField_and_tendsto_spectrum ν ξ η).2.1 t _
    isSpectrumTest_mul_one_sub (by simp)
  rw [h'] at h
  convert h using 3
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : I), Measure.ae_ne volume (1 : I)] with y h₀ h₁
  have h₀' : (y : ℝ) ≠ 0 := fun h => h₀ (Subtype.ext h)
  have h₁' : 1 - (y : ℝ) ≠ 0 := sub_ne_zero.2 fun h => h₁ (Subtype.ext h.symm)
  rw [afsKernel_zero]
  field_simp

-- Without selection, the spectrum at frequency `1 / 2` increases to the stationary value `4 ν`.
example (ν : ℝ≥0) (ξ : ∀ M : ℕ, WrightFisherStart 0 (1 / M))
    (η : ∀ x : I, WrightFisherStart 0 x) (y : I) (hy : (y : ℝ) = 1 / 2) :
    Monotone (fun t : ℝ≥0 => ν * conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t * 4) ∧
      Tendsto (fun t : ℝ≥0 => ν * conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t * 4) atTop
        (𝓝 (ν * 4)) := by
  have h := (tendsto_expectedField_and_tendsto_spectrum ν ξ η).2.2 y (by rw [hy]; norm_num)
  have h4 : afsKernel 0 (y : ℝ) = 4 := by rw [afsKernel_zero, hy]; norm_num
  simpa [kimuraSlope, h4] using And.intro h.1 h.2.1

end DomainsTest.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrumLimit
