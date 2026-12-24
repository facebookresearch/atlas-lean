/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrumTendstoExpectedField
import Domains.Biology.PopulationGenetics.Diffusion.NeutralMartingaleProblem.Markov

/-!
# Tests for the non-equilibrium allele frequency spectrum

Test the pairing with `y (1 - y)²` at positive time and mutation rate, using the neutral
realization and arbitrary families with a positive selection coefficient.
-/

open MeasureTheory Filter Set
open scoped NNReal unitInterval Topology

namespace DomainsTest.Biology.PopulationGenetics.Diffusion
namespace NonEquilibriumSpectrumTendstoExpectedField

open Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum
open MathlibExt.Biology.PopulationGenetics.Diffusion
open MathlibExt.Biology.PopulationGenetics.Diffusion.NeutralMartingaleProblem
open MathlibExt.Biology.PopulationGenetics.Diffusion.NeutralWrightFisherRaw
open WantedExt.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrumWanted

private def frequencyWeight (y : ℝ) : ℝ := y * (1 - y) ^ 2

private theorem isSpectrumTest_frequencyWeight : IsSpectrumTest frequencyWeight := by
  refine ⟨by unfold frequencyWeight; fun_prop, ⟨1, ?_⟩, by simp [frequencyWeight], ?_⟩
  · intro y hy
    have hy' := sub_nonneg.mpr hy.2
    unfold frequencyWeight
    rw [abs_of_nonneg (mul_nonneg hy.1 (sq_nonneg _))]
    calc
      y * (1 - y) ^ 2 ≤ 1 * (1 - y) ^ 2 := mul_le_mul_of_nonneg_right hy.2 (sq_nonneg _)
      _ ≤ 1 := by nlinarith [mul_nonneg hy.1 hy']
  · have hc : Continuous (fun y : ℝ => (1 - y) ^ 2) := by fun_prop
    refine ((hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun
      (fun y hy => ?_) measurableSet_Ioc
    exact (mul_div_cancel_left₀ ((1 - y) ^ 2) hy.1.ne').symm

example : ∃ (ξ : ∀ M : ℕ, WrightFisherStart.{0} 0 (1 / M))
    (η : ∀ x : I, WrightFisherStart.{0} 0 x),
    Tendsto (fun M : ℕ => expectedField M 2 1 (ξ M).μ (ξ M).X frequencyWeight) atTop
      (𝓝 (2 * ∫ y : I, frequencyWeight y *
        conditionedFixationCDF (η (σ y)).μ (η (σ y)).X 1 * (2 / (y : ℝ)))) := by
  let η (x : I) : WrightFisherStart 0 x :=
    { Ω := SamplePath
      μ := rawMeasure x
      ℱ := naturalFiltration x
      X := modifiedProcess x
      isSolution := isWrightFisherSolution_zero_modifiedProcess x
      ae_initial := ae_of_all _ (modifiedProcess_zero x) }
  let ξ (M : ℕ) : WrightFisherStart 0 (1 / M) := η ⟨1 / (M : ℝ), by
    refine ⟨by positivity, ?_⟩
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · exact (div_le_one (by exact_mod_cast hM)).mpr (by exact_mod_cast hM)⟩
  refine ⟨ξ, η, ?_⟩
  simpa [kimuraSlope, afsKernel_zero] using
    tendsto_expectedField 2 1 ξ η isSpectrumTest_frequencyWeight (by simp [frequencyWeight])

example (ξ : ∀ M : ℕ, WrightFisherStart 1 (1 / M))
    (η : ∀ x : I, WrightFisherStart 1 x) :
    Tendsto (fun M : ℕ => expectedField M 2 1 (ξ M).μ (ξ M).X frequencyWeight) atTop
      (𝓝 (2 * kimuraSlope 1 * ∫ y : I, frequencyWeight y *
        conditionedFixationCDF (η (σ y)).μ (η (σ y)).X 1 *
        ((1 - Real.exp (-2 * (1 - (y : ℝ)))) / (y * (1 - (y : ℝ)))))) := by
  simpa [afsKernel_of_ne_zero (one_ne_zero : (1 : ℝ) ≠ 0)] using
    tendsto_expectedField 2 1 ξ η isSpectrumTest_frequencyWeight (by simp [frequencyWeight])

end NonEquilibriumSpectrumTendstoExpectedField
end DomainsTest.Biology.PopulationGenetics.Diffusion
