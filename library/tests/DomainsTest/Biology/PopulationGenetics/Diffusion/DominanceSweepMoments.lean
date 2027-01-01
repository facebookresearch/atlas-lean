/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepMoments

/-! Tests of the sweep moments at the recessive and dominant endpoints. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweepMoments

variable {α : ℝ} {Ω : Type} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℝ≥0 → Ω → ℝ}

-- Reconstruct the raw second moment, not just the centered one.
theorem recessive_second_moment (hα : 0 < α)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 0) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) :
    ∫ ω, (fixationTime X ω : ℝ) ^ 2 ∂μ = sweepTimeVariance α 0 + sweepMeanTime α 0 ^ 2 := by
  obtain ⟨h2, hm, hv⟩ := fixationTime_moments α 0 hα ⟨le_rfl, zero_le_one⟩ Ω ℱ μ X hX hX0
  rw [variance_eq_sub h2, hm] at hv
  simp only [Pi.pow_apply] at hv
  exact sub_eq_iff_eq_add.mp hv

-- At full dominance both Green integrals enter the deviation bound.
theorem dominant_deviation_bound (hα : 0 < α)
    (hX : IsWrightFisherDriftSolution (conditionedSweepDrift α 1) ℱ μ X)
    (hX0 : ∀ᵐ ω ∂μ, X 0 ω = 0) {c : ℝ} (hc : 0 < c) :
    μ {ω | c ≤ |(fixationTime X ω : ℝ) - sweepMeanTime α 1|} ≤
      ENNReal.ofReal (sweepTimeVariance α 1 / c ^ 2) := by
  obtain ⟨h2, hm, hv⟩ := fixationTime_moments α 1 hα ⟨zero_le_one, le_rfl⟩ Ω ℱ μ X hX hX0
  rw [← hm, ← hv]
  exact meas_ge_le_variance_div_sq h2 hc

end DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweepMoments
