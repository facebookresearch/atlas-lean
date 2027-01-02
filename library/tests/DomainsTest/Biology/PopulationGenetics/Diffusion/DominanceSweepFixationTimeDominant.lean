/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepFixationTimeDominant

/-! # Tests for the dominant sweep fixation-time asymptotics

The centered mean has normalized limit one, and the variance multiplied by the selection
coefficient has a strictly positive limit.
-/

open Asymptotics Filter MeasureTheory ProbabilityTheory Real
open scoped NNReal Topology

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweepFixationTimeDominant

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

variable (Ω : Type) [mΩ : MeasurableSpace Ω]
  (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω) (hμ : ∀ α, IsProbabilityMeasure (μ α))
  (X : ℝ → ℝ≥0 → Ω → ℝ)
  (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α 1) (ℱ α) (μ α) (X α))
  (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0)

/-- The centered mean divided by its logarithmic correction tends to one. -/
example : Tendsto (fun α =>
    ((∫ ω, (fixationTime (X α) ω : ℝ) ∂μ α) - π ^ ((3 : ℝ) / 2) / (2 * √α)) /
      (3 * log α / (2 * α))) atTop (𝓝 1) := by
  have hnz : ∀ᶠ α in atTop, 3 * log α / (2 * α) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    exact (div_pos (mul_pos (by norm_num) (log_pos hα))
      (mul_pos two_pos (zero_lt_one.trans hα))).ne'
  exact (isEquivalent_iff_tendsto_one hnz).mp (fixationTime_dominant Ω ℱ μ hμ X hX hX0).1

/-- The scaled variance converges to a strictly positive real number. -/
example : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun α => α * variance (fun ω => (fixationTime (X α) ω : ℝ)) (μ α))
      atTop (𝓝 c) := by
  obtain ⟨c, hc, hv⟩ := (fixationTime_dominant Ω ℱ μ hμ X hX hX0).2
  refine ⟨c, hc, ?_⟩
  have he := (IsEquivalent.refl (l := atTop) (u := fun α : ℝ => α)).mul hv
  apply (he.congr_right ?_).tendsto_const
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  change α * (c / α) = c
  field_simp

end DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweepFixationTimeDominant
