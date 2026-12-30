/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FreeProbability.AnalyticRTransform

open Filter MeasureTheory WantedExt.Probability.FreeProbability
open scoped Topology

-- The public representative recovers a right inverse after restoring the pole.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (hc : IsCompact μ.support) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), -resolventTransform μ ((analyticRTransform μ hc).val w + w⁻¹) = w := by
  obtain ⟨_, δ, _, K, -, hδ, -, -, -, -, -, -, hi, -, -, heq⟩ :=
    (analyticRTransform μ hc).property.2
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ), self_mem_nhdsWithin]
    with w hw hw₀
  rw [heq ⟨hw, hw₀⟩, sub_add_cancel]
  exact hi.2 ⟨hw, hw₀⟩

private lemma compact_dirac_support (a : ℝ) : IsCompact (Measure.dirac a).support := by
  refine (isCompact_singleton (x := a)).of_isClosed_subset Measure.isClosed_support ?_
  exact Measure.support_subset_of_isClosed isClosed_singleton (by simp [ae_dirac_eq])

-- A point mass has constant R-transform, including at the removable singularity.
example (a : ℝ) :
    (analyticRTransform (Measure.dirac a) (compact_dirac_support a)).val =ᶠ[𝓝 0]
      fun _ => (a : ℂ) := by
  let R := analyticRTransform (Measure.dirac a) (compact_dirac_support a)
  obtain ⟨_, δ, _, K, -, hδ, -, -, -, -, -, -, hi, -, ha, heq⟩ := R.property.2
  have hp : R.val =ᶠ[𝓝[≠] 0] fun _ => (a : ℂ) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ), self_mem_nhdsWithin]
      with w hw hw₀
    have hinv : -resolventTransform (Measure.dirac a) (K w) = w := hi.2 ⟨hw, hw₀⟩
    rw [resolventTransform_dirac, resolvent, Ring.inverse_eq_inv', ← inv_neg, neg_sub,
      inv_eq_iff_eq_inv] at hinv
    change K w - (a : ℂ) = w⁻¹ at hinv
    refine (heq ⟨hw, hw₀⟩).trans ?_
    change K w - w⁻¹ = (a : ℂ)
    rw [← hinv, sub_sub_cancel]
  have h₀ : R.val 0 = (a : ℂ) := tendsto_nhds_unique_of_eventuallyEq
    ((ha 0 (Metric.mem_ball_self hδ)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    tendsto_const_nhds hp
  filter_upwards [eventually_nhdsWithin_iff.mp hp] with w hw
  by_cases hw₀ : w = 0
  · subst w; exact h₀
  exact hw hw₀
