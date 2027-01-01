/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepFixationTimeVarianceIncomplete

/-! # Tests for the variance of the length of an incompletely dominant sweep -/

open MeasureTheory Filter Set Real Asymptotics ProbabilityTheory
open scoped NNReal Topology
open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

/-- The co-dominant sweep `h = 1 / 2`: the variance is `~ 4 (c' + c'') / α²`. -/
example : ∃ c' c'' : ℝ, 0 < c' ∧ 0 < c'' ∧
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω),
      (∀ α, IsProbabilityMeasure (μ α)) → ∀ X : ℝ → ℝ≥0 → Ω → ℝ,
      (∀ α, 0 < α →
        IsWrightFisherDriftSolution (conditionedSweepDrift α (1 / 2)) (ℱ α) (μ α) (X α)) →
      (∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) →
      (fun α => variance (fun ω => (fixationTime (X α) ω : ℝ)) (μ α)) ~[atTop]
        fun α => 4 * (c' + c'') / α ^ 2 := by
  obtain ⟨c', c'', hc', hc'', H⟩ := fixationTime_variance_incomplete
  refine ⟨c', c'', hc', hc'', ?_⟩
  intro Ω mΩ ℱ μ hμ X hX hX0
  refine (H (1 / 2) ⟨by norm_num, by norm_num⟩ Ω ℱ μ hμ X hX hX0).congr_right ?_
  filter_upwards with α
  ring

/-- For `h = 1 / 4` the variance of the sweep length tends to `0` as `α → ∞`. -/
example (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω)
    (hμ : ∀ α, IsProbabilityMeasure (μ α)) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α →
      IsWrightFisherDriftSolution (conditionedSweepDrift α (1 / 4)) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    Tendsto (fun α => variance (fun ω => (fixationTime (X α) ω : ℝ)) (μ α)) atTop (𝓝 0) := by
  obtain ⟨c', c'', -, -, H⟩ := fixationTime_variance_incomplete
  refine (H (1 / 4) ⟨by norm_num, by norm_num⟩ Ω ℱ μ hμ X hX hX0).symm.tendsto_nhds ?_
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)

/-- For every `h ∈ (0, 1)`, `α² V[T*_α]` tends to the positive constant
`c' / h² + c'' / (1 - h)²`, which is unbounded at both `h → 0` and `h → 1`. -/
example : ∃ c' c'' : ℝ, 0 < c' ∧ 0 < c'' ∧ ∀ h ∈ Ioo (0 : ℝ) 1,
    0 < c' / h ^ 2 + c'' / (1 - h) ^ 2 ∧
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω),
      (∀ α, IsProbabilityMeasure (μ α)) → ∀ X : ℝ → ℝ≥0 → Ω → ℝ,
      (∀ α, 0 < α →
        IsWrightFisherDriftSolution (conditionedSweepDrift α h) (ℱ α) (μ α) (X α)) →
      (∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) →
      Tendsto (fun α => α ^ 2 * variance (fun ω => (fixationTime (X α) ω : ℝ)) (μ α)) atTop
        (𝓝 (c' / h ^ 2 + c'' / (1 - h) ^ 2)) := by
  obtain ⟨c', c'', hc', hc'', H⟩ := fixationTime_variance_incomplete
  refine ⟨c', c'', hc', hc'', fun h hh => ⟨?_, ?_⟩⟩
  · have := hh.1
    have := sub_pos.2 hh.2
    positivity
  intro Ω mΩ ℱ μ hμ X hX hX0
  have key := (IsEquivalent.refl (u := fun α : ℝ => α ^ 2) (l := atTop)).mul
    (H h hh Ω ℱ μ hμ X hX hX0)
  refine key.symm.tendsto_nhds (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with α hα
  simp only [Pi.mul_apply]
  field_simp
