/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepTendstoSqrtMulFixationTime
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for convergence of the rescaled recessive sweep duration

The limit applies to an oscillatory test function and to the Laplace transform at rate two.
-/

@[expose] public section

open Filter MeasureTheory Real
open scoped ENNReal NNReal Topology

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweepTendstoSqrtMulFixationTime

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

variable {Ω Ω' : Type} [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
  {ℱ : ℝ → Filtration ℝ≥0 mΩ} {μ : ℝ → Measure Ω} (hμ : ∀ α, IsProbabilityMeasure (μ α))
  {X : ℝ → ℝ≥0 → Ω → ℝ}
  (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α 0) (ℱ α) (μ α) (X α))
  (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0)
  {𝒢 : Filtration ℝ≥0 mΩ'} {ν : Measure Ω'} [IsProbabilityMeasure ν] {Y : ℝ≥0 → Ω' → ℝ≥0∞}
  (hY : IsExplodingSolution 𝒢 ν Y) (hY0 : ∀ᵐ ω ∂ν, Y 0 ω = 0)

example :
    Tendsto (fun α => ∫ ω, cos (√α * fixationTime (X α) ω) ∂μ α) atTop
      (𝓝 (∫ ω, cos (explosionTime Y ω) ∂ν)) :=
  tendsto_sqrt_mul_fixationTime Ω ℱ μ hμ X hX hX0 Ω' 𝒢 ν Y hY hY0 cos
    continuous_cos ⟨1, abs_cos_le_one⟩

example :
    Tendsto (fun α => ∫ ω, exp (-(2 * (√α * fixationTime (X α) ω))) ∂μ α) atTop
      (𝓝 (∫ ω, exp (-(2 * explosionTime Y ω)) ∂ν)) := by
  let g (t : ℝ) := exp (-(2 * |t|))
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgb : ∃ C : ℝ, ∀ t, |g t| ≤ C := by
    refine ⟨1, fun t => ?_⟩
    dsimp [g]
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg zero_le_two (abs_nonneg _)))
  have h := tendsto_sqrt_mul_fixationTime Ω ℱ μ hμ X hX hX0 Ω' 𝒢 ν Y hY hY0 g hg hgb
  simpa only [g, abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (NNReal.coe_nonneg _)),
    abs_of_nonneg (NNReal.coe_nonneg _)] using h

end DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweepTendstoSqrtMulFixationTime
