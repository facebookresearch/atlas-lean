/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Diffusion.DominanceSweepLineageBeneficialProbRecessive

/-! Tests for `lineageBeneficialProb_recessive`. The rate hypothesis `ρ_α / √α → κ` is checked
for the explicit families `ρ_α = 2 √α + 1` and `ρ_α = 2 √α`, so the theorem applies to them with
`κ = 2`. Two consequences follow: rate families with the same limit `κ` give asymptotically
equivalent single-lineage probabilities, so the limit depends only on `κ`; and since
`E[e^{-κ √α T*}]` lies in `[0, 1]`, the single-lineage probability and `E[e^{-κ √α T*}]` differ
by `o(1)`. -/

@[expose] public section

open MeasureTheory Filter Real Asymptotics
open scoped Topology NNReal

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweepLineageBeneficialProbRecessive

open Domains.Biology.PopulationGenetics.Diffusion.DominanceSweep
open WantedExt.Biology.PopulationGenetics.Diffusion.DominanceSweepWanted

/-- The rates `ρ_α = 2 √α + 1` satisfy `ρ_α / √α → 2`. -/
private theorem tendsto_rate_add_one :
    Tendsto (fun α : ℝ => (2 * √α + 1) / √α) atTop (𝓝 2) := by
  have h : Tendsto (fun α : ℝ => 2 + 1 / √α) atTop (𝓝 2) := by
    have h1 : Tendsto (fun α : ℝ => (1 : ℝ) / √α) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add h1
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with α hα
  have : 0 < √α := sqrt_pos.2 hα
  field_simp

/-- The rates `ρ_α = 2 √α` satisfy `ρ_α / √α → 2`. -/
private theorem tendsto_rate :
    Tendsto (fun α : ℝ => 2 * √α / √α) atTop (𝓝 2) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with α hα
  have : 0 < √α := sqrt_pos.2 hα
  field_simp

/-- With `κ = 2` and `ρ_α = 2 √α + 1`, the mean single-lineage probability is asymptotically
equivalent to `E[e^{-2 √α T*}]`. -/
example (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω)
    (hμ : ∀ α, IsProbabilityMeasure (μ α)) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α 0) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    (fun α => ∫ ω, lineageBeneficialProb (2 * √α + 1) (fixationTime (X α) ω)
        (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω) ∂μ α) ~[atTop]
      fun α => ∫ ω, exp (-(2 * (√α * fixationTime (X α) ω))) ∂μ α :=
  lineageBeneficialProb_recessive 2 two_pos (fun α => 2 * √α + 1) tendsto_rate_add_one Ω ℱ μ hμ
    X hX hX0

/-- The limit depends on the recombination rates only through `κ`: the rates `2 √α + 1` and
`2 √α` give asymptotically equivalent mean single-lineage probabilities. -/
example (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω)
    (hμ : ∀ α, IsProbabilityMeasure (μ α)) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α 0) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    (fun α => ∫ ω, lineageBeneficialProb (2 * √α + 1) (fixationTime (X α) ω)
        (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω) ∂μ α) ~[atTop]
      fun α => ∫ ω, lineageBeneficialProb (2 * √α) (fixationTime (X α) ω)
        (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω) ∂μ α :=
  (lineageBeneficialProb_recessive 2 two_pos (fun α => 2 * √α + 1) tendsto_rate_add_one Ω ℱ μ
    hμ X hX hX0).trans
    (lineageBeneficialProb_recessive 2 two_pos (fun α => 2 * √α) tendsto_rate Ω ℱ μ hμ X hX
      hX0).symm

/-- Since `E[e^{-κ √α T*}] ∈ [0, 1]`, the mean single-lineage probability and
`E[e^{-κ √α T*}]` differ by `o(1)`. -/
example (κ : ℝ) (hκ : 0 < κ) (ρ : ℝ → ℝ) (hρ : Tendsto (fun α => ρ α / √α) atTop (𝓝 κ))
    (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : ℝ → Filtration ℝ≥0 mΩ) (μ : ℝ → Measure Ω)
    (hμ : ∀ α, IsProbabilityMeasure (μ α)) (X : ℝ → ℝ≥0 → Ω → ℝ)
    (hX : ∀ α, 0 < α → IsWrightFisherDriftSolution (conditionedSweepDrift α 0) (ℱ α) (μ α) (X α))
    (hX0 : ∀ α, 0 < α → ∀ᵐ ω ∂μ α, X α 0 ω = 0) :
    Tendsto (fun α => (∫ ω, lineageBeneficialProb (ρ α) (fixationTime (X α) ω)
        (fun t => X α (Real.toNNReal t) ω) (fixationTime (X α) ω) ∂μ α) -
      ∫ ω, exp (-(κ * (√α * fixationTime (X α) ω))) ∂μ α) atTop (𝓝 0) := by
  have h := lineageBeneficialProb_recessive κ hκ ρ hρ Ω ℱ μ hμ X hX hX0
  have hb : (fun α => ∫ ω, exp (-(κ * (√α * fixationTime (X α) ω))) ∂μ α) =O[atTop]
      fun _ => (1 : ℝ) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun α => ?_)
    have := hμ α
    rw [norm_one, one_mul]
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun ω => ?_)).trans
      (by simp)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact (exp_le_exp.2 (neg_nonpos.2 (by positivity))).trans_eq exp_zero
  exact (isLittleO_one_iff ℝ).1 (h.isLittleO.trans_isBigO hb)

end DomainsTest.Biology.PopulationGenetics.Diffusion.DominanceSweepLineageBeneficialProbRecessive
