/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.ExcessReturnExamples

/-! # Checks for threshold excesses and return levels -/

open Filter MeasureTheory ProbabilityTheory Set
open MathlibExt.Probability.ThresholdExcess
open WantedExt.Probability WantedExt.Probability.GeneralizedPareto

variable (F : StieltjesFunction ℝ) (hF : IsDistributionFunction F)

-- The CDF equations are exactly those of the existing GEV construction.
example (μ σ ξ : ℝ) (hσ : 0 < σ) :
    ∃ H, IsDistributionFunction H ∧ IsGEV H μ σ ξ :=
  GeneralizedExtremeValue.generalizedExtremeValueDistribution μ σ ξ hσ

-- Strict conditioning excludes the threshold itself, even at a jump.
example (u : {u : ℝ // F u < 1}) : (excessAndReturn F hF).val u 0 = 0 := by
  simp [(excessAndReturn F hF).property.1 u 0 |>.2]

-- The exact rate-one excess law is the scale-one, shape-zero Pareto law.
example (u y : ℝ) (hu : 0 ≤ u) (hy : 0 ≤ y) :
    (cond (expMeasure 1) (Ioi u) {x : ℝ | x - u ≤ y}).toReal =
      (generalizedParetoDistributionFunction 0 1 one_pos).val y := by
  have hμ : IsDistributionFunction (cdf (expMeasure 1)) :=
    ⟨tendsto_cdf_atBot _, tendsto_cdf_atTop _⟩
  obtain ⟨_, _, _, ⟨he, _⟩, _⟩ := (excessAndReturn _ hμ).property
  rw [he u y hu hy, (generalizedParetoDistributionFunction 0 1 one_pos).property.2.2.2.1 y hy rfl,
    div_one]

-- Two independent blocks give a three-quarter chance of exceeding the median at least once.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (hc : Continuous (cdf μ))
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Fin 2 → Ω → ℝ)
    (hi : iIndepFun X P) (hl : ∀ i, HasLaw (X i) μ P) :
    P.real {ω | ∃ i, cdfQuantile μ (1 / 2) < X i ω} = 3 / 4 := by
  have hμ : IsDistributionFunction (cdf μ) := ⟨tendsto_cdf_atBot _, tendsto_cdf_atTop _⟩
  obtain ⟨_, _, _, _, _, ret, _⟩ := (excessAndReturn (cdf μ) hμ).property
  have h := (ret μ 2 (by norm_num) hc).2.2 Ω P 2 X hi hl
  norm_num at h ⊢
  exact h

-- For shape -1 the Pareto cutoff is the scale itself, not an excluded boundary.
example (H : StieltjesFunction ℝ) (hH : IsDistributionFunction H)
    (hn : ∀ c : ℝ, H ≠ cdf (Measure.dirac c)) (hg : IsGEV H 0 1 (-1))
    (hd : F ∈ (maximumDomainOfAttraction H hH hn).val) :
    ∃ β : {u : ℝ // F u < 1} → ℝ, (∀ u, 0 < β u) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ u in atTop, |(excessAndReturn F hF).val u (β u) - 1| < ε := by
  obtain ⟨_, _, _, _, _, _, limit⟩ := (excessAndReturn F hF).property
  obtain ⟨β, hp, hu⟩ := limit H hH hn 0 1 (-1) one_pos hg hd
  refine ⟨β, hp, fun ε hε => ?_⟩
  filter_upwards [hu ε hε] with u h
  have he := (generalizedParetoDistributionFunction (-1) (β u) (hp u)).property.2.2.2.2.2
  simpa only [he (β u) (by norm_num) (by simp)] using h (β u) (hp u).le
