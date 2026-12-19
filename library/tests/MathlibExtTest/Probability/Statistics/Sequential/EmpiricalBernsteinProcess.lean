/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.EmpiricalBernsteinProcess

/-!
# Tests for the empirical-Bernstein supermartingale

The one-step bound holds with $\lambda = 0$ and any $\psi \ge 0$, so the general theorem applies
there and gives the supermartingale $\exp(-\psi V_n)$. The main theorem applies to observations
and forecasts in $[0, 1]$ with $\lambda = 1/2$.
-/

@[expose] public section

open MeasureTheory

/-- With $\lambda = 0$ and $\psi \ge 0$ the one-step bound reads $\exp(-\psi x^2) \le 1$, so
`empiricalBernstein_supermartingale_of_factor` applies. -/
example {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {X P : ℕ → Ω → ℝ} {a b ψ : ℝ} (hψ : 0 ≤ ψ)
    (hX : ∀ i, StronglyMeasurable[ℱ (i + 1)] (X i)) (hP : ∀ i, StronglyMeasurable[ℱ i] (P i))
    (hXb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b) (hPb : ∀ i, ∀ᵐ ω ∂μ, P i ω ∈ Set.Icc a b) :
    Supermartingale
      (fun n ω => Real.exp ((0 : ℝ) * (∑ i ∈ Finset.range n, (X i ω - (μ[X i | ℱ i]) ω))
        - ψ * (∑ i ∈ Finset.range n, (X i ω - P i ω) ^ 2))) ℱ μ :=
  MathlibExt.Probability.Statistics.empiricalBernstein_supermartingale_of_factor μ
    (fun x _ => by
      have h : 0 ≤ ψ * x ^ 2 := mul_nonneg hψ (sq_nonneg x)
      simpa [Real.exp_le_one_iff] using h)
    hX hP hXb hPb

/-- Observations and forecasts in $[0, 1]$ with $\lambda = 1/2$, where $(1 - 0) \cdot 1/2 < 1$. -/
example {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m0} {X P : ℕ → Ω → ℝ}
    (hX : ∀ i, StronglyMeasurable[ℱ (i + 1)] (X i)) (hP : ∀ i, StronglyMeasurable[ℱ i] (P i))
    (hXb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 1) (hPb : ∀ i, ∀ᵐ ω ∂μ, P i ω ∈ Set.Icc 0 1) :
    Supermartingale
      (fun n ω => Real.exp ((1 / 2 : ℝ) * (∑ i ∈ Finset.range n, (X i ω - (μ[X i | ℱ i]) ω))
        - MathlibExt.Probability.Statistics.empiricalBernsteinPsi (1 - 0) (1 / 2)
          * (∑ i ∈ Finset.range n, (X i ω - P i ω) ^ 2))) ℱ μ :=
  MathlibExt.Probability.Statistics.empiricalBernstein_supermartingale μ (by norm_num)
    (by norm_num) (by norm_num) hX hP hXb hPb

#print axioms MathlibExt.Probability.Statistics.empiricalBernstein_supermartingale_of_factor
#print axioms MathlibExt.Probability.Statistics.empiricalBernstein_supermartingale
