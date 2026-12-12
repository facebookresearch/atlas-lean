/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Riccati comparison for a second-order non-autonomous linear ODE -/

@[expose] public section

namespace WantedExt.Biology.RiccatiComparisonWanted

/-- The half-open time interval `[t₀, t₁)`, with `t₁ = ⊤` allowing an infinite endpoint. -/
def timeInterval (t₀ : ℝ) (t₁ : WithTop ℝ) : Set ℝ :=
  {t | t₀ ≤ t ∧ (t : WithTop ℝ) < t₁}

/-- An interval-relative `C²` solution of `Y'' + F Y' + G Y = 0`.
Both derivatives are taken within `I`, including the right derivatives at its left endpoint. -/
def IsLinearODESolutionOn (I : Set ℝ) (F G Y : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 Y I ∧ ∀ t ∈ I,
    derivWithin (derivWithin Y I) I t + F t * derivWithin Y I t + G t * Y t = 0

/-- **Riccati comparison and its fixed-rate exponential corollary.**
On `I = [t₀, t₁)`, where `0 ≤ t₀ < t₁ ≤ ∞`, let `F` and `G` be continuous.
For a positive interval-relative `C²` function `Φ`, the bound
`G ≤ -Φ'' / Φ - (Φ' / Φ) F` implies existence of a solution with initial data
`Y(t₀) = Φ(t₀)` and `Y'(t₀) = Φ'(t₀)`; every solution with these data satisfies `Y ≥ Φ > 0`.
For a positive interval-relative `C²` function `μ` and a fixed `δ > 0`, the bound
`G ≤ -μ'' / μ - (μ' / μ + δ) F - 2 δ (μ' / μ) - δ²` implies existence of a solution
satisfying both `Y ≥ μ exp(δ t)` and `Y / μ ≥ exp(δ t)` on `I`.
All derivatives are within `I`; no regularity outside `I` is assumed.

Source: R. A. Van Gorder, V. Klika and A. L. Krause,
*Turing conditions for pattern forming systems on evolving manifolds*, J. Math. Biol. (2021),
Section 3.1, Theorem 3.1 and its corollary (preprint numbering),
https://doi.org/10.1007/s00285-021-01552-y; https://arxiv.org/abs/1904.09683.
The exponential corollary fixes a positive rate rather than taking the preprint's limit. -/
theorem_wanted riccati_comparison_and_exponential_growth
    (t₀ : ℝ) (t₁ : WithTop ℝ) (ht₀ : 0 ≤ t₀) (ht₁ : (t₀ : WithTop ℝ) < t₁)
    (F G : ℝ → ℝ) (hF : ContinuousOn F (timeInterval t₀ t₁))
    (hG : ContinuousOn G (timeInterval t₀ t₁)) :
    let I := timeInterval t₀ t₁
    (∀ (Φ : ℝ → ℝ) (hΦ : ContDiffOn ℝ 2 Φ I) (hΦpos : ∀ t ∈ I, 0 < Φ t)
        (hbound : ∀ t ∈ I,
          G t ≤ -derivWithin (derivWithin Φ I) I t / Φ t -
            (derivWithin Φ I t / Φ t) * F t),
      (∃ Y : ℝ → ℝ, IsLinearODESolutionOn I F G Y ∧ Y t₀ = Φ t₀ ∧
        derivWithin Y I t₀ = derivWithin Φ I t₀) ∧
      ∀ (Y : ℝ → ℝ) (hY : IsLinearODESolutionOn I F G Y) (hY₀ : Y t₀ = Φ t₀)
        (hY₁ : derivWithin Y I t₀ = derivWithin Φ I t₀),
        ∀ t ∈ I, Φ t ≤ Y t ∧ 0 < Φ t) ∧
    (∀ (μ : ℝ → ℝ) (δ : ℝ) (hμ : ContDiffOn ℝ 2 μ I) (hμpos : ∀ t ∈ I, 0 < μ t)
        (hδ : 0 < δ) (hbound : ∀ t ∈ I,
          G t ≤ -derivWithin (derivWithin μ I) I t / μ t -
            (derivWithin μ I t / μ t + δ) * F t -
            2 * δ * (derivWithin μ I t / μ t) - δ ^ 2),
      ∃ Y : ℝ → ℝ, IsLinearODESolutionOn I F G Y ∧
        ∀ t ∈ I, μ t * Real.exp (δ * t) ≤ Y t ∧ Real.exp (δ * t) ≤ Y t / μ t)

end WantedExt.Biology.RiccatiComparisonWanted
