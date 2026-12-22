/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Global dynamics of the additional-food predator–pest model with competition

For the additional-food predator–pest model with predator competition of
`Domains.Biology.Ecology.AdditionalFoodPredatorPestCompetition`, write `D = 1 + α ξ`. Parshad,
Wickramasooriya, Antwi-Fordjour and Banerjee rule out periodic orbits in the open quadrant for
`c > 1 / (2 ξ D)` by Dulac's criterion with the factor `1 / (x y)`, and conclude global
statements from the local analysis proved in that module: a unique interior equilibrium is
globally attracting when moreover `c > c₃*`, and the pest-free state attracts every positive
solution when `γ > D` and `c < c₁*`. These three statements remain wanted. The local analysis
(the pest-free state, its linearization and local exponential stability, and the interior
equilibria) is proved in `Domains.Biology.Ecology.AdditionalFoodPredatorPestCompetition`.

Source: R. D. Parshad, S. Wickramasooriya, K. Antwi-Fordjour and A. Banerjee, "Additional food
causes predators to explode — unless the predators compete", Internat. J. Bifur. Chaos 33 (2023)
2350034, numbering of arXiv:2208.00153v1 (the version read): Section 5.1, Theorems 5.6 and 5.7.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.AdditionalFoodPredatorPestCompetition

@[expose] public section

namespace WantedExt.Biology.Ecology.AdditionalFoodPredatorPestCompetitionWanted

open Domains.Biology.Ecology.AdditionalFoodPredatorPestCompetition (Params)
open MathlibExt.Analysis.ODE (IsForwardSolution)
open Filter Topology

/-- **No periodic orbits in the open quadrant under strong competition.** Let `ξ > 0` and
`c > 1 / (2 ξ (1 + α ξ))`. Every solution of the additional-food model with competition that is
defined for all real times, stays in the open quadrant `x, y > 0` and is periodic with some
period `T > 0` is constant.

The source's version: for `c > 1 / (2 ξ (1 + α ξ))` there are no limit cycles, under the
standing hypotheses `δ / (β - δ α) < ξ < 1 / (1 - α)`, for `α > 0`; the proof is Dulac's criterion
with the factor `1 / (x y)`, whose divergence is `-1/(γ y) + 1/(1 + α ξ + x)² - c ξ / x < 0`.

Source: Parshad, Wickramasooriya, Antwi-Fordjour and Banerjee, Internat. J. Bifur. Chaos 33 (2023)
2350034, numbering of arXiv:2208.00153v1 (the version read): Section 5.1, the divergence computation
in the proof of Theorem 5.6. -/
public theorem_wanted eq_of_periodic (p : Params) (hξ : 0 < p.ξ)
    (hc : 1 / (2 * p.ξ * (1 + p.α * p.ξ)) < p.c) (z : ℝ → ℝ × ℝ)
    (hz : ∀ t, HasDerivAt z (p.field (z t)) t) (hpos : ∀ t, 0 < (z t).1 ∧ 0 < (z t).2)
    {T : ℝ} (hT : 0 < T) (hper : ∀ t, z (t + T) = z t) : ∀ t, z t = z 0

/-- **Global attraction of a unique interior equilibrium under strong competition.** Assume
`α < 1`, `β > δ α`, `δ / (β - δ α) < ξ < 1 / (1 - α)`,
`c > c₃* = ((β - δ α) ξ - δ) / (ξ (1 + α ξ)²)` and `c > 1 / (2 ξ (1 + α ξ))`. If `E` is the only
zero of the field in the open quadrant, every solution on `[0, ∞)` with `x(0) > 0` and
`y(0) > 0` tends to `E`.

The source's version: Theorem 5.6 states, for `c > 1 / (2 ξ (1 + α ξ))` alone, that there is
only one interior equilibrium and that it is globally attracting, for `α > 0`; its proof uses
that `(0, y*)` is a saddle, which needs `c > c₃*`, and does not show uniqueness.

Source: Parshad, Wickramasooriya, Antwi-Fordjour and Banerjee, Internat. J. Bifur. Chaos 33 (2023)
2350034, numbering of arXiv:2208.00153v1 (the version read): Section 5.1, Theorem 5.6. -/
public theorem_wanted tendsto_interiorEquilibrium (p : Params) (hα : p.α < 1)
    (hβ : p.δ * p.α < p.β) (hξ₁ : p.δ / (p.β - p.δ * p.α) < p.ξ) (hξ₂ : p.ξ < 1 / (1 - p.α))
    (hc₃ : p.c₃ < p.c) (hc : 1 / (2 * p.ξ * (1 + p.α * p.ξ)) < p.c) (E : ℝ × ℝ)
    (hE : ∀ w : ℝ × ℝ, 0 < w.1 ∧ 0 < w.2 ∧ p.field w = 0 ↔ w = E) (z : ℝ → ℝ × ℝ)
    (hz : IsForwardSolution p.field z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) :
    Tendsto z atTop (𝓝 E)

/-- **Global attraction of the pest-free state under weak competition.** Assume `α < 1`,
`β > δ α`, `δ / (β - δ α) < ξ < 1 / (1 - α)`, `γ > 1 + α ξ` and `c < c₁*`, the minimum of
`4 γ (β - δ) / (ξ (1 + α ξ + γ)²)`, `((β - δ α) ξ - δ) / (ξ (1 + α ξ)²)` and
`(4 β / ξ) ((1 + α ξ - ξ) / (1 + α ξ + γ)²) (γ / (γ - (1 + α ξ)))`. Every solution on `[0, ∞)`
with `x(0) > 0` and `y(0) > 0` tends to the pest-free state `(0, y*)`,
`y* = ((β - δ α) ξ - δ) / (c ξ (1 + α ξ))`.

The source's version: Theorem 5.7 states that `(0, y*)` is globally stable with no interior
equilibrium when `c < c₁*`, with `1 + α ξ + γ` in place of `(1 + α ξ + γ)²` in the third bound,
for `α > 0`; its proof uses `γ > 1 + α ξ` and the squared bound. Under these hypotheses
`(0, y*)` is locally exponentially stable and there is no interior equilibrium (items 2 and 3 of
the competition thresholds); the statement here is the global attraction.

Source: Parshad, Wickramasooriya, Antwi-Fordjour and Banerjee, Internat. J. Bifur. Chaos 33 (2023)
2350034, numbering of arXiv:2208.00153v1 (the version read): Section 5.1, Theorem 5.7. -/
public theorem_wanted tendsto_pestFree (p : Params) (hα : p.α < 1) (hβ : p.δ * p.α < p.β)
    (hξ₁ : p.δ / (p.β - p.δ * p.α) < p.ξ) (hξ₂ : p.ξ < 1 / (1 - p.α))
    (hγ : 1 + p.α * p.ξ < p.γ) (hc : p.c < min (min p.c₂ p.c₃) p.slopeBound) (z : ℝ → ℝ × ℝ)
    (hz : IsForwardSolution p.field z) (h₀₁ : 0 < (z 0).1) (h₀₂ : 0 < (z 0).2) :
    Tendsto z atTop (𝓝 (0, p.pestFreeDensity))

end WantedExt.Biology.Ecology.AdditionalFoodPredatorPestCompetitionWanted
