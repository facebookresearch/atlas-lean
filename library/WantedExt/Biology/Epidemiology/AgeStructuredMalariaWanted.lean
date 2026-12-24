/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AgeStructuredMalaria
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius

/-!
# Stability statements for the age-structured SIRS–SI malaria model

The physical state is the nonnegative cone of three `L¹` human age profiles and two mosquito
counts. The statement at the critical threshold retains both stability and attraction.
-/

open MeasureTheory Set Filter Topology
open scoped NNReal
open Domains.Biology.Epidemiology.AgeStructuredMalaria

namespace Domains.Biology.Epidemiology.AgeStructuredMalaria.Rates

/-- For Assumption 1, the nonnegative cone has the unique global mild-solution semiflow, and
the parasite-free state with the stated susceptible profile is a fixed point. Each orbit has
compact closure. The sum of the human profiles at age `a` is bounded by the natural survival
profile for `a ≤ t`, or by the surviving initial density at age `a − t` for `a > t`.
The age inequality holds almost everywhere at each time, as the profiles are `L¹` classes.

Source: Djaoue et al., [arXiv:2603.15201v1](https://arxiv.org/abs/2603.15201v1), Theorem 1 and
Eq. (8) for the semiflow and the two age bounds, §3 (opening paragraph) for the parasite-free
state, and Lemma 2 (pp. 12–13) for relative compactness.

Relative compactness under Assumption 1 alone is derived here by inspecting the proof of Lemma 2.
Although the paper has adopted Assumption 2 by that point, the proof uses the demographic bounds
and the compactness decomposition, not the strict positivity of transmission in Assumption 2. -/
theorem_wanted exists_solutionSemiflow (p : Rates) {μ₀ : ℝ} (hp : p.Admissible μ₀) :
    ∃ Φ : ℝ≥0 → State → State, p.IsSolutionSemiflow Φ ∧
      ((p.parasiteFreeState.1 0 : Density) : ℝ → ℝ) =ᵐ[ageMeasure] p.parasiteFreeHuman ∧
      0 ≤ p.parasiteFreeState ∧ (∀ t, Φ t p.parasiteFreeState = p.parasiteFreeState) ∧
      ∀ x, 0 ≤ x → IsCompact (closure (range (fun t => Φ t x))) ∧
        ∀ t : ℝ≥0, ∀ᵐ a ∂ageMeasure,
          (∑ k : Fin 3, ((Φ t x).1 k) a) ≤
            if a ≤ (t : ℝ) then p.parasiteFreeHuman a else
              (∑ k : Fin 3, (x.1 k) (a - (t : ℝ))) *
                Real.exp (-∫ b in (a - (t : ℝ))..a, (p.μh b : ℝ))

/-- Under Assumptions 1 and 2, the next-generation operator on human infection densities and
mosquito infection counts has radius `R₀`. Its first component is `βv s⁰ Bv / μv`, and its second
component is the human-age and infectious-duration integral against `S⁰ βh` and survival. The
Gelfand radius expresses spectral radius using the real operator.

Source: Djaoue et al., [arXiv:2603.15201v1, §3.1, Eqs. (15) and Theorem 2](https://arxiv.org/abs/2603.15201v1). -/
theorem_wanted nextGeneration_radius (p : Rates) {μ₀ : ℝ} (hp : p.Admissible μ₀)
    (htrans : p.PositiveTransmission μ₀) :
    ∃ K : (Density × ℝ) →L[ℝ] (Density × ℝ),
      (∀ z : Density × ℝ,
        ((K z).1 : ℝ → ℝ) =ᵐ[ageMeasure] (fun a =>
          (p.βv a : ℝ) * p.parasiteFreeHuman a * z.2 / p.μv) ∧
        (K z).2 = p.parasiteFreeMosquito *
          ∫ s, (∫ a, (p.βh (a + s) : ℝ) * z.1 a *
            Real.exp (-∫ u in a..(a + s), ((p.μh u : ℝ) + p.r₁ u + p.δ u))
              ∂ageMeasure) ∂ageMeasure) ∧
      gelfandRadius K = p.R0

/-- Under Assumptions 1 and 2, for `R₀ ≤ 1` the parasite-free state with the stated age profile
is a fixed point of the model's nonnegative mild-solution semiflow, Lyapunov stable and globally
attractive in that cone. This includes `R₀ = 1`.

Source: Djaoue et al., [arXiv:2603.15201v1, Theorems 1 and 3–5](https://arxiv.org/abs/2603.15201v1). -/
theorem_wanted parasiteFree_globalAsymptoticStability (p : Rates) {μ₀ : ℝ}
    (hp : p.Admissible μ₀) (htrans : p.PositiveTransmission μ₀) (hR₀ : p.R0 ≤ 1) :
    ∃ Φ : ℝ≥0 → State → State, p.IsSolutionSemiflow Φ ∧
      ((p.parasiteFreeState.1 0 : Density) : ℝ → ℝ) =ᵐ[ageMeasure] p.parasiteFreeHuman ∧
      0 ≤ p.parasiteFreeState ∧ (∀ t, Φ t p.parasiteFreeState = p.parasiteFreeState) ∧
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x, 0 ≤ x → dist x p.parasiteFreeState < δ →
        ∀ t, dist (Φ t x) p.parasiteFreeState < ε) ∧
      ∀ x, 0 ≤ x → Tendsto (fun t => Φ t x) atTop (𝓝 p.parasiteFreeState)

/-- Under Assumptions 1 and 2, for `R₀ > 1` the parasite-free state is unstable: a fixed
positive-radius neighborhood is left by a nonnegative solution starting arbitrarily close.

Source: Djaoue et al., [arXiv:2603.15201v1, §3.2, Proposition 4](https://arxiv.org/abs/2603.15201v1). -/
theorem_wanted parasiteFree_unstable (p : Rates) {μ₀ : ℝ} (hp : p.Admissible μ₀)
    (htrans : p.PositiveTransmission μ₀) (hR₀ : 1 < p.R0) :
    ∃ Φ : ℝ≥0 → State → State, p.IsSolutionSemiflow Φ ∧
      ∃ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ x, 0 ≤ x ∧ dist x p.parasiteFreeState < δ ∧
        ∃ t, ε ≤ dist (Φ t x) p.parasiteFreeState

/-- Under Assumptions 1 and 2, if immunity does not wane and `R₀ > 1`, there is exactly one
nonnegative endemic equilibrium (a fixed point with strictly positive infected mosquito count).
The uniqueness is among endemic equilibria; the parasite-free equilibrium still exists.

Source: Djaoue et al., [arXiv:2603.15201v1, §3.5, Assumption 3 and proof of Theorem 6](https://arxiv.org/abs/2603.15201v1).

The proof's conclusion is for a positive solution with `R₀ > 1`, not for every equilibrium. -/
theorem_wanted existsUnique_endemic_of_noWaning (p : Rates) {μ₀ : ℝ} (hp : p.Admissible μ₀)
    (htrans : p.PositiveTransmission μ₀) (hwaning : ∀ᵐ a ∂ageMeasure, p.r₂ a = 0)
    (hR₀ : 1 < p.R0) :
    ∃ Φ : ℝ≥0 → State → State, p.IsSolutionSemiflow Φ ∧
      ∃! x : State, 0 ≤ x ∧ 0 < x.2 1 ∧ ∀ t, Φ t x = x

end Domains.Biology.Epidemiology.AgeStructuredMalaria.Rates
