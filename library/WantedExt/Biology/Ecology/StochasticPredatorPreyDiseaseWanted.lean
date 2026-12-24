/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.StochasticPredatorPreyDisease

/-!
# Thresholds of the stochastic predator–prey model with disease in the predator

The page's theorem for the system of
`Domains.Biology.Ecology.StochasticPredatorPreyDisease`: global solvability with a moment
bound on the prey, the thresholds below which the predators or the prey decline, and the
conditions under which the disease dies out while prey and susceptible predators persist in
mean.

The source's Borel invariant measure (its Theorem 5.1) is not stated: on the closed octant it
is satisfied by the Dirac mass at the origin (issue #43380).

## References

* Y. Gao, M. Banerjee and T. V. Ta, "Dynamics of infectious diseases in predator–prey
  populations: A stochastic model, sustainability, and invariant measure", *Mathematics and
  Computers in Simulation* 227 (2025), 103–120,
  <https://doi.org/10.1016/j.matcom.2024.07.031>; preprint arXiv:2306.08752 (2023),
  <https://doi.org/10.48550/arXiv.2306.08752>, Sections 2–4.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

open Domains.Biology.Ecology.StochasticPredatorPreyDisease

@[expose] public section

namespace WantedExt.Biology.Ecology.StochasticPredatorPreyDiseaseWanted

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Global solutions and a moment bound on the prey.** For every nonnegative initial state
the system has a solution that stays in the closed positive octant, unique up to
indistinguishability, which stays in the open octant when the initial state is positive; and
every moment of the prey is bounded in time.

Source: Y. Gao, M. Banerjee and T. V. Ta, "Dynamics of infectious diseases in predator–prey
populations: A stochastic model, sustainability, and invariant measure", *Mathematics and
Computers in Simulation* 227 (2025), 103–120,
https://doi.org/10.1016/j.matcom.2024.07.031, Section 2, Theorems 2.1 and 2.2 (numbering of
arXiv:2306.08752v1). -/
theorem_wanted exists_unique_nonnegativeSolution {P : Parameters} (hP : Hypotheses P)
    (prob : Measure Ω) [IsProbabilityMeasure prob] (F : Filtration ℝ≥0 mΩ)
    {W₁ W₂ W₃ : ℝ≥0 → Ω → ℝ} (hW : IsDriverTriple prob F W₁ W₂ W₃)
    {x₀ S₀ I₀ : ℝ} (hnonneg : 0 ≤ x₀ ∧ 0 ≤ S₀ ∧ 0 ≤ I₀) :
    ∃ x S I : ℝ≥0 → Ω → ℝ,
      IsNonnegativeSolution P prob F W₁ W₂ W₃ x S I ∧
      (∀ᵐ ω ∂prob, x 0 ω = x₀ ∧ S 0 ω = S₀ ∧ I 0 ω = I₀) ∧
      (∀ y T J : ℝ≥0 → Ω → ℝ, IsNonnegativeSolution P prob F W₁ W₂ W₃ y T J →
        (∀ᵐ ω ∂prob, y 0 ω = x₀ ∧ T 0 ω = S₀ ∧ J 0 ω = I₀) →
        ∀ᵐ ω ∂prob, ∀ t : ℝ≥0, y t ω = x t ω ∧ T t ω = S t ω ∧ J t ω = I t ω) ∧
      ((0 < x₀ ∧ 0 < S₀ ∧ 0 < I₀) → IsPositiveSolution P prob F W₁ W₂ W₃ x S I) ∧
      ∀ θ : ℝ, 1 ≤ θ → ∃ C : ℝ, ∀ t : ℝ≥0, (∫ ω, (x t ω) ^ θ ∂prob) ≤ C

/-- **Predator decline.** When `max {β* - α, a₂}` is below `1 / (2(σ₂⁻² + σ₃⁻²))`, both
predator densities tend to `0` almost surely.

Source: Y. Gao, M. Banerjee and T. V. Ta, "Dynamics of infectious diseases in predator–prey
populations: A stochastic model, sustainability, and invariant measure", *Mathematics and
Computers in Simulation* 227 (2025), 103–120,
https://doi.org/10.1016/j.matcom.2024.07.031, Section 3, Theorem 3.1 (numbering of
arXiv:2306.08752v1). -/
theorem_wanted tendsto_predators_zero {P : Parameters} (hP : Hypotheses P)
    (prob : Measure Ω) [IsProbabilityMeasure prob] (F : Filtration ℝ≥0 mΩ)
    {W₁ W₂ W₃ x S I : ℝ≥0 → Ω → ℝ} (hW : IsDriverTriple prob F W₁ W₂ W₃)
    (hsol : IsNonnegativeSolution P prob F W₁ W₂ W₃ x S I)
    (hstart : ∀ᵐ ω ∂prob, 0 < x 0 ω ∧ 0 < S 0 ω + I 0 ω)
    (hthr : max (P.βstar - P.α) P.a₂ < 1 / (2 * ((P.σ₂ ^ 2)⁻¹ + (P.σ₃ ^ 2)⁻¹))) :
    ∀ᵐ ω ∂prob, Tendsto (fun t : ℝ≥0 => S t ω) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ≥0 => I t ω) atTop (𝓝 0)

/-- **Prey decline.** When the noise-corrected growth rate of the prey is negative, the prey
density tends to `0` almost surely.

Source: Y. Gao, M. Banerjee and T. V. Ta, "Dynamics of infectious diseases in predator–prey
populations: A stochastic model, sustainability, and invariant measure", *Mathematics and
Computers in Simulation* 227 (2025), 103–120,
https://doi.org/10.1016/j.matcom.2024.07.031, Section 3, Theorem 3.2 (numbering of
arXiv:2306.08752v1). -/
theorem_wanted tendsto_prey_zero {P : Parameters} (hP : Hypotheses P)
    (prob : Measure Ω) [IsProbabilityMeasure prob] (F : Filtration ℝ≥0 mΩ)
    {W₁ W₂ W₃ x S I : ℝ≥0 → Ω → ℝ} (hW : IsDriverTriple prob F W₁ W₂ W₃)
    (hsol : IsNonnegativeSolution P prob F W₁ W₂ W₃ x S I)
    (hstart : ∀ᵐ ω ∂prob, 0 < x 0 ω ∧ 0 < S 0 ω + I 0 ω)
    (hthr : P.a₁ - P.σ₁ ^ 2 / 2 < 0) :
    ∀ᵐ ω ∂prob, Tendsto (fun t : ℝ≥0 => x t ω) atTop (𝓝 0)

/-- **Disease-free sustainability.** Under the three threshold conditions the infection dies
out almost surely, and prey and susceptible predators persist in mean: their time averages
stay above a positive level that does not depend on the initial state.

Source: Y. Gao, M. Banerjee and T. V. Ta, "Dynamics of infectious diseases in predator–prey
populations: A stochastic model, sustainability, and invariant measure", *Mathematics and
Computers in Simulation* 227 (2025), 103–120,
https://doi.org/10.1016/j.matcom.2024.07.031, Section 4, Theorem 4.1 (numbering of
arXiv:2306.08752v1). -/
theorem_wanted exists_persistence_of_sustainability {P : Parameters} (hP : Hypotheses P)
    (hprey : 0 < P.a₁ - P.a - P.σ₁ ^ 2 / 2)
    (hpred : 0 < P.a₂ - P.βstar - P.σ₂ ^ 2 / 2)
    (hdis : P.βstar - P.α - P.σ₃ ^ 2 / 2 < 0) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} (prob : Measure Ω) (_ : IsProbabilityMeasure prob)
        (F : Filtration ℝ≥0 mΩ) (W₁ W₂ W₃ x S I : ℝ≥0 → Ω → ℝ),
        IsDriverTriple prob F W₁ W₂ W₃ →
        IsNonnegativeSolution P prob F W₁ W₂ W₃ x S I →
        (∀ᵐ ω ∂prob, 0 < x 0 ω ∧ 0 < S 0 ω + I 0 ω) →
        ∀ᵐ ω ∂prob, Tendsto (fun t : ℝ≥0 => I t ω) atTop (𝓝 0) ∧
          ε ≤ liminf (fun t : ℝ => (∫ u in (0 : ℝ)..t, x u.toNNReal ω) / t) atTop ∧
          ε ≤ liminf (fun t : ℝ => (∫ u in (0 : ℝ)..t, S u.toNNReal ω) / t) atTop

end WantedExt.Biology.Ecology.StochasticPredatorPreyDiseaseWanted
