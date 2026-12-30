/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ApproximateCorrelatedSmoothness

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.GameTheory.NoRegretDynamics (IsSmooth socialCost)
open MathlibExt.GameTheory.CorrelatedEquilibrium (IsCorrelatedEq IsSwitchingCorrelatedEq
  productDist pureCost expected_socialCost_le_of_mixedNash)

/-- **Smoothness bounds the cost of approximate correlated equilibria.** Let `G` be a finite
cost-minimisation game that is `(λ, μ)`-smooth with `μ < 1` (social cost need not be
nonnegative). If
`σ` is an approximate correlated equilibrium in which player `i` gains at most `ε i` from any
switching function, then for every profile `sstar` the expected social cost under `σ` satisfies
`E[C] ≤ (λ * C(sstar) + ∑ i, ε i) / (1 - μ)`. In particular, exact correlated equilibria and
mixed Nash equilibria cost at most `λ / (1 - μ)` times the social cost of any profile.

Finiteness of the player and strategy types is the finite-game hypothesis of the source.

Roughgarden assumes nonnegative social cost; the statement without that nonnegativity hypothesis is
derived here.

Source: Tim Roughgarden, *Intrinsic Robustness of the Price of Anarchy*, Journal of the ACM
62(5) (2015), Article 32, Definition 2.1, §3.1 and Theorem 3.2 (smoothness and the exact
bound). The additive switching-error bound is the extension in
`MathlibExt.GameTheory.ApproximateCorrelatedSmoothness`; §4.1 of the paper uses a
multiplicative approximation. -/
public theorem smoothness_bounds_approxCorrelatedEq_cost
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
    [∀ i, DecidableEq (S i)] {cost : ι → (∀ i, S i) → ℝ} {σ : (∀ i, S i) → ℝ}
    {ε : ι → ℝ} {lam mu : ℝ}
    (hsm : IsSmooth cost lam mu) (hmu : mu < 1)
    (hσ : IsSwitchingCorrelatedEq cost σ ε) :
    (∀ sstar, ∑ s, σ s * socialCost cost s ≤
      (lam * socialCost cost sstar + ∑ i, ε i) / (1 - mu)) ∧
      (∀ {τ : (∀ i, S i) → ℝ}, IsCorrelatedEq cost τ 0 → ∀ sstar,
        ∑ s, τ s * socialCost cost s ≤ lam / (1 - mu) * socialCost cost sstar) ∧
      ∀ {ψ : ∀ i, S i → ℝ}, (∀ i a, 0 ≤ ψ i a) → (∀ i, ∑ a, ψ i a = 1) →
        (∀ i a, ∑ s, productDist ψ s * cost i s ≤ pureCost cost ψ i a) → ∀ sstar,
          ∑ s, productDist ψ s * socialCost cost s ≤
            lam / (1 - mu) * socialCost cost sstar :=
  ⟨fun t => hσ.expected_socialCost_le hsm hmu t,
    fun hτ t => hτ.expected_socialCost_le_of_isSmooth hsm hmu t,
    fun h0 h1 hn t => expected_socialCost_le_of_mixedNash h0 h1 hn hsm hmu t⟩

end

end MetaMathlibExt
