/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
public import MathlibExt.Dynamics.PolynomialNetworks.StochasticMassAction

/-!
# The chemical master equation

The forward equation uses the network's propensities, not necessarily mass-action rates.
Only the initial distribution is required to have total mass one. Conservation of mass
under non-explosion is a separate question, not a condition on solutions here.
-/

@[expose] public section

namespace MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.StochasticCRN

/-- A solution of the **chemical master equation** for a well-mixed network with finite
species set $S$ and finite reaction set $ρ$. The propensities $a_r$ are nonnegative and
vanish if the state lacks any reactant. The initial law $μ₀$ is a probability mass function
on $ℕ^S$. At each state $x$, $P(t,x)$ starts at $μ₀(x)$, takes values in $[0,1]$ for $t ≥ 0$,
and has derivative (from the right at zero)

$$\sum_r \big[a_r(x-ζ_r) P(t,x-ζ_r) - a_r(x) P(t,x)\big],$$

where $ζ_r$ is product minus reactant and both functions extend by zero off $ℕ^S$.
When the product fits in $x$, `unfire` subtracts it before adding the reactant, with no
truncation. Otherwise the predecessor has a negative count or lacks a reactant, so the
incoming term is zero in either case.

Source: ATLAS, *Chemical master equation for stochastic reaction networks* (Definition). -/
def SolvesChemicalMasterEquation {S ρ : Type*} [Fintype S] [Fintype ρ] (N : StochasticCRN S ρ)
    (μ₀ : PMF (S → ℕ)) (P : ℝ → (S → ℕ) → ℝ) : Prop :=
  (∀ x, P 0 x = (μ₀ x).toReal) ∧
    ∀ t ≥ 0, ∀ x, P t x ∈ Set.Icc (0 : ℝ) 1 ∧
      HasDerivWithinAt (fun u => P u x)
        (∑ r, ((if N.network.prod r ≤ x then
            N.propensity r (N.network.unfire r x) * P t (N.network.unfire r x)
          else 0) - N.propensity r x * P t x)) (Set.Ici 0) t

end MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.StochasticCRN
