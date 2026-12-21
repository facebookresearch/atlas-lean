/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.DynamicalComplexBalance
public import Domains.Biology.Dynamics.StochasticCRNRegeneration
public import Mathlib.Data.List.TFAE

/-!
# Time-dependent product-Poisson laws for stochastic mass action

The jump process uses `StochasticCRNRegeneration.massAction`, with falling-factorial
propensities. Neither a global deterministic solution nor non-explosion of the stochastic
model is an extra hypothesis of the three-way equivalence.

The locators below refer to arXiv:1904.11583v2. Journal edition: D. F. Anderson,
D. Schnoerr and C. Yuan, J. Math. Biol. 80 (2020), 1919–1951 (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.DynamicalComplexBalanceWanted

open MathlibExt.Biology.Dynamics
open ComplexBalanced DynamicalComplexBalance StochasticCRNConditioned StochasticCRNRegeneration

variable {S ρ : Type*} [Fintype S] [Fintype ρ] (N : ReactionNetwork S ρ) {κ : ρ → ℝ}

/-- **Time-dependent product-Poisson laws.** Let a finite network have no loops or duplicate
reactions and use every species. Take positive rate constants `κ` and strictly positive
initial means `c₀`. Start the stochastic mass-action chain with independent Poisson counts
of means `c₀`. At state `x`, a reaction of source `y` and product `y'` adds `y' - y` at
its rate constant times the product of the falling factorials of `x s` of orders `y s`
(zero if any reactant is unavailable). The following are equivalent:

1. A nonnegative solution `c` of the deterministic mass-action ODE from `c₀` exists on
   `[0, ∞)` and balances the incoming and outgoing deterministic rates at every complex
   of total multiplicity at least two at each time in this interval.
2. At each `t ≥ 0` the chain has a product-Poisson law with means `c t` for some
   nonnegative parameter path starting at `c₀`, with no ODE or regularity assumed.
3. The same law holds with a parameter path solving the deterministic ODE from `c₀`.

The ODE uses the product minus source vector weighted by the rate constant times the
source monomial, summed over reactions, with a right derivative at zero. The laws count
only paths before explosion. Constant solutions are included.

Source: [D. F. Anderson, D. Schnoerr and C. Yuan, *Time-dependent product-form Poisson
distributions for reaction networks with higher order complexes* (Definitions 2.1 and 2.3,
Eqs. (5), (7)–(9), Theorem 3.1, Eqs. (21)–(23), pp. 3–5, 9–10)][anderson2019time]. -/
theorem_wanted productPoisson_tfae (hκ : ∀ r, 0 < κ r) {c₀ : S → ℝ} (hc₀ : ∀ s, 0 < c₀ s) :
    IsSimpleAndCovered N →
    let M := massAction N κ (fun r => (hκ r).le)
    List.TFAE [
      ∃ c : ℝ → S → ℝ, c 0 = c₀ ∧ IsMassActionTrajectory N κ c ∧
        HasRestrictedComplexBalance N κ c,
      ∃ c, HasPoissonMarginals M (fun s => (hc₀ s).le) c,
      ∃ c, HasPoissonMarginals M (fun s => (hc₀ s).le) c ∧ IsMassActionTrajectory N κ c]

/-- For a finite network without loops or duplicate reactions, using every species, take
positive rates and a product-Poisson start with strictly positive means `c₀`. If the
stochastic mass-action chain has product-Poisson laws of means `c t` for all `t ≥ 0`, with
`c 0 = c₀`, then this very path `c` solves the deterministic mass-action ODE on `[0, ∞)`
(right derivative at zero). Each coordinate of the expectation is the corresponding
parameter: the sum of the count times its state probability converges to `c t s`.

Source: [D. F. Anderson, D. Schnoerr and C. Yuan, *Time-dependent product-form Poisson
distributions for reaction networks with higher order complexes* (Proposition 3.1,
Eqs. (8), (22), (25)–(26), pp. 5, 10–12)][anderson2019time]. -/
theorem_wanted mean_and_ode_of_poissonMarginals (hκ : ∀ r, 0 < κ r) {c₀ : S → ℝ}
    (hc₀ : ∀ s, 0 < c₀ s) (c : ℝ → S → ℝ) :
    IsSimpleAndCovered N →
    let M := massAction N κ (fun r => (hκ r).le)
    let h₀ : ∀ s, 0 ≤ c₀ s := fun s => (hc₀ s).le
    HasPoissonMarginals M h₀ c → IsMassActionTrajectory N κ c ∧
      ∀ t ≥ 0, ∀ s, HasSum (fun x : S → ℕ => (x s : ℝ) * transientMass M (poissonPMF h₀) t x)
        (c t s)

/-- For a finite network without loops or duplicate reactions, using every species, take
positive rates and a nonnegative deterministic mass-action solution on `[0, ∞)` starting
strictly positive. If the complexes of multiplicity at least two balance along this path,
all concentrations remain strictly positive and a single matrix `A` and vector `b` give
the field as `A c(t) + b` along the path. This is linear dynamics allowing a constant
inflow term, not linearity of the field on the whole space.

Source: [D. F. Anderson, D. Schnoerr and C. Yuan, *Time-dependent product-form Poisson
distributions for reaction networks with higher order complexes* (Lemma 2.1, p. 6,
Eq. (11) and Appendix A, pp. 21–23)][anderson2019time]. -/
theorem_wanted positive_and_affine_of_restrictedComplexBalance (κ : ρ → ℝ) (c : ℝ → S → ℝ) :
    IsSimpleAndCovered N → (∀ r, 0 < κ r) → (∀ s, 0 < c 0 s) →
    IsMassActionTrajectory N κ c → HasRestrictedComplexBalance N κ c →
      (∀ t ≥ 0, ∀ s, 0 < c t s) ∧
      ∃ (A : Matrix S S ℝ) (b : S → ℝ), ∀ t ≥ 0, N.massActionField κ (c t) = A.mulVec (c t) + b

/-- For a finite network using every species, without loops or duplicate reactions, with
positive rates and at most two molecules in each complex, let `u` be a nonnegative
deterministic mass-action solution on `[0, ∞)`. Balance at every two-molecule complex
throughout this interval is equivalent to vanishing of every entry of the Poisson
representation's diffusion matrix along `u` throughout the interval.

Source: [D. F. Anderson, D. Schnoerr and C. Yuan, *Time-dependent product-form Poisson
distributions for reaction networks with higher order complexes* (Eq. (20), Lemma 3.1,
pp. 9–11)][anderson2019time]. -/
theorem_wanted restrictedComplexBalance_iff_poissonDiffusion_eq_zero (κ : ρ → ℝ)
    (u : ℝ → S → ℝ) :
    IsSimpleAndCovered N → (∀ r, 0 < κ r) → (∀ z ∈ N.complexes, ∑ s, z s ≤ 2) →
    IsMassActionTrajectory N κ u →
      (HasRestrictedComplexBalance N κ u ↔ ∀ t ≥ 0, ∀ i j, poissonDiffusion N κ (u t) i j = 0)

/-- For a finite one-species network using its species, with positive rates, no loops and
no duplicate reactions, the following are equivalent: for some Poisson initial law of
strictly positive mean, the stochastic mass-action chain has Poisson marginals at all
forward times with a nonconstant mean solving the deterministic mass-action ODE; every
complex has order at most one; the complexes are
exactly the empty complex and the single molecule. The initial mean is existential:
the source's sufficiency argument does not establish nonconstancy for a prescribed
initial mean at equilibrium.

Source: [D. F. Anderson, D. Schnoerr and C. Yuan, *Time-dependent product-form Poisson
distributions for reaction networks with higher order complexes* (Definition 2.1,
Theorem 3.1, Remark 3.1 and Proposition 4.1, pp. 3, 9–10, 17–18)][anderson2019time]. -/
theorem_wanted nonconstantPoisson_one_species_tfae (hκ : ∀ r, 0 < κ r) :
    IsSimpleAndCovered N → Fintype.card S = 1 →
    let M := massAction N κ (fun r => (hκ r).le)
    List.TFAE [
      ∃ (c₀ : S → ℝ) (hc₀ : ∀ s, 0 < c₀ s) (c : ℝ → S → ℝ),
        HasPoissonMarginals M (fun s => (hc₀ s).le) c ∧ IsMassActionTrajectory N κ c ∧
          ∃ t ≥ 0, c t ≠ c₀,
      ∀ z ∈ N.complexes, ∑ s, z s ≤ 1,
      N.complexes = {0, fun _ => 1}]

end WantedExt.Biology.Biophysics.DynamicalComplexBalanceWanted
