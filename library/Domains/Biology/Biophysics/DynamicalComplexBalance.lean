/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StochasticCRNConditioned
public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
public import Mathlib.Analysis.ODE.Basic

/-!
# Dynamical and restricted complex balance

The balance test uses deterministic rates, but the marginal probabilities refer to the
jump process itself. They count only paths still alive at the observation time, not the
fallback value returned by `StochasticCRN.path` after explosion.
-/

@[expose] public section

namespace MathlibExt.Biology.Dynamics.DynamicalComplexBalance

open ComplexBalanced StochasticCRNConditioned StochasticCRNNonExplosion SystemsBiology

variable {S ρ : Type*}

/-- Reactions have distinct endpoints and no ordered pair of endpoints occurs twice.
Each species occurs in some complex. The complexes are exactly the sources and products
by the definition of `ReactionNetwork.complexes`.

Source: [D. F. Anderson, D. Schnoerr and C. Yuan, *Time-dependent product-form Poisson
distributions for reaction networks with higher order complexes* (Definition 2.1,
p. 3)][anderson2019time]. -/
def IsSimpleAndCovered (N : ReactionNetwork S ρ) : Prop :=
  (∀ r, N.src r ≠ N.prod r) ∧ Function.Injective (fun r => (N.src r, N.prod r)) ∧
    ∀ s, ∃ z ∈ N.complexes, 0 < z s

section Deterministic

variable [Fintype S] [Fintype ρ]

/-- On a network with finitely many species and reactions and real rate constants `κ`,
`c` is a nonnegative trajectory on the entire forward half-line with derivative equal
to the mass-action field (right derivative at zero). Reaction `r` contributes its product
minus its source, multiplied by `κ r` times the source monomial at `c t`, with `0 ^ 0 = 1`.

Source: [D. F. Anderson, D. Schnoerr and C. Yuan, *Time-dependent product-form Poisson
distributions for reaction networks with higher order complexes* (Eq. (8),
p. 5)][anderson2019time]. -/
def IsMassActionTrajectory (N : ReactionNetwork S ρ) (κ : ρ → ℝ) (c : ℝ → S → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ s, 0 ≤ c t s) ∧ IsIntegralCurveOn c (fun _ => N.massActionField κ) (Set.Ici 0)

/-- The DR equalities for a finite network with real rate constants `κ` along a real
path `c`: for every time `t ≥ 0` and every complex containing at least two molecules,
the total outgoing mass-action rate equals the total incoming rate. No balance is required
at the empty complex or at a single molecule. The sums adapt
`ReactionNetwork.IsComplexBalanced` from `Domains.Biology.Dynamics.ComplexBalanced`:
both use each reaction's source monomial, with `0 ^ 0 = 1`.
The requirement that `c` solve the deterministic system is separate.

Source: [D. F. Anderson, D. Schnoerr and C. Yuan, *Time-dependent product-form Poisson
distributions for reaction networks with higher order complexes* (Definition 2.3,
Eq. (9), p. 5)][anderson2019time]. -/
def HasRestrictedComplexBalance (N : ReactionNetwork S ρ) (κ : ρ → ℝ)
    (c : ℝ → S → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ z ∈ N.complexes, 2 ≤ ∑ s, z s →
    ∑ r ∈ Finset.univ.filter (fun r => N.src r = z), N.rate κ (c t) r =
      ∑ r ∈ Finset.univ.filter (fun r => N.prod r = z), N.rate κ (c t) r

open scoped Classical in
/-- Entry `(i,j)` of the Poisson representation's diffusion matrix at the real vector `u`
for a finite network with real rate constants. For each reaction from `y` to `y'`, multiply
its mass-action rate at `u` by `y' i * y' j - y i * y j`, correcting the latter factor by
subtracting `y' i - y i` when `i = j`. Sum these terms over all reactions. The expression
is defined regardless of network order; the binary case uses complexes of order at most two.

Source: [D. F. Anderson, D. Schnoerr and C. Yuan, *Time-dependent product-form Poisson
distributions for reaction networks with higher order complexes* (Eq. (20),
p. 9)][anderson2019time]. -/
noncomputable def poissonDiffusion (N : ReactionNetwork S ρ) (κ : ρ → ℝ) (u : S → ℝ)
    (i j : S) : ℝ :=
  ∑ r, N.rate κ u r * ((N.prod r i : ℝ) * N.prod r j - (N.src r i : ℝ) * N.src r j -
    if i = j then (N.prod r i : ℝ) - N.src r i else 0)

end Deterministic

variable [Fintype ρ]

/-- Mass of a count vector `x` at time `t` before explosion for a stochastic network with
finitely many species and reactions, with initial law `μ` independent of the jump and
holding-time draws. A jump time strictly after `t` must exist: at or after explosion no
state receives mass. Absorbing states use the chain's rate-one self-loops. At negative
times `path` returns the initial state and the zeroth jump time is zero. This choice of
survival guard specifies the convention here.

Source: [D. F. Anderson, D. Schnoerr and C. Yuan, *Time-dependent product-form Poisson
distributions for reaction networks with higher order complexes* (§2, pp. 4–5,
notation in Eq. (7))][anderson2019time]. -/
noncomputable def transientMass [Finite S] (M : StochasticCRN S ρ) (μ : PMF (S → ℕ))
    (t : ℝ) (x : S → ℕ) : ℝ :=
  (μ.toMeasure.prod M.inputMeasure).real
    {w | (∃ n, t < M.jumpTime w.1 w.2 n) ∧ M.path w.1 w.2 t = x}

/-- In a finite stochastic reaction network started with independent Poisson counts of
nonnegative means `c₀`, the chain has independent Poisson counts of means `c t` at each
`t ≥ 0`: the pre-explosion mass at `x` is the product
of `exp (-c t s) * (c t s) ^ x s / (x s)!` over species `s`, with `0 ^ 0 = 1`.
The parameter starts at `c₀` and is nonnegative, with no regularity imposed. Only
one-time laws are specified, not independence between times.

Source: [D. F. Anderson, D. Schnoerr and C. Yuan, *Time-dependent product-form Poisson
distributions for reaction networks with higher order complexes* (Eqs. (21)–(22),
pp. 9–10)][anderson2019time]. -/
def HasPoissonMarginals [Fintype S] (M : StochasticCRN S ρ) {c₀ : S → ℝ}
    (hc₀ : ∀ s, 0 ≤ c₀ s) (c : ℝ → S → ℝ) : Prop :=
  c 0 = c₀ ∧ ∀ t ≥ 0, (∀ s, 0 ≤ c t s) ∧
    ∀ x, transientMass M (poissonPMF hc₀) t x = poissonWeight (c t) x

end MathlibExt.Biology.Dynamics.DynamicalComplexBalance
