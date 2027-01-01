/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Domains.Biology.PopulationDynamics.RandomGamesCorrelatedEquilibria

/-!
# The expected number of internal equilibria with correlated payoffs
-/

@[expose] public section

open MeasureTheory RandomPolynomial Set Filter
open scoped Asymptotics
open EvolutionaryGame.CorrelatedPayoffs

namespace EvolutionaryGame.CorrelatedPayoffs

/-- **Expected number of internal equilibria.** In a symmetric two-strategy game with `m+2`
players and `n=m+1` co-players, let the payoff differences have the jointly Gaussian law `μ`
with zero means, unit variances and common off-diagonal covariance `0 ≤ r ≤ 1`. Count the distinct
positive roots of `∑ₖ βₖ choose(n,k) yᵏ` (internal frequencies are `y/(1+y)`). The count is
integrable and its expectation is twice the integral on `(0,1)` of the positive-ray integrable
function `f(t)=√(∂ₓ∂ᵧ log K(x,y)|ₓ₌ᵧ₌ₜ)/π`, where
`K(x,y)=(1-r)∑ₖ choose(n,k)²(xy)ᵏ+r(1+x)ⁿ(1+y)ⁿ`. The zero polynomial is assigned count zero
on a null event. This includes both independent differences and perfect correlation.

Sources:
M. H. Duong, H. M. Tran and T. A. Han, *On the Expected Number of Internal Equilibria
in Random Evolutionary Games with Correlated Payoff Matrix*, Dynamic Games and Applications 9
(2019), 458–485, https://doi.org/10.1007/s13235-018-0276-4; arXiv:1708.01672v3, Lemma 3.1
(7), (9)–(11), and Theorem 3.2 (15). -/
public theorem_wanted expected_internalCount_eq_twice_integral (m : ℕ) (r : ℝ) (hr : r ∈ Icc 0 1) :
    let n := m + 1
    let μ := payoffLaw n r
    let N := fun b : EuclideanSpace ℝ (Fin (n + 1)) ↦ (internalCount n (fun i ↦ b i) : ℝ)
    let f := edelmanKostlanDensity (gameKernel n r)
    Integrable N μ ∧ IntegrableOn f (Ioi 0) ∧ (∫ b, N b ∂μ) = 2 * ∫ t in Ioo 0 1, f t

/-- With `m+2` players, jointly Gaussian differences with zero means, unit variances and common
correlation `r`, and any nonnegative odds `t`, both the density at `t` and the mean count are
nonincreasing in `r` on `[0,1]`.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, Theorems 1.1(2) and 3.4, (20). -/
public theorem_wanted density_and_mean_antitone (m : ℕ) :
    (∀ t : ℝ, 0 ≤ t → AntitoneOn
      (fun r ↦ edelmanKostlanDensity (gameKernel (m + 1) r) t) (Icc 0 1)) ∧
    AntitoneOn (expectedInternalCount (m + 1)) (Icc 0 1)

/-- In the two-strategy, `m+2`-player Gaussian model, positive roots with negative derivative
have integrable count and their mean is half the mean count of positive roots, for `0 ≤ r ≤ 1`.
Their mean is also nonincreasing in `r` on that interval. This is stated for the joint law of
the payoff differences themselves: simultaneous sign reversal preserves that law
(`payoffLaw_map_neg`). In particular it covers payoff realizations satisfying the source's
exchangeability condition without imposing a second symmetry hypothesis on this Gaussian law.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, Theorem 3.6, (21)–(23), and Corollary 3.7. -/
public theorem_wanted mean_stable_half_and_antitone (m : ℕ) :
    (∀ r ∈ Icc (0 : ℝ) 1,
      Integrable (fun b ↦ (stableInternalCount (m + 1) (fun i ↦ b i) : ℝ))
        (payoffLaw (m + 1) r) ∧
      expectedStableInternalCount (m + 1) r = expectedInternalCount (m + 1) r / 2) ∧
    AntitoneOn (expectedStableInternalCount (m + 1)) (Icc 0 1)

/-- For independent standard Gaussian differences (`r=0`), as the number `n` of co-players
increases, the mean count is asymptotic to `√(2d-1)/2`, where `d=n+1` is the player count.
Can, Duong and Pham give `√(2n)` as an asymptotic equivalent for the mean number of all real zeros;
sign symmetry gives half as many positive zeros in expectation, and `√(2n)` is asymptotic to
`√(2d-1)`. This declaration states the independent-case result without a Lean proof.

Sources:
Duong, Tran and Han, arXiv:1708.01672v3, Proposition 4.1 and Theorem 1.1(3);
Can, Duong and Pham, arXiv:2010.14198v1, Theorem 1.2, eq. (1.9), `γ = 1`. -/
public theorem_wanted independent_mean_asymptotic :
    (fun n : ℕ ↦ expectedInternalCount n 0) ~[atTop]
      (fun n ↦ Real.sqrt (2 * ((n : ℝ) + 1) - 1) / 2)

end EvolutionaryGame.CorrelatedPayoffs
