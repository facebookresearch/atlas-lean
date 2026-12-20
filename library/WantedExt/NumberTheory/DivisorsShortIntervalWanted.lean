/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import MathlibExt.Algebra.BigOperators.PrefixSumReordering
public import MathlibExt.NumberTheory.CohenLcmGcd
public import MathlibExt.NumberTheory.DivisorsShortInterval
public import MathlibExt.NumberTheory.DivisorsShortIntervalCardUnsolvableSqAddPrimePow
public import MathlibExt.NumberTheory.DivisorsShortIntervalExistsShortIntervalDivisorCountLeOfWindowThetaSq
public import MathlibExt.NumberTheory.DivisorsShortIntervalPrimePowLargeSieve
public import MathlibExt.NumberTheory.DivisorsShortIntervalExistsShortIntervalDivisorCountSqrtWindowLe

namespace MetaMathlibExt

@[expose] public section

/-! Definitions follow the arXiv version of the paper (arXiv:2503.12146v1), which states
`D_n`, Conjecture 2, `V(n)` and `ξ(θ, η)` explicitly. Implied constants of `≪` and `≫` are
absolute: every dependence on `θ`, `η` and `ε` is displayed in the paper's bounds. Corollary 1
appears only in the journal version (INTEGERS 26 (2026), A115, PDF) and is taken from it.
Proposition 5, also only in the journal version, is proved in
`MathlibExt.NumberTheory.DivisorsShortIntervalExistsShortIntervalDivisorCountSqrtWindowLe`. -/

/-- **Letendre's bound for divisors in short intervals.** For a natural number $n$ and real numbers
$X$, $Y$, let $D_n(X, Y)$ be the number of divisors $d$ of $n$ with $X \le d \le X + Y$, let
$\tau(n)$ be the number of divisors of $n$, let $V(n)$ be the largest exponent in the prime
factorization of $n$, and let $\xi(\theta, \eta)$ be Letendre's saving exponent. There is an
absolute constant $C$ such that for all real numbers $\theta$, $\eta$ with $0 < \eta < \theta < 1$
and every integer $n \ge 2$,
$D_n(n^\theta, n^\eta) \le C \tau(n)^{1 - \xi(\theta, \eta)} V(n) \log \tau(n) /
(\theta(1 - \theta))$.

Source: Patrick Letendre, *Divisors of an Integer in a Short Interval*, INTEGERS 26 (2026),
Article A115, Theorem 1 (`integers-2026-A115-thm-1`). -/
public theorem_wanted exists_shortIntervalDivisorCount_le_letendre :
    ∃ C : ℝ, ∀ θ η : ℝ, 0 < η → η < θ → θ < 1 → ∀ n : ℕ, 2 ≤ n →
      (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) : ℝ) ≤
        C * (n.divisors.card : ℝ) ^ (1 - letendreXi θ η) *
          ((n.primeFactors.sup n.factorization : ℕ) * Real.log n.divisors.card /
            (θ * (1 - θ)))

/-- **Lower bound for constants bounding divisors in short windows.** There is an absolute
constant $c > 0$ with the following property. Let $\theta$, $\varepsilon$ and $k$ be real numbers
with $0 < \theta < 1$ and $0 < \varepsilon < \theta$, and suppose that for every integer $n \ge 1$
the number of divisors $d$ of $n$ with $n^\theta \le d \le n^\theta + n^{\theta - \varepsilon}$ is
at most $k$. Then $c \sqrt{\varepsilon} \, (\theta(1 - \theta))^{3/2} \,
\left(1 / (\theta^\theta (1 - \theta)^{1 - \theta})\right)^{1/\varepsilon} \le k$.

Source: Patrick Letendre, *Divisors of an Integer in a Short Interval*, INTEGERS 26 (2026),
Article A115, Theorem 2 (`integers-2026-A115-thm-2`). -/
public theorem_wanted exists_lower_bound_conjecture_constant :
    ∃ c : ℝ, 0 < c ∧ ∀ θ ε k : ℝ, 0 < θ → θ < 1 → 0 < ε → ε < θ →
      (∀ n : ℕ, 1 ≤ n →
        (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ (θ - ε)) : ℝ) ≤ k) →
      c * Real.sqrt ε * (θ * (1 - θ)) ^ (3 / 2 : ℝ) *
          (1 / (θ ^ θ * (1 - θ) ^ (1 - θ))) ^ (1 / ε) ≤ k


/-- **Letendre's square-root bound for divisors in short intervals.** For a natural number $n$
and real numbers $X$, $Y$, let $D_n(X, Y)$ be the number of divisors $d$ of $n$ with
$X \le d \le X + Y$, let $\tau(n)$ be the number of divisors of $n$, and let $\xi(\theta, \eta)$
be Letendre's saving exponent. There is an absolute constant $C$ such that for all real numbers
$\theta$, $\eta$ with $0 < \eta < \theta < 1$ and every integer $n \ge 2$,
$D_n(n^\theta, n^\eta) \le C \tau(n)^{1 - \xi(\theta, \eta)/2}
\sqrt{\log \tau(n) / (\theta(1 - \theta))}$.

Source: Patrick Letendre, *Divisors of an Integer in a Short Interval*, INTEGERS 26 (2026),
Article A115, Corollary 1 (`integers-2026-A115-cor-1`, journal version). -/
public theorem_wanted exists_shortIntervalDivisorCount_le_sqrt_letendre :
    ∃ C : ℝ, ∀ θ η : ℝ, 0 < η → η < θ → θ < 1 → ∀ n : ℕ, 2 ≤ n →
      (shortIntervalDivisorCount n ((n : ℝ) ^ θ) ((n : ℝ) ^ η) : ℝ) ≤
        C * (n.divisors.card : ℝ) ^ (1 - letendreXi θ η / 2) *
          Real.sqrt (Real.log n.divisors.card / (θ * (1 - θ)))

end

end MetaMathlibExt
