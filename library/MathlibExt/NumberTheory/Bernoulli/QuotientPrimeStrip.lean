/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import MathlibExt.NumberTheory.Bernoulli.KellnerDerivativeImplications
public import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.StripLimit

/-!
# Kellner's large part and integral first derivatives

The large prime factor count has leading constant two. Apply
`kellner_conjectures_imply_bernoulli_integral_derivative_conjectures`
to conclude that only finitely many positive indices give Bernoulli
polynomials with integer coefficients in their first derivative.
-/

namespace MetaMathlibExt

@[expose] public section

open Polynomial UniqueFactorizationMonoid

/-- **Bordellès–Luca–Moree–Shparlinski asymptotic and finiteness of integral derivatives.** For
$n \in \mathbb{N}$ let $\mathbb{D}^{+}_n$ be the product of the primes $p > \sqrt{n}$ whose
base-$p$ digit sum $s_p(n)$ satisfies $s_p(n) \ge p$, and let $\omega(m)$ be the number of
distinct prime factors of $m$. There is a real number $\kappa > 1$ with
$\omega(\mathbb{D}^{+}_n) \sim \kappa \sqrt{n} / \log n$ as $n \to \infty$, and the set of
$n \ge 1$ such that the derivative $B_n'(x)$ of the Bernoulli polynomial $B_n(x)$ has integer
coefficients is finite.

Bordellès, Luca, Moree and Shparlinski prove the asymptotic with $\kappa = 2$.

Source: Bernd C. Kellner, *On the Finiteness of Bernoulli Polynomials Whose Derivative Has Only
Integral Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.2.8, Corollary 4, quoting
Bordellès, Luca, Moree, and Shparlinski (2018), Corollary 1.6 (`jis-2024-24.2.8-cor-4`). -/
public theorem kellnerLargePartAsymptoticConjecture_and_finite_integral_derivative :
    KellnerLargePartAsymptoticConjecture ∧ (bernoulliIntegralDerivativeIndices 1).Finite := by
  have h : KellnerLargePartAsymptoticConjecture :=
    ⟨2, by norm_num, MathlibExt.NumberTheory.QuotientPrimeStrip.large_part_asymptotic⟩
  exact ⟨h, kellner_conjectures_imply_bernoulli_integral_derivative_conjectures.2 h⟩

end

end MetaMathlibExt
