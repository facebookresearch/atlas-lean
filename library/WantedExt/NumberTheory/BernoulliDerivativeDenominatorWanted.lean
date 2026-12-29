/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.RingTheory.Radical.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import MathlibExt.NumberTheory.Bernoulli.DifferenceDenominatorLCM
public import MathlibExt.NumberTheory.Bernoulli.IntegralDerivativeSmallIndices
public import MathlibExt.NumberTheory.Bernoulli.KellnerSondowBernoulliDenominator
public import MathlibExt.NumberTheory.Bernoulli.OddRadical
public import MathlibExt.NumberTheory.Bernoulli.PolynomialDenominatorRadical
public import MathlibExt.NumberTheory.BernoulliDerivativeDenominatorBernoulliDerivativeIntegralIff
public import MathlibExt.NumberTheory.Bernoulli.KellnerDerivativeImplications
public import MathlibExt.NumberTheory.BernoulliDerivativeDenominatorLargePartEventuallyGtDescFactorial
public import MathlibExt.NumberTheory.BernoulliDerivativeDenominatorBernoulliDiffDenominatorEqRadicalSuccProperties

/-!
# Remaining targets for Bernoulli polynomial denominators

The remaining statement concerns finiteness and inclusion of the sets of indices for which the
Bernoulli polynomial has an integral derivative of a given positive order.
-/

namespace MetaMathlibExt

@[expose] public section

open Polynomial UniqueFactorizationMonoid


/-- **Finitely many Bernoulli polynomials have an integral $k$-th derivative.** For $k \ge 1$ let
$\overline{\mathcal{S}}_k$ be the set of $n \ge 1$ such that the $k$-th derivative $B_n^{(k)}(x)$
of the Bernoulli polynomial $B_n(x)$ has integer coefficients. For every $k \ge 1$ the set
$\overline{\mathcal{S}}_k$ is finite and
$\overline{\mathcal{S}}_k \subseteq \overline{\mathcal{S}}_{k+1}$.

The paper writes $\subset$ for this inclusion; its proof gives inclusion, not strict inclusion.

Source: Bernd C. Kellner, *On the Finiteness of Bernoulli Polynomials Whose Derivative Has Only
Integral Coefficients*, Journal of Integer Sequences 27 (2024), Article 24.2.8, Theorem 14
(`jis-2024-24.2.8-thm-14`). -/
public theorem_wanted bernoulliIntegralDerivativeIndices_finite_and_mono :
    (∀ k : ℕ, 1 ≤ k → (bernoulliIntegralDerivativeIndices k).Finite) ∧
    ∀ k : ℕ, 1 ≤ k →
      bernoulliIntegralDerivativeIndices k ⊆ bernoulliIntegralDerivativeIndices (k + 1)

end

end MetaMathlibExt
