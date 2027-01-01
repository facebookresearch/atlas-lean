/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.WeightedDirichletConvolutionBFreeDivisorSumAsymptotic
import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.BigOperators.HomogeneousGeomSum
public import MathlibExt.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import MathlibExt.NumberTheory.ArithmeticFunction.WeightedDirichletConvolution
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.WeightedDirichletConvolution
public import MathlibExt.NumberTheory.WeightedDirichletConvolutionBFreeCoprimeIndicatorMulMoebius
public import MathlibExt.NumberTheory.WeightedDirichletBFreeMoebius
public import MathlibExt.NumberTheory.WeightedDirichletConvolutionKFreeDivisorSumAsymptotic

namespace MetaMathlibExt

open ArithmeticFunction Filter Asymptotics
open scoped ArithmeticFunction.Moebius

@[expose] public section

open scoped Classical in
/-- **Values of the $B_\kappa$-free indicator.** Let $\kappa$ be a function from the natural
numbers to the natural numbers. For every natural number $n$, the indicator $q_{B_\kappa}$ of
$B_\kappa$-free integers satisfies $q_{B_\kappa}(n) = 1$ if $n \ne 0$ and no $p^{\kappa(p)}$ with
$p$ prime divides $n$, and $q_{B_\kappa}(n) = 0$ otherwise.

Source: André Pierro de Camargo, *Weighted Summation of Dirichlet Convolutions and Applications
to Some Divisor Problems over k-Free and B-Free Integers*, INTEGERS 24 (2024), Article A75,
Equations (11), (12). -/
public theorem bFreeIndicator_apply (κ : ℕ → ℕ) (n : ℕ) :
    bFreeIndicator κ n = if n ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ^ κ p ∣ n then 1 else 0 :=
  rfl

open scoped Classical in
/-- **The prime power $p^{\kappa(p)}$ is not $B_\kappa$-free.** Let $\kappa$ be a function from
the natural numbers to the natural numbers and let $p$ be a prime. Then the indicator
$q_{B_\kappa}$ of $B_\kappa$-free integers satisfies $q_{B_\kappa}(p^{\kappa(p)}) = 0$.

No positivity of $\kappa(p)$ is assumed; for $\kappa(p) = 0$ the statement is
$q_{B_\kappa}(1) = 0$.

Source: André Pierro de Camargo, *Weighted Summation of Dirichlet Convolutions and Applications
to Some Divisor Problems over k-Free and B-Free Integers*, INTEGERS 24 (2024), Article A75,
Equation (12). -/
public theorem bFreeIndicator_prime_pow {κ : ℕ → ℕ} {p : ℕ} (hp : p.Prime) :
    bFreeIndicator κ (p ^ κ p) = 0 := by
  have : ¬ (p ^ κ p ≠ 0 ∧ ∀ q : ℕ, q.Prime → ¬ q ^ κ q ∣ p ^ κ p) := by
    rintro ⟨-, h⟩
    exact h p hp dvd_rfl
  rw [bFreeIndicator_apply, ite_eq_right_iff]
  intro hc
  exact absurd hc this

end

end MetaMathlibExt
