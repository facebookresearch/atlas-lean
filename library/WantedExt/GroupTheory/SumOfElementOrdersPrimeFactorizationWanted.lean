/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Field.Rat
public import MathlibExt.GroupTheory.SumOfElementOrdersPrimePower

open scoped BigOperators

public section

namespace WantedExt.GroupTheory.SumOfElementOrdersPrimeFactorizationWanted

/-- **Prime-factorization formula for a cyclic order sum.** Let $G$ be a finite cyclic group
of order $n=\prod_{i=1}^r p_i^{a_i}$, where the $p_i$ are distinct primes and the $a_i$ are
positive integers. The sum $\psi(G)$ of the orders of the elements of $G$ satisfies
$\psi(G)=\prod_{i=1}^r \frac{p_i^{2a_i+1}+1}{p_i+1}$, with both products evaluated in
$\mathbb{Q}$. When $r=0$, the empty products give $n=1$ and $\psi(G)=1$.
The formula holds because $G$ is cyclic, although its terms do not refer to that hypothesis.

Source: M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of
element orders*, arXiv:1904.03340, Lemma 1.2(1),(4). -/
theorem_wanted sum_of_element_orders_eq_prod_prime_power_factors
    (G : Type*) [Group G] [Fintype G] [_h : IsCyclic G]
    (r : ℕ) (p a : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime) (hdistinct : Function.Injective p) (ha : ∀ i, 1 ≤ a i)
    (hcard : (Fintype.card G : ℚ) = ∏ i, (p i : ℚ) ^ (a i)) :
    (Group.sumOfElementOrders G : ℚ) =
      ∏ i, (((p i : ℚ) ^ (2 * a i + 1) + 1) / ((p i : ℚ) + 1))

end WantedExt.GroupTheory.SumOfElementOrdersPrimeFactorizationWanted
