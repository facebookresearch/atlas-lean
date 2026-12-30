/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Nat.Factorization.Basic

/-!
# The modulus for integral power-series roots

The multiplier counts each prime divisor once. The full modulus also includes the original
factor $n$. We compute the multiplicities in both numbers, without asserting that a root exists.
-/

namespace IntegralRootScale

/-- For an integer $n \ge 2$, the modulus for the integral power-series root test is
$\mu_n = n \prod_{p \mid n} p$, where the product runs over the distinct prime divisors of $n$.
The argument `_hn` restricts the domain to the stated root degrees, although the arithmetic
expression makes sense for all natural numbers.

Source: Nadia Heninger, E. M. Rains and N. J. A. Sloane, *On the integrality of nth roots of
generating functions*, *Journal of Combinatorial Theory, Series A* 113 (2006), 1732–1745,
arXiv:math/0509316v4, §2, p. 3 (not read; unverified).

Source: ATLAS, *Detecting an integral power-series root by coefficient reduction*, definition
of the modulus (coefficient-reduction.md, lines 3–9, revision
696b1189bef69016b9ea711fa068979f635f58c8) (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (Mathlib/Data/Nat/PrimeFin.lean, lines 38 and 45,
Nat.primeFactors and Nat.mem_primeFactors_of_ne_zero)][mathlib-v4-36-0]. -/
@[expose] public def modulus (n : ℕ) (_hn : 2 ≤ n) : ℕ := n * ∏ p ∈ n.primeFactors, p

/-- For $n \ge 2$, the modulus $\mu_n$ is $n$ times the product of the distinct primes dividing
$n$. These are exactly the elements of `n.primeFactors` by `Nat.mem_primeFactors_of_ne_zero`.
For every natural number $p$, the exponent at $p$ in that product is one if $p$ is such a prime
and zero otherwise. In $\mu_n$ the exponent is the one in $n$ plus this contribution. These
formulas follow here from `Nat.factorization_prod_apply`, `Nat.Prime.factorization` and
`Nat.factorization_mul`.

Source: Nadia Heninger, E. M. Rains and N. J. A. Sloane, *On the integrality of nth roots of
generating functions*, *Journal of Combinatorial Theory, Series A* 113 (2006), 1732–1745,
arXiv:math/0509316v4, §2, p. 3 (not read; unverified).

Source: ATLAS, *Detecting an integral power-series root by coefficient reduction*, definition
of the modulus (coefficient-reduction.md, lines 3–9, revision
696b1189bef69016b9ea711fa068979f635f58c8) (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (Mathlib/Data/Nat/PrimeFin.lean, lines 38 and 45,
Nat.primeFactors and Nat.mem_primeFactors_of_ne_zero)][mathlib-v4-36-0]. -/
public theorem rules (n : ℕ) (hn : 2 ≤ n) :
    (∀ p, p ∈ n.primeFactors ↔ Nat.Prime p ∧ p ∣ n) ∧
    modulus n hn = n * (∏ p ∈ n.primeFactors, p) ∧
    (∀ p, (∏ q ∈ n.primeFactors, q).factorization p = if p ∈ n.primeFactors then 1 else 0) ∧
    (∀ p, (modulus n hn).factorization p = n.factorization p +
      if Nat.Prime p ∧ p ∣ n then 1 else 0) := by
  have hn0 : n ≠ 0 := by omega
  have hq : ∀ q ∈ n.primeFactors, q ≠ 0 := fun _ h ↦ (Nat.prime_of_mem_primeFactors h).ne_zero
  have hprod (p : ℕ) : (∏ q ∈ n.primeFactors, q).factorization p =
      if p ∈ n.primeFactors then 1 else 0 := by
    rw [Nat.factorization_prod_apply hq]
    refine (Finset.sum_congr rfl ?_).trans (Finset.sum_ite_eq' n.primeFactors p (fun _ ↦ 1))
    intro q h
    rw [(Nat.prime_of_mem_primeFactors h).factorization, Finsupp.single_apply]
  refine ⟨fun _ ↦ Nat.mem_primeFactors_of_ne_zero hn0, rfl, hprod, ?_⟩
  intro p
  rw [modulus, Nat.factorization_mul hn0 (Finset.prod_ne_zero_iff.mpr hq), Finsupp.add_apply,
    hprod]
  simp only [Nat.mem_primeFactors_of_ne_zero hn0]

end IntegralRootScale
