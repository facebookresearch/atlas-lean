/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GaussianBinomial
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The finite $q$-binomial theorem

Removing the first factor from the product leaves the same product with $x$ replaced by $xq$.
On the sum side, the corresponding recurrence follows from the Gaussian Pascal rule.
-/

@[expose] public section

namespace MathlibExt

open Finset

/-- **Finite $q$-binomial theorem.** For $q$ and $x$ in a commutative semiring and any natural
number $n$, the product $\prod_{i=0}^{n-1}(1+xq^i)$ equals
$\sum_{k=0}^{n}x^k q^{\binom{k}{2}}\binom{n}{k}_q$, where $\binom{n}{k}_q$ is the Gaussian
binomial coefficient.

Source: Richard P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed.,
[§1.8, equation (1.87), p. 74](https://math.mit.edu/~rstan/ec/ec1.pdf#page=74). -/
theorem prod_one_add_mul_pow_eq_sum_gaussBinom {R : Type*} [CommSemiring R] (q x : R) (n : ℕ) :
    ∏ i ∈ range n, (1 + x * q ^ i) =
      ∑ k ∈ range (n + 1), x ^ k * q ^ (k.choose 2) * gaussBinom q n k := by
  let term (n : ℕ) (x : R) (k : ℕ) := x ^ k * q ^ (k.choose 2) * gaussBinom q n k
  change _ = ∑ k ∈ range (n + 1), term n x k
  have tri (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_succ' k 1
  have step (n k : ℕ) (x : R) : term (n + 1) x (k + 1) =
      term n (x * q) (k + 1) + x * term n (x * q) k := by
    simp only [term, gaussBinom_succ_succ, tri, pow_add, mul_pow, pow_succ]
    ring
  induction n generalizing x with
  | zero => simp [term]
  | succ n ih =>
    have top : term n (x * q) (n + 1) = 0 := by
      simp [term, gaussBinom_eq_zero_of_lt q n _ n.lt_succ_self]
    -- Shifting the sum loses its constant term but gains a zero top term.
    have shift := sum_range_succ' (term n (x * q)) (n + 1)
    rw [sum_range_succ (term n (x * q)), top, add_zero] at shift
    rw [prod_range_succ']
    simp_rw [pow_succ' q, ← mul_assoc x q, ih]
    rw [sum_range_succ' (term (n + 1) x)]
    simp_rw [step, sum_add_distrib, ← mul_sum, shift]
    simp [term]
    ring

end MathlibExt
