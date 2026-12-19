/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.LinearCombination

/-!
# The symmetric Pascal identity for sums of even powers

## References

* J. Sondow and E. Tsukerman, [*The p-adic order of power sums, the Erdős–Moser equation, and Bernoulli numbers*](https://arxiv.org/abs/1401.0322v1),
  Theorem 2, p. 6.
-/

namespace MetaMathlibExt

open Finset

private lemma symmetric_binomial (x : ℤ) (n : ℕ) (he : Even n) :
    (x+1)^n + (x-1)^n = 2*(∑ j ∈ (range n).filter Even, x^j * n.choose j) + 2*x^n := by
  have H : (x+1)^n + (-x+1)^n = 2*∑ j ∈ (range (n+1)).filter Even, x^j * n.choose j := by
    rw [add_pow,add_pow,sum_filter,Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro j _
    rcases Nat.even_or_odd j with h|h
    · simp [h,h.neg_pow,two_mul]
    · simp [Nat.not_even_iff_odd.mpr h,h.neg_pow]
  have hneg : -x+1 = -(x-1) := by ring
  rw [hneg,he.neg_pow] at H
  rw [range_add_one, filter_insert,ite_eq_left he,sum_insert (by simp),Nat.choose_self] at H
  push_cast at H; linear_combination H

/-- **Symmetric Pascal identity for even power sums.** Write $S_j(a)=\sum_{i=1}^a i^j$,
including $S_0(a)=a$. For every $a\ge0$ and even $n\ge2$, twice the sum of
$\binom{n}{j}S_j(a)$ over even $0\le j<n$ equals $(a+1)^n-a^n-1$.

Source: J. Sondow and E. Tsukerman, [*The p-adic order of power sums, the Erdős–Moser equation, and Bernoulli numbers*](https://arxiv.org/abs/1401.0322v1),
Theorem 2, p. 6. -/
public theorem symmetric_pascal_even_power_sum (a n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    2 * (∑ j ∈ (range n).filter Even, (n.choose j : ℤ) * ∑ i ∈ range a, ((i:ℤ)+1)^j) =
      ((a:ℤ)+1)^n - (a:ℤ)^n - 1 := by
  induction a with
  | zero => simp [zero_pow (by omega : n ≠ 0)]
  | succ a ih =>
    simp_rw [sum_range_succ (f := fun i : ℕ ↦ ((i:ℤ)+1)^_) a, mul_add, sum_add_distrib]
    rw [mul_add,ih]; push_cast
    have H := symmetric_binomial ((a:ℤ)+1) n he
    simp only [add_sub_cancel_right] at H
    conv in (∑ j ∈ _, _ * _) => enter [2,j]; rw [mul_comm]
    linear_combination H.symm

end MetaMathlibExt
