/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

/-- **Splitting a power of minus one.** For natural numbers $k \le n$, we have
$(-1)^{n-k} \cdot (-1)^k = (-1)^n$ in $\mathbb{Q}$. -/
theorem staver_sign_mul (n k : ℕ) (hk : k ≤ n) :
    (-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ k = (-1 : ℚ) ^ n := by
  rw [← pow_add, Nat.sub_add_cancel hk]

/-- **Squares of powers of minus one.** For every natural number $k$, we have
$(-1)^k \cdot (-1)^k = 1$ in $\mathbb{Q}$. -/
theorem staver_sign_sq (k : ℕ) : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
  rw [← pow_add]
  exact Even.neg_one_pow ⟨k, rfl⟩

/-- **Reflecting a power of minus one.** For natural numbers $k \le n$, we have
$(-1)^{n-k} = (-1)^n \cdot (-1)^k$ in $\mathbb{Q}$. -/
private theorem staver_sign_sub {n k : ℕ} (hk : k ≤ n) :
    (-1 : ℚ) ^ (n - k) = (-1 : ℚ) ^ n * (-1 : ℚ) ^ k := by
  rw [← staver_sign_mul n k hk, mul_assoc, staver_sign_sq, mul_one]

/-- **Reflecting a power of minus one, odd case.** If $n$ is an odd natural number and
$k \le n$ is a natural number, then $(-1)^{n-k} = -(-1)^k$ in $\mathbb{Q}$. -/
theorem staver_sign_odd {n k : ℕ} (hodd : Odd n) (hk : k ≤ n) :
    (-1 : ℚ) ^ (n - k) = -(-1 : ℚ) ^ k := by
  rw [staver_sign_sub hk, hodd.neg_one_pow, neg_one_mul]

/-- **Reflecting a power of minus one, even case.** If $n$ is an even natural number and
$k \le n$ is a natural number, then $(-1)^{n-k} = (-1)^k$ in $\mathbb{Q}$. -/
theorem staver_sign_even {n k : ℕ} (heven : Even n) (hk : k ≤ n) :
    (-1 : ℚ) ^ (n - k) = (-1 : ℚ) ^ k := by
  rw [staver_sign_sub hk, heven.neg_one_pow, one_mul]

/-- **Reflection of a reciprocal binomial sum.** For every natural number $n$ and every
$f : \mathbb{N} \to \mathbb{N} \to \mathbb{Q}$,
$\sum_{k=0}^{n} f(k, n-k) \binom{n}{k}^{-1} = \sum_{k=0}^{n} f(n-k, k) \binom{n}{k}^{-1}$
in $\mathbb{Q}$. -/
private theorem staver_sum_reflect (n : ℕ) (f : ℕ → ℕ → ℚ) :
    (∑ k ∈ Finset.range (n + 1), f k (n - k) * ((Nat.choose n k : ℚ))⁻¹) =
    ∑ k ∈ Finset.range (n + 1), f (n - k) k * ((Nat.choose n k : ℚ))⁻¹ := by
  rw [← Finset.sum_range_reflect
    (fun k => f k (n - k) * ((Nat.choose n k : ℚ))⁻¹) (n + 1)]
  apply Finset.sum_congr rfl
  intro k hk
  have hkle : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have e1 : n + 1 - 1 - k = n - k := by omega
  have e2 : n - (n - k) = k := by omega
  have e3 : Nat.choose n (n - k) = Nat.choose n k := Nat.choose_symm hkle
  rw [e1, e2, e3]

/-- **Reflection of the alternating reciprocal binomial sum.** For every natural number $n$,
$\sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k}^{-1} = \sum_{k=0}^{n} (-1)^{k} \binom{n}{k}^{-1}$
in $\mathbb{Q}$. -/
theorem staver_reflect_zero (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (n - k) * ((Nat.choose n k : ℚ))⁻¹) =
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ k * ((Nat.choose n k : ℚ))⁻¹ :=
  staver_sum_reflect n (fun _ j => (-1 : ℚ) ^ j)

/-- **Reflection of the weighted alternating reciprocal binomial sum.** For every natural
number $n$,
$\sum_{k=0}^{n} (-1)^{n-k} \, k \binom{n}{k}^{-1} =
\sum_{k=0}^{n} (-1)^{k} (n-k) \binom{n}{k}^{-1}$ in $\mathbb{Q}$. -/
theorem staver_reflect_one (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (n - k) * (k : ℚ) * ((Nat.choose n k : ℚ))⁻¹) =
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ k * ((n - k : ℕ) : ℚ) * ((Nat.choose n k : ℚ))⁻¹ :=
  staver_sum_reflect n (fun i j => (-1 : ℚ) ^ j * (i : ℚ))

/-- **Staver's identity for alternating reciprocal binomial sums.** For a natural number $n$,
let $S_0(n) = \sum_{k=0}^{n} (-1)^{n-k} \binom{n}{k}^{-1}$ and
$S_1(n) = \sum_{k=0}^{n} (-1)^{n-k} \, k \binom{n}{k}^{-1}$, computed in $\mathbb{Q}$.
If $n$ is even, then $S_1(n) = \frac{n}{2} S_0(n)$; if $n$ is odd, then $S_0(n) = 0$.

Source: Renzo Sprugnoli, "Alternating Weighted Sums of Inverses of Binomial
Coefficients," Journal of Integer Sequences 15 (2012), Article 12.6.3
(Staver's identity),
<https://cs.uwaterloo.ca/journals/JIS/VOL15/Sprugnoli/sprugnoli6.tex>.
Both parts follow by pairing `k ↔ n - k`: for odd `n`
the pairs cancel, for even `n` they average to `n/2`.
Proves `Wanted` entry `staver_identity`. -/
theorem staver_identity (n : ℕ) :
    (Even n →
      ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n - k) * (k : ℚ) * ((Nat.choose n k : ℚ))⁻¹ =
        (n : ℚ) / 2 * ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n - k) * ((Nat.choose n k : ℚ))⁻¹) ∧
    (Odd n →
      ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ (n - k) * ((Nat.choose n k : ℚ))⁻¹ = 0) := by
  have htwo : (2 : ℚ) ≠ 0 := by norm_num
  constructor
  · intro heven
    rw [div_mul_eq_mul_div, eq_div_iff htwo, mul_two]
    nth_rewrite 2 [staver_reflect_one]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [staver_sign_even heven hkn, Nat.cast_sub hkn]
    ring
  · intro hodd
    apply mul_right_cancel₀ htwo
    rw [zero_mul, mul_two]
    nth_rewrite 2 [staver_reflect_zero]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [staver_sign_odd hodd hkn, neg_mul, neg_add_cancel]

end MetaMathlibExt
