/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace MetaMathlibExt

-- Use (n + 1) + 1 - 2 * k for the previous row's length so it vanishes when 2 * k = n + 2.
private theorem inner_pascal (n k : ℕ) (h : 2 * k ≤ n + 2) :
    (∑ q ∈ Finset.range (n + 2 - 2 * k + 1), (n + 2 - k).choose q)
      = 2 * (∑ q ∈ Finset.range (n + 2 - 2 * k), (n + 1 - k).choose q)
        + (if k = 0 then (0:ℕ) else (n + 1 - k).choose (k - 1)) := by
  rw [show n + 2 - k = n + 1 - k + 1 by omega, Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ', Finset.sum_add_distrib]
  rw [add_assoc, show (n + 1 - k + 1).choose 0 = (n + 1 - k).choose 0 by simp,
    ← Finset.sum_range_succ', Finset.sum_range_succ, ← add_assoc, ← two_mul]
  congr 1
  split
  · exact Nat.choose_eq_zero_of_lt (by omega)
  · exact Nat.choose_symm_of_eq_add (by omega)

/-- For all `N r : ℕ`, the sum over `k ∈ range (r + 1)` of `(N + 1 - k).choose (k - 1)`, with the
`k = 0` term replaced by `0`, equals the sum over `j ∈ range r` of `(N - j).choose j`: drop the
zero term and shift the index by one. -/
private theorem sum_shift_choose (N r : ℕ) :
    (∑ k ∈ Finset.range (r + 1), (if k = 0 then (0:ℕ) else (N + 1 - k).choose (k - 1)))
      = ∑ j ∈ Finset.range r, (N - j).choose j := by
  rw [Finset.sum_range_succ']
  simp

private theorem S_add_two (n : ℕ) :
    (∑ k ∈ Finset.range ((n + 2) / 2 + 1),
      ∑ q ∈ Finset.range (n + 2 - 2 * k + 1), (n + 2 - k).choose q)
    = 2 * (∑ k ∈ Finset.range ((n + 1) / 2 + 1),
        ∑ q ∈ Finset.range (n + 1 - 2 * k + 1), (n + 1 - k).choose q)
      + Nat.fib (n + 1) := by
  have hpascal := Finset.sum_congr (s₁ := Finset.range ((n + 2) / 2 + 1)) rfl
    fun k hk => inner_pascal n k (by have := Finset.mem_range.mp hk; omega)
  rw [hpascal, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · congr 1
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
    · intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_range] at hk
      rw [show n + 2 - 2 * k = 0 by omega, Finset.sum_range_zero]
    · intro k hk
      have := Finset.mem_range.mp hk
      rw [show n + 1 - 2 * k + 1 = n + 2 - 2 * k by omega]
  · -- The correction terms form the Fibonacci antidiagonal; terms past n / 2 vanish.
    rw [show (n + 2) / 2 = n / 2 + 1 by omega, sum_shift_choose, Nat.fib_succ_eq_sum_choose,
      ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro k _ hk
    rw [Finset.mem_range] at hk
    exact Nat.choose_eq_zero_of_lt (by omega)

/--
**A binomial double sum equal to a power of two minus a Fibonacci number.** For every natural
number $n$,

$$\sum_{k=0}^{\lfloor n/2 \rfloor} \sum_{q=0}^{n-2k} \binom{n-k}{q} = 2^{n+1} - F_{n+2},$$

where $F_m$ is the $m$-th Fibonacci number, with $F_0 = 0$ and $F_1 = 1$.

Proves `Wanted` entry `binomial_double_sum_eq_pow_sub_fib`.

Source: Denis Neiter and Amsha Proag, "Links Between Sums Over Paths in
Bernoulli's Triangles and the Fibonacci Numbers," Journal of Integer
Sequences 19 (2016), Article 16.8.3, Theorem (label theoremS2),
lines 247–252,
https://cs.uwaterloo.ca/journals/JIS/VOL19/Proag/proag3.tex
-/
theorem binomial_double_sum_eq_pow_sub_fib (n : ℕ) :
    (∑ k ∈ Finset.range (n / 2 + 1),
      ∑ q ∈ Finset.range (n - 2 * k + 1), Nat.choose (n - k) q) =
      2 ^ (n + 1) - Nat.fib (n + 2) := by
  apply Nat.eq_sub_of_add_eq
  induction n using Nat.twoStepInduction with
  | zero => simp [Nat.fib_two]
  | one => simp [Finset.sum_range_succ, Nat.fib_add_two, Nat.fib_one]
  | more n _ ih =>
    rw [S_add_two, Nat.fib_add_two (n := n + 2), pow_succ', ← ih, mul_add,
      add_assoc, ← add_assoc (Nat.fib (n + 1)), ← Nat.fib_add_two, two_mul (Nat.fib _)]

end MetaMathlibExt
