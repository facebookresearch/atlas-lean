/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Combinatorics.Enumerative.FubiniNumber
public import MathlibExt.Combinatorics.Enumerative.SignedStirlingFirst
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import MathlibExt.Combinatorics.Enumerative.StirlingMatrices

@[expose] public section

namespace MetaMathlibExt

private theorem stirling_key (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), signedStirlingFirst n i * (fubiniNumber i : ℤ) =
      (Nat.factorial n : ℤ) := by
  have h : ∀ i ∈ Finset.range (n + 1), signedStirlingFirst n i * (fubiniNumber i : ℤ) =
      ∑ k ∈ Finset.range (n + 1),
        signedStirlingFirst n i * (Nat.stirlingSecond i k : ℤ) * (Nat.factorial k : ℤ) := by
    intro i hi
    rw [fubiniNumber_eq_sum, Finset.sum_subset (Finset.range_subset_range.2 (Finset.mem_range.1 hi))
      fun k _ hk => by rw [Nat.stirlingSecond_eq_zero_of_lt (by simpa using hk), zero_mul]]
    simp only [Nat.cast_sum, Nat.cast_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_signedStirlingFirst_mul_stirlingSecond, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.self_mem_range_succ, ite_true]

/-- **Alternating recurrence for the Fubini numbers.** For every natural number $n$, the Fubini
number $F(n)$ satisfies

$$F(n) = n! - \sum_{j=1}^{n} s(n, n-j)\, F(n-j),$$

where $s(n, k)$ is the signed Stirling number of the first kind.

Proves `Wanted` entry `fubini_eq_factorial_sub_sum_signed_stirling`.

Source: Benjamin Schreyer, "Rigged Horse Numbers and their Modular
Periodicity," Journal of Integer Sequences 28 (2025), Article 25.4.1,
Corollary (label cor:auseful), lines 253–257,
https://cs.uwaterloo.ca/journals/JIS/VOL28/Schreyer/schreyer7.tex -/
theorem fubiniNumber_eq_factorial_sub_sum_signed_stirling (n : ℕ) : (fubiniNumber n : ℤ) =
    (Nat.factorial n : ℤ) -
      ∑ j ∈ Finset.Icc 1 n, signedStirlingFirst n (n - j) * (fubiniNumber (n - j) : ℤ) := by
  have hrefl := Finset.sum_Ico_reflect
    (fun i => signedStirlingFirst n i * (fubiniNumber i : ℤ)) 1 (le_refl (n + 1))
  rw [Finset.Ico_add_one_right_eq_Icc, Nat.sub_self, Nat.add_sub_cancel,
    Nat.Ico_zero_eq_range] at hrefl
  rw [hrefl, ← stirling_key, Finset.sum_range_succ, signedStirlingFirst_self, one_mul,
    add_sub_cancel_left]

end MetaMathlibExt
