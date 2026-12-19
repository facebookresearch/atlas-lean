/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Deterministic truncation of the number of distinct prime factors
-/

namespace Nat
open Finset

open scoped Classical in
/-- **Product bound for large prime divisors.** For a positive integer $n$ and a nonnegative
real threshold $T$, let $r$ count the distinct prime divisors $p\ge T$ of $n$. Then $T^r\le n$.

Source: E. Kowalski, [*An introduction to probabilistic number theory*](https://people.math.ethz.ch/~kowalski/probabilistic-number-theory.pdf), 10 May 2021, §2.3, Step 1 after (2.8), p. 28. The threshold formulation is derived here. -/
public theorem threshold_pow_card_large_primeFactors {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 ≤ T) :
    T ^ (n.primeFactors.filter (fun p : ℕ => T ≤ (p : ℝ))).card ≤ n := by
  let S := n.primeFactors.filter (fun p : ℕ => T ≤ (p : ℝ))
  have hd : (∏ p ∈ S, p) ∣ n := (Finset.prod_dvd_prod_of_subset _ _ _
    (show S ⊆ n.primeFactors from filter_subset ..)).trans (prod_primeFactors_dvd n)
  calc _ = ∏ _p ∈ S, T := by rw [prod_const]
       _ ≤ ∏ p ∈ S, (p : ℝ) := prod_le_prod₀ (fun _ _ => hT) (fun p hp => (mem_filter.mp hp).2)
       _ ≤ _ := by rw [← Nat.cast_prod]; exact_mod_cast le_of_dvd hn hd

open scoped Classical in
/-- **Truncating distinct prime factors at a power threshold.** If $1\le n\le N$, $N>1$, and
$\alpha>0$, at most $1/\alpha$ distinct prime divisors of $n$ are at least $N^\alpha$. Thus
removing all such primes from the count of distinct prime factors changes it by at most
$1/\alpha$, for every $n$, not only on average.

Source: E. Kowalski, [*An introduction to probabilistic number theory*](https://people.math.ethz.ch/~kowalski/probabilistic-number-theory.pdf), 10 May 2021, §2.3, Step 1, between (2.8) and (2.9), p. 28. -/
public theorem primeFactor_truncation_error {n N : ℕ} (hn : 0 < n) (hle : n ≤ N) (hN : 1 < N)
    {α : ℝ} (ha : 0 < α) :
    (n.primeFactors.card : ℝ) - (n.primeFactors.filter (fun p : ℕ => (p : ℝ) < (N : ℝ) ^ α)).card ≤
      1 / α := by
  let T := (N : ℝ)^α
  let S := n.primeFactors.filter fun p : ℕ => T ≤ (p : ℝ)
  have hr : (S.card : ℝ) ≤ 1/α := by
    apply (le_div_iff₀ ha).mpr
    have hb : (1 : ℝ) < N := by exact_mod_cast hN
    apply (Real.rpow_le_rpow_left_iff hb).mp
    rw [mul_comm, Real.rpow_mul_natCast (by positivity), Real.rpow_one]
    exact (threshold_pow_card_large_primeFactors hn (show 0 ≤ T by positivity)).trans
      (by exact_mod_cast hle)
  have H := card_filter_add_card_filter_not (s := n.primeFactors) (p := fun p : ℕ => T ≤ p)
  simp only [not_le] at H
  change _ - ((n.primeFactors.filter fun p : ℕ => (p : ℝ) < T).card : ℝ) ≤ _
  have hh : (S.card : ℝ) + ((n.primeFactors.filter fun p : ℕ => (p : ℝ) < T).card : ℝ) =
      n.primeFactors.card := by exact_mod_cast H
  linarith

end Nat
