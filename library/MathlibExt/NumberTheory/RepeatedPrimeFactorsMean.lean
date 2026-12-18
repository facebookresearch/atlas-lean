/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Choose.Factorization

/-!
# The mean number of repeated prime factors
-/

namespace ArithmeticFunction
open Finset

/-- **Repeated prime factors on average.** Among the integers from $1$ to $N$, counting each
prime occurrence beyond its first appearance gives at most $N$ occurrences altogether. Equivalently,
the sum of $\Omega(n)$, counting multiplicity, exceeds the sum of $\omega(n)$, counting distinct
primes, by at most $N$.

Source: posed as an exercise in T. Tao, [*254A, Notes 1: Elementary multiplicative number theory*](https://terrytao.wordpress.com/2014/11/23/254a-notes-1-elementary-multiplicative-number-theory/), §4, Exercise 46(i), case $k=1$. The explicit bound is derived here. -/
public theorem sum_cardFactors_le_add_distinct (N : ℕ) :
    ∑ n ∈ range N, cardFactors (n + 1) ≤ N + ∑ n ∈ range N, cardDistinctFactors (n + 1) := by
  let T := Ico 2 (N+2)
  let S := T.filter Nat.Prime
  have hs {m : ℕ} (hm : m ≤ N) : m.primeFactors ⊆ S := by
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    have := Nat.le_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h.two_le, by omega⟩, h⟩
  have mult (k : ℕ) (hk : k ∈ range N) : cardFactors (k+1) = ∑ p ∈ S, (k+1).factorization p := by
    rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    apply sum_subset (hs (mem_range.mp hk))
    intro p hp hnot
    simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] using hnot
  have dist (k : ℕ) (hk : k ∈ range N) :
      cardDistinctFactors (k+1) = ∑ p ∈ S, if p ∣ k+1 then 1 else 0 := by
    rw [cardDistinctFactors_eq_card_primeFactors, ← card_filter]
    congr 1; ext p; rw [mem_filter]; constructor
    · intro h; exact ⟨hs (mem_range.mp hk) h, Nat.dvd_of_mem_primeFactors h⟩
    · intro h; exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp h.1).2, h.2, by omega⟩
  have hf (k p : ℕ) : ∑ i ∈ range k, (i+1).factorization p = k.factorial.factorization p := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih, Nat.factorial_succ,
        Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply, add_comm]
  rw [sum_congr rfl mult, sum_congr rfl dist, sum_comm, sum_comm (s := range N)]
  simp_rw [hf, ← card_filter, Nat.card_multiples]
  let gap (p : ℕ) := N/(p-1) - N/p
  have telescope (k : ℕ) : (∑ p ∈ Ico 2 (k+2), gap p) + N/(k+1) = N := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_Ico_succ_top (by omega)]
      have hle : N/(k+2) ≤ N/(k+1) := Nat.div_le_div_left (by omega) (by omega)
      change (∑ p ∈ Ico 2 (k+2), gap p) + (N/(k+1)-N/(k+2)) + N/(k+2) = N
      omega
  have hgap : ∑ p ∈ S, gap p ≤ N := (sum_le_sum_of_subset (filter_subset _ _)).trans
    (show (∑ p ∈ T, gap p) ≤ N from (Nat.le_add_right _ _).trans_eq (telescope N))
  calc
    _ ≤ ∑ p ∈ S, (gap p + N/p) := sum_le_sum fun p hp => by
      have h := (mem_filter.mp hp).2
      have hle := Nat.factorization_factorial_le_div_pred h N
      have hdiv : N/p ≤ N/(p-1) := Nat.div_le_div_left (by omega) (by have := h.two_le; omega)
      dsimp [gap]; omega
    _ ≤ _ := by rw [sum_add_distrib]; omega

end ArithmeticFunction
