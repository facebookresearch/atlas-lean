/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.Products
public import MathlibExt.NumberTheory.EvenPseudoprimeSum.Harmonic
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An Euler product bound from the logarithmic moment

Enlarge a finite set of integers to include all their divisors.
This permits division by each prime in turn. Summing the resulting
exponent bounds with logarithmic weights gives an upper bound on
the product in terms of a sum over the permitted primes.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

variable {s t : Finset ℕ}

/-- Expand the logarithm over any finite set containing the prime
factors, using `Real.log_nat_eq_sum_factorization`. -/
theorem log_expand {n : ℕ} (ht : n.primeFactors ⊆ t) :
    log n = ∑ p ∈ t, (n.factorization p : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization]
  exact Finsupp.sum_of_support_subset _ (by rwa [Nat.support_factorization]) _ (fun _ _ => by simp)

private theorem weighted_sum (ht : ∀ p ∈ t, Nat.Prime p)
    (hs : ∀ n ∈ s, n ∈ Nat.factoredNumbers t) (hd : ∀ n ∈ s, ∀ m, m ∣ n → m ∈ s) :
    (∑ n ∈ s, log n / n) ≤ (∑ n ∈ s, 1 / (n : ℝ)) * ∑ p ∈ t, log p / (p - 1) := by
  have he (n : ℕ) (hn : n ∈ s) :
      log n / n = ∑ p ∈ t, (n.factorization p : ℝ) / n * log p := by
    rw [log_expand (Nat.primeFactors_subset_of_mem_factoredNumbers (hs n hn)), sum_div]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl he, sum_comm, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have h := ht p hp
  have hn : ∀ n ∈ s, 1 ≤ n :=
    fun n hm => Nat.one_le_iff_ne_zero.mpr (Nat.ne_zero_of_mem_factoredNumbers (hs n hm))
  have hpos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast h.one_lt)
  rw [← sum_mul, ← mul_div_assoc, le_div_iff₀ hpos, mul_right_comm, mul_comm _ ((p : ℝ) - 1)]
  exact mul_le_mul_of_nonneg_right (exponent_mean hn hd h) (log_natCast_nonneg p)

private theorem finite_bound (ht : ∀ p ∈ t, Nat.Prime p)
    (hs : ∀ n ∈ s, n ∈ Nat.factoredNumbers t) (hd : ∀ n ∈ s, ∀ m, m ∣ n → m ∈ s) :
    (∑ n ∈ s, 1 / (n : ℝ)) ≤ 2 * (1 + ∑ p ∈ t, log p / (p - 1)) := by
  have h := triangle (s := s) (fun n hn =>
    Nat.one_le_iff_ne_zero.mpr (Nat.ne_zero_of_mem_factoredNumbers (hs n hn)))
  simp only [add_div, sum_add_distrib] at h
  have hpos : 0 ≤ ∑ p ∈ t, log p / (p - 1) := by
    apply sum_nonneg
    intro p hp
    exact div_nonneg (log_natCast_nonneg p) (sub_nonneg.mpr (by exact_mod_cast (ht p hp).one_lt.le))
  have hw := weighted_sum ht hs hd
  by_contra! hlt
  have ha : 0 < (∑ n ∈ s, 1 / (n : ℝ)) := lt_trans (by positivity) hlt
  nlinarith only [h, hw, mul_lt_mul_of_pos_left hlt ha]

/-- For any finite set of primes the product of `p/(p-1)` is at most
twice one plus twice the sum of `log p/(p-1)` over the same primes. -/
theorem product_bound (ht : ∀ p ∈ t, Nat.Prime p) :
    (∏ p ∈ t, (p : ℝ) / (p - 1)) ≤ 2 * (1 + ∑ p ∈ t, log p / (p - 1)) := by
  apply (product_iff ht _).mpr
  intro s hs
  let u := s.biUnion Nat.divisors
  have sub : s ⊆ u := fun n hn => mem_biUnion.mpr
    ⟨n, hn, Nat.mem_divisors.mpr ⟨dvd_refl _, Nat.ne_zero_of_mem_factoredNumbers (hs n hn)⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    (finite_bound ht ?_ ?_)
  · intro n hn
    obtain ⟨a, ha, hd⟩ := mem_biUnion.mp hn
    exact Nat.mem_factoredNumbers_of_dvd (hs a ha) (Nat.mem_divisors.mp hd).1
  intro n hn m hm
  obtain ⟨a, ha, hd⟩ := mem_biUnion.mp hn
  obtain ⟨he, hne⟩ := Nat.mem_divisors.mp hd
  exact mem_biUnion.mpr ⟨a, ha, Nat.mem_divisors.mpr ⟨hm.trans he, hne⟩⟩

end MathlibExt.NumberTheory.EvenPseudoprimeSum
