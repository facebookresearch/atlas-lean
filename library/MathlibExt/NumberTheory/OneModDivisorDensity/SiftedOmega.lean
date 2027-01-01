/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OneModDivisorDensity.Concentration
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.NumberTheory.RepeatedPrimeFactorsMean
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Linarith

/-!
# Prime factors of a greatest common divisor

Over a complete period, the average number of prime factors beyond the first occurrence of
each prime is at most one. For $n\ne 0$, the greatest common divisor of $n$ and $L$ has no more
repeated prime factors than $n$.
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensity

open Finset ArithmeticFunction

private theorem distinct_le_total (n : ℕ) : cardDistinctFactors n ≤ cardFactors n := by
  rw [cardDistinctFactors_eq_length_dedup_primeFactorsList, cardFactors_apply]
  exact (List.dedup_sublist _).length_le

private def excess (n : ℕ) := cardFactors n - cardDistinctFactors n

private theorem excess_mono {d n : ℕ} (hd : d ∣ n) (hn : n ≠ 0) : excess d ≤ excess n := by
  obtain ⟨k, rfl⟩ := hd
  have hd0 := left_ne_zero_of_mul hn
  have hk0 := right_ne_zero_of_mul hn
  simp only [excess, cardFactors_mul hd0 hk0, cardDistinctFactors_eq_card_primeFactors,
    Nat.primeFactors_mul hd0 hk0]
  have hdle := distinct_le_total d
  have hkle := distinct_le_total k
  simp only [cardDistinctFactors_eq_card_primeFactors] at hdle hkle
  have hu := card_union_le d.primeFactors k.primeFactors
  omega

private theorem sum_excess_gcd_le {L Q : ℕ} (hLQ : L ∣ Q) :
    ∑ n ∈ range Q, excess (n.gcd L) ≤ Q := by
  have hshift : ∑ n ∈ range Q, excess (n.gcd L) = ∑ n ∈ range Q, excess ((n + 1).gcd L) := by
    have he := sum_range_succ' (fun n ↦ excess (n.gcd L)) Q
    rw [sum_range_succ, Nat.gcd_eq_right hLQ, Nat.gcd_zero_left] at he
    omega
  rw [hshift]
  apply (sum_le_sum (fun n _ ↦ excess_mono (Nat.gcd_dvd_left (n + 1) L) (Nat.succ_ne_zero n))).trans
  have h := sum_cardFactors_le_add_distinct Q
  have he : (∑ i ∈ range Q, excess (i + 1)) + (∑ i ∈ range Q, cardDistinctFactors (i + 1)) =
      ∑ i ∈ range Q, cardFactors (i + 1) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ ↦ Nat.sub_add_cancel (distinct_le_total (i + 1)))
  omega

private theorem excess_tail {L Q : ℕ} (hQ : 0 < Q) (hLQ : L ∣ Q) {v : ℝ} (hv : 0 < v) :
    ((range Q).filter (fun n ↦ v < (excess (n.gcd L) : ℝ))).card / (Q : ℝ) ≤ 1 / v := by
  classical
  let s := (range Q).filter (fun n ↦ v < (excess (n.gcd L) : ℝ))
  have h1 : (s.card : ℝ) * v ≤ ∑ n ∈ range Q, (excess (n.gcd L) : ℝ) := calc
    _ = ∑ _ ∈ s, v := by simp
    _ ≤ ∑ n ∈ s, (excess (n.gcd L) : ℝ) := sum_le_sum (fun n hn ↦ (mem_filter.mp hn).2.le)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ ↦ Nat.cast_nonneg _)
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr hQ) hv, one_mul]
  exact h1.trans (by exact_mod_cast sum_excess_gcd_le hLQ)

private theorem distinct_gcd {L : ℕ} (hL : 0 < L) (n : ℕ) :
    cardDistinctFactors (n.gcd L) = (L.primeFactors.filter (· ∣ n)).card := by
  rw [cardDistinctFactors_eq_card_primeFactors]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, Nat.dvd_gcd_iff, mem_filter]
  have hn : n.gcd L ≠ 0 := (Nat.gcd_pos_of_pos_right n hL).ne'
  have hL' : L ≠ 0 := hL.ne'
  tauto

/-- **Concentration with repeated prime factors.** Let $Q$ be a positive multiple of $L>0$ and
let $\mu$ denote the sum of the reciprocals of the prime divisors of $L$. For $u\in\mathbb R$
and $v,t>0$, the fraction of $n<Q$ for which $\gcd(n,L)$ has more than $u+v$ prime factors
with multiplicity is at most $\exp((e^t-1)\mu-tu)+1/v$. -/
public theorem gcd_factor_count_tail {L Q : ℕ} (hL : 0 < L) (hQ : 0 < Q) (hLQ : L ∣ Q)
    (u : ℝ) {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    ((range Q).filter (fun n ↦ u + v < (cardFactors (n.gcd L) : ℝ))).card / (Q : ℝ) ≤
      Real.exp ((Real.exp t - 1) * (∑ p ∈ L.primeFactors, (p : ℝ)⁻¹) - t * u) + 1 / v := by
  classical
  let A := (range Q).filter (fun n ↦ t * u ≤ ((L.primeFactors.filter (· ∣ n)).card : ℝ) * t)
  let B := (range Q).filter (fun n ↦ v < (excess (n.gcd L) : ℝ))
  have hsub : (range Q).filter (fun n ↦ u + v < (cardFactors (n.gcd L) : ℝ)) ⊆ A ∪ B := by
    intro n hn
    obtain ⟨hN, homega⟩ := mem_filter.mp hn
    simp only [A, B, mem_union, mem_filter, hN, true_and]
    by_cases hx : u ≤ (cardDistinctFactors (n.gcd L) : ℝ)
    · left
      rw [← distinct_gcd hL, mul_comm t]
      exact mul_le_mul_of_nonneg_right hx ht.le
    · right
      have he := Nat.sub_add_cancel (distinct_le_total (n.gcd L))
      change excess (n.gcd L) + cardDistinctFactors (n.gcd L) = cardFactors (n.gcd L) at he
      have he' := congrArg (fun k : ℕ ↦ (k : ℝ)) he
      push_cast at he'
      linarith
  have hc := (card_le_card hsub).trans (card_union_le A B)
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg Q : 0 ≤ (Q : ℝ))).trans
  rw [Nat.cast_add, add_div]
  exact add_le_add (prime_divisor_count_tail (fun p hp ↦ Nat.prime_of_mem_primeFactors hp) hQ
    ((Nat.prod_primeFactors_dvd L).trans hLQ) (t * u) t) (excess_tail hQ hLQ hv)

end MathlibExt.NumberTheory.OneModDivisorDensity
