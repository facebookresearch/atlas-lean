/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith

/-!
# Mean truncation error in the Euler product for the totient ratio
-/

namespace Nat
open Finset

private lemma tail_bound (s : Finset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) :
    1 - ∏ p ∈ s, (1 - (p : ℝ)⁻¹) ≤ ∑ p ∈ s, (p : ℝ)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [prod_insert hp, sum_insert hp]
    have H := ih (fun q hq => hs q (mem_insert_of_mem hq))
    have hu : ∏ q ∈ s, (1 - (q : ℝ)⁻¹) ≤ 1 := prod_le_one₀
      (fun q hq => sub_nonneg.mpr
        (inv_le_one_of_one_le₀ (by exact_mod_cast hs q (mem_insert_of_mem hq))))
      (fun q _ => sub_le_self _ (by positivity))
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ (p : ℝ)⁻¹ by positivity)]

private lemma point {n M N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    |(∏ p ∈ n.primeFactors.filter (· ≤ M), (1 - (p : ℝ)⁻¹)) - n.totient / (n : ℝ)| ≤
      ∑ p ∈ Ioc M N, if p ∣ n then (p : ℝ)⁻¹ else 0 := by
  classical
  let S := n.primeFactors.filter (· ≤ M)
  let T := n.primeFactors.filter (fun p => ¬ p ≤ M)
  let A := ∏ p ∈ S, (1 - (p : ℝ)⁻¹)
  let B := ∏ p ∈ T, (1 - (p : ℝ)⁻¹)
  have hfull : (n.totient : ℝ) = n * (A*B) := by
    rw [show A*B = ∏ p ∈ n.primeFactors, (1-(p : ℝ)⁻¹) from prod_filter_mul_prod_filter_not ..]
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using congrArg (fun x : ℚ => (x : ℝ)) (totient_eq_mul_prod_factors n)
  have range_val {s : Finset ℕ} (h : s ⊆ n.primeFactors) :
      0 ≤ (∏ p ∈ s, (1-(p : ℝ)⁻¹)) ∧ (∏ p ∈ s, (1-(p : ℝ)⁻¹)) ≤ 1 := by
    have H (p : ℕ) (hp : p ∈ s) : 0 ≤ 1-(p : ℝ)⁻¹ := sub_nonneg.mpr
      (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_mem_primeFactors (h hp)))
    exact ⟨prod_nonneg H, prod_le_one₀ H (fun _ _ => sub_le_self _ (by positivity))⟩
  have hA := range_val (s := S) (filter_subset ..)
  have hB := range_val (s := T) (filter_subset ..)
  have hT : T ⊆ Ioc M N := fun p hp =>
    mem_Ioc.mpr ⟨lt_of_not_ge (mem_filter.mp hp).2, (le_of_mem_primeFactors
      (mem_filter.mp hp).1).trans hnN⟩
  change |A - _| ≤ _
  rw [hfull, mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne'), ← mul_one_sub,
    abs_of_nonneg (mul_nonneg hA.1 (sub_nonneg.mpr hB.2))]
  calc _ ≤ 1-B := mul_le_of_le_one_left (sub_nonneg.mpr hB.2) hA.2
       _ ≤ ∑ p ∈ T, (p : ℝ)⁻¹ := tail_bound _
         (fun p hp => pos_of_mem_primeFactors (mem_filter.mp hp).1)
       _ ≤ _ := by
         rw [← sum_filter]; apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
         intro p hp; exact mem_filter.mpr ⟨hT hp, dvd_of_mem_primeFactors (mem_filter.mp hp).1⟩

/-- **Mean truncation error for the totient ratio.** For $1\le M\le N$, omit from the Euler
product for $\varphi(n)/n$ all prime factors larger than $M$. The sum of the absolute errors
for $1\le n\le N$ is at most $N/M$, hence the mean error is at most $1/M$.

Source: E. Kowalski, [*An introduction to probabilistic number theory*](https://people.math.ethz.ch/~kowalski/probabilistic-number-theory.pdf), 10 May 2021, §1.4, proof of Proposition 1.4.1, pp. 15–16, estimate of the truncation error. -/
public theorem totient_ratio_truncation {M N : ℕ} (hM : 0 < M) (hN : M ≤ N) :
    (∑ i ∈ range N, |(∏ p ∈ (i+1).primeFactors.filter (· ≤ M), (1-(p : ℝ)⁻¹)) -
      (i+1).totient / (i+1 : ℕ)|) ≤ (N : ℝ) / M := by
  calc
    _ ≤ ∑ i ∈ range N, ∑ p ∈ Ioc M N, if p ∣ i+1 then (p : ℝ)⁻¹ else 0 :=
      sum_le_sum fun i hi => point (by omega) (mem_range.mp hi)
    _ = ∑ p ∈ Ioc M N, (N/p : ℕ) * (p : ℝ)⁻¹ := by
      rw [sum_comm]; apply sum_congr rfl; intro p _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples]
    _ ≤ (N : ℝ) * ∑ p ∈ Ioc M N, ((p : ℝ)^2)⁻¹ := by
      rw [mul_sum]; apply sum_le_sum; intro p _
      calc _ ≤ ((N : ℝ)/p) * (p : ℝ)⁻¹ :=
             mul_le_mul_of_nonneg_right Nat.cast_div_le (by positivity)
           _ = _ := by ring
    _ ≤ _ := by
      have H := sum_Ioc_inv_sq_le_sub (α := ℝ) hM.ne' hN
      rw [div_eq_mul_inv]; gcongr; exact H.trans (sub_le_self _ (by positivity))

end Nat
