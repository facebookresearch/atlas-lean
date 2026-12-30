/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OneModDivisorDensity.FiniteAverage
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-!
# Exponential concentration for the number of prime divisors

Over a common period the generating function factors over the primes. Either sign of its
exponential parameter gives a tail bound.
-/

open Finset Real

namespace MathlibExt.NumberTheory.OneModDivisorDensity

private theorem exp_moment_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {Q : ℕ}
    (hQ : 0 < Q) (hsQ : (∏ p ∈ s, p) ∣ Q) (t : ℝ) :
    (∑ n ∈ range Q, exp (((s.filter (· ∣ n)).card : ℝ) * t)) / Q ≤
      exp ((exp t - 1) * ∑ p ∈ s, (p : ℝ)⁻¹) := by
  have h := mean_prod_prime_divisors hs hQ hsQ (fun _ ↦ exp t)
  simp only [prod_const] at h
  simp_rw [exp_nat_mul]
  rw [h, mul_sum, exp_sum]
  apply prod_le_prod₀
  · intro p hp
    have hp' : (1 : ℝ) < p := by exact_mod_cast (hs p hp).one_lt
    apply nonneg_of_mul_nonneg_left (b := (p : ℝ)) _ (zero_lt_one.trans hp')
    rw [add_mul, one_mul, div_mul_cancel₀ _ (zero_lt_one.trans hp').ne']
    linarith [exp_pos t]
  · intro p _
    simpa only [div_eq_mul_inv, add_comm] using add_one_le_exp ((exp t - 1) * (p : ℝ)⁻¹)

/-- **Exponential tail bound for divisibility counts.** Let $S$ be a finite set of primes,
$Q$ a positive multiple of their product, and $\mu=\sum_{p\in S}1/p$. For real $a,t$, the
fraction of integers $0\le n<Q$ with $t\,\#\{p\in S:p\mid n\}\ge a$ is at most
$\exp((e^t-1)\mu-a)$. -/
public theorem prime_divisor_count_tail {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) {Q : ℕ}
    (hQ : 0 < Q) (hsQ : (∏ p ∈ s, p) ∣ Q) (a t : ℝ) :
    ((range Q).filter (fun n ↦ a ≤ ((s.filter (· ∣ n)).card : ℝ) * t)).card / (Q : ℝ) ≤
      exp ((exp t - 1) * (∑ p ∈ s, (p : ℝ)⁻¹) - a) := by
  let b := (range Q).filter (fun n ↦ a ≤ ((s.filter (· ∣ n)).card : ℝ) * t)
  let w (n : ℕ) := exp (((s.filter (· ∣ n)).card : ℝ) * t)
  have hmass : (b.card : ℝ) * exp a ≤ ∑ n ∈ range Q, w n := calc
    _ = ∑ _ ∈ b, exp a := by simp
    _ ≤ ∑ n ∈ b, w n := sum_le_sum fun n hn ↦ exp_le_exp.mpr (mem_filter.mp hn).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun n _ _ ↦ (exp_pos _).le
  rw [exp_sub, le_div_iff₀ (exp_pos a)]
  change (b.card : ℝ) / Q * exp a ≤ _
  rw [div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right hmass (Nat.cast_nonneg _)).trans (exp_moment_le hs hQ hsQ t)

end MathlibExt.NumberTheory.OneModDivisorDensity
