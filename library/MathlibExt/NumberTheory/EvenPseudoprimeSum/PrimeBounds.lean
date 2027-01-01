/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EvenPseudoprimeSum.OrderSum
public import MathlibExt.NumberTheory.EvenPseudoprimeSum.Theta
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the largest-prime estimates

Through 262143 apply the finite order estimate. From 262144 on,
sum the terms of the pointwise bound separately. The combined
bound here concerns only the range starting at 1024.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

open Finset Real

private theorem middle_sum (s : Finset ℕ)
    (h : ∀ p ∈ s, Allowed p ∧ 1024 ≤ p ∧ p < 262144) :
    (∑ p ∈ s, coefficient p / ((p : ℝ) * orderOf (2 : ZMod p))) ≤
      (4 / 3 + 14 / 4) * (271 / 1000000) := by
  calc
    _ ≤ ∑ p ∈ s, (4 / 3 + 14 / 4) * (1 / ((p : ℝ) * orderOf (2 : ZMod p))) := by
      apply sum_le_sum
      intro p hp
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (coefficient_short (h p hp).2.2) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (middle_bounds s h).1.le (by norm_num)

private theorem tail_sum (s : Finset ℕ)
    (h : ∀ p ∈ s, Allowed p ∧ 262144 ≤ p) :
    (∑ p ∈ s, coefficient p / ((p : ℝ) * orderOf (2 : ZMod p))) ≤
      0.72 * ((11 / 3) * 1.39 / 1536 + (384 + 550) * 0.7 / 262144) := by
  have h₁ := theta_bound s fun p hp => ⟨(h p hp).1.prime, (h p hp).2⟩
  have h₂ := order_bound s fun p hp => (h p hp).1
  refine (sum_le_sum (s := s) (fun p hp =>
    pointwise (h p hp).2 (h p hp).1.odd.pos)).trans ?_
  rw [← mul_sum, sum_add_distrib, ← sum_div, ← sum_div]
  linarith only [h₁, h₂]

/-- For any finite set of allowed primes at least 1024 the sum of
the individual largest-prime bounds is less than `55 / 10000`. -/
theorem prime_bound (s : Finset ℕ) (hs : ∀ p ∈ s, Allowed p ∧ 1024 ≤ p) :
    (∑ p ∈ s, coefficient p / ((p : ℝ) * orderOf (2 : ZMod p))) < 55 / 10000 := by
  rw [← sum_filter_add_sum_filter_not s (fun p => p < 262144)]
  have h₁ := middle_sum (s.filter (· < 262144)) fun p hp =>
    ⟨(hs p (mem_filter.mp hp).1).1, (hs p (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  have h₂ := tail_sum (s.filter (fun p => ¬p < 262144)) fun p hp =>
    ⟨(hs p (mem_filter.mp hp).1).1, le_of_not_gt (mem_filter.mp hp).2⟩
  exact lt_of_le_of_lt (add_le_add h₁ h₂) (by norm_num)

end MathlibExt.NumberTheory.EvenPseudoprimeSum
