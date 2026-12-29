/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip.ScaledBands
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Module

/-!
# Summation by parts on the prime weights

Compare the logarithmically rescaled prime count to the counting
measure on positive integers. A relative error bound throughout an
interval gives an error bound for the sum of a nonnegative decreasing
weight. For the reciprocal weights, the comparison sum telescopes.
-/

@[expose] public noncomputable section

namespace MathlibExt.NumberTheory.QuotientPrimeStrip

open Finset Real
open scoped FourierTransform

variable {m N : ℕ} {X L ε : ℝ}

private lemma ones (n : ℕ) :
    ∑ i ∈ range (n + 1), (if i = 0 then (0 : ℝ) else 1) = n := by
  rw [sum_range_succ']
  simp

private lemma differences {w f : ℕ → ℝ} (hm : m < N)
    (hw : ∀ i > m, 0 ≤ w i) (hd : ∀ i > m, w (i + 1) ≤ w i)
    (hf : ∀ k ∈ Icc m N, |∑ i ∈ range (k + 1), f i| ≤ ε * k) :
    |∑ i ∈ Ioc m N, w i * f i| ≤ ε * ((∑ i ∈ Ioc m N, w i) + 2 * w (m + 1) * m) := by
  have hh := sum_Ioc_by_parts w (fun i => if i = 0 then (0 : ℝ) else 1) hm
  simp only [smul_eq_mul, ones] at hh
  have hleft : (∑ i ∈ Ioc m N, w i * (if i = 0 then 0 else 1)) = ∑ i ∈ Ioc m N, w i := by
    refine sum_congr rfl fun i hi => ?_
    simp [(Nat.zero_le m |>.trans_lt (mem_Ioc.mp hi).1).ne']
  rw [hleft] at hh
  have ht (k : ℕ) (hk : k ∈ Icc m N) {c : ℝ} (hc : 0 ≤ c) :
      |c * ∑ i ∈ range (k + 1), f i| ≤ ε * (c * k) := by
    rw [abs_mul, abs_of_nonneg hc, mul_left_comm ε]
    exact mul_le_mul_of_nonneg_left (hf k hk) hc
  have hp := sum_Ioc_by_parts w f hm
  simp only [smul_eq_mul] at hp
  rw [hp, hh]
  refine (abs_sub _ _).trans ?_
  calc
    _ ≤ (ε * (w N * N) + ε * (w (m + 1) * m)) +
        ∑ k ∈ Ioc m (N - 1), ε * ((w k - w (k + 1)) * k) := by
      refine add_le_add ((abs_sub _ _).trans (add_le_add (ht N (by simp [hm.le]) (hw _ hm))
        (ht m (by simp [hm.le]) (hw _ (Nat.lt_succ_self _))))) ?_
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
      obtain ⟨hk₁, hk₂⟩ := mem_Ioc.mp hk
      rw [← neg_sub (w k), neg_mul, abs_neg]
      exact ht k (mem_Icc.mpr ⟨hk₁.le, by omega⟩) (sub_nonneg.mpr (hd k hk₁))
    _ = _ := by
      simp_rw [← mul_sum, show ∀ k, (w k - w (k + 1)) * k =
        -((w (k + 1) - w k) * k) by intro k; ring, sum_neg_distrib]
      ring

/-- For `m ≤ N`, the sum of `weight X p` over `m < p ≤ N` equals
`X² / (m + 1) - X² / (N + 1)`. -/
theorem weight_sum (X : ℝ) (hm : m ≤ N) :
    ∑ p ∈ Ioc m N, weight X p = X ^ 2 / (m + 1 : ℝ) - X ^ 2 / (N + 1 : ℝ) := by
  let f (p : ℕ) := -(X ^ 2 / p)
  rw [← Ico_add_one_add_one_eq_Ioc]
  refine Eq.trans ?_ ((sum_Ico_sub f (Nat.succ_le_succ hm)).trans ?_)
  · refine sum_congr rfl fun p hp => ?_
    have hp₀ := (Nat.succ_pos _).trans_le (mem_Ico.mp hp).1
    unfold weight f
    push_cast
    field_simp
    ring
  · simp only [f, Nat.cast_succ]
    ring

/-- Given `m < N` and `ε ≥ 0`, suppose the prime count multiplied by
`log X` differs from `k` by at most `ε k` at every integer
`m ≤ k ≤ N`. For `0 ≤ X ≤ m+1`, `Finset.sum_Ioc_by_parts` bounds
the difference between the rescaled prime weight and the total weight
on `(m,N]` by `3 ε X`. -/
theorem weighted_error (hm : m < N) (hx : 0 ≤ X) (hx' : X ≤ m + (1 : ℝ))
    (he : 0 ≤ ε)
    (hp : ∀ k ∈ Icc m N, |(k.primeCounting : ℝ) * log X - k| ≤ ε * k) :
    |(∑ p ∈ (Ioc m N).filter Nat.Prime, weight X p) * log X -
      ∑ p ∈ Ioc m N, weight X p| ≤ 3 * ε * X := by
  let f (i : ℕ) := (if i.Prime then log X else 0) - if i = 0 then 0 else 1
  have hf (k : ℕ) (hk : k ∈ Icc m N) : |∑ i ∈ range (k + 1), f i| ≤ ε * k := by
    unfold f
    rw [sum_sub_distrib, ones, ← sum_filter, sum_const, nsmul_eq_mul]
    simpa only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range] using hp k hk
  have hw (i : ℕ) (_ : i > m) : 0 ≤ weight X i := by unfold weight; positivity
  have hd (i : ℕ) (hi : i > m) : weight X (i + 1) ≤ weight X i := by
    have hi' := (Nat.zero_le m).trans_lt hi
    unfold weight
    push_cast
    gcongr <;> linarith
  have H := differences hm hw hd hf
  have h₁ : X ^ 2 / (m + 1 : ℝ) ≤ X := by
    rw [div_le_iff₀ (by positivity), sq]
    gcongr
  have h₂ : weight X (m + 1) * m ≤ X := by
    refine le_trans ?_ h₁
    unfold weight
    push_cast
    field_simp
    nlinarith [sq_nonneg X]
  have h₃ : ∑ i ∈ Ioc m N, weight X i ≤ X := by
    rw [weight_sum X hm.le]
    exact (sub_le_self _ (by positivity)).trans h₁
  rw [sum_mul, sum_filter, ← sum_sub_distrib]
  refine le_trans (le_of_eq (congrArg abs ?_)) (H.trans ?_)
  · refine sum_congr rfl fun i hi => ?_
    have hi' := (Nat.zero_le m).trans_lt (mem_Ioc.mp hi).1
    simp [f, hi'.ne', mul_sub, mul_ite]
  rw [show 3 * ε * X = ε * (3 * X) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) he

end MathlibExt.NumberTheory.QuotientPrimeStrip
