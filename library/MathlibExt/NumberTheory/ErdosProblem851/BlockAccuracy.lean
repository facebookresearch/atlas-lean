/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosProblem851.BrunBlock
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Accuracy of a truncated Euler product in one sieve block -/

namespace MathlibExt.NumberTheory.Brun

open Finset

private theorem abs_trunc_sub_le {α : Type*} (B : Finset α) (k : ℕ) (g : α → ℝ)
    (hg : ∀ p ∈ B, 0 ≤ g p) :
    |trunc B k g - ∏ p ∈ B, (1 - g p)| ≤ (∏ p ∈ B, (1 + 2 * g p)) / 2 ^ k := by
  classical
  let v (t : Finset α) := (-1 : ℝ) ^ t.card * ∏ p ∈ t, g p
  let u (t : Finset α) := ∏ p ∈ t, 2 * g p
  have hall : ∏ p ∈ B, (1 - g p) = ∑ t ∈ B.powerset, v t := by
    simp only [sub_eq_add_neg, prod_one_add, v, Finset.prod_neg]
  have htail := sum_filter_add_sum_filter_not B.powerset (fun t ↦ t.card ≤ k) v
  rw [hall, trunc_eq_sum]
  change |(∑ t ∈ B.powerset with t.card ≤ k, v t) - _| ≤ _
  rw [← htail, sub_add_cancel_left, abs_neg, le_div_iff₀ (by positivity)]
  calc
    _ ≤ (∑ t ∈ B.powerset with ¬ t.card ≤ k, |v t|) * 2 ^ k :=
      mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)
    _ ≤ ∑ t ∈ B.powerset with ¬ t.card ≤ k, u t := by
      rw [sum_mul]
      apply sum_le_sum
      intro t ht
      obtain ⟨hsub, hsize⟩ := mem_filter.mp ht
      have hpos : 0 ≤ ∏ p ∈ t, g p := prod_nonneg fun p hp ↦ hg p (mem_powerset.mp hsub hp)
      simp only [v, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hpos,
        u, prod_mul_distrib, prod_const]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_right_mono₀ (by norm_num) (by omega)) hpos
    _ ≤ ∑ t ∈ B.powerset, u t := sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun t ht _ ↦ prod_nonneg fun p hp ↦ mul_nonneg (by norm_num) (hg p (mem_powerset.mp ht hp)))
    _ = _ := (prod_one_add _).symm

private theorem factor_ratio_le {x : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ 2 / 3) :
    1 + 2 * x ≤ Real.exp (9 * x) * (1 - x) := by
  have hp : 0 < 1 - x := by linarith
  have h : (1 + 2 * x) / (1 - x) ≤ 9 * x + 1 := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_nonneg hx (show 0 ≤ 2 / 3 - x by linarith)]
  exact (div_le_iff₀ hp).mp (h.trans (Real.add_one_le_exp _))

/-- **Relative truncation error in a sieve block.** For nonnegative local densities
$g_p\le 2/3$ in a finite block $B$, the degree-$k$ product differs from $V=\prod(1-g_p)$
by at most $V\exp(9\sum g_p)/2^k$ in absolute value. -/
public theorem abs_trunc_sub_le_relative {α : Type*} (B : Finset α) (k : ℕ) (g : α → ℝ)
    (hg : ∀ p ∈ B, 0 ≤ g p ∧ g p ≤ 2 / 3) :
    |trunc B k g - ∏ p ∈ B, (1 - g p)| ≤
      Real.exp (9 * ∑ p ∈ B, g p) / 2 ^ k * ∏ p ∈ B, (1 - g p) := by
  apply (abs_trunc_sub_le B k g fun p hp ↦ (hg p hp).1).trans
  have h := prod_le_prod₀ (s := B) (fun p hp ↦ by linarith [(hg p hp).1] :
      ∀ p ∈ B, 0 ≤ 1 + 2 * g p) (fun p hp ↦ factor_ratio_le (hg p hp).1 (hg p hp).2)
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum] at h
  calc
    _ ≤ (Real.exp (9 * ∑ p ∈ B, g p) * ∏ p ∈ B, (1 - g p)) / 2 ^ k :=
      div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by ring

end MathlibExt.NumberTheory.Brun
