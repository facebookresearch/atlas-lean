/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.DistinctProducts
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential growth of weighted distinct products

Pairing the factors of a factorial from opposite ends bounds it by the corresponding
power of their arithmetic mean. This suffices for growth without Stirling's formula.
-/

open Finset

namespace MathlibExt.NumberTheory.CrootUnitFractions

private theorem factorial_le_mean_pow (n : ℕ) :
    (n.factorial : ℝ) ≤ (((n : ℝ) + 1) / 2) ^ n := by
  let f (i : ℕ) : ℝ := i + 1
  have hf : (∏ i ∈ range n, f i) = n.factorial := by
    simpa only [f, Nat.cast_prod, Nat.cast_add, Nat.cast_one] using
      congrArg (Nat.cast (R := ℝ)) (prod_range_add_one_eq_factorial n)
  have hf' := (prod_range_reflect f n).trans hf
  have hsq : (n.factorial : ℝ) ^ 2 ≤ ((((n : ℝ) + 1) / 2) ^ n) ^ 2 := by
    calc
      _ = ∏ i ∈ range n, f i * f (n - 1 - i) := by rw [prod_mul_distrib, hf, hf', sq]
      _ ≤ ∏ _i ∈ range n, (((n : ℝ) + 1) / 2) ^ 2 := by
        refine prod_le_prod₀ (fun i _ ↦ mul_nonneg (by dsimp [f]; positivity)
          (by dsimp [f]; positivity)) fun i hi ↦ ?_
        have hi' := mem_range.mp hi
        have he : i + 1 + (n - 1 - i) = n := by omega
        have he' := congrArg (Nat.cast (R := ℝ)) he
        simp only [Nat.cast_add, Nat.cast_one] at he'
        dsimp only [f]
        conv_rhs => rw [← he']
        nlinarith [sq_nonneg ((i : ℝ) - ((n - 1 - i : ℕ) : ℝ))]
      _ = _ := by rw [prod_const, card_range, ← pow_mul, ← pow_mul, Nat.mul_comm]
  exact le_of_sq_le_sq hsq (by positivity)

/-- For `r ≥ 10`, weights in `[0,1/16]` of total mass at least `9*r/10` have elementary
symmetric sum of degree `r` at least `(3/2)^r`. -/
public theorem geom_le_sum_distinct_products {α : Type*} {r : ℕ} (hr : 10 ≤ r) (S : Finset α)
    (w : α → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p ∧ w p ≤ 1 / 16)
    (hm : 9 * (r : ℝ) / 10 ≤ ∑ p ∈ S, w p) :
    (3 / 2 : ℝ) ^ r ≤ ∑ t ∈ S.powersetCard r, ∏ p ∈ t, w p := by
  have hr' : 10 ≤ (r : ℝ) := by exact_mod_cast hr
  let a := ((r : ℝ) + 1) / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hm' : 3 / 2 * a + r * (1 / 16 : ℝ) ≤ ∑ p ∈ S, w p := by dsimp [a]; linarith
  have h := pow_le_factorial_mul_sum_distinct_products r S w
    (mul_nonneg (by norm_num) ha.le) (by norm_num) hw hm'
  rw [mul_pow] at h
  apply le_of_mul_le_mul_right (a := a ^ r) _ (pow_pos ha r)
  have hpos : 0 ≤ ∑ t ∈ S.powersetCard r, ∏ p ∈ t, w p :=
    sum_nonneg fun t ht ↦ prod_nonneg fun p hp ↦ (hw p ((mem_powersetCard.mp ht).1 hp)).1
  exact h.trans <| (mul_le_mul_of_nonneg_right (factorial_le_mean_pow r) hpos).trans_eq
    (mul_comm ..)

end MathlibExt.NumberTheory.CrootUnitFractions
