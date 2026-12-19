/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.LeastUpperBoundProperty
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.NumberTheory.Real.Irrational

/-! Tests for the least-upper-bound property: the real numbers have it, and the rational numbers
do not, with the set of rationals whose square is less than $2$ (Lebl, *Basic Analysis I*,
Example 1.1.4) as the witness. -/

namespace MathlibExtTest.Order.LeastUpperBoundProperty

open MathlibExt.Order

/-- The strict total order `<` of a linear order. -/
def ofLinearOrder (β : Type*) [LinearOrder β] : StrictTotalOrder β where
  lt := (· < ·)
  irrefl := lt_irrefl
  trans := lt_trans
  total := lt_or_gt_of_ne

/-- For the strict order of a linear order, `x = y ∨ x < y` is the linear order's own `≤`, so the
property is the usual statement that every nonempty subset bounded above has a least upper bound. -/
theorem hasLeastUpperBoundProperty_ofLinearOrder_iff (β : Type*) [LinearOrder β] :
    (ofLinearOrder β).HasLeastUpperBoundProperty ↔
      ∀ A : Set β, A.Nonempty → BddAbove A → ∃ s, IsLUB A s := by
  have h : partialOrderOfSO (ofLinearOrder β).lt = (inferInstance : PartialOrder β) :=
    PartialOrder.ext fun _ _ => le_iff_eq_or_lt.symm
  dsimp only [StrictTotalOrder.HasLeastUpperBoundProperty]
  rw [h]

-- The real numbers have the least-upper-bound property.
example : (ofLinearOrder ℝ).HasLeastUpperBoundProperty :=
  (hasLeastUpperBoundProperty_ofLinearOrder_iff ℝ).2 fun _ hne hbdd => Real.exists_isLUB hne hbdd

-- The rational numbers do not: the rationals with square less than `2` have no least upper bound.
example : ¬ (ofLinearOrder ℚ).HasLeastUpperBoundProperty := by
  rw [hasLeastUpperBoundProperty_ofLinearOrder_iff]
  intro h
  obtain ⟨s, hs⟩ := h {x : ℚ | x * x < 2} ⟨0, by norm_num⟩
    ⟨2, fun x (hx : x * x < 2) => by nlinarith⟩
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h0 : (0 : ℝ) ≤ √2 := Real.sqrt_nonneg 2
  have hle : √2 ≤ (s : ℝ) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hlt (Real.sqrt_pos.2 two_pos))
    have hsq : (s : ℝ) < q := (le_max_left _ _).trans_lt hq1
    have hq0 : (0 : ℝ) < q := (le_max_right _ _).trans_lt hq1
    have hqA : q * q < 2 := by
      have : ((q * q : ℚ) : ℝ) < ((2 : ℚ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast this
    have : (q : ℝ) ≤ s := by exact_mod_cast hs.1 hqA
    linarith
  have hge : (s : ℝ) ≤ √2 := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq : q ∈ upperBounds {x : ℚ | x * x < 2} := by
      intro x (hx : x * x < 2)
      by_contra hxq
      rw [not_le] at hxq
      have hx' : (x : ℝ) * x < 2 := by exact_mod_cast hx
      have hqx : (q : ℝ) < x := by exact_mod_cast hxq
      nlinarith
    have : (s : ℝ) ≤ q := by exact_mod_cast hs.2 hq
    linarith
  exact irrational_sqrt_two ⟨s, le_antisymm hge hle⟩

end MathlibExtTest.Order.LeastUpperBoundProperty
