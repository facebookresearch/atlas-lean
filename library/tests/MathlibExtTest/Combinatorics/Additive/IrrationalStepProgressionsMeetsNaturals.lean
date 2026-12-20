/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Additive.IrrationalStepProgressions

/-! Independent finite counts and real clients for the shifted irrational progression. -/

open scoped Pointwise
open MetaMathlibExt

-- Under (a,b) ↦ a + b√2, the five points are 0, 1, 2, 4 − √2, and 4.
-- Heights −2, −1, 0 contribute 1, 4, 8 sums; heights −1, 0, 1 give 4, 9, 4 differences.
private def twoTerms : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (2, 0), (4, -1), (4, 0)}

example : (twoTerms + twoTerms).card = 13 := by decide +kernel
example : (twoTerms - twoTerms).card = 17 := by decide +kernel

-- Adding 4 + √2 makes the natural point interior rather than an endpoint.
private def threeTerms : Finset (ℤ × ℤ) := insert (4, 1) twoTerms

example : (threeTerms + threeTerms).card = 18 := by decide +kernel
example : (threeTerms - threeTerms).card = 25 := by decide +kernel

private theorem separated : (3 : ℝ) - 1 < 4 - Real.sqrt 2 := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg 2
  nlinarith

private theorem start_not_nat : 4 - Real.sqrt 2 ∉ Set.range ((↑) : ℕ → ℝ) := by
  rintro ⟨i, hi⟩
  apply irrational_sqrt_two.ne_int (4 - (i : ℤ))
  norm_num
  linarith only [hi]

private theorem hits_nat (m : ℕ) (hm : 1 ≤ m) :
    ∃ j, 1 ≤ j ∧ j ≤ m ∧ (4 - Real.sqrt 2) + j * Real.sqrt 2 ∈ Set.range ((↑) : ℕ → ℝ) := by
  refine ⟨1, le_rfl, hm, 4, ?_⟩
  norm_num

example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet (4 - Real.sqrt 2) 1 (Real.sqrt 2)) :=
  not_isMSTDSet_intervalAP_irrational_of_exists_nat 3 1 _ _ (by decide) start_not_nat
    irrational_sqrt_two (Real.sqrt_pos.2 (by norm_num)) separated (hits_nat 1 le_rfl)

example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet (4 - Real.sqrt 2) 2 (Real.sqrt 2)) :=
  not_isMSTDSet_intervalAP_irrational_of_exists_nat 3 2 _ _ (by decide) start_not_nat
    irrational_sqrt_two (Real.sqrt_pos.2 (by norm_num)) separated (hits_nat 2 (by decide))
