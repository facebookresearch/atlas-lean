/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.KnuthOldSumCatalanAndEvenGammaBinom

open MetaMathlibExt

/--
info: 'MetaMathlibExt.gammaBinom_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gammaBinom_zero_right

/--
info: 'MetaMathlibExt.sum_neg_one_pow_choose_two_pow_catalan' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_neg_one_pow_choose_two_pow_catalan

/--
info: 'MetaMathlibExt.sum_choose_two_mul_gammaBinom_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms sum_choose_two_mul_gammaBinom_even

/-! ## Regression examples for smallest indices and negative admissible parameters -/

example : gammaBinom (-1 / 2 : ℂ) 0 = 1 :=
  gammaBinom_zero_right (-1 / 2) (by norm_num)

example :
    ∑ k ∈ Finset.range 1, (-1 : ℚ) ^ k * ((0 : ℕ).choose k : ℚ) * (2 * k + 1) / (k + 2) *
        2 ^ 1 / 2 ^ (2 * k) * catalan k = 1 := by
  rw [sum_neg_one_pow_choose_two_pow_catalan 0]
  norm_num [catalan_zero]

example :
    ∑ k ∈ Finset.range 2, (-1 : ℚ) ^ k * ((1 : ℕ).choose k : ℚ) * (2 * k + 1) / (k + 2) *
        2 ^ 2 / 2 ^ (2 * k) * catalan k = 1 := by
  rw [sum_neg_one_pow_choose_two_pow_catalan 1]
  norm_num [catalan_zero]

example :
    ∑ k ∈ Finset.range 3, (-1 : ℚ) ^ k * ((2 : ℕ).choose k : ℚ) * (2 * k + 1) / (k + 2) *
        2 ^ 3 / 2 ^ (2 * k) * catalan k = 5 / 4 := by
  rw [sum_neg_one_pow_choose_two_pow_catalan 2]
  norm_num [Finset.sum_range_succ, catalan_zero, catalan_one]

example :
    ∑ k ∈ Finset.range 1,
        ((2 * 0).choose (2 * k) : ℂ) * ((2 * (0 - k)).choose (0 - k) : ℂ) *
          gammaBinom (2 * k + (0 : ℝ)) ((2 * k + (0 : ℝ)) / 2) *
          (gammaBinom ((2 * ((0 : ℕ) : ℂ) + (0 : ℝ)) / 2) (((0 : ℕ) : ℂ) - k))⁻¹ = 1 := by
  rw [sum_choose_two_mul_gammaBinom_even 0 0 (by norm_num)]
  simp only [Nat.zero_div, zero_add, Finset.sum_range_one]
  push_cast
  norm_num [Nat.choose_self]
  rw [gammaBinom_zero_right _ (by norm_num)]
  simp

example :
    ∑ k ∈ Finset.range 1,
        ((2 * 0).choose (2 * k) : ℂ) * ((2 * (0 - k)).choose (0 - k) : ℂ) *
          gammaBinom (2 * k + (-1 / 2 : ℝ)) ((2 * k + (-1 / 2 : ℝ)) / 2) *
          (gammaBinom ((2 * ((0 : ℕ) : ℂ) + (-1 / 2 : ℝ)) / 2) (((0 : ℕ) : ℂ) - k))⁻¹ =
      gammaBinom (-1 / 2 : ℂ) (-1 / 4) := by
  rw [sum_choose_two_mul_gammaBinom_even 0 (-1 / 2) (by norm_num)]
  simp only [Nat.zero_div, zero_add, Finset.sum_range_one]
  push_cast
  norm_num [Nat.choose_self]
  rw [gammaBinom_zero_right _ (by norm_num)]
  simp

example :
    2 * gammaBinom (-1 / 2 : ℂ) (-1 / 4) * (gammaBinom (3 / 4 : ℂ) 1)⁻¹ +
      gammaBinom (3 / 2 : ℂ) (3 / 4) =
      4 * gammaBinom (-1 / 2 : ℂ) (-1 / 4) := by
  have h := sum_choose_two_mul_gammaBinom_even 1 (-1 / 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  push_cast at h
  norm_num [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self] at h ⊢
  rw [gammaBinom_zero_right _ (by norm_num)] at h
  rw [gammaBinom_zero_right _ (by norm_num)] at h
  simpa using h

example :
    ∑ k ∈ Finset.range 3,
        ((2 * 2).choose (2 * k) : ℂ) * ((2 * (2 - k)).choose (2 - k) : ℂ) *
          gammaBinom (2 * k + (-1 / 2 : ℝ)) ((2 * k + (-1 / 2 : ℝ)) / 2) *
          (gammaBinom ((2 * 2 + (-1 / 2 : ℝ)) / 2) ((2 : ℂ) - k))⁻¹ =
      ∑ k ∈ Finset.range 2,
        ((2 : ℕ).choose (2 * k) : ℂ) * 2 ^ (2 * 2 - 2 * k) * ((2 * k).choose k : ℂ) *
          gammaBinom (2 * k + (-1 / 2 : ℝ)) ((2 * k + (-1 / 2 : ℝ)) / 2) *
          (gammaBinom ((4 * k + (-1 / 2 : ℝ)) / 2) k)⁻¹ := by
  simpa using sum_choose_two_mul_gammaBinom_even 2 (-1 / 2) (by norm_num)
