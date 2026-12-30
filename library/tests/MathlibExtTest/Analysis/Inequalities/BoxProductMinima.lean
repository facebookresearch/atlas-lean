/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Inequalities.BoxProductMinima
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The two-variable mean inequality and concrete product ranges -/

open Finset Set Real

namespace BoxProductMinimaTest

-- Jiří Lebl, Basic Analysis I, v6.3, §1.2, Exercise 1.2.7, p. 34, https://www.jirka.org/ra/.
-- The equality assertion is a separate part of the exercise, not only a sufficient condition.
example {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : √(x*y) ≤ (x+y)/2 ∧
    (√(x*y) = (x+y)/2 ↔ x = y) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [sqrt_mul hx.le, sqrt_eq_rpow, sqrt_eq_rpow, show (x+y)/2 = (1/2)*x + (1/2)*y by ring]
  exact ⟨geom_mean_le_arith_mean2_weighted hhalf.le hhalf.le hx.le hy.le hsum,
    geom_mean_eq_arith_mean2_weighted_iff_of_pos hhalf hhalf hx.le hy.le hsum⟩

private abbrev slice := {x : Fin 3 → ℝ | (∀ i, x i ∈ Set.Icc 1 4) ∧ ∑ i, x i = 7}

-- Every product in this interval, not just its endpoints, occurs.
example : (fun x : Fin 3 → ℝ ↦ ∏ i, x i) '' slice = Set.Icc 8 ((7/3 : ℝ)^3) := by
  have H := image_box_product_eq_Icc (a := 1) (b := 4) (c := 2) zero_lt_one (by norm_num) 1 1
  norm_num [slice] at H ⊢
  exact H

-- An interior product is attainable and a value strictly below the minimum is impossible.
example : (∃ x ∈ slice, ∏ i, x i = 10) ∧ ¬ ∃ x ∈ slice, ∏ i, x i = 7 := by
  have H := image_box_product_eq_Icc (a := 1) (b := 4) (c := 2) zero_lt_one (by norm_num) 1 1
  change (10 : ℝ) ∈ (fun x : Fin 3 → ℝ ↦ ∏ i, x i) '' slice ∧
    (7 : ℝ) ∉ (fun x : Fin 3 → ℝ ↦ ∏ i, x i) '' slice
  have he : (fun x : Fin 3 → ℝ ↦ ∏ i, x i) '' slice = Set.Icc 8 ((7/3 : ℝ)^3) := by
    norm_num [slice] at H ⊢; exact H
  rw [he]; norm_num

private def permuted : Fin 3 → ℝ := ![4, 1, 2]
private def interior : Fin 3 → ℝ := ![2, 2, 3]

-- Equality is insensitive to order. A tuple with several interior entries is strictly above it.
example : (∏ i, permuted i) = 8 ∧ 8 < ∏ i, interior i := by
  have hb (x : Fin 3 → ℝ) (h : x ∈ slice) := box_product_lower (p := 1) (q := 1)
    (a := 1) (b := 4) (c := 2) zero_lt_one (by norm_num) h.1 (by norm_num; exact h.2)
  have he (x : Fin 3 → ℝ) (h : x ∈ slice) := box_product_eq_lower_iff (p := 1) (q := 1)
    (a := 1) (b := 4) (c := 2) zero_lt_one (by norm_num) h.1 (by norm_num; exact h.2)
  have hp : permuted ∈ slice := by
    constructor
    · intro i; fin_cases i <;> norm_num [permuted]
    · norm_num [permuted, Fin.sum_univ_succ]
  have hi : interior ∈ slice := by
    constructor
    · intro i; fin_cases i <;> norm_num [interior]
    · norm_num [interior, Fin.sum_univ_succ]
  constructor
  · have hset : Finset.univ.filter (fun i ↦ permuted i = 4) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      fin_cases i <;> norm_num [permuted]
    have H := (he _ hp).mpr ⟨fun i ↦ by fin_cases i <;> norm_num [permuted], by simp [hset]⟩
    norm_num at H; exact H
  · have H := hb _ hi; norm_num at H
    apply lt_of_le_of_ne H; intro h
    have h' : (∏ i, interior i) = (1 : ℝ)^1 * 4^1 * 2 := by norm_num; exact h.symm
    have hval := ((he _ hi).mp h').1 (2 : Fin 3)
    norm_num [interior] at hval

-- The residual may equal the upper endpoint, and a collapsed box has just one attainable product.
example : (fun x : Fin 2 → ℝ ↦ ∏ i, x i) ''
    {x | (∀ i, x i ∈ Set.Icc 3 3) ∧ ∑ i, x i = 6} = {9} := by
  have H := image_box_product_eq_Icc (a := 3) (b := 3) (c := 3) (by norm_num) (by norm_num) 1 0
  norm_num at H
  simpa only [Set.Icc_self, Set.mem_singleton_iff] using H

end BoxProductMinimaTest
