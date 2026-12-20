/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MeanInequalities

/-!
# `ℓᵖ` metrics from symmetric differences of finsets

For `p ≥ 1` and finsets `A, B, C`, the quantity `d(A, C) = (|A \ C|ᵖ + |C \ A|ᵖ)^(1/p)`
satisfies the triangle inequality `d(A, C) ≤ d(A, B) + d(B, C)`: the two one-sided differences
are subadditive (`|A \ C| ≤ |A \ B| + |B \ C|`), and Minkowski's inequality for two terms does
the rest.
-/

@[expose] public section

open Finset NNReal

namespace Finset

/-- The `ℓᵖ` combination of the one-sided differences of finsets satisfies the triangle
inequality for `p ≥ 1`. -/
theorem rpow_card_sdiff_add_rpow_card_sdiff_rpow_le {α : Type*} [DecidableEq α]
    (p : ℝ) (hp : 1 ≤ p)
    (A B C : Finset α) :
    ((↑(A \ C).card : ℝ≥0) ^ p + (↑(C \ A).card : ℝ≥0) ^ p) ^ (1 / p) ≤
      ((↑(A \ B).card : ℝ≥0) ^ p + (↑(B \ A).card : ℝ≥0) ^ p) ^ (1 / p) +
      ((↑(B \ C).card : ℝ≥0) ^ p + (↑(C \ B).card : ℝ≥0) ^ p) ^ (1 / p) := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le one_pos hp
  have hp0' : (0 : ℝ) ≤ p := le_of_lt hp0
  have h1p : (0 : ℝ) ≤ 1 / p := div_nonneg zero_le_one hp0'
  have hAC : (A \ C).card ≤ (A \ B).card + (B \ C).card := by
    have : A \ C ⊆ (A \ B) ∪ (B \ C) := by
      intro x hx
      simp only [mem_sdiff, mem_union] at hx ⊢
      obtain ⟨hxA, hxnC⟩ := hx
      by_cases hxB : x ∈ B
      · right; exact ⟨hxB, hxnC⟩
      · left; exact ⟨hxA, hxB⟩
    calc (A \ C).card ≤ ((A \ B) ∪ (B \ C)).card := card_le_card this
      _ ≤ (A \ B).card + (B \ C).card := card_union_le _ _
  have hCA : (C \ A).card ≤ (B \ A).card + (C \ B).card := by
    have : C \ A ⊆ (B \ A) ∪ (C \ B) := by
      intro x hx
      simp only [mem_sdiff, mem_union] at hx ⊢
      obtain ⟨hxC, hxnA⟩ := hx
      by_cases hxB : x ∈ B
      · left; exact ⟨hxB, hxnA⟩
      · right; exact ⟨hxC, hxB⟩
    calc (C \ A).card ≤ ((B \ A) ∪ (C \ B)).card := card_le_card this
      _ ≤ (B \ A).card + (C \ B).card := card_union_le _ _
  have hAC' : (↑(A \ C).card : ℝ≥0) ≤ ↑(A \ B).card + ↑(B \ C).card := by
    exact_mod_cast hAC
  have hCA' : (↑(C \ A).card : ℝ≥0) ≤ ↑(B \ A).card + ↑(C \ B).card := by
    exact_mod_cast hCA
  have hmono : ((↑(A \ C).card : ℝ≥0) ^ p + (↑(C \ A).card : ℝ≥0) ^ p) ^ (1 / p) ≤
      ((↑(A \ B).card + ↑(B \ C).card : ℝ≥0) ^ p +
        (↑(B \ A).card + ↑(C \ B).card : ℝ≥0) ^ p) ^ (1 / p) := by
    apply NNReal.rpow_le_rpow _ h1p
    apply add_le_add
    · exact NNReal.rpow_le_rpow hAC' hp0'
    · exact NNReal.rpow_le_rpow hCA' hp0'
  have hmink : ((↑(A \ B).card + ↑(B \ C).card : ℝ≥0) ^ p +
        (↑(B \ A).card + ↑(C \ B).card : ℝ≥0) ^ p) ^ (1 / p) ≤
      ((↑(A \ B).card : ℝ≥0) ^ p + (↑(B \ A).card : ℝ≥0) ^ p) ^ (1 / p) +
      ((↑(B \ C).card : ℝ≥0) ^ p + (↑(C \ B).card : ℝ≥0) ^ p) ^ (1 / p) := by
    have := NNReal.Lp_add_le (s := Finset.univ) (f := ![↑(A \ B).card, ↑(B \ A).card])
      (g := ![↑(B \ C).card, ↑(C \ B).card]) hp
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_div] at this
    convert this using 2 <;> simp [one_div]
  exact le_trans hmono hmink

end Finset
