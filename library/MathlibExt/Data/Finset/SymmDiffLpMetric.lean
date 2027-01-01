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
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have tri (X Y Z : Finset α) : (#(X \ Z) : ℝ≥0) ≤ #(X \ Y) + #(Y \ Z) := by
    exact_mod_cast (card_le_card (_root_.sdiff_triangle X Y Z)).trans (card_union_le ..)
  have h := NNReal.Lp_add_le univ ![(#(A \ B) : ℝ≥0), #(B \ A)] ![(#(B \ C) : ℝ≥0), #(C \ B)] hp
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  refine (NNReal.rpow_le_rpow (add_le_add (NNReal.rpow_le_rpow (tri A B C) hp0)
    (NNReal.rpow_le_rpow ?_ hp0)) (one_div_nonneg.2 hp0)).trans h
  simpa only [add_comm] using tri C B A

end Finset
