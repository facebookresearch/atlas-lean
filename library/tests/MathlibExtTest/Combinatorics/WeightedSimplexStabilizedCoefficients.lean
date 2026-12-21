/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedSimplexStabilizedCoefficients

/-! # Two different overlap boundaries for weights two and three -/

open MetaMathlibExt Filter Polynomial Finset

-- The least common multiple is six, although neither weight is six. The first two
-- intervals of monomials are adjacent rather than overlapping. The sixth stabilization
-- has a peak, a dip, and another peak at degrees 11, 12, and 16.
private lemma sixth_weights :
    reflexiveStabilizationAt [2, 3] 6 = List.replicate 30 1 ++ [2, 3] := by
  have h : IsReflexive (weightedSimplexList [2, 3]) := by
    apply (isReflexive_weightedSimplexList_iff _ (by decide)).mpr
    decide
  have hs : reflexiveStabilizationNumber [2, 3] = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Nat.sInf_le (s := {k | IsReflexive (weightedSimplexList (List.replicate k 1 ++ [2, 3]))})
      (m := 0) h
  rw [reflexiveStabilizationAt, hs]; rfl

example : let p := hStarFormula (reflexiveStabilizationAt [2, 3] 6)
    (p.coeff 5, p.coeff 6, p.coeff 11, p.coeff 12, p.coeff 16) = (1, 1, 2, 1, 2) := by
  rw [sixth_weights]
  simp only [hStarFormula, finsetSum_coeff, coeff_X_pow, sum_boole]
  decide +kernel

-- The same weights keep a non-unimodal geometric h*-polynomial after sufficiently
-- many stabilizations, not only in this example computed from the formula.
example : ∀ᶠ m in atTop,
    ¬IsHStarUnimodal (weightedSimplexList (reflexiveStabilizationAt [2, 3] m)) :=
  (stabilization_eventually_not_unimodal_coefficients_one_or_two [2, 3] (by decide)
    (by decide +kernel)).mono fun _ h ↦ h.1
