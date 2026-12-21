/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.KBoxLongAscentMoments
import MathlibExt.Combinatorics.Enumerative.KBoxReturnGF

/-! # Boundary and moment checks for long ascents of box paths -/

open MetaMathlibExt SkewDyckStep

-- Here the cleared second identity is 0 = 0; the raw square sum is actually 1.
example : (∑ w ∈ kBoxPaths 1 1, skewLongAscents w) = 1 ∧
    (∑ w ∈ kBoxPaths 1 1, skewLongAscents w ^ 2) = 1 := by
  rw [kBoxPaths_one_one]
  decide

-- Two size-two box words have different numbers of marked ascents.
example : skewLongAscents (boxWord 1 [3, 2]) = 2 ∧ skewLongAscents (boxWord 1 [4, 1]) = 1 := by
  decide

-- At size two, the raw square moment differs both from the first moment and its square.
example : (∑ w ∈ kBoxPaths 1 2, skewLongAscents w) = 3 ∧
    (∑ w ∈ kBoxPaths 1 2, skewLongAscents w ^ 2) = 5 := by
  obtain ⟨h₁, h₂⟩ := sum_kBoxPaths_longAscents (k := 1) (n := 2) (by decide) (by decide)
  rw [show (1 + 2) * 2 - 3 = 3 by decide,
    show (1 + 1) * 2 ^ 2 - 2 - 1 = 5 by decide,
    show (3 : ℕ).choose (2 - 1) = 3 by decide] at h₂
  exact ⟨h₁, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (h₂.trans (Nat.mul_comm 5 3))⟩

-- The unique size-one path has one long ascent.
example : ((kBoxPaths 1 1).filter fun w => skewLongAscents w = 1).card = 1 := by
  rw [kBoxPaths_one_one]
  decide

-- A marker beyond the size contributes nothing, even if the first binomial is nonzero.
example : ((kBoxPaths 2 2).filter fun w => skewLongAscents w = 3).card = 0 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  rw [card_kBoxPaths_longAscents (k := 2) (n := 2) (j := 3) (by decide) (by decide) (by decide)]
  decide

-- In the size-four extraction the degree-three marker coefficient is 4 times the count.
open PowerSeries in
example : (coeff 3 ((1 + X : PowerSeries (Polynomial ℤ)) ^ 6 *
    (X + C Polynomial.X) ^ 4)).coeff 3 = 60 := by
  exact (coeff_one_add_X_pow_mul_X_add_C_pow 6 4 (by decide : 1 ≤ 3)).trans (by decide)

-- The cleared counting formula, in contrast, multiplies the count by 3.
example : ((kBoxPaths 1 4).filter fun w => skewLongAscents w = 3).card = 15 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  rw [card_kBoxPaths_longAscents (k := 1) (n := 4) (j := 3) (by decide) (by decide) (by decide)]
  decide

-- At the square endpoint the path count is 4, not 8 (the cleared expression).
example : ((kBoxPaths 1 3).filter fun w => skewLongAscents w = 2).card = 4 := by
  have h := second_polygonal_eq_card_kBoxPaths_two_longAscents (K := 4) (n := 2)
    (by decide) (by decide)
  have hcount : 2 * 4 = 2 * ((kBoxPaths 1 3).filter fun w => skewLongAscents w = 2).card := by
    simpa only [show (4 : ℕ) - 3 = 1 by decide, show (2 : ℕ) + 1 = 3 by decide] using h
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  exact hcount.symm

-- At K = 5 the positive polygonal correction matters: this is 7, not 5.
example : ((kBoxPaths 2 3).filter fun w => skewLongAscents w = 2).card = 7 := by
  have h := second_polygonal_eq_card_kBoxPaths_two_longAscents (K := 5) (n := 2)
    (by decide) (by decide)
  have hcount : 2 * 7 = 2 * ((kBoxPaths 2 3).filter fun w => skewLongAscents w = 2).card := by
    simpa only [show (5 : ℕ) - 3 = 2 by decide, show (2 : ℕ) + 1 = 3 by decide] using h
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  exact hcount.symm

-- The filter accepts the two runs of length four and three. Another path of the
-- same size has two box factors but only one long ascent (runs of six and one).
example :
    boxWord 2 [4, 3] ∈ (kBoxPaths 2 2).filter (fun w => skewLongAscents w = 2) ∧
    boxWord 2 [6, 1] ∈ kBoxPaths 2 2 ∧
    boxWord 2 [6, 1] ∉ (kBoxPaths 2 2).filter (fun w => skewLongAscents w = 2) := by
  have h := (kBoxPaths_structure (k := 2) (n := 2) (by decide) (by decide)).2
  have h₁ : IsSkewDyckWord (boxWord 2 [4, 3]) := by decide
  have h₂ : IsSkewDyckWord (boxWord 2 [6, 1]) := by decide
  refine ⟨Finset.mem_filter.mpr ⟨h _ (by decide) (by simp) (by decide) h₁.2.2.2,
    by decide⟩, h _ (by decide) (by simp) (by decide) h₂.2.2.2, ?_⟩
  intro hw
  exact (by decide : skewLongAscents (boxWord 2 [6, 1]) ≠ 2) (Finset.mem_filter.mp hw).2
