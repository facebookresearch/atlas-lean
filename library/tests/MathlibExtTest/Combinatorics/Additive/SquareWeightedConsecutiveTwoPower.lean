/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedConsecutiveTwoPower

/-! # Consecutive square-weighted blocks in small even powers of two -/

open MetaMathlibExt

example : weightedConsecutiveConstant 4 (squareSet 4) ≤ 4 :=
  weightedConsecutiveConstant_squareSet_twoPower_le_four 2 (by decide) ⟨1, rfl⟩

example : weightedConsecutiveConstant 16 (squareSet 16) ≤ 4 :=
  weightedConsecutiveConstant_squareSet_twoPower_le_four 4 (by decide) ⟨2, rfl⟩

open scoped BigOperators

/-- Three ones modulo four have no nonempty consecutive block with zero
sum when each weight must be a nonzero square. -/
example : ¬ HasConsecutiveWeightedZeroSumSubseq (squareSet 4)
    (fun _ : Fin 3 => (1 : ZMod 4)) := by
  have hsquare : ∀ x y : ZMod 4, x ≠ 0 → x = y ^ 2 → x = 1 := by decide
  have hblock : ∀ s t : Fin 3, s ≤ t →
      (∑ _i ∈ Finset.Icc s t, (1 : ZMod 4)) ≠ 0 := by decide
  intro h
  obtain ⟨s, t, hst, a, ha, hz⟩ := hasConsecutiveWeightedZeroSumSubseq_iff.mp h
  apply hblock s t hst
  calc
    (∑ _i ∈ Finset.Icc s t, (1 : ZMod 4)) = ∑ i ∈ Finset.Icc s t, a i * 1 := by
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hne, y, hy⟩ := mem_squareSet_iff.mp (ha i hi)
      simp [hsquare (a i) y hne hy]
    _ = 0 := hz
