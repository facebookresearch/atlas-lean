/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.RealProgressionRecurrence
import MathlibExt.Combinatorics.Additive.UnionTwoAPNotMSTDOverlapHalfOddDen
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Combinatorics.Additive.UnionTwoAPNotMSTDOverlapHalfOddDen

open MetaMathlibExt
open scoped Pointwise

private def rationalExample : Finset ℚ := {0, 1, 2, 31 / 6, 17 / 6, 1 / 2}

private theorem realIntervalSet_three : realIntervalSet 3 = {0, 1, 2} := by
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi, rfl⟩ := mem_realIntervalSet.mp hz
    interval_cases i <;> norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl)
    · exact mem_realIntervalSet.mpr ⟨0, by decide, by norm_num⟩
    · exact mem_realIntervalSet.mpr ⟨1, by decide, by norm_num⟩
    · exact mem_realIntervalSet.mpr ⟨2, by decide, by norm_num⟩

private theorem rationalExample_cast :
    rationalExample.image (Rat.castHom ℝ) = realIntervalSet 3 ∪ realAPSet (1 / 2) 2 (7 / 3) := by
  have hAP : realAPSet (1 / 2) (0 + 1 + 1) (7 / 3) = {31 / 6, 17 / 6, 1 / 2} := by
    rw [realAPSet_succ, realAPSet_succ, realAPSet_zero]
    norm_num
  rw [realIntervalSet_three, hAP]
  ext z
  norm_num [rationalExample, Finset.image_insert, Finset.image_singleton, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, or_assoc, or_left_comm, or_comm]

-- Compute the sumset and difference set over `ℚ`, then transport both counts to `ℝ`.
example :
    let A := realIntervalSet 3 ∪ realAPSet (1 / 2) 2 (7 / 3)
    (A + A).card = 18 ∧ (A - A).card = 25 := by
  dsimp only
  rw [← rationalExample_cast]
  have hsum : (rationalExample + rationalExample).image (Rat.castHom ℝ) =
      rationalExample.image (Rat.castHom ℝ) + rationalExample.image (Rat.castHom ℝ) :=
    Finset.image_image₂_distrib (map_add (Rat.castHom ℝ))
  have hdiff : (rationalExample - rationalExample).image (Rat.castHom ℝ) =
      rationalExample.image (Rat.castHom ℝ) - rationalExample.image (Rat.castHom ℝ) :=
    Finset.image_image₂_distrib (map_sub (Rat.castHom ℝ))
  rw [← hsum, ← hdiff]
  simp only [Rat.coe_castHom, Finset.card_image_of_injective _ Rat.cast_injective]
  unfold rationalExample
  decide +kernel

example : ¬ IsMSTDSet (realIntervalSet 3 ∪ realAPSet (1 / 2) 2 (7 / 3)) :=
  not_isMSTDSet_intervalAP_overlap_half_odd_den 3 2 (1 / 2) (7 / 3) 0 2 1 3
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MathlibExtTest.Combinatorics.Additive.UnionTwoAPNotMSTDOverlapHalfOddDen
