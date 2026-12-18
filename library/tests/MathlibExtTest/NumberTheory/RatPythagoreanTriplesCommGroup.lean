/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RatPythagoreanTriplesCommGroup

/-! # Tests for Amato's group on rational Pythagorean triples -/

open MetaMathlibExt

example : ((1, 0, 1) : ℚ × ℚ × ℚ) ∈ ratPythagoreanTriples := by
  norm_num [mem_ratPythagoreanTriples_iff_mul]

example : ((1 / 3, -4 / 9, 5 / 9) : ℚ × ℚ × ℚ) ∈ ratPythagoreanTriples := by
  norm_num [mem_ratPythagoreanTriples_iff_mul]

example : pythagoreanTripleMul ((3, 4, 5) : ℚ × ℚ × ℚ) (1 / 3, -4 / 9, 5 / 9) = (1, 0, 1) := by
  norm_num [pythagoreanTripleMul_eq_half_sub_add]

example : pythagoreanTripleMul ((3, 4, 5) : ℚ × ℚ × ℚ) (1, 0, 1) = (3, 4, 5) := by
  norm_num [pythagoreanTripleMul_eq_half_sub_add]

example :
    pythagoreanTripleMul ((3, 4, 5) : ℚ × ℚ × ℚ) (5, 12, 13) =
      pythagoreanTripleMul (5, 12, 13) (3, 4, 5) := by
  trans (15, 112, 113) <;> norm_num [pythagoreanTripleMul_eq_half_sub_add]

example :
    pythagoreanTripleMul (pythagoreanTripleMul ((3, 4, 5) : ℚ × ℚ × ℚ) (5, 12, 13)) (-2, 0, 2) =
      pythagoreanTripleMul (3, 4, 5) (pythagoreanTripleMul (5, 12, 13) (-2, 0, 2)) := by
  trans (-30, 224, 226) <;> norm_num [pythagoreanTripleMul_eq_half_sub_add]

-- Even the triples with negative first coordinate and zero second coordinate are infinite.
example : ratPythagoreanTriples.Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (-(n : ℚ) - 1, 0, (n : ℚ) + 1))
  · intro m n h
    exact_mod_cast add_right_cancel (congrArg (fun v : ℚ × ℚ × ℚ => v.2.2) h :
      (m : ℚ) + 1 = (n : ℚ) + 1)
  · intro n
    rw [mem_ratPythagoreanTriples_iff_mul]
    dsimp
    constructor
    · have hn : (0 : ℚ) ≤ (n : ℚ) := by positivity
      linarith
    · ring

-- Client: extract the inverse property of the public result for a nondegenerate triple.
example : ∃ v ∈ ratPythagoreanTriples,
    pythagoreanTripleMul ((3, 4, 5) : ℚ × ℚ × ℚ) v = (1, 0, 1) :=
  ratPythagoreanTriples_commGroup.2.2.2.2.1 _ three_four_five_mem_ratPythagoreanTriples
