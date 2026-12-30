/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Diophantine.IntervalMultiplePositivity
import Mathlib.Tactic.NormNum

/-! # Tests for the bounded positivity test for a multiple in an open interval -/

namespace MathlibExtTest.NumberTheory.Diophantine.IntervalMultiplePositivity

open MetaMathlibExt (bounded_positivity_test_interval_multiple)

-- The multiple `3` of `3` lies in `(1, 5)`, so the bounded test holds; at `y = 7` the left
-- disjunct holds.
example : (1 : ℤ) < (7 - 1) * 3 ∨ (7 : ℤ) * 3 < 5 :=
  (bounded_positivity_test_interval_multiple 3 1 5 (by norm_num)).1.mp
    ⟨1, by norm_num, by norm_num⟩ 7 (by norm_num) (by norm_num)

-- No multiple of `5` lies in `(1, 4)`: the bounded test fails at `y = 1`.
example : ¬ ∃ z : ℤ, 1 < z * 5 ∧ z * 5 < 4 := by
  intro h
  rcases (bounded_positivity_test_interval_multiple 5 1 4 (by norm_num)).1.mp h 1
    (by norm_num) (by norm_num) with h1 | h1 <;> norm_num at h1

-- With `t - s = 3 ≤ 5 = g`, the product form gives the same answer: `Z(1) = -1`.
example : ¬ ∃ z : ℤ, 1 < z * 5 ∧ z * 5 < 4 := by
  intro h
  have := (bounded_positivity_test_interval_multiple 5 1 4 (by norm_num)).2.1 (by norm_num) |>.mp h
    1 (by norm_num) (by norm_num)
  norm_num at this

-- The product form needs `t - s ≤ g`: for `g = 2`, `s = 0` and `t = 5` the multiple `2` lies in
-- `(0, 5)`, but `Z(2) = 2 * (-1) < 0` inside the tested range.
example : (∃ z : ℤ, 0 < z * 2 ∧ z * 2 < 5) ∧ ¬ (0 : ℤ) < ((2 - 1) * 2 - 0) * (2 * 2 - 5) :=
  ⟨⟨1, by norm_num, by norm_num⟩, by norm_num⟩

-- Outside the tested range the product is positive, here at `y = 30 > L = 28` and `y = -28`.
example : (0 : ℤ) < ((30 - 1) * 3 - 1) * (30 * 3 - 5) :=
  (bounded_positivity_test_interval_multiple 3 1 5 (by norm_num)).2.2.2 30 (by norm_num)

example : (0 : ℤ) < ((-28 - 1) * 3 - 1) * (-28 * 3 - 5) :=
  (bounded_positivity_test_interval_multiple 3 1 5 (by norm_num)).2.2.1 (-28) (by norm_num)

end MathlibExtTest.NumberTheory.Diophantine.IntervalMultiplePositivity
