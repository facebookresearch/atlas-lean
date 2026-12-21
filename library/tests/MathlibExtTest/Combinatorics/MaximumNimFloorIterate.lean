/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.MaximumNimFloorIterate
meta import MathlibExt.Combinatorics.MaximumNimJosephus

/-! # Tests for the iterated floor reduction in Maximum Nim -/

namespace MathlibExtTest.MaximumNimFloorIterate

open MetaMathlibExt

-- At i = n the fixed decrement lasts two steps, not three.
example : let F := fun x : ℕ => 6 * x / 7
    Nat.iterate F 1 18 = 15 ∧ Nat.iterate F 2 18 = 12 ∧ Nat.iterate F 3 18 = 10 := by decide

-- Compute the recursive mex values without using the reduction theorem. Extending the
-- fixed decrement to a third step would predict pile 9, even with the wrong Grundy value.
#guard ([18, 15, 12, 10, 9].map (maximumNimGrundy (· / 7))) == [0, 0, 0, 0, 1]

-- At i = h = 1 the final pile is a multiple: preservation does not extend to the next step.
example : ¬7 ∣ 20 ∧ ¬7 ∣ 17 ∧ 7 ∣ 14 := by decide

example : maximumNimGrundy (· / 7) 20 = maximumNimGrundy (· / 7) 14 := by
  obtain ⟨h₁, h₂⟩ := maximumNimGrundy_mul_sub_eq_iterate_F 7 3 2 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h₁.trans h₂

#guard ([20, 17, 14, 12].map (maximumNimGrundy (· / 7))) == [2, 2, 2, 0]

-- The smallest admissible n, t and k take one step to the empty pile.
example : maximumNimGrundy (· / 2) 1 = maximumNimGrundy (· / 2) 0 := by
  obtain ⟨h₁, h₂⟩ := maximumNimGrundy_mul_sub_eq_iterate_F 2 1 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h₁.trans h₂


-- With k = 3 * 2 + 2 and i = 1, the third step still subtracts three stones.
example : maximumNimGrundy (· / 8) 23 = maximumNimGrundy (· / 8) 14 := by
  obtain ⟨h₁, h₂⟩ := maximumNimGrundy_mul_sub_eq_succ_iterate_F 8 3 2 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h₁.trans h₂

-- At i = h the t-th pile is a multiple, and the extra step can change the value.
#guard ([23, 20, 17, 14, 22, 19, 16].map (maximumNimGrundy (· / 8))) == [1, 1, 1, 1, 2, 2, 2]

-- The smallest admissible n with h > i has n = h = 2, so n - h is zero.
example : maximumNimGrundy (· / 4) 7 = maximumNimGrundy (· / 4) 3 := by
  obtain ⟨h₁, h₂⟩ := maximumNimGrundy_mul_sub_eq_succ_iterate_F 4 2 1 2 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact h₁.trans h₂

end MathlibExtTest.MaximumNimFloorIterate
