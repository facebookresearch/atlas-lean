/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.LineAvoidingBlockersErdosProblem105Wanted

namespace MathlibExt.Geometry.LineAvoidingBlockersErdosProblem105Wanted

/-- The statement is proved and available under its name. -/
example : ¬ lineAvoidingBlockers := lineAvoidingBlockers_refuted

/-- The two configurations have the sizes in the statement: `|A| = |B| + 3`. -/
example : pointsA.card = pointsB.card + 3 := by
  rw [pointsA_card, pointsB_card]

/-- The line through `(0, 6930)` and `(0, 7920)` (the vertical line `x = 0`) meets `B` at
`(0, 9240)`. -/
example : intPoint (0, 9240) ∈ line[ℝ, intPoint (0, 6930), intPoint (0, 7920)] :=
  intPoint_mem_line _ _ _ (by decide) (by decide)

/-- Every ordered pair of distinct points of `A` has a point of `B` on its line. -/
example (p q : ℤ × ℤ) (hp : p ∈ pointsA) (hq : q ∈ pointsA) (hpq : p ≠ q) :
    ∃ b ∈ pointsB, intPoint b ∈ line[ℝ, intPoint p, intPoint q] := by
  obtain ⟨b, hb, h⟩ := exists_cross_eq_zero p hp q hq hpq
  exact ⟨b, hb, intPoint_mem_line p q b hpq h⟩

end MathlibExt.Geometry.LineAvoidingBlockersErdosProblem105Wanted
