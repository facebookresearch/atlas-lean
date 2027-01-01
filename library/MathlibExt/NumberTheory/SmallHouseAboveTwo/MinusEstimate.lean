/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.SmallHouseAboveTwo.MinusProduct

/-!
# A weighted polynomial inequality with a plus sign

For real numbers `x` and `y` in `[-2, 413 / 125]` and `z = (x ^ 2 - 2 + y) / 4`, the absolute value
of `minusProduct x z * minusWeight x` is less than `minusWeight y` (`abs_minusProduct_mul_lt`).
-/

namespace MathlibExt.NumberTheory.SmallHouseAboveTwo

open FixedInterval

private theorem covered_minusTest_right_left : covered minusTest 10 range.right range.left := by
  decide +kernel

private theorem covered_minusTest_right_right : covered minusTest 10 range.right range.right := by
  decide +kernel

/-- If `x` and `y` lie in `[-2, 413 / 125]` and `z = (x ^ 2 - 2 + y) / 4`, then the absolute value
of `minusProduct x z * minusWeight x` is less than `minusWeight y`. -/
public theorem abs_minusProduct_mul_lt {x y : ℝ} (hx : x ∈ Set.Icc (-2) (413 / 125))
    (hy : y ∈ Set.Icc (-2) (413 / 125)) :
    |minusProduct x ((x ^ 2 - 2 + y) / 4) * minusWeight x| < minusWeight y :=
  of_covered (P := fun x y ↦ |minusProduct x ((x ^ 2 - 2 + y) / 4) * minusWeight x| <
      minusWeight y) lt_of_minusTest
    (covered_of_quarters covered_minusTest_left_left covered_minusTest_left_right
      covered_minusTest_right_left covered_minusTest_right_right)
    (encloses_range hx) (encloses_range hy)

end MathlibExt.NumberTheory.SmallHouseAboveTwo
