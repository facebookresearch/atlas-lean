/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.FastTwoSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Floor

/-! # FastTwoSum tests -/

namespace CSLibExtTest.Algorithms.Lean.Numerical.FastTwoSumTests

open Cslib.Algorithms.Lean.FloatingPoint

/-- `1` is a `p = 3` float. -/
theorem isFloat_3_one : IsFloat 3 (1 : ℚ) := by
  refine ⟨1, 0, by norm_num, by norm_num⟩

/-- `12` is a `p = 3` float. -/
theorem isFloat_3_twelve : IsFloat 3 (12 : ℚ) := by
  refine ⟨3, 2, by norm_num, by norm_num⟩

/-- Magnitude hypothesis fails for `(a, b) = (1, 12)`. -/
theorem boundary_hyp_false : ¬ |(12 : ℚ)| ≤ |(1 : ℚ)| := by
  norm_num

/-- Invalid order computes `(12, 0)`. -/
theorem boundary_pair : fastTwoSum 3 (1 : ℚ) 12 = (12, 0) := by
  decide +kernel

/-- Invalid-order component sum is `12`. -/
theorem boundary_sum :
    (fastTwoSum 3 (1 : ℚ) 12).1 + (fastTwoSum 3 (1 : ℚ) 12).2 = 12 := by
  rw [boundary_pair]
  norm_num

/-- Invalid-order sum `12` differs from `1 + 12 = 13`. -/
theorem boundary_sum_ne :
    (fastTwoSum 3 (1 : ℚ) 12).1 + (fastTwoSum 3 (1 : ℚ) 12).2 ≠
      (1 : ℚ) + 12 := by
  rw [boundary_sum]
  norm_num

/-- Valid order sums to `13` via `fastTwoSum_add`. -/
theorem valid_order_sum :
    (fastTwoSum 3 (12 : ℚ) 1).1 + (fastTwoSum 3 (12 : ℚ) 1).2 = 13 := by
  have h := fastTwoSum_add (p := 3) (by norm_num) isFloat_3_twelve
    isFloat_3_one (by norm_num)
  have h13 : (12 : ℚ) + 1 = 13 := by norm_num
  rw [h13] at h
  exact h

/-- 53-bit precision (as in binary64), with unbounded exponents, over
the reals. -/
example {a b : ℝ} (ha : IsFloat 53 a) (hb : IsFloat 53 b)
    (h : |b| ≤ |a|) :
    (fastTwoSum 53 a b).1 + (fastTwoSum 53 a b).2 = a + b :=
  fastTwoSum_add (by norm_num) ha hb h

#print axioms fastTwoSum_add

end CSLibExtTest.Algorithms.Lean.Numerical.FastTwoSumTests
