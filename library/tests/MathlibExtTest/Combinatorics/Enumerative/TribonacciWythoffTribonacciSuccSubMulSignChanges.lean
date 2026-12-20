/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.TribonacciWythoffTribonacciSuccSubMulSignChanges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for sign changes of the Tribonacci differences

With `α` the real root of `X ^ 3 = X ^ 2 + X + 1` (about `1.839`), the differences
`T (k + 1) - α * T k` for `k = 3, 4` are `2 - α` and `4 - 2 * α`, both positive. So two
consecutive differences can share a sign, and the window of three steps in
`tribonacci_succ_sub_mul_sign_changes` cannot be shortened to two.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.TribonacciWythoffTribonacciSuccSubMulSignChanges

open MetaMathlibExt

/-- The differences at `k = 3` and `k = 4` are both positive: `T₄ = 2`, `T₃ = 1`, `T₅ = 4` and
`α < 2`. -/
example (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) :
    0 < (tribonacci 4 : ℝ) - α * tribonacci 3 ∧ 0 < (tribonacci 5 : ℝ) - α * tribonacci 4 := by
  have hα2 : α < 2 := by nlinarith [sq_nonneg α, sq_nonneg (α - 1), sq_nonneg (α + 1)]
  have h3 : tribonacci 3 = 1 := by decide
  have h4 : tribonacci 4 = 2 := by decide
  have h5 : tribonacci 5 = 4 := by decide
  rw [h3, h4, h5]
  norm_num
  constructor <;> linarith

/-- At `n = 3` the third difference, `T₆ - α T₅ = 7 - 4 α`, cannot also be positive. -/
example (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1) :
    ¬ (∀ i < 3, 0 < (tribonacci (3 + i + 1) : ℝ) - α * tribonacci (3 + i)) :=
  (tribonacci_succ_sub_mul_sign_changes α hα 3).1

end MathlibExtTest.Combinatorics.Enumerative.TribonacciWythoffTribonacciSuccSubMulSignChanges
