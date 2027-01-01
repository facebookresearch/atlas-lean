/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.BoundedPositiveSubsequenceRigidity

/-! # Multiplicity-sensitive equality in bounded sums of positive subsequences -/

namespace MathlibExtTest.BoundedPositiveSubsequenceRigidity

open MetaMathlibExt Finset
open scoped Pointwise

-- The pair need not be in the ratio 1:2 when the smaller value occurs only once.
example : (boundedSubsequenceSums 1 0 (repetitionSequence ![(2 : ℤ), 5] ![1, 3])).card = 7 ∧
    yangChenBound ![3, 1, 3] 4 = 7 := by decide

-- With two copies of the smaller value the same pair misses equality; 2,4 attain it.
example : (boundedSubsequenceSums 1 0 (repetitionSequence ![(2 : ℤ), 5] ![2, 2])).card = 8 ∧
    (boundedSubsequenceSums 1 0 (repetitionSequence ![(2 : ℤ), 4] ![2, 2])).card = 6 ∧
    yangChenBound ![3, 2, 2] 4 = 6 := by decide

-- The nonarithmetic triple 2,5,7 attains the bound with a repeat only at its largest value.
example : (boundedSubsequenceSums 1 0 (repetitionSequence ![(2 : ℤ), 5, 7] ![1, 1, 2])).card = 9 ∧
    yangChenBound ![3, 1, 1, 2] 4 = 9 := by decide

-- Moving that repeat separately to either of the smaller values destroys equality.
example : (boundedSubsequenceSums 1 0 (repetitionSequence ![(2 : ℤ), 5, 7] ![2, 1, 1])).card = 9 ∧
    yangChenBound ![3, 2, 1, 1] 4 = 7 ∧
    (boundedSubsequenceSums 1 0 (repetitionSequence ![(2 : ℤ), 5, 7] ![1, 2, 1])).card = 9 ∧
    yangChenBound ![3, 1, 2, 1] 4 = 8 := by decide

-- Exercise the inverse direction of the actual theorem with nonconstant multiplicities,
-- and with both a lower and an upper restriction on the number selected.
example (b : Fin 4 → ℤ) (hb : StrictMono b) (pos : ∀ i, 0 < b i)
    (extremal : ((boundedSubsequenceSums 2 1 (repetitionSequence b ![1, 2, 1, 2])).card : ℤ) =
      yangChenBound ![3, 1, 2, 1, 2] 5) :
    ∃ e : ℤ, 0 < e ∧ univ.image b = e • Icc 1 (4 : ℤ) := by
  have h := boundedSubsequenceSums_inverse_of_pos (by decide : 2 ≤ 4) b hb pos ![1, 2, 1, 2]
    (by decide) 6 (by decide) 2 1 (by decide) (by decide) (by decide) (by decide)
  exact (h.2.2.2.2 (by decide)).mp extremal

end MathlibExtTest.BoundedPositiveSubsequenceRigidity
