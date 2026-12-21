/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Order.Fin.Tuple
import MathlibExt.Combinatorics.Additive.BoundedSubsequenceSumsNonnegativeZeroInverse

open MetaMathlibExt
open scoped Pointwise

-- One copy of the middle term permits unequal gaps, even at the shortest allowed length.
example : ((boundedSubsequenceSums 1 1
    (repetitionSequence ![(0 : ℤ), 2, 9] ![1, 1, 1])).card : ℤ) = 4 := by
  have he := (boundedSubsequenceSums_inverse_of_nonneg_zero (m := 2) (by decide) ![2, 9]
    (by rw [Fin.strictMono_iff_lt_succ]; decide) (by decide) ![1, 1, 1] (by decide)
    3 (by decide) 1 1 (by decide) (by decide) (by decide) (by decide)).1 rfl rfl
  exact he.trans (by decide)

-- With the middle term doubled the five distinct sums exceed the four-element bound.
example : ¬ ∃ e : ℤ, 0 < e ∧
    Finset.univ.image (![(0 : ℤ), 3, 8] : Fin 3 → ℤ) = e • Finset.Icc 0 (2 : ℤ) := by
  have he := (boundedSubsequenceSums_inverse_of_nonneg_zero (m := 2) (by decide) ![3, 8]
    (by rw [Fin.strictMono_iff_lt_succ]; decide) (by decide) ![1, 2, 1] (by decide)
    4 (by decide) 1 2 (by decide) (by decide) (by decide) (by decide)).2.1 rfl (by decide)
  exact he.not.mp (by decide)

-- The four-term exception need not be a progression. Check the sums independently.
example : boundedSubsequenceSums 1 2 (repetitionSequence ![(0 : ℤ), 2, 5, 7] ![1, 1, 1, 1]) =
    {0, 2, 5, 7, 9, 12} := by decide

example : ((boundedSubsequenceSums 1 2
    (repetitionSequence ![(0 : ℤ), 2, 5, 7] ![1, 1, 1, 1])).card : ℤ) = 6 := by
  have he := (boundedSubsequenceSums_inverse_of_nonneg_zero (m := 3) (by decide) ![2, 5, 7]
    (by rw [Fin.strictMono_iff_lt_succ]; decide) (by decide) ![1, 1, 1, 1] (by decide)
    4 (by decide) 1 2 (by decide) (by decide) (by decide) (by decide)).2.2.1 rfl rfl rfl
  exact (he.mpr ⟨2, 5, by decide, by decide, by decide⟩).trans (by decide)

-- Repeating only the second positive value rules out the same exceptional support.
example : ¬ ∃ e : ℤ, 0 < e ∧
    Finset.univ.image (![(0 : ℤ), 2, 5, 7] : Fin 4 → ℤ) = e • Finset.Icc 0 (3 : ℤ) := by
  have he := (boundedSubsequenceSums_inverse_of_nonneg_zero (m := 3) (by decide) ![2, 5, 7]
    (by rw [Fin.strictMono_iff_lt_succ]; decide) (by decide) ![1, 1, 2, 1] (by decide)
    5 (by decide) 2 2 (by decide) (by decide) (by decide) (by decide)).2.2.2.1 rfl
    (.inr (by decide))
  exact he.not.mp (by decide)

-- Five distinct terms, no repeats and the largest possible lower cutoff.
example : ((boundedSubsequenceSums 3 1
    (repetitionSequence ![(0 : ℤ), 2, 4, 6, 8] ![1, 1, 1, 1, 1])).card : ℤ) =
      yangChenBound ![2, 1, 1, 1, 1] 4 := by
  have he := (boundedSubsequenceSums_inverse_of_nonneg_zero (m := 4) (by decide) ![2, 4, 6, 8]
    (by rw [Fin.strictMono_iff_lt_succ]; decide) (by decide) ![1, 1, 1, 1, 1] (by decide)
    5 (by decide) 3 1 (by decide) (by decide) (by decide) (by decide)).2.2.2.2 le_rfl
  exact he.mpr ⟨2, by decide, by decide⟩
