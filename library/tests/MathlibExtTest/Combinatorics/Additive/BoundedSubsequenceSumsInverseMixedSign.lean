/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Order.Fin.Tuple
import MathlibExt.Combinatorics.Additive.BoundedSubsequenceSumsInverseMixedSign

open MetaMathlibExt

-- The outer gaps agree but the middle gap differs. One copy of each middle value suffices.
example : ((boundedSubsequenceSums 1 1 (repetitionSequence ![(-3 : ℤ)] ![1] +
    repetitionSequence ![1, 4] ![1, 1])).card : ℤ) = yangChenBound ![1, 1, 1, 1] 2 := by
  have inv := boundedSubsequenceSums_inverse_mixedSign (n := 1) (p := 2) (by decide) (by decide)
    ![-3] ![1, 4] (by rw [Fin.strictMono_iff_lt_succ]; decide) (by decide)
    (by rw [Fin.strictMono_iff_lt_succ]; decide) (by decide) ![1] ![1, 1] (by decide) (by decide)
    3 (by decide) (by decide) 1 1 (by decide) (by decide) (by decide) (by decide)
  exact (inv.1 rfl rfl rfl).mpr ⟨1, 4, by decide, by decide, by decide⟩

-- Doubling the first positive entry destroys equality for the same support and one padding zero.
example : yangChenBound ![1, 1, 2, 1] 3 <
    (boundedSubsequenceSums 2 1 (repetitionSequence ![(-3 : ℤ)] ![1] +
      repetitionSequence ![1, 4] ![2, 1])).card := by decide

-- The two-element support excluded from the conclusion can attain equality without symmetry.
example : ((boundedSubsequenceSums 1 1 (repetitionSequence ![(-2 : ℤ)] ![1] +
    repetitionSequence ![7] ![2])).card : ℤ) = yangChenBound ![1, 1, 2] 2 := by decide

-- With five padded entries and all capacities one, equality recovers a punctured progression.
open scoped Pointwise in
example : ∃ e : ℤ, 0 < e ∧ Finset.univ.image ![(-4 : ℤ), -2] ∪ Finset.univ.image ![2, 4] =
    e • (Finset.Icc (-2 : ℤ) 2).erase 0 := by
  have inv := boundedSubsequenceSums_inverse_mixedSign (n := 2) (p := 2) (by decide) (by decide)
    ![-4, -2] ![2, 4] (by rw [Fin.strictMono_iff_lt_succ]; decide) (by decide)
    (by rw [Fin.strictMono_iff_lt_succ]; decide) (by decide) ![1, 1] ![1, 1] (by decide) (by decide)
    4 (by decide) (by decide) 2 1 (by decide) (by decide) (by decide) (by decide)
  exact (inv.2 (by decide) (by decide)).mp (by decide)
