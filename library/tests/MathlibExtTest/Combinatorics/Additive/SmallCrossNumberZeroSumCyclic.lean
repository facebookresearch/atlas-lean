/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SmallCrossNumberZeroSumCyclic

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Additive.SmallCrossNumberZeroSumCyclic

-- The six elements `0, 1, 2, 3, 4, 5` of `ℤ/6ℤ` have a nonempty zero-sum subsequence with cross
-- number at most one.
example : ∃ s : Finset (Fin 6), s.Nonempty ∧ ∑ i ∈ s, ((i : ℕ) : ZMod 6) = 0 ∧
    ∑ i ∈ s, (1 : ℚ) / addOrderOf ((i : ℕ) : ZMod 6) ≤ 1 :=
  ZMod.exists_zero_sum_cross_number_le_one (by decide) _

end MathlibExtTest.Combinatorics.Additive.SmallCrossNumberZeroSumCyclic
