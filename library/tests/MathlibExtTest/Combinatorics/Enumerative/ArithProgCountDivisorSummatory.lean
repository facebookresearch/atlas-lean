/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.ArithProgCountDivisorSummatory

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.ArithProgCountDivisorSummatory

-- The right-hand side at `n = 4` is `0 + 1 + 3 + 5 = 9`.
example : ∑ m ∈ Finset.range 4, ∑ k ∈ Finset.Icc 1 m, m / k = 9 := by decide

-- In `{1, 2, 3, 4}` there are `6` pairs, the `2` three-term progressions `{1, 2, 3}` and
-- `{2, 3, 4}`, and the full set, so `9` progressions in all.
example : {S : Finset ℕ | S ⊆ Finset.Icc 1 4 ∧ 2 ≤ S.card ∧
        ∃ a d : ℕ, 1 ≤ d ∧ (S : Set ℕ).IsAPOfLengthWith S.card a d}.ncard = 9 := by
  rw [ncard_arithProg_eq_sum_divisorSummatory 4 (by decide)]
  decide

end MathlibExtTest.Combinatorics.Enumerative.ArithProgCountDivisorSummatory
