/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.PerfectCoverZModTwoPowerCount

namespace MetaMathlibExt

open PerfectSubsetSumCover

example : count (ZMod 1) = 1 := count_zmod_two_pow 0

example : count (ZMod 8) = 8 := count_zmod_two_pow 3

-- Both the odd representative and the order-four representative can be changed.
example : IsPerfectCover ({1, 2, 4} : Finset (ZMod 8)) ∧
    IsPerfectCover ({3, 4, 6} : Finset (ZMod 8)) ∧
    ({1, 2, 4} : Finset (ZMod 8)) ≠ {3, 4, 6} := by decide

-- Repetition of the order-eight class leaves the order-four class unrepresented.
example : ¬ IsPerfectCover ({1, 3, 4} : Finset (ZMod 8)) := by decide

-- Independently enumerate the finite subsets using the decidable cover predicate.
example : count (ZMod 8) = 8 := by
  rw [count_eq_card_filter]
  decide

end MetaMathlibExt
