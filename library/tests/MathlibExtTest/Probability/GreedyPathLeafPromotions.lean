/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.GreedyPathLeafPromotions
import Mathlib.Tactic

/-! # One-sided leaf promotions for a greedy path

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.4, greedy conditional expectations, p. 59. Vadhan selects a child with maximal conditional success. The coherent minimum number of Boolean leaf promotions is proved here. -/

namespace GreedyPathLeafPromotionsTest
open MathlibExt.Probability.GreedyPathLeafPromotions
example : reachable 0 [3,1,0] 7 ∧ deficit 0 [3,1,0]=2 := by
  constructor
  · exact ⟨4,3,⟨2,2,⟨1,1,by simp [reachable],by decide,by decide,by decide,rfl⟩,
      by decide,by decide,by decide,rfl⟩,by decide,by decide,by decide,rfl⟩
  · decide
end GreedyPathLeafPromotionsTest
