/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeightedSchreierSmallOffset
import MathlibExt.Combinatorics.Enumerative.WeightedSchreierSplit

open MetaMathlibExt

-- On the diagonal, the four sets are ∅, {2}, {3}, and {2, 3}.
example : weightedSchreierCount 3 3 = 2 * Nat.fib 3 := by
  rw [weightedSchreierCount_three_three]
  decide

-- For k = 4 and n = 6, the eight sets omitting 4 consist of the empty set,
-- four singletons (2, 3, 5, 6), and three pairs from {3, 5, 6}.
-- Each is small enough to also include 4.
example : weightedSchreierCount 4 6 = 16 := by
  rw [weightedSchreierCount_eq_card_omit_add_card_insert (by decide) (by decide)]
  decide

-- Client at the endpoint k = l + 2, with l positive.
example : weightedSchreierCount 4 6 = 16 :=
  (weightedSchreierCount_add_of_le (k := 4) (l := 2) (by decide)).trans (by decide)
