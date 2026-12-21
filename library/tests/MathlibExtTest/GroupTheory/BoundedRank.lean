/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BoundedRank

/-!
# Tests for groups of bounded rank

* Rank at most `r` implies rank at most any `s ≥ r`.
-/

namespace BoundedRankTest

open MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58Wanted

example (G : Type*) [Group G] {r s : ℕ} (h : RankLE G r) (hrs : r ≤ s) : RankLE G s :=
  fun H hH => (h H hH).imp fun _ hS => ⟨hS.1.trans hrs, hS.2⟩

end BoundedRankTest
