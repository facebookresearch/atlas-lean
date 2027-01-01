/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ThreeMaximalSubgroupsInfiniteKourovka17Problem17

/-! # Tests for infinite groups with exactly three maximal subgroups -/

namespace MathlibExtTest.ThreeMaximalSubgroupsInfiniteKourovka17Problem17

open MathlibExt.GroupTheory.ThreeMaximalSubgroupsInfiniteKourovka17Problem17Wanted

-- Recover a single infinite group with a finite generating set and three maximal subgroups.
example : ∃ (G : Type) (_ : Group G), Group.FG G ∧
    {M : Subgroup G | IsCoatom M}.ncard = 3 ∧ Infinite G := by
  by_contra! h
  exact threeMaximalSubgroupsFinite_refuted fun G _ hfg hcard => h G _ hfg hcard

end MathlibExtTest.ThreeMaximalSubgroupsInfiniteKourovka17Problem17
