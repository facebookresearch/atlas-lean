/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicPairDerived.DerivedWords

/-!
# Second derived word
-/

open MathlibExt.GroupTheory.CyclicPairDerived
open scoped commutatorElement

example {G : Type*} [Group G] (a b c d : G) :
    ⁅⁅a, b⁆, ⁅c, d⁆⁆ ∈ Subgroup.derivedSeries G 2 := by
  rw [← closure_words]
  apply Subgroup.subset_closure
  exact ⟨_, ⟨a, Set.mem_univ _, b, Set.mem_univ _, rfl⟩,
    _, ⟨c, Set.mem_univ _, d, Set.mem_univ _, rfl⟩, rfl⟩
