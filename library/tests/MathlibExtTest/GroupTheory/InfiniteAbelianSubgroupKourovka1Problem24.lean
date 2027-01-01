/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.InfiniteAbelianSubgroupKourovka1Problem24

open MathlibExt.GroupTheory.InfiniteAbelianSubgroupKourovka1Problem24Wanted

-- Recover the existential form without restricting the quantifier to proper subgroups.
example : ∃ (G : Type) (_ : Group G), Infinite G ∧
    ∀ H : Subgroup G, (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) → (H : Set G).Finite := by
  by_contra h
  apply infiniteGroupHasInfiniteAbelianSubgroup_refuted
  intro G inst hG
  by_contra hn
  exact h ⟨G, inst, hG, fun H hc => Classical.byContradiction fun hf => hn ⟨H, hc, hf⟩⟩
