/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TwoGroupAbelianRankLinearBound

/-!
# A counterexample to the particular bound `n + 3`

Extract a finite 2-group requiring more than three generators beyond the bound for its
abelian subgroups. This uses only the public theorem, not its private construction.
-/

open MathlibExt.GroupTheory.TwoGroupAbelianRankLinearBoundKourovka4Problem61Wanted

example : ∃ (n : ℕ) (G : Type) (_ : Group G) (_ : Finite G), IsPGroup 2 G ∧
    (∀ A : Subgroup G, (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) → Group.rank A ≤ n) ∧
    n + 3 < Group.rank G := by
  by_contra h
  apply existsLinearGeneratorBoundTwoGroups_refuted
  refine ⟨1, 3, ?_⟩
  intro n G _ _ hp hA
  rw [one_mul]
  exact le_of_not_gt fun hg ↦ h ⟨n, G, inferInstance, inferInstance, hp, hA, hg⟩
