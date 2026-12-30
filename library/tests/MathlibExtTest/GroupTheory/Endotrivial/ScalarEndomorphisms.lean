/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.ScalarEndomorphisms

-- On the trivial line the projector is already the identity.
example {G k : Type} [Group G] [Fintype G] [Field k] (H : Subgroup G) [Fintype H]
    (hc : (Fintype.card H : k) = 0) (hi : (H.index : k) ≠ 0) :
    ∃ P : Rep.{0} k G, CategoryTheory.Projective P ∧
      Nonempty ((CategoryTheory.ihom (Rep.trivial k G k)).obj (Rep.trivial k G k) ≅
        CategoryTheory.Limits.biprod (Rep.trivial k G k) P) := by
  refine Endotrivial.scalar_complement (Rep.trivial k G k) H hc hi (1 : k)
    LinearMap.id rfl ?_
  have he : (LinearMap.id : k →ₗ[k] k).smulRight (1 : k) = 1 := by
    apply LinearMap.ext
    intro a
    simp
  rw [he, sub_self]
  exact Submodule.zero_mem _
