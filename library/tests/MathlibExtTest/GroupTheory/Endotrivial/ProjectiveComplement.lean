/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.ProjectiveComplement

-- With both maps the identity the complementary projector is zero.
example {G k : Type} [Group G] [Fintype G] [Field k] (M : Rep.{0} k G) :
    ∃ P : Rep.{0} k G, CategoryTheory.Projective P ∧
      Nonempty (M ≅ CategoryTheory.Limits.biprod M P) := by
  refine (Endotrivial.complement_iff M M).mpr ⟨LinearMap.id, LinearMap.id,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, ?_⟩
  rw [LinearMap.id_comp, sub_self]
  exact Submodule.zero_mem _
