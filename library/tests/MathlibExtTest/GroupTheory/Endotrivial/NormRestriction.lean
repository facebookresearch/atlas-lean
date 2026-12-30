/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.Endotrivial.NormRestriction

-- The two norm images on invariant vectors agree for index invertible in k.
example {G k V : Type} [Group G] [Fintype G] [Field k] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (H : Subgroup G) [Fintype H]
    (hi : (H.index : k) ≠ 0) (x : V) (hx : ∀ g, ρ g x = x) :
    x ∈ LinearMap.range ρ.norm ↔
      x ∈ LinearMap.range (Representation.norm (ρ.comp H.subtype)) :=
  ⟨fun h => Endotrivial.norm_restrict ρ H h,
    Endotrivial.norm_of_restriction ρ H hi hx⟩
