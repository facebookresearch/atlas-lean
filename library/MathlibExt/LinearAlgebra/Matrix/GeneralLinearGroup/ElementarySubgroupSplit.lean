/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.ElementarySubgroup

/-!
# Reflection of elementary membership under split coefficient maps

The argument uses the landed coefficient maps in `GeneralLinearGroup/Map.lean` and
membership preservation in `GeneralLinearGroup/ElementarySubgroup.lean`.
-/

public section

namespace Matrix.GeneralLinearGroup

/-- An entrywise coefficient map with a ring-homomorphic left inverse preserves and reflects
membership in the finite elementary subgroup. -/
lemma mapRingHom_mem_elementarySubgroup_iff_of_split {n : Type*} [DecidableEq n] [Fintype n]
    {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (r : S →+* R)
    (hr : r.comp f = RingHom.id R) (g : GL n R) :
    mapRingHom f g ∈ elementarySubgroup n S ↔ g ∈ elementarySubgroup n R := by
  refine ⟨?_, ElementarySubgroup.mapRingHom_mem f⟩
  intro hg
  have back := ElementarySubgroup.mapRingHom_mem r hg
  change (mapRingHom r).comp (mapRingHom f) g ∈ elementarySubgroup n R at back
  rw [← mapRingHom_comp f r, hr, mapRingHom_id] at back
  exact back

end Matrix.GeneralLinearGroup
