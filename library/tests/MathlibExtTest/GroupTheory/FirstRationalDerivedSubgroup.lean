/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FirstRationalDerivedSubgroup

open Group

example (G : Type*) [Group G] : (firstRationalDerivedSubgroup G).Normal := inferInstance

example (G : Type*) [Group G] : commutator G ≤ firstRationalDerivedSubgroup G := by
  intro g hg
  exact mem_firstRationalDerivedSubgroup_iff.mpr ⟨1, Nat.one_pos, by rwa [pow_one]⟩

example (G : Type*) [CommGroup G] : firstRationalDerivedSubgroup G = CommGroup.torsion G := by
  ext g
  simp only [mem_firstRationalDerivedSubgroup_iff, commutator_eq_bot, Subgroup.mem_bot,
    CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
