/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.QSubgroup

/-! # Tests for Q-subgroups -/

open Subgroup

variable {G : Type*} [Group G]

-- Recover the intersection in the ambient group.
example (K : Subgroup G) (hK : K.IsQSubgroup) (N : Subgroup K) (hN : N.Normal) :
    K ⊓ normalClosure (N.map K.subtype : Set G) = N.map K.subtype := by
  rw [inf_comm, ← subgroupOf_map_subtype, hK N hN]

example : (⊤ : Subgroup G).IsQSubgroup := by
  intro N hN
  have : (N.map (⊤ : Subgroup G).subtype).Normal :=
    hN.map _ fun g => ⟨⟨g, mem_top g⟩, rfl⟩
  rw [normalClosure_eq_self]
  exact comap_map_eq_self_of_injective (⊤ : Subgroup G).subtype_injective N

example : (⊥ : Subgroup G).IsQSubgroup :=
  fun _ _ => Subsingleton.elim _ _
