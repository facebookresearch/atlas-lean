/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TwoClosedSL.Coupling

open MathlibExt.GroupTheory.TwoClosedSL MulAction Subgroup

variable {G Ω : Type} [Group G] [MulAction G Ω]

-- A free first orbit leaves no room for a shift on any orbit.
example (x y : Ω) (h : stabilizer G x = ⊥) : coupling G x y = stabilizer G y := by
  apply le_antisymm _ (stabilizer_le_coupling G x y)
  intro g hg
  obtain ⟨k, hk, e⟩ := hg 1
  rw [one_smul, h, mem_bot] at hk
  exact mem_stabilizer_iff.mpr (by rw [e, hk, one_smul])

-- When the second point is fixed by the group, the coupling subgroup is the whole group.
example (x y : Ω) (h : stabilizer G y = ⊤) : coupling G x y = ⊤ :=
  top_unique (h ▸ stabilizer_le_coupling G x y)
