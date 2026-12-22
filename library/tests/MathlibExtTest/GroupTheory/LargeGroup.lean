/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LargeGroup

-- The subgroup need not be proper: the full group has index one.
example : Group.IsLarge (FreeGroup (Fin 2)) := by
  let H : Subgroup (FreeGroup (Fin 2)) := ⊤
  refine ⟨H, inferInstanceAs (⊤ : Subgroup (FreeGroup (Fin 2))).FiniteIndex, H.subtype, ?_⟩
  intro x
  exact ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩

-- Finite index alone is insufficient: the map must hit both free generators.
example (G : Type*) [Group G] [Subsingleton G] : ¬ Group.IsLarge G := by
  rintro ⟨H, _, f, hf⟩
  obtain ⟨x, hx⟩ := hf (FreeGroup.of (0 : Fin 2))
  obtain ⟨y, hy⟩ := hf (FreeGroup.of (1 : Fin 2))
  have he := congrArg f (Subsingleton.elim x y)
  rw [hx, hy] at he
  exact (by decide : (0 : Fin 2) ≠ 1) (FreeGroup.of_injective he)
