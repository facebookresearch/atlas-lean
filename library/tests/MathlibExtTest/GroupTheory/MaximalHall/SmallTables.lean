/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MaximalHall.SmallTables

open MaximalHall Matrix

example : ∃ H : Subgroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 7)), H.index = 7 := by
  obtain ⟨hc, H, h⟩ := seven_table
  refine ⟨H, ?_⟩
  have he := H.card_mul_index
  rw [hc, h] at he
  omega

example : ∃ H : Subgroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod 11)), H.index = 11 := by
  obtain ⟨hc, H, h⟩ := eleven_table
  refine ⟨H, ?_⟩
  have he := H.card_mul_index
  rw [hc, h] at he
  omega
