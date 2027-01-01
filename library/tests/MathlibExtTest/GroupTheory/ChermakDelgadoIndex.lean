/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ChermakDelgadoIndex

/-- At index three the bound is nine, with no normality hypothesis on the given subgroup. -/
example {G : Type*} [Group G] [Finite G] (A : Subgroup G) [IsMulCommutative A]
    (hA : A.index = 3) :
    ∃ B : Subgroup G, B.Characteristic ∧ IsMulCommutative B ∧ B.index ≤ 9 := by
  obtain ⟨B, hc, ha, hi⟩ := A.exists_characteristic_isMulCommutative_index_le_sq
  rw [hA] at hi
  exact ⟨B, hc, ha, hi⟩

/-- For the whole of a finite abelian group the bound forces the witness to be the whole group. -/
example (G : Type*) [CommGroup G] [Finite G] :
    ∃ B : Subgroup G, B.Characteristic ∧ IsMulCommutative B ∧ B = ⊤ := by
  obtain ⟨B, hc, ha, hi⟩ :=
    (⊤ : Subgroup G).exists_characteristic_isMulCommutative_index_le_sq
  rw [Subgroup.index_top, one_pow] at hi
  exact ⟨B, hc, ha, Subgroup.index_eq_one.mp (le_antisymm hi B.index_pos)⟩
