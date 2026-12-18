/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MonsterFirstKind

/-! # Tests for `MathlibExt.GroupTheory.MonsterFirstKind` -/

namespace MathlibExtTest.GroupTheory.MonsterFirstKind

open MathlibExt.GroupTheory.MonsterTorsionFreeCentralExtensionKourovka14Problem104Wanted

/-- A monster of the first kind is infinite. -/
example (G : Type) [Group G] (h : IsMonsterFirstKind G) : Infinite G := h.1

/-- The defining clauses of a monster of the first kind. -/
example (G : Type) [Group G] : IsMonsterFirstKind G ↔
    Infinite G ∧ (∃ a : G, orderOf a ∉ ({1, 2} : Set ℕ)) ∧
      ∀ a : G, orderOf a ∉ ({1, 2} : Set ℕ) → ∀ H : Subgroup G, H ≠ ⊤ →
        ∃ g ∉ H, Subgroup.closure {a, g⁻¹ * a * g} = ⊤ := Iff.rfl

end MathlibExtTest.GroupTheory.MonsterFirstKind
