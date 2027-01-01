/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.MixedMonsterSecondKind

/-! # Tests for mixed monsters of the second kind -/

open MathlibExt.GroupTheory.MonsterSecondKindExistenceKourovka6Problem64Wanted

example : ∃ (G : Type) (_ : Group G), IsMonsterSecondKind G ∧
    (∃ x : G, x ≠ 1 ∧ IsOfFinOrder x) ∧ ∃ y : G, ¬ IsOfFinOrder y :=
  existsMixedMonsterSecondKind_holds

-- Infinite order is represented by zero and is included in the generation condition.
example {G : Type} [Group G] (h : IsMonsterSecondKind G) (a : G) (ha : orderOf a = 0)
    (H : Subgroup G) (hH : H ≠ ⊤) :
    {c : G | ∃ g ∉ H, c = g⁻¹ * a * g ∧ Subgroup.closure {a, c} = ⊤}.Infinite :=
  h.2 a (by simp [ha]) H hH
