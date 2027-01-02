/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PGroupMaximalAbelianNormal
import Mathlib.Algebra.Group.PUnit
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! # Centralizers of maximal abelian normal subgroups in groups of orders one and eight -/

open Subgroup DihedralGroup

-- The maximal abelian normal subgroup need not be proper.
example : centralizer (↑(⊤ : Subgroup PUnit) : Set PUnit) = ⊤ := by
  apply (IsPGroup.of_subsingleton 2 PUnit).centralizer_eq_of_maximal_abelian_normal
  exact ⟨⟨inferInstance, inferInstance⟩, fun _ _ _ ↦ le_top⟩

-- The rotation subgroup of the symmetries of a square has index two.
example : centralizer (zpowers (r 1 : DihedralGroup 4) : Set (DihedralGroup 4)) =
    zpowers (r 1 : DihedralGroup 4) := by
  let A := zpowers (r 1 : DihedralGroup 4)
  have hG : IsPGroup 2 (DihedralGroup 4) :=
    IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; decide)
  have hi : A.index = 2 := by
    have h := A.index_mul_card
    rw [Nat.card_zpowers, orderOf_r_one, DihedralGroup.nat_card] at h
    omega
  have hmax : IsCoatom A := isCoatom_of_index_prime (by rw [hi]; exact Nat.prime_two)
  apply hG.centralizer_eq_of_maximal_abelian_normal
  refine ⟨⟨normal_of_index_eq_two hi, inferInstance⟩, ?_⟩
  intro B hB hAB
  refine (isCoatom_iff_ge_of_le.mp hmax).2 B ?_ hAB
  rintro rfl
  exact DihedralGroup.not_commutative (by decide) (by decide) (topEquiv.isMulCommutative.mp hB.2)
