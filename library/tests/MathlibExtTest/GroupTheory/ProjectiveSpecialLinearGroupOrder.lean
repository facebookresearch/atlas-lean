/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ProjectiveSpecialLinearGroupOrder
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Numerical checks for projective special linear groups

These fields give centers of orders one, two and three, respectively.
-/

open scoped MatrixGroups
open Matrix.ProjectiveSpecialLinearGroup

example : Nat.card PSL(2, ZMod 2) = 6 := by
  rw [natCard (by decide) (ZMod 2), Matrix.card_SL_field, ZMod.card, Nat.card_zmod]
  decide

example : Nat.card PSL(2, ZMod 3) = 12 := by
  rw [natCard (by decide) (ZMod 3), Matrix.card_SL_field, ZMod.card, Nat.card_zmod]
  decide

example : Nat.card PSL(3, GaloisField 2 2) = 20160 := by
  let instFintype : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  rw [natCard (by decide) (GaloisField 2 2), Matrix.card_SL_field, Fintype.card_eq_nat_card,
    GaloisField.card 2 2 (by decide)]
  decide
