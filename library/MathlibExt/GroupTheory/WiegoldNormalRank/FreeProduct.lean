/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.IsPerfect

/-!
# Finiteness and perfectness of a free product

The two factor images generate the free product. Finite generation and containment in the
derived subgroup can therefore be checked on the two images separately.
-/

namespace Monoid.Coprod

variable {A B : Type*} [Group A] [Group B]

/-- A free product of two finitely generated groups is finitely generated. -/
public instance instFG [Group.FG A] [Group.FG B] : Group.FG (A ∗ B) := by
  apply Group.fg_def.mpr
  rw [← range_inl_sup_range_inr]
  infer_instance

/-- The free product of two perfect groups is perfect. -/
public instance instIsPerfect [Group.IsPerfect A] [Group.IsPerfect B] :
    Group.IsPerfect (A ∗ B) := by
  apply Group.isPerfect_def.mpr
  apply top_unique
  rw [← range_inl_sup_range_inr]
  apply sup_le <;>
    exact (Subgroup.isPerfect_iff.mp (Group.IsPerfect.range _)).symm.le.trans
      (Subgroup.commutator_mono le_top le_top)

end Monoid.Coprod
