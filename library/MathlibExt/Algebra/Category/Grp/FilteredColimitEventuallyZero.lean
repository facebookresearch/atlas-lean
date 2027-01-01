/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Eventual-zero criterion for filtered colimits of additive groups

If every element of every object in a filtered diagram of additive
commutative groups maps to zero at some later object, then the colimit is
subsingleton, hence a zero object.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AddCommGrpCat

/-- A filtered colimit is subsingleton when every representative eventually
maps to zero. -/
theorem filteredColimit_subsingleton_of_eventually_zero
    {J : Type u} [Category.{v} J] [IsFiltered J] [UnivLE.{v, u}]
    (D : J ⥤ AddCommGrpCat.{u})
    (hzero : ∀ (j : J) (x : D.obj j),
      ∃ (k : J) (f : j ⟶ k), D.map f x = 0) :
    Subsingleton ↑(colimit D) := by
  let c := colimit.cocone D
  let _ : PreservesFilteredColimitsOfSize.{v, u}
      (forget AddCommGrpCat.{u}) :=
    preservesFilteredColimitsOfSize_of_univLE.{u, u, v, u}
      (forget AddCommGrpCat.{u})
  have hc : IsColimit ((forget AddCommGrpCat).mapCocone c) :=
    isColimitOfPreserves (forget AddCommGrpCat) (colimit.isColimit D)
  constructor
  intro x y
  have hz : ∀ z : ↑(colimit D), z = 0 := by
    intro z
    obtain ⟨j, xj, hxj⟩ := Types.jointly_surjective_of_isColimit hc z
    obtain ⟨k, f, hf⟩ := hzero j xj
    calc
      z = (colimit.ι D j) xj := hxj.symm
      _ = (colimit.ι D k) (D.map f xj) := by
        exact (ConcreteCategory.congr_hom (colimit.w D f) xj).symm
      _ = (colimit.ι D k) 0 := by rw [hf]
      _ = 0 := map_zero _
  exact (hz x).trans (hz y).symm

/-- The categorical zero-object form of the eventual-zero criterion. -/
theorem filteredColimit_isZero_of_eventually_zero
    {J : Type u} [Category.{v} J] [IsFiltered J] [UnivLE.{v, u}]
    (D : J ⥤ AddCommGrpCat.{u})
    (hzero : ∀ (j : J) (x : D.obj j),
      ∃ (k : J) (f : j ⟶ k), D.map f x = 0) :
    IsZero (colimit D) := by
  let _ : Subsingleton ↑(colimit D) :=
    filteredColimit_subsingleton_of_eventually_zero D hzero
  exact AddCommGrpCat.isZero_of_subsingleton _

end AddCommGrpCat
