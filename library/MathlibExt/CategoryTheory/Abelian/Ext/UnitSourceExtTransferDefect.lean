/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.UnitSourceExtTransfer
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The quotient obstruction to lifting through the source-unit transfer

The quotient of Ext(X,G(Z),n) by the actual transfer image records
classes that cannot be lifted to Ext(F(X),Z,n). Coefficient morphisms
induce its additive maps by the native transfer naturality equation.
No comparison isomorphism or image-preservation hypothesis is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Abelian.Ext

universe uC uD vC vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) (G : D ⥤ C) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : 𝟭 C ⟶ F ⋙ G)

/-- The actual additive quotient obstruction for the original coefficient object. -/
def UnitTransferDefect (X : C) (Z : D) (n : ℕ) : Type wC :=
  Ext.{wC} X (G.obj Z) n ⧸ (unitSourceExtTransfer F G η (𝟙 (G.obj Z)) n).range

instance instAddCommGroupUnitTransferDefect (X : C) (Z : D) (n : ℕ) :
    AddCommGroup (UnitTransferDefect F G η X Z n) :=
  inferInstanceAs (AddCommGroup (Ext.{wC} X (G.obj Z) n ⧸
    (unitSourceExtTransfer F G η (𝟙 (G.obj Z)) n).range))

/-- The native quotient projection gives the original class's lift obstruction. -/
def unitTransferObstruction (X : C) (Z : D) (n : ℕ) :
    Ext.{wC} X (G.obj Z) n →+ UnitTransferDefect F G η X Z n :=
  QuotientAddGroup.mk' (unitSourceExtTransfer F G η (𝟙 (G.obj Z)) n).range

instance instCoeUnitTransferDefect (X : C) (Z : D) (n : ℕ) :
    Coe (Ext.{wC} X (G.obj Z) n) (UnitTransferDefect F G η X Z n) :=
  ⟨unitTransferObstruction F G η X Z n⟩

/-- A quotient class is zero precisely when the original Ext class has a transfer lift. -/
lemma unitTransferDefect_zero_iff {X : C} {Z : D} {n : ℕ}
    (x : Ext.{wC} X (G.obj Z) n) :
    (x : UnitTransferDefect F G η X Z n) = 0 ↔
      ∃ a : Ext.{wD} (F.obj X) Z n,
        unitSourceExtTransfer F G η (𝟙 (G.obj Z)) n a = x := by
  change (x : Ext.{wC} X (G.obj Z) n ⧸
    (unitSourceExtTransfer F G η (𝟙 (G.obj Z)) n).range) = 0 ↔ _
  exact QuotientAddGroup.eq_zero_iff x

/-- Coefficient morphisms preserve the transfer image by an actual source prelift. -/
def unitTransferDefectCoefficientMap {X : C} {Z Z' : D} (f : Z ⟶ Z') (n : ℕ) :
    UnitTransferDefect F G η X Z n →+ UnitTransferDefect F G η X Z' n :=
  QuotientAddGroup.map
    (unitSourceExtTransfer F G η (𝟙 (G.obj Z)) n).range
    (unitSourceExtTransfer F G η (𝟙 (G.obj Z')) n).range
    ((mk₀ (G.map f)).postcomp X (add_zero n)) (by
      rintro x ⟨a, rfl⟩
      change ∃ b : Ext.{wD} (F.obj X) Z' n,
        unitSourceExtTransfer F G η (𝟙 (G.obj Z')) n b =
          (unitSourceExtTransfer F G η (𝟙 (G.obj Z)) n a).comp
            (mk₀ (G.map f)) (add_zero n)
      refine ⟨a.comp (mk₀ f) (add_zero n), ?_⟩
      exact unitSourceExtTransfer_postcomp F G η (𝟙 (G.obj Z))
        (𝟙 (G.obj Z')) f (G.map f) (by simp only [Category.comp_id, Category.id_comp]) n a)

/-- The quotient coefficient map has its original Ext representative. -/
lemma unitTransferDefectCoefficientMap_mk {X : C} {Z Z' : D}
    (f : Z ⟶ Z') (n : ℕ) (x : Ext.{wC} X (G.obj Z) n) :
    unitTransferDefectCoefficientMap F G η f n (x : UnitTransferDefect F G η X Z n) =
      (x.comp (mk₀ (G.map f)) (add_zero n) : UnitTransferDefect F G η X Z' n) := rfl

/-- Identity coefficients induce the identity map on the actual lift obstruction. -/
lemma unitTransferDefectCoefficientMap_id (X : C) (Z : D) (n : ℕ) :
    unitTransferDefectCoefficientMap F G η (X := X) (𝟙 Z) n =
      AddMonoidHom.id (UnitTransferDefect F G η X Z n) := by
  apply AddMonoidHom.ext
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  simp only [unitTransferDefectCoefficientMap_mk, Functor.map_id,
    comp_mk₀_id, AddMonoidHom.id_apply]

/-- Composed coefficients give the composed additive obstruction maps. -/
lemma unitTransferDefectCoefficientMap_comp {X : C} {Z Z' Z'' : D}
    (f : Z ⟶ Z') (g : Z' ⟶ Z'') (n : ℕ) :
    unitTransferDefectCoefficientMap F G η (X := X) (f ≫ g) n =
      (unitTransferDefectCoefficientMap F G η g n).comp
        (unitTransferDefectCoefficientMap F G η f n) := by
  apply AddMonoidHom.ext
  intro x
  refine Quotient.inductionOn x ?_
  intro a
  simp only [unitTransferDefectCoefficientMap_mk, AddMonoidHom.comp_apply,
    Functor.map_comp, ← mk₀_comp_mk₀, comp_assoc_of_second_deg_zero]

end CategoryTheory.Abelian.Ext
