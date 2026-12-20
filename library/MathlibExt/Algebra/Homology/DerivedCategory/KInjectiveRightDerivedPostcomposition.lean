/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveModelTest
public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveRightDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived

/-!
# Postcomposition of a right-derived functor computed on K-injectives

The universal comparison from the derived postcomposition is invertible on
K-injective models because both derived units are invertible there. The model
test then makes the whole comparison invertible and proves that postcomposition
retains the right-derived universal property.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

universe uC uD uH vC vD vH wC w

variable {C : Type uC} {D : Type uD} {H : Type uH}
  [Category.{vC} C] [Category.{vD} D] [Category.{vH} H]
  [Abelian C] [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C]
  (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ D)
  (RF : DerivedCategory C ⥤ D) (α : F ⟶ DerivedCategory.Qh ⋙ RF)
  [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
  (G : D ⥤ H)

/-- K-injective model units earn the right-derived property after any postcomposition. -/
theorem isRightDerivedFunctor_postcompose_of_kInjective_models :
    (RF ⋙ G).IsRightDerivedFunctor
      (whiskerRight α G ≫ (Functor.associator DerivedCategory.Qh RF G).hom)
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) := by
  let W := HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
  let R := (F ⋙ G).totalRightDerived DerivedCategory.Qh W
  let u := (F ⋙ G).totalRightDerivedUnit DerivedCategory.Qh W
  let β := whiskerRight α G ≫ (Functor.associator DerivedCategory.Qh RF G).hom
  let σ := R.rightDerivedDesc u W (RF ⋙ G) β
  have hmodel (I : CochainComplex C ℤ) (hI : I.IsKInjective) :
      IsIso (σ.app (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I))) := by
    letI : I.IsKInjective := hI
    let A := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I
    letI : IsIso (α.app A) :=
      F.isIso_rightDerivedUnit_app_of_isKInjective DerivedCategory.Qh RF α I
    letI : IsIso (u.app A) :=
      (F ⋙ G).isIso_rightDerivedUnit_app_of_isKInjective DerivedCategory.Qh R u I
    letI : IsIso (β.app A) := by
      change IsIso (G.map (α.app A) ≫
        (Functor.associator DerivedCategory.Qh RF G).hom.app A)
      infer_instance
    exact IsIso.of_isIso_fac_left (R.rightDerived_fac_app u W (RF ⋙ G) β A)
  letI : IsIso σ := DerivedCategory.isIso_of_isIso_on_kInjective_models σ hmodel
  exact (R.isRightDerivedFunctor_iff_isIso_rightDerivedDesc u W (RF ⋙ G) β).mpr
    (by infer_instance)

end CategoryTheory.Functor
