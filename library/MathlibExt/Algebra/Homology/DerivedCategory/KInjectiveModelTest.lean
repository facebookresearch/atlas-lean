/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedTermwiseInjectiveModel
public import Mathlib.CategoryTheory.NatIso

/-!
# Testing transformations on K-injective models

Every derived object of a Grothendieck abelian category has a K-injective model.
A transformation between functors out of the derived category is invertible if
its components on these models are invertible. Naturality transports the model
test to an arbitrary derived object.
-/

@[expose] public noncomputable section

namespace DerivedCategory

open CategoryTheory

universe uC uD vC vD wC w

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C]
  {F G : DerivedCategory C ⥤ D} (τ : F ⟶ G)

/-- K-injective representatives suffice to test each component of a transformation. -/
theorem isIso_app_of_isIso_on_kInjective_models
    (hτ : ∀ I : CochainComplex C ℤ, I.IsKInjective →
      IsIso (τ.app (Qh.obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)) ))
    (X : DerivedCategory C) : IsIso (τ.app X) := by
  let K := Q.objPreimage X
  obtain ⟨I, q, _, hI, hq⟩ := CochainComplex.exists_termwiseInjective_kInjective_model K
  letI : IsIso (Q.map q) := (isIso_Q_map_iff_quasiIso q).mpr hq
  let e : Qh.obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) ≅ X :=
    (quotientCompQhIso C).app I ≪≫ (asIso (Q.map q)).symm ≪≫ Q.objObjPreimageIso X
  letI : IsIso (τ.app (Qh.obj
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I))) := hτ I hI
  letI : IsIso (F.map e.hom) := inferInstance
  letI : IsIso (τ.app (Qh.obj
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)) ≫ G.map e.hom) := inferInstance
  exact IsIso.of_isIso_fac_left (τ.naturality e.hom)

/-- The model-component criterion gives invertibility of the whole transformation. -/
theorem isIso_of_isIso_on_kInjective_models
    (hτ : ∀ I : CochainComplex C ℤ, I.IsKInjective →
      IsIso (τ.app (Qh.obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)) )) :
    IsIso τ := by
  letI (X : DerivedCategory C) : IsIso (τ.app X) :=
    isIso_app_of_isIso_on_kInjective_models τ hτ X
  exact NatIso.isIso_of_isIso_app τ

end DerivedCategory
