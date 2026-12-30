/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedKInjective
public import MathlibExt.AlgebraicGeometry.FourierMukai
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# Derived direct images of a sheaf of modules

* `derivedPushforwardSingleIso`: the derived direct image of a sheaf of modules is computed by the
  direct image of an injective resolution.
* `derivedPullbackIdIso`: the derived pullback along an identity morphism is the identity.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExt.AlgebraicGeometry.DerivedDirectImage

universe u

/-! ### Derived direct images and pullbacks of sheaves of modules -/

section Sheaves

open _root_.AlgebraicGeometry FourierMukai

attribute [local instance] HasDerivedCategory.standard

variable {X Y : Scheme.{u}}

-- The derived direct image of a sheaf is computed by an injective resolution.
def derivedPushforwardSingleIso [HasDerivedPushforwards.{u}] (f : X ⟶ Y) {E : X.Modules}
    (I : InjectiveResolution E) :
    (derivedPushforward f).obj ((DerivedCategory.singleFunctor X.Modules 0).obj E) ≅
      DerivedCategory.Q.obj (((Scheme.Modules.pushforward f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj I.cochainComplex) := by
  have hI : I.cochainComplex.IsKInjective := CochainComplex.isKInjective_of_injective _ 0
  let α : (Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ derivedPushforward f := derivedPushforwardUnit f
  have : (derivedPushforward f).IsRightDerivedFunctor α
      (HomologicalComplex.quasiIso X.Modules (ComplexShape.up ℤ)) :=
    derivedPushforward_isRightDerivedFunctor f
  have : IsIso ((derivedPushforwardUnit f).app I.cochainComplex) :=
    RightDerivedKInjective.isIso_unit (Scheme.Modules.pushforward f) α I.cochainComplex
  have : IsIso (DerivedCategory.Q.map I.ι') :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules _).2 inferInstance
  exact (derivedPushforward f).mapIso ((DerivedCategory.singleFunctorIsoCompQ X.Modules 0).app E ≪≫
    asIso (DerivedCategory.Q.map I.ι')) ≪≫
      (asIso ((derivedPushforwardUnit f).app I.cochainComplex)).symm

-- The derived pullback along the identity is the identity.
def derivedPullbackIdIso [HasDerivedPullbacks.{u}] (Y : Scheme.{u}) :
    derivedPullback (𝟙 Y) ≅ 𝟭 (D Y) := by
  let e : DerivedCategory.Q ⋙ 𝟭 (D Y) ≅ pullbackSource (𝟙 Y) :=
    Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight
      ((Functor.mapHomologicalComplexIdIso Y.Modules (ComplexShape.up ℤ)).symm ≪≫
        NatIso.mapHomologicalComplex (Scheme.Modules.pullbackId Y).symm (ComplexShape.up ℤ))
          DerivedCategory.Q
  have : (𝟭 (D Y)).IsLeftDerivedFunctor e.hom (quasiIso Y) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ e
  exact Functor.leftDerivedUnique _ _ (derivedPullbackCounit (𝟙 Y)) e.hom (quasiIso Y)

end Sheaves

end MathlibExt.AlgebraicGeometry.DerivedDirectImage
