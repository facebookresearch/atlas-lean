/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions are adapted from AxiomMath/Stacks,
StacksFrontier/Algebra/Homology/DerivedCategory/ExactFunctorBoundedBelow.lean
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived

/-!
# The original bounded exact derived action and its localization comparison
-/

@[expose] public noncomputable section

universe u₁ v₁ w₁ u₂ v₂ w₂

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

section Exact

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The action of an exact functor on the bounded below derived category: the restriction of
its action on the unbounded derived category, which preserves boundedness below. -/
def mapDerivedCategoryPlus : DerivedCategory.Plus A ⥤ DerivedCategory.Plus B :=
  DerivedCategory.TStructure.t.plus.lift (DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory) (by
    intro K
    let M := DerivedCategory.Plus.Qh.objPreimage K
    let e := (F.mapDerivedCategory.mapIso
      (DerivedCategory.Plus.ι.mapIso (DerivedCategory.Plus.Qh.objObjPreimageIso K))).symm ≪≫
      F.mapDerivedCategoryFactorsh.app M.obj
    exact DerivedCategory.TStructure.t.plus.prop_of_iso e.symm
      (DerivedCategory.Plus.Qh.obj (F.mapHomotopyCategoryPlus.obj M)).property)

/-- The bounded below derived action of an exact functor is induced degreewise. -/
def mapDerivedCategoryPlusFactorsh :
    DerivedCategory.Plus.Qh ⋙ F.mapDerivedCategoryPlus ≅
      F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh :=
  NatIso.ofComponents (fun K ↦ ObjectProperty.isoMk _ (F.mapDerivedCategoryFactorsh.app K.obj))
    (by intro K L f; ext; exact F.mapDerivedCategoryFactorsh.hom.naturality f.hom)

/-- `mapDerivedCategoryPlusFactorsh` presents the bounded below derived action as a lift of the
degreewise action along the localization functor. -/
instance mapDerivedCategoryPlusLifting :
    Localization.Lifting DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A)
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) F.mapDerivedCategoryPlus :=
  ⟨F.mapDerivedCategoryPlusFactorsh⟩

/-- The localization comparison exhibits the bounded action of an exact functor as a
right derived functor of its degreewise action followed by localization. -/
theorem mapDerivedCategoryPlus_isRightDerivedFunctor :
    F.mapDerivedCategoryPlus.IsRightDerivedFunctor
      F.mapDerivedCategoryPlusFactorsh.inv (HomotopyCategory.Plus.quasiIso A) :=
  Functor.isRightDerivedFunctor_of_inverts (HomotopyCategory.Plus.quasiIso A)
    F.mapDerivedCategoryPlus F.mapDerivedCategoryPlusFactorsh

variable [EnoughInjectives A]

/-- The right derived functor of an exact functor on bounded-below derived categories
is canonically isomorphic to its action induced degreewise. -/
def rightDerivedFunctorPlusExactIso :
    F.rightDerivedFunctorPlus ≅ F.mapDerivedCategoryPlus := by
  letI := F.mapDerivedCategoryPlus_isRightDerivedFunctor
  exact Functor.rightDerivedUnique F.rightDerivedFunctorPlus F.mapDerivedCategoryPlus
    F.rightDerivedFunctorPlusUnith F.mapDerivedCategoryPlusFactorsh.inv
    (HomotopyCategory.Plus.quasiIso A)

/-- On a localized bounded-below homotopy complex, the exact comparison carries the
right-derived unit to the inverse of the degreewise factorization isomorphism. -/
theorem rightDerivedFunctorPlusExactIso_unith_app (K : HomotopyCategory.Plus A) :
    F.rightDerivedFunctorPlusUnith.app K ≫
        F.rightDerivedFunctorPlusExactIso.hom.app (DerivedCategory.Plus.Qh.obj K) =
      F.mapDerivedCategoryPlusFactorsh.inv.app K := by
  let α := F.rightDerivedFunctorPlusUnith
  let β := F.mapDerivedCategoryPlusFactorsh.inv
  let W := HomotopyCategory.Plus.quasiIso A
  let τ : F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
      F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh := 𝟙 _
  change α.app K ≫
      (Functor.rightDerivedNatTrans F.rightDerivedFunctorPlus F.mapDerivedCategoryPlus
        α β W τ).app (DerivedCategory.Plus.Qh.obj K) = β.app K
  simpa only [τ, NatTrans.id_app, Category.id_comp] using
    (Functor.rightDerivedNatTrans_app F.rightDerivedFunctorPlus F.mapDerivedCategoryPlus
      α β W τ K)

end Exact

end CategoryTheory.Functor
