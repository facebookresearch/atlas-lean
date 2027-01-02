/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.ExactFunctorHomology
public import MathlibExt.Algebra.Homology.DerivedCategory.ExactFunctorPlusAction
public import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-!
# The bounded restriction of an exact functor on derived categories

The earned exact-functor homology comparison preserves the original lower
and upper cohomological bounds. Its native derived functor therefore lifts
to the full bounded-below derived category. The underlying complexes and
maps are the same native derived images, and the single-object comparison
is the preimage of the native comparison under the fully faithful inclusion.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD wC wD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor preserves the original cohomological lower bound. -/
theorem mapDerivedCategory_obj_isGE (K : DerivedCategory C) (a : ℤ) [K.IsGE a] :
    (F.mapDerivedCategory.obj K).IsGE a := by
  rw [DerivedCategory.isGE_iff]
  intro n hn
  exact (F.map_isZero (K.isZero_of_isGE a n hn)).of_iso
    ((F.mapDerivedCategoryHomologyIso n).app K)

/-- An exact functor also preserves the original cohomological upper bound. -/
theorem mapDerivedCategory_obj_isLE (K : DerivedCategory C) (a : ℤ) [K.IsLE a] :
    (F.mapDerivedCategory.obj K).IsLE a := by
  rw [DerivedCategory.isLE_iff]
  intro n hn
  exact (F.map_isZero (K.isZero_of_isLE a n hn)).of_iso
    ((F.mapDerivedCategoryHomologyIso n).app K)

/-- Forgetting the bounded restriction gives exactly the original native derived functor. -/
def mapDerivedCategoryPlusCompιIso :
    F.mapDerivedCategoryPlus ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory := Iso.refl _

theorem mapDerivedCategoryPlus_obj_isGE (K : DerivedCategory.Plus C)
    (a : ℤ) [K.IsGE a] : (F.mapDerivedCategoryPlus.obj K).IsGE a := by
  rw [← DerivedCategory.Plus.isGE_ι_obj_iff]
  exact F.mapDerivedCategory_obj_isGE (DerivedCategory.Plus.ι.obj K) a

theorem mapDerivedCategoryPlus_obj_isLE (K : DerivedCategory.Plus C)
    (a : ℤ) [K.IsLE a] : (F.mapDerivedCategoryPlus.obj K).IsLE a := by
  rw [← DerivedCategory.Plus.isLE_ι_obj_iff]
  exact F.mapDerivedCategory_obj_isLE (DerivedCategory.Plus.ι.obj K) a

/-- The bounded cohomology comparison is the same earned native comparison. -/
def mapDerivedCategoryPlusHomologyIso (n : ℤ) :
    F.mapDerivedCategoryPlus ⋙ DerivedCategory.Plus.homologyFunctor D n ≅
      DerivedCategory.Plus.homologyFunctor C n ⋙ F :=
  (Functor.associator F.mapDerivedCategoryPlus DerivedCategory.Plus.ι
    (DerivedCategory.homologyFunctor D n)).symm ≪≫
  isoWhiskerRight F.mapDerivedCategoryPlusCompιIso (DerivedCategory.homologyFunctor D n) ≪≫
  Functor.associator DerivedCategory.Plus.ι F.mapDerivedCategory
    (DerivedCategory.homologyFunctor D n) ≪≫
  isoWhiskerLeft DerivedCategory.Plus.ι (F.mapDerivedCategoryHomologyIso n) ≪≫
  (Functor.associator DerivedCategory.Plus.ι (DerivedCategory.homologyFunctor C n) F).symm

/-- The actual single-object comparison in the bounded full subcategory. -/
def mapDerivedCategoryPlusSingleFunctor (n : ℤ) :
    DerivedCategory.Plus.singleFunctor C n ⋙ F.mapDerivedCategoryPlus ≅
      F ⋙ DerivedCategory.Plus.singleFunctor D n :=
  NatIso.ofComponents
    (fun X => (DerivedCategory.Plus.ι (C := D)).preimageIso
      ((F.mapDerivedCategorySingleFunctor n).app X)) (by
    intro X Y f
    let I := DerivedCategory.Plus.ι (C := D)
    let S := DerivedCategory.Plus.singleFunctor C n ⋙ F.mapDerivedCategoryPlus
    let T := F ⋙ DerivedCategory.Plus.singleFunctor D n
    let s : I.obj (S.obj X) ⟶ I.obj (S.obj Y) :=
      F.mapDerivedCategory.map ((DerivedCategory.singleFunctor C n).map f)
    let t : I.obj (T.obj X) ⟶ I.obj (T.obj Y) :=
      (DerivedCategory.singleFunctor D n).map (F.map f)
    let e (Z : C) : I.obj (S.obj Z) ⟶ I.obj (T.obj Z) :=
      (F.mapDerivedCategorySingleFunctor n).hom.app Z
    let p (Z : C) : S.obj Z ⟶ T.obj Z :=
      I.preimage (X := S.obj Z) (Y := T.obj Z) (e Z)
    have hp (Z : C) : I.map (p Z) = e Z :=
      I.map_preimage (X := S.obj Z) (Y := T.obj Z) (e Z)
    have hNat : s ≫ e Y = e X ≫ t :=
      (F.mapDerivedCategorySingleFunctor n).hom.naturality f
    apply I.map_injective
    change s ≫ I.map (p Y) = I.map (p X) ≫ t
    exact Eq.trans (congrArg (fun k : I.obj (S.obj Y) ⟶ I.obj (T.obj Y) => s ≫ k) (hp Y))
      (Eq.trans hNat
        (congrArg (fun k : I.obj (S.obj X) ⟶ I.obj (T.obj X) => k ≫ t) (hp X).symm)))

end CategoryTheory.Functor
