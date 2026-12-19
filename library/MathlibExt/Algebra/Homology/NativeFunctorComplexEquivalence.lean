/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexAssembly
public import Mathlib.CategoryTheory.Equivalence

/-!
# Original functor-of-complexes equivalence

Use the existing native complexOfFunctorsToFunctorToComplex in the
forward direction and the actual degreewise assembly in reverse.
Original identity components give both comparison isomorphisms and the
triangle equation. No replacement of the differentials or supplied
comparison isomorphism is needed; zero morphisms suffice.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {ι : Type uI} {c : ComplexShape ι}

/-- Original identity components compare a complex of functors with its assembled native image. -/
def functorComplexUnitIso (K : HomologicalComplex (J ⥤ D) c) :
    K ≅ ofFunctor K.asFunctor :=
  isoOfComponents
    (fun i => NatIso.ofComponents (fun j => Iso.refl _) (by
      intro j j' u
      change (K.X i).map u ≫ 𝟙 _ = 𝟙 _ ≫ (K.X i).map u
      simp only [Category.comp_id, Category.id_comp]))
    (by
      intro i k _
      apply NatTrans.ext
      funext j
      change 𝟙 _ ≫ (K.d i k).app j = (K.d i k).app j ≫ 𝟙 _
      simp only [Category.id_comp, Category.comp_id])

/--
Original identity components compare the assembled functor with its original functor of
complexes.
-/
def functorComplexCounitIso (F : J ⥤ HomologicalComplex D c) :
    (ofFunctor F).asFunctor ≅ F :=
  NatIso.ofComponents
    (fun j => isoOfComponents (fun i => Iso.refl _) (by
      intro i k _
      change 𝟙 _ ≫ (F.obj j).d i k = (F.obj j).d i k ≫ 𝟙 _
      simp only [Category.id_comp, Category.comp_id]))
    (by
      intro j j' u
      apply hom_ext
      intro i
      change (F.map u).f i ≫ 𝟙 _ = 𝟙 _ ≫ (F.map u).f i
      simp only [Category.comp_id, Category.id_comp])

/-- The original complex unit is natural in every actual morphism of diagram-valued complexes. -/
def functorComplexUnitNatIso :
    𝟭 (HomologicalComplex (J ⥤ D) c) ≅
      complexOfFunctorsToFunctorToComplex ⋙ functorToComplexOfFunctors :=
  NatIso.ofComponents functorComplexUnitIso (by
    intro K L u
    apply hom_ext
    intro i
    apply NatTrans.ext
    funext j
    change (u.f i).app j ≫ 𝟙 _ = 𝟙 _ ≫ (u.f i).app j
    simp only [Category.comp_id, Category.id_comp])

/-- The original functor counit is natural in every actual natural transformation of complexes. -/
def functorComplexCounitNatIso :
    functorToComplexOfFunctors ⋙ complexOfFunctorsToFunctorToComplex ≅
      𝟭 (J ⥤ HomologicalComplex D c) :=
  NatIso.ofComponents functorComplexCounitIso (by
    intro F G a
    apply NatTrans.ext
    funext j
    apply hom_ext
    intro i
    change (a.app j).f i ≫ 𝟙 _ = 𝟙 _ ≫ (a.app j).f i
    simp only [Category.comp_id, Category.id_comp])

/-- Actual degreewise assembly is inverse to the existing native functor of complexes. -/
def functorComplexEquivalence :
    HomologicalComplex (J ⥤ D) c ≌ (J ⥤ HomologicalComplex D c) where
  functor := complexOfFunctorsToFunctorToComplex
  inverse := functorToComplexOfFunctors
  unitIso := functorComplexUnitNatIso
  counitIso := functorComplexCounitNatIso
  functor_unitIso_comp := by
    intro K
    apply NatTrans.ext
    funext j
    apply hom_ext
    intro i
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp only [Category.id_comp]

/-- The original complex unit component is the identity at each diagram object and degree. -/
theorem functorComplexUnitIso_hom_f_app
    (K : HomologicalComplex (J ⥤ D) c) (i : ι) (j : J) :
    ((functorComplexUnitIso K).hom.f i).app j = 𝟙 ((K.X i).obj j) := rfl

/-- The original complex unit inverse is also the identity at every actual component. -/
theorem functorComplexUnitIso_inv_f_app
    (K : HomologicalComplex (J ⥤ D) c) (i : ι) (j : J) :
    ((functorComplexUnitIso K).inv.f i).app j = 𝟙 ((K.X i).obj j) := rfl

/-- The original functor counit is the identity at every diagram object and complex degree. -/
theorem functorComplexCounitIso_hom_app_f
    (F : J ⥤ HomologicalComplex D c) (j : J) (i : ι) :
    ((functorComplexCounitIso F).hom.app j).f i = 𝟙 ((F.obj j).X i) := rfl

/-- The original functor counit inverse retains the same actual identity components. -/
theorem functorComplexCounitIso_inv_app_f
    (F : J ⥤ HomologicalComplex D c) (j : J) (i : ι) :
    ((functorComplexCounitIso F).inv.app j).f i = 𝟙 ((F.obj j).X i) := rfl

end HomologicalComplex
