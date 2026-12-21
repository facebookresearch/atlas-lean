/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SplitNeighbourRows.Diagram
public import MathlibExt.Algebra.Homology.SplitNeighbourRows.PreservesBiproductCoefficients

/-!
# Functor coherence of actual biproduct realizations and coefficients

Original diagrams realize in the canonical boundary models by their earned complex
isomorphisms. Preserved row bicones give a natural coefficient comparison of the
structural model functors. Original diagram transformations, independent row choices
and coefficient transformations retain their original component maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD w uA vA

namespace HomologicalComplex.NeighbourSplitRows

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {ι : Type w} {c : ComplexShape ι} {A : Type uA} [Category.{vA} A]
  (J : A ⥤ HomologicalComplex C c) (R : ∀ X, NeighbourSplitRows (J.obj X))

section Realization

variable [∀ X i, HasBinaryBiproduct ((R X).B i) ((R X).H i)]
  [∀ X i, HasBinaryBiproduct ((R X).B i ⊞ (R X).H i) ((R X).D i)]

/-- The actual original diagram realizes in its canonical biproduct complexes. -/
def biproductRealizationFunctor : A ⥤ HomologicalComplex C c where
  obj X := (R X).biproductData.complex
  map {X Y} f := (R X).realizationIso.inv ≫ J.map f ≫ (R Y).realizationIso.hom
  map_id X := by
    rw [J.map_id]
    simp only [Category.id_comp, Iso.inv_hom_id]
  map_comp {X Y Z} f g := by
    rw [J.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The earned original complex isomorphisms give the realization natural isomorphism. -/
def biproductRealizationNatIso : J ≅ biproductRealizationFunctor J R :=
  NatIso.ofComponents (fun X => (R X).realizationIso) (by
    intro X Y f
    change J.map f ≫ (R Y).realizationIso.hom =
      (R X).realizationIso.hom ≫
        ((R X).realizationIso.inv ≫ J.map f ≫ (R Y).realizationIso.hom)
    simp only [Category.assoc, Iso.hom_inv_id_assoc])

end Realization

variable (F : C ⥤ D) [F.PreservesZeroMorphisms]
  (h₁ : ∀ X i, (F.mapBinaryBicone ((R X).boundarySplitting i).binaryBicone).IsBilimit)
  (h₂ : ∀ X i, (F.mapBinaryBicone ((R X).termSplitting i).binaryBicone).IsBilimit)

/-- Actual row-bicone preservation gives the coefficient comparison of model functors. -/
def modelCoefficientNatIso :
    modelFunctor J R ⋙ F.mapHomologicalComplex c ≅
      modelFunctor (J ⋙ F.mapHomologicalComplex c)
        (fun X => (R X).mapOfIsBinaryBilimits F (h₁ X) (h₂ X)) :=
  NatIso.ofComponents (fun X => zeroDifferentialCoefficientIso F (R X).H) (by
    intro X Y f
    exact (R X).mapOfIsBinaryBilimits_modelMap F (h₁ X) (h₂ X)
      (R Y) (h₁ Y) (h₂ Y) (J.map f))

/-- The coefficient natural isomorphism has the original zero-model comparison component. -/
lemma modelCoefficientNatIso_hom_app (X : A) :
    (modelCoefficientNatIso J R F h₁ h₂).hom.app X =
      (zeroDifferentialCoefficientIso F (R X).H).hom := rfl

variable {J} {J' : A ⥤ HomologicalComplex C c}
  (S : ∀ X, NeighbourSplitRows (J'.obj X))
  (h₁S : ∀ X i, (F.mapBinaryBicone ((S X).boundarySplitting i).binaryBicone).IsBilimit)
  (h₂S : ∀ X i, (F.mapBinaryBicone ((S X).termSplitting i).binaryBicone).IsBilimit)

/-- Original diagram transformations commute with the coefficient model comparisons. -/
lemma modelCoefficientNatIso_naturality (α : J ⟶ J') :
    Functor.whiskerRight (modelNatTrans R S α) (F.mapHomologicalComplex c) ≫
        (modelCoefficientNatIso J' S F h₁S h₂S).hom =
      (modelCoefficientNatIso J R F h₁ h₂).hom ≫
        modelNatTrans
          (fun X => (R X).mapOfIsBinaryBilimits F (h₁ X) (h₂ X))
          (fun X => (S X).mapOfIsBinaryBilimits F (h₁S X) (h₂S X))
          (Functor.whiskerRight α (F.mapHomologicalComplex c)) := by
  apply NatTrans.ext
  funext X
  exact (R X).mapOfIsBinaryBilimits_modelMap F (h₁ X) (h₂ X)
    (S X) (h₁S X) (h₂S X) (α.app X)

/-- Independent row-family choices commute with the coefficient model comparisons. -/
lemma modelCoefficientNatIso_choice (T : ∀ X, NeighbourSplitRows (J.obj X))
    (h₁T : ∀ X i, (F.mapBinaryBicone ((T X).boundarySplitting i).binaryBicone).IsBilimit)
    (h₂T : ∀ X i, (F.mapBinaryBicone ((T X).termSplitting i).binaryBicone).IsBilimit) :
    Functor.whiskerRight (choiceNatIso R T).hom (F.mapHomologicalComplex c) ≫
        (modelCoefficientNatIso J T F h₁T h₂T).hom =
      (modelCoefficientNatIso J R F h₁ h₂).hom ≫
        (choiceNatIso
          (fun X => (R X).mapOfIsBinaryBilimits F (h₁ X) (h₂ X))
          (fun X => (T X).mapOfIsBinaryBilimits F (h₁T X) (h₂T X))).hom := by
  apply NatTrans.ext
  funext X
  exact (R X).mapOfIsBinaryBilimits_comparison F (h₁ X) (h₂ X)
    (T X) (h₁T X) (h₂T X)

variable (G : C ⥤ D) [G.PreservesZeroMorphisms]
  (h₁G : ∀ X i, (G.mapBinaryBicone ((R X).boundarySplitting i).binaryBicone).IsBilimit)
  (h₂G : ∀ X i, (G.mapBinaryBicone ((R X).termSplitting i).binaryBicone).IsBilimit)

/-- Actual coefficient transformations commute with the structural model-functor comparison. -/
lemma modelCoefficientNatIso_coefficient (α : F ⟶ G) :
    Functor.whiskerLeft (modelFunctor J R) (NatTrans.mapHomologicalComplex α c) ≫
        (modelCoefficientNatIso J R G h₁G h₂G).hom =
      (modelCoefficientNatIso J R F h₁ h₂).hom ≫
        modelNatTrans
          (fun X => (R X).mapOfIsBinaryBilimits F (h₁ X) (h₂ X))
          (fun X => (R X).mapOfIsBinaryBilimits G (h₁G X) (h₂G X))
          (Functor.whiskerLeft J (NatTrans.mapHomologicalComplex α c)) := by
  apply NatTrans.ext
  funext X
  change (NatTrans.mapHomologicalComplex α c).app
      ((zeroDifferentialFunctor c).obj (R X).H) ≫
        (zeroDifferentialCoefficientIso G (R X).H).hom =
    (zeroDifferentialCoefficientIso F (R X).H).hom ≫
      ((R X).mapOfIsBinaryBilimits F (h₁ X) (h₂ X)).modelMap
        ((R X).mapOfIsBinaryBilimits G (h₁G X) (h₂G X))
        ((NatTrans.mapHomologicalComplex α c).app (J.obj X))
  rw [(R X).modelMap_coefficientNatTrans F (h₁ X) (h₂ X) G (h₁G X) (h₂G X)]
  exact zeroDifferentialCoefficientIso_natTrans F G α (R X).H

end HomologicalComplex.NeighbourSplitRows
