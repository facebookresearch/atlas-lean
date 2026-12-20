/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.EndpointPastingReaders
public import MathlibExt.Algebra.Homology.HomotopyCofiber.EndpointPastingCoefficientMap

/-!
# Coefficient transport of the induced cofiber homotopy

The additive image of the explicitly constructed endpoint homotopy is
transported through the native cofiber comparison isomorphisms. This produces
the homotopy between the coefficient square maps. Its four readers are the
additive images of the original matrix entries, with shifted sign −a and
unshifted entry b. The construction does not require an exact coefficient functor.
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits Preadditive HomologicalComplex

universe u v u' v'

namespace HomologicalComplex.homotopyCofiber

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v'} D] [Preadditive D]
  (H : C ⥤ D) [H.Additive]
  {F G F' G' : ChainComplex C ℤ}
  (φ : F ⟶ G) (φ' : F' ⟶ G')
  [HasHomotopyCofiber φ] [HasHomotopyCofiber φ']
  [HasHomotopyCofiber ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map φ)]
  [HasHomotopyCofiber ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map φ')]
  {u₀ u₁ : F ⟶ F'} {v₀ v₁ : G ⟶ G'}
  (h : Homotopy (φ ≫ v₀) (u₀ ≫ φ'))
  (a : Homotopy u₀ u₁) (b : Homotopy v₀ v₁)

/-- The additive coefficient image of the induced cofiber homotopy, in
canonical cofiber coordinates at both endpoints. -/
def endpointPastingCoefficientHomotopy :
    Homotopy
      (homotopySquareMap
        ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map φ)
        ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map φ') integerPredecessorWitness
        ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map u₀)
        ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map v₀)
        (endpointMappedSquareHomotopy H φ φ' h))
      (endpointPastedCofiberMap
        ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map φ)
        ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map φ')
        (endpointMappedSquareHomotopy H φ φ' h) (H.mapHomotopy a) (H.mapHomotopy b)
        integerPredecessorWitness) :=
  (Homotopy.ofEq (by
      simpa only [Category.assoc] using
        (homotopySquareMap_coefficient H φ φ' h integerPredecessorWitness).symm)).trans
    ((((H.mapHomotopy (endpointPastingCofiberHomotopy φ φ' h a b)).compLeft
        (mapHomologicalComplexObjIso φ H).inv).compRight
          (mapHomologicalComplexObjIso φ' H).hom).trans
      (Homotopy.ofEq (by
        simpa only [Category.assoc] using
          (endpointPastedCofiberMap_coefficient H φ φ' h integerPredecessorWitness a b))))

/-- The actual coefficient homotopy is the original matrix transported through
both native comparison morphisms. -/
lemma endpointPastingCoefficientHomotopy_hom (i j : ℤ) :
    (endpointPastingCoefficientHomotopy H φ φ' h a b).hom i j =
      (mapHomologicalComplexObjXIso φ H i).inv ≫
        H.map ((endpointPastingCofiberHomotopy φ φ' h a b).hom i j) ≫
          (mapHomologicalComplexObjXIso φ' H j).hom := by
  simpa only [endpointPastingCoefficientHomotopy, Homotopy.trans_hom,
    Homotopy.ofEq_hom, Homotopy.compLeft_hom, Homotopy.compRight_hom,
    Functor.mapHomotopy_hom, zero_add, add_zero, Category.assoc]

/-- The shifted coefficient reader retains the negative left homotopy. -/
lemma endpointPastingCoefficientHomotopy_inl_fst (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inlX ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map φ)
        (i - 1) i (integerDownRel i) ≫
      (endpointPastingCoefficientHomotopy H φ φ' h a b).hom i j ≫
        fstX ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map φ')
          j (j - 1) (integerDownRel j) = -H.map (a.hom (i - 1) (j - 1)) := by
  rw [endpointPastingCoefficientHomotopy_hom]
  simp only [Category.assoc, inlX_mapHomologicalComplexObjXIso_inv_assoc,
    mapHomologicalComplexObjXIso_hom_fstX]
  simp only [← Category.assoc, ← H.map_comp]
  simp only [Category.assoc, endpointPastingCofiberHomotopy_inl_fst φ φ' h a b i j hij,
    Functor.map_neg]

/-- The unshifted coefficient reader retains the right endpoint homotopy. -/
lemma endpointPastingCoefficientHomotopy_inr_snd (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inrX ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map φ) i ≫
      (endpointPastingCoefficientHomotopy H φ φ' h a b).hom i j ≫
        sndX ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map φ') j =
      H.map (b.hom i j) := by
  rw [endpointPastingCoefficientHomotopy_hom]
  simp only [Category.assoc, inrX_mapHomologicalComplexObjXIso_inv_assoc,
    mapHomologicalComplexObjXIso_hom_sndX]
  simp only [← Category.assoc, ← H.map_comp]
  simp only [Category.assoc, endpointPastingCofiberHomotopy_inr_snd φ φ' h a b i j hij]

/-- The shifted-to-unshifted coefficient homotopy cross term is zero. -/
lemma endpointPastingCoefficientHomotopy_inl_snd (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inlX ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map φ)
        (i - 1) i (integerDownRel i) ≫
      (endpointPastingCoefficientHomotopy H φ φ' h a b).hom i j ≫
        sndX ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map φ') j = 0 := by
  rw [endpointPastingCoefficientHomotopy_hom]
  simp only [Category.assoc, inlX_mapHomologicalComplexObjXIso_inv_assoc,
    mapHomologicalComplexObjXIso_hom_sndX]
  simp only [← Category.assoc, ← H.map_comp]
  simp only [Category.assoc, endpointPastingCofiberHomotopy_inl_snd φ φ' h a b i j hij,
    Functor.map_zero]

/-- The opposite coefficient homotopy cross term is also zero. -/
lemma endpointPastingCoefficientHomotopy_inr_fst (i j : ℤ)
    (hij : (ComplexShape.down ℤ).Rel j i) :
    inrX ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map φ) i ≫
      (endpointPastingCoefficientHomotopy H φ φ' h a b).hom i j ≫
        fstX ((H.mapHomologicalComplex (ComplexShape.down ℤ)).map φ')
          j (j - 1) (integerDownRel j) = 0 := by
  rw [endpointPastingCoefficientHomotopy_hom]
  simp only [Category.assoc, inrX_mapHomologicalComplexObjXIso_inv_assoc,
    mapHomologicalComplexObjXIso_hom_fstX]
  simp only [← Category.assoc, ← H.map_comp]
  simp only [Category.assoc, endpointPastingCofiberHomotopy_inr_fst φ φ' h a b i j hij,
    Functor.map_zero]

end HomologicalComplex.homotopyCofiber
