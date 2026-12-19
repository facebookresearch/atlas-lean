/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Embedding.MapExtendHomotopy
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Quotient and extension isomorphisms for resolution cohomology

An additive functor commutes with extension by zero of cochain complexes.
The homotopy quotient carries this comparison to an isomorphism, and its
homology isomorphisms agree with extension homology on the complexes.
The single-object isomorphism in the derived category likewise agrees with
the cochain-to-homotopy quotient isomorphism. The resolution homology equations hold in every
nonnegative degree, and the single-object equation holds in every integer
degree. Both orientations of the comparisons are identified.
-/

@[expose] public noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory

variable {D : Type u} [Category.{v} D] [Abelian D]

/-- The inverse homotopy extension comparison is the quotient of the inverse cochain comparison. -/
theorem Functor.mapHomotopyCategoryExtendIso_inv_app
    {C : Type*} [Category* C] [Abelian C] (F : C ⥤ D) [F.Additive]
    (K : CochainComplex C ℕ) :
    (F.mapHomotopyCategoryExtendIso ComplexShape.embeddingUpNat).inv.app
        ((HomotopyCategory.quotient C (.up ℕ)).obj K) =
      (HomotopyCategory.quotient D (.up ℤ)).map
        ((F.mapHomologicalComplexExtendIso ComplexShape.embeddingUpNat).inv.app K) := by
  apply (cancel_epi ((F.mapHomotopyCategoryExtendIso ComplexShape.embeddingUpNat).hom.app
    ((HomotopyCategory.quotient C (.up ℕ)).obj K))).1
  rw [Iso.hom_inv_id_app, F.mapHomotopyCategoryExtendIso_hom_app,
    ← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id]

/-- The inverse homotopy extension homology comparison agrees with the inverse cochain extension
homology isomorphism. -/
theorem HomotopyCategory.extendHomologyFunctorIso_inv_factor
    (K : CochainComplex D ℕ) (p : ℕ) :
    (HomotopyCategory.extendHomologyFunctorIso ComplexShape.embeddingUpNat p (p : ℤ) rfl).inv.app
        ((HomotopyCategory.quotient D (.up ℕ)).obj K) ≫
        (HomotopyCategory.homologyFunctorFactors D (.up ℤ) (p : ℤ)).hom.app
          (K.extend ComplexShape.embeddingUpNat) =
      (HomotopyCategory.homologyFunctorFactors D (.up ℕ) p).hom.app K ≫
        (K.extendHomologyIso ComplexShape.embeddingUpNat rfl).inv := by
  simp only [HomotopyCategory.extendHomologyFunctorIso, Quotient.natIsoLift_inv,
    Quotient.natTransLift_app, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app]
  simp only [ComplexShape.Embedding.extendHomotopyFunctorFactors, Iso.refl_inv,
    NatTrans.id_app, Functor.map_id, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id,
    HomologicalComplex.extendHomologyFunctorIso_inv_app, Category.assoc,
    Iso.inv_hom_id_app_assoc]

/-- The forward homotopy extension homology comparison agrees with the cochain extension homology
isomorphism. -/
theorem HomotopyCategory.extendHomologyFunctorIso_hom_factor
    (K : CochainComplex D ℕ) (p : ℕ) :
    (HomotopyCategory.homologyFunctorFactors D (.up ℤ) (p : ℤ)).inv.app
        (K.extend ComplexShape.embeddingUpNat) ≫
        (HomotopyCategory.extendHomologyFunctorIso ComplexShape.embeddingUpNat p (p : ℤ) rfl).hom.app
          ((HomotopyCategory.quotient D (.up ℕ)).obj K) =
      (K.extendHomologyIso ComplexShape.embeddingUpNat rfl).hom ≫
        (HomotopyCategory.homologyFunctorFactors D (.up ℕ) p).inv.app K := by
  let e := (HomotopyCategory.extendHomologyFunctorIso ComplexShape.embeddingUpNat p (p : ℤ) rfl).app
    ((HomotopyCategory.quotient D (.up ℕ)).obj K)
  have hi := HomotopyCategory.extendHomologyFunctorIso_inv_factor K p
  have hh : e.hom ≫ (HomotopyCategory.homologyFunctorFactors D (.up ℕ) p).hom.app K =
      (HomotopyCategory.homologyFunctorFactors D (.up ℤ) (p : ℤ)).hom.app
        (K.extend ComplexShape.embeddingUpNat) ≫ (K.extendHomologyIso ComplexShape.embeddingUpNat rfl).hom := by
    apply (cancel_epi e.inv).1
    rw [← Category.assoc, e.inv_hom_id, Category.id_comp, ← Category.assoc, hi,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (cancel_mono (HomotopyCategory.homologyFunctorFactors D (.up ℕ) p).hom.app K).1
  rw [Category.assoc, hh, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

variable [HasDerivedCategory.{w} D]

/-- The derived-single/homotopy-single isomorphism equals the cochain quotient isomorphism in every
integer degree. -/
theorem DerivedCategory.singleFunctorIsoCompQh_hom_quotient_factor (n : ℤ) (X : D) :
    (DerivedCategory.singleFunctorIsoCompQh D n).hom.app X =
      (DerivedCategory.quotientCompQhIso D).inv.app ((CochainComplex.singleFunctor D n).obj X) := by
  simp only [DerivedCategory.singleFunctorIsoCompQh, DerivedCategory.singleFunctorsPostcompQhIso,
    Functor.mapIso_hom, SingleFunctors.evaluation_map, Iso.trans_hom, SingleFunctors.comp_hom,
    SingleFunctors.postcompIsoOfIso_hom_hom, SingleFunctors.postcompPostcompIso_inv_hom,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app, Category.comp_id]

end CategoryTheory
