/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.CoefficientTransformation

/-!
# Gluing coefficient and original-arrow diagrams

The native mapArrow functor sends a coefficient transformation to a natural
transformation of arrow functors. Applying the complete cofiber-sequence functor
gives a natural family of sequence maps. Identity and composition are inherited
from these native functors. Its naturality square joins an arbitrary original
arrow square with an arbitrary coefficient transformation; neither needs to be
invertible. The sequence coefficient isomorphisms fit this same square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace HomologicalComplex.CofiberCoefficients

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {H J L : C ⥤ D} [H.Additive] [J.Additive] [L.Additive]

/-- A coefficient transformation gives a natural transformation of complete sequence functors. -/
def coefficientSequenceNatTrans (σ : H ⟶ J) :
    (H.mapHomologicalComplex (.down ℤ)).mapArrow ⋙ sequenceFunctor (C := D) ⟶
      (J.mapHomologicalComplex (.down ℤ)).mapArrow ⋙ sequenceFunctor (C := D) :=
  whiskerRight
    ((Functor.mapArrowFunctor (ChainComplex C ℤ) (ChainComplex D ℤ)).map
      (NatTrans.mapHomologicalComplex σ (.down ℤ))) (sequenceFunctor (C := D))

/-- The natural-transformation component is the sequence map of the native coefficient square. -/
theorem coefficientSequenceNatTrans_app (σ : H ⟶ J)
    {A B : ChainComplex C ℤ} (φ : A ⟶ B) :
    (coefficientSequenceNatTrans σ).app (Arrow.mk φ) =
      sequenceMap ((H.mapHomologicalComplex (.down ℤ)).map φ)
        ((J.mapHomologicalComplex (.down ℤ)).map φ) (coefficientArrowSquare σ φ) := by
  rfl

/-- Identity coefficients induce the identity transformation on the sequence functor. -/
@[simp]
theorem coefficientSequenceNatTrans_id :
    coefficientSequenceNatTrans (𝟙 H) =
      𝟙 ((H.mapHomologicalComplex (.down ℤ)).mapArrow ⋙ sequenceFunctor (C := D)) := by
  simp only [coefficientSequenceNatTrans, NatTrans.mapHomologicalComplex_id,
    Functor.map_id, whiskerRight_id']

/-- Coefficient sequence transformations compose in the actual coefficient order. -/
theorem coefficientSequenceNatTrans_comp (σ : H ⟶ J) (τ : J ⟶ L) :
    coefficientSequenceNatTrans (σ ≫ τ) =
      coefficientSequenceNatTrans σ ≫ coefficientSequenceNatTrans τ := by
  simp only [coefficientSequenceNatTrans, NatTrans.mapHomologicalComplex_comp,
    Functor.map_comp, whiskerRight_comp]

/-- Original arrow squares commute with arbitrary coefficient transformations on all
sequence terms. -/
@[reassoc]
theorem original_arrow_coefficient_square (σ : H ⟶ J)
    {A B A' B' : ChainComplex C ℤ} (φ : A ⟶ B) (ψ : A' ⟶ B')
    (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    sequenceMap ((H.mapHomologicalComplex (.down ℤ)).map φ)
        ((J.mapHomologicalComplex (.down ℤ)).map φ) (coefficientArrowSquare σ φ) ≫
      sequenceMap ((J.mapHomologicalComplex (.down ℤ)).map φ)
        ((J.mapHomologicalComplex (.down ℤ)).map ψ)
        ((J.mapHomologicalComplex (.down ℤ)).mapArrow.map a) =
    sequenceMap ((H.mapHomologicalComplex (.down ℤ)).map φ)
        ((H.mapHomologicalComplex (.down ℤ)).map ψ)
        ((H.mapHomologicalComplex (.down ℤ)).mapArrow.map a) ≫
      sequenceMap ((H.mapHomologicalComplex (.down ℤ)).map ψ)
        ((J.mapHomologicalComplex (.down ℤ)).map ψ) (coefficientArrowSquare σ ψ) := by
  exact ((coefficientSequenceNatTrans σ).naturality a).symm

/-- The first term of the mixed square retains the original target map. -/
theorem original_arrow_coefficient_square_target (σ : H ⟶ J)
    {A B A' B' : ChainComplex C ℤ} (φ : A ⟶ B) (ψ : A' ⟶ B')
    (a : Arrow.mk φ ⟶ Arrow.mk ψ) :
    (NatTrans.mapHomologicalComplex σ (.down ℤ)).app B ≫
        (J.mapHomologicalComplex (.down ℤ)).map a.right =
      (H.mapHomologicalComplex (.down ℤ)).map a.right ≫
        (NatTrans.mapHomologicalComplex σ (.down ℤ)).app B' := by
  exact ((NatTrans.mapHomologicalComplex σ (.down ℤ)).naturality a.right).symm

/-- The last term retains the preceding-degree original source map. -/
theorem original_arrow_coefficient_square_source (σ : H ⟶ J)
    {A A' : ChainComplex C ℤ} (a : A ⟶ A') (i : ℤ) :
    σ.app (A.X (i - 1)) ≫ J.map (a.f (i - 1)) =
      H.map (a.f (i - 1)) ≫ σ.app (A'.X (i - 1)) := by
  exact (σ.naturality (a.f (i - 1))).symm

/-- The full coefficient sequence chart intertwines the constructed transformations. -/
theorem sequenceCoefficientIso_gluing (σ : H ⟶ J)
    {A B : ChainComplex C ℤ} (φ : A ⟶ B) :
    (cofiberSequence φ).mapNatTrans (NatTrans.mapHomologicalComplex σ (.down ℤ)) ≫
      (sequenceCoefficientIso J φ).hom =
    (sequenceCoefficientIso H φ).hom ≫
      (coefficientSequenceNatTrans σ).app (Arrow.mk φ) := by
  exact sequenceCoefficientIso_transformation σ φ

end HomologicalComplex.CofiberCoefficients

