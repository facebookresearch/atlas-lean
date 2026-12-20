/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerCoefficientDescent
public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerFunctorialCoefficientClass

/-!
# Coefficient transformations on descended row-layer observables

The actual coefficient class is epic when the outgoing kernel is preserved.
Its characteristic and the existing coefficient naturality determine the
transformation of every descended boundary-vanishing observable.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe uC uD vC vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]
  (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ)
  [(rowLayerBicomplex Q k).HasTotal (ComplexShape.down ℤ)]
  [(rowLayerBicomplex (mapBicomplex F Q) k).HasTotal (ComplexShape.down ℤ)]

private theorem coefficientClass_epi (p : ℤ)
    [PreservesLimit (parallelPair ((Q.X k).d p ((ComplexShape.down ℤ).next p)) 0) F] :
    Epi (rowLayerCoefficientClassMap F Q k p) := by
  letI : Epi (rowLayerCycleMap (mapBicomplex F Q) k p ≫
      ((rowLayerBicomplex (mapBicomplex F Q) k).total
        (ComplexShape.down ℤ)).homologyπ (p + k)) :=
    rowLayerCycleMap_homologyπ_epi (mapBicomplex F Q) k p
  change Epi (cycleCoefficientComparison F (Q.X k) p ≫
    (rowLayerCycleMap (mapBicomplex F Q) k p ≫
      ((rowLayerBicomplex (mapBicomplex F Q) k).total
        (ComplexShape.down ℤ)).homologyπ (p + k)))
  infer_instance

variable (G : C ⥤ D) [G.Additive]
  [(rowLayerBicomplex (mapBicomplex G Q) k).HasTotal (ComplexShape.down ℤ)]

/-- An actual coefficient transformation carries the descended observable naturally. -/
@[reassoc]
theorem rowLayerCoefficientDescHomology_natTrans (α : F ⟶ G) (p : ℤ)
    [PreservesLimit (parallelPair ((Q.X k).d p ((ComplexShape.down ℤ).next p)) 0) F]
    [PreservesLimit (parallelPair ((Q.X k).d p ((ComplexShape.down ℤ).next p)) 0) G]
    {X : C} (a : (Q.X k).cycles p ⟶ X) (ha : RowCycleBoundaryVanishes Q k p a) :
    rowLayerHomologyTransport (k := k)
        ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℤ)).app (Q.X k)) p ≫
      rowLayerCoefficientDescHomology G Q k p a ha =
    rowLayerCoefficientDescHomology F Q k p a ha ≫ α.app X := by
  letI := coefficientClass_epi F Q k p
  have hc := rowLayerCoefficientClassMap_coefficient_naturality
    (F := F) (G := G) (Q := Q) (k := k) α p
  apply (cancel_epi (rowLayerCoefficientClassMap F Q k p)).1
  rw [← Category.assoc, ← hc, Category.assoc,
    rowLayerCoefficientDescHomology_characteristic, ← Category.assoc,
    rowLayerCoefficientDescHomology_characteristic]
  exact (α.naturality a).symm

/-- The same transformation law records the coefficient natural-isomorphism hom. -/
@[reassoc]
theorem rowLayerCoefficientDescHomology_natIso (e : F ≅ G) (p : ℤ)
    [PreservesLimit (parallelPair ((Q.X k).d p ((ComplexShape.down ℤ).next p)) 0) F]
    [PreservesLimit (parallelPair ((Q.X k).d p ((ComplexShape.down ℤ).next p)) 0) G]
    {X : C} (a : (Q.X k).cycles p ⟶ X) (ha : RowCycleBoundaryVanishes Q k p a) :
    rowLayerHomologyTransport (k := k)
        ((NatTrans.mapHomologicalComplex e.hom (ComplexShape.down ℤ)).app (Q.X k)) p ≫
      rowLayerCoefficientDescHomology G Q k p a ha =
    rowLayerCoefficientDescHomology F Q k p a ha ≫ e.hom.app X :=
  rowLayerCoefficientDescHomology_natTrans F Q k G e.hom p a ha

end ChainComplex
