/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerCoefficientBoundary
public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerCoefficientClassMap

/-!
# Exact coefficient descent of original cycle observables

An original observable vanishing on boundaries transports through the actual
outgoing-kernel comparison and descends by the existing native row-layer map.
Its coefficient class characteristic determines the descended map uniquely.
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

/-- An original boundary-vanishing observable has its actual coefficient descent. -/
def rowLayerCoefficientDescHomology (p : ℤ)
    [PreservesLimit (parallelPair ((Q.X k).d p ((ComplexShape.down ℤ).next p)) 0) F]
    {X : C} (a : (Q.X k).cycles p ⟶ X) (ha : RowCycleBoundaryVanishes Q k p a) :
    ((rowLayerBicomplex (mapBicomplex F Q) k).total
      (ComplexShape.down ℤ)).homology (p + k) ⟶ F.obj X :=
  rowLayerDescHomology (mapBicomplex F Q) k p
    (cycleCoefficientObservable F (Q.X k) p a)
    (rowCycleBoundaryVanishes_coefficient F Q k p a ha)

/-- The coefficient class reads the original mapped observable exactly. -/
@[reassoc]
theorem rowLayerCoefficientDescHomology_characteristic (p : ℤ)
    [PreservesLimit (parallelPair ((Q.X k).d p ((ComplexShape.down ℤ).next p)) 0) F]
    {X : C} (a : (Q.X k).cycles p ⟶ X) (ha : RowCycleBoundaryVanishes Q k p a) :
    rowLayerCoefficientClassMap F Q k p ≫
        rowLayerCoefficientDescHomology F Q k p a ha = F.map a := by
  let aF := cycleCoefficientObservable F (Q.X k) p a
  let hF := rowCycleBoundaryVanishes_coefficient F Q k p a ha
  let CF := rowLayerCycleMap (mapBicomplex F Q) k p ≫
    ((rowLayerBicomplex (mapBicomplex F Q) k).total
      (ComplexShape.down ℤ)).homologyπ (p + k)
  change (cycleCoefficientComparison F (Q.X k) p ≫ CF) ≫
    rowLayerDescHomology (mapBicomplex F Q) k p aF hF = F.map a
  calc
    _ = cycleCoefficientComparison F (Q.X k) p ≫
        (CF ≫ rowLayerDescHomology (mapBicomplex F Q) k p aF hF) := by
      simp only [Category.assoc]
    _ = cycleCoefficientComparison F (Q.X k) p ≫ aF := by
      rw [rowLayerCycleClass_descHomology (mapBicomplex F Q) k p aF hF]
    _ = _ := cycleCoefficientObservable_characteristic F (Q.X k) p a

/-- The actual coefficient class characteristic determines the descended map. -/
theorem rowLayerCoefficientDescHomology_unique (p : ℤ)
    [PreservesLimit (parallelPair ((Q.X k).d p ((ComplexShape.down ℤ).next p)) 0) F]
    {X : C} (a : (Q.X k).cycles p ⟶ X) (ha : RowCycleBoundaryVanishes Q k p a)
    (b : ((rowLayerBicomplex (mapBicomplex F Q) k).total
      (ComplexShape.down ℤ)).homology (p + k) ⟶ F.obj X)
    (hb : rowLayerCoefficientClassMap F Q k p ≫ b = F.map a) :
    b = rowLayerCoefficientDescHomology F Q k p a ha := by
  letI : Epi (rowLayerCycleMap (mapBicomplex F Q) k p ≫
      ((rowLayerBicomplex (mapBicomplex F Q) k).total
        (ComplexShape.down ℤ)).homologyπ (p + k)) :=
    rowLayerCycleMap_homologyπ_epi (mapBicomplex F Q) k p
  letI : Epi (rowLayerCoefficientClassMap F Q k p) := by
    change Epi (cycleCoefficientComparison F (Q.X k) p ≫
      (rowLayerCycleMap (mapBicomplex F Q) k p ≫
        ((rowLayerBicomplex (mapBicomplex F Q) k).total
          (ComplexShape.down ℤ)).homologyπ (p + k)))
    infer_instance
  apply (cancel_epi (rowLayerCoefficientClassMap F Q k p)).1
  rw [hb, rowLayerCoefficientDescHomology_characteristic]

end ChainComplex
