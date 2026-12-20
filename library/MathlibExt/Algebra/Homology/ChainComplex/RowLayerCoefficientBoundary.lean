/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.CycleCoefficientObservable
public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerClassDescent

/-!
# Boundary vanishing after a coefficient functor

The original row boundary condition is the native incoming-to-cycles
condition. Preservation of the actual outgoing kernel transports an
original observable and proves its mapped boundary condition.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe uC uD vC vD

section Original

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ)
  [(rowLayerBicomplex Q k).HasTotal (ComplexShape.down ℤ)]

/-- The original row condition is vanishing on its native incoming boundary map. -/
theorem rowCycleBoundaryVanishes_iff_toCycles (p : ℤ) {X : C}
    (a : (Q.X k).cycles p ⟶ X) :
    RowCycleBoundaryVanishes Q k p a ↔ (Q.X k).toCycles (p + 1) p ≫ a = 0 := by
  let e := rowLayerOriginalCyclesChart Q k p
  have hc : (Q.X k).toCycles (p + 1) p ≫ e.hom =
      (rowLayerRowShortComplex Q k p).toCycles :=
    HomologicalComplex.toCycles_cyclesIsoSc'_hom
      (K := Q.X k) (i := p + 1) (j := p) (k := p - 1)
      (hi := by simp) (hk := by simp)
  change (rowLayerRowShortComplex Q k p).toCycles ≫ (e.inv ≫ a) = 0 ↔ _
  rw [← hc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

end Original

section Coefficient

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive]
  (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ)
  [(rowLayerBicomplex Q k).HasTotal (ComplexShape.down ℤ)]
  [(rowLayerBicomplex (mapBicomplex F Q) k).HasTotal (ComplexShape.down ℤ)]

/-- The transported observable satisfies the actual mapped-row boundary condition. -/
theorem rowCycleBoundaryVanishes_coefficient (p : ℤ)
    [PreservesLimit (parallelPair ((Q.X k).d p ((ComplexShape.down ℤ).next p)) 0) F]
    {X : C} (a : (Q.X k).cycles p ⟶ X) (ha : RowCycleBoundaryVanishes Q k p a) :
    RowCycleBoundaryVanishes (mapBicomplex F Q) k p
      (cycleCoefficientObservable F (Q.X k) p a) := by
  have h := (rowCycleBoundaryVanishes_iff_toCycles Q k p a).mp ha
  apply (rowCycleBoundaryVanishes_iff_toCycles (mapBicomplex F Q) k p
    (cycleCoefficientObservable F (Q.X k) p a)).mpr
  change ((F.mapHomologicalComplex (ComplexShape.down ℤ)).obj (Q.X k)).toCycles (p + 1) p ≫
    cycleCoefficientObservable F (Q.X k) p a = 0
  rw [cycleCoefficientObservable_toCycles, h, F.map_zero]

end Coefficient

end ChainComplex
