/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusUnboundedComparison

/-!
# Complex-level compatibility of bounded and total derived units

The existing bounded-to-total derived-functor comparison applies to every object
of the bounded-below derived category. This file records its actual action on the
cohomology of the termwise unit. The equality retains the original unit maps,
rather than replacing a comparison by an assumed model-agreement isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace CategoryTheory.Functor

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
variable (F : C ⥤ D) [F.Additive] [EnoughInjectives C]
variable (hC : ∀ K : CochainComplex C ℤ,
  ∃ (I : CochainComplex C ℤ) (q : K ⟶ I), I.IsKInjective ∧ QuasiIso q)
variable (RF : DerivedCategory C ⥤ DerivedCategory D)
variable (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
  DerivedCategory.Qh ⋙ RF)
variable [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

/-- The cohomology comparison has the original bounded-to-total map as its component.

For every bounded-below complex \(K\), it is the map obtained by applying
\(H^n\) to the canonical comparison \(R^+F(K)\to RF(K)\). -/
theorem rightDerivedComplexComparison_hom_app (K : DerivedCategory.Plus C) (n : ℤ) :
    (F.rightDerivedFunctorPlusUnboundedHomologyIso hC RF α n).hom.app K =
      (DerivedCategory.homologyFunctor D n).map
        ((F.rightDerivedFunctorPlusUnboundedIso hC RF α).hom.app K) := by
  simp only [rightDerivedFunctorPlusUnboundedHomologyIso, Iso.trans_hom,
    NatTrans.comp_app, isoWhiskerRight_hom, whiskerRight_app,
    Functor.associator_inv_app, Functor.associator_hom_app,
    Category.id_comp, Category.comp_id]

/-- The cohomology comparison identifies the actual termwise units of the two models.

The equality is \(H^n(\eta^+_K)c_K=H^n(\eta^{\rm total}_K)\).
It holds for the original bounded-below complex, with the maps in both models
specified by their native universal units. -/
@[reassoc]
theorem rightDerivedComplexComparison_termwise_unit
    (K : CochainComplex.Plus C) (n : ℤ) :
    (DerivedCategory.homologyFunctor D n).map
        ((DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlusUnit.app K)) ≫
      (F.rightDerivedFunctorPlusUnboundedHomologyIso hC RF α n).hom.app
        (DerivedCategory.Plus.Q.obj K) =
      (DerivedCategory.homologyFunctor D n).map
        ((F.rightDerivedFunctorPlusToUnbounded hC RF α).app K) := by
  rw [rightDerivedComplexComparison_hom_app, ← Functor.map_comp,
    ← rightDerivedFunctorPlusToUnbounded_app]

/-- The unit equality also holds after the cochain-to-derived homology chart.

Thus the original \(H^n(FK)\) maps to the same total-derived class after
the bounded comparison. The source is cohomology of the termwise complex, not
\(F(H^nK)\). -/
@[reassoc]
theorem rightDerivedComplexComparison_original_cochain_unit
    (K : CochainComplex.Plus C) (n : ℤ) :
    (DerivedCategory.homologyFunctorFactors D n).inv.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj) ≫
      (DerivedCategory.homologyFunctor D n).map
        ((DerivedCategory.Plus.ι (C := D)).map (F.rightDerivedFunctorPlusUnit.app K)) ≫
      (F.rightDerivedFunctorPlusUnboundedHomologyIso hC RF α n).hom.app
        (DerivedCategory.Plus.Q.obj K) =
      (DerivedCategory.homologyFunctorFactors D n).inv.app
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K.obj) ≫
      (DerivedCategory.homologyFunctor D n).map
        ((F.rightDerivedFunctorPlusToUnbounded hC RF α).app K) := by
  rw [rightDerivedComplexComparison_termwise_unit]

end CategoryTheory.Functor
