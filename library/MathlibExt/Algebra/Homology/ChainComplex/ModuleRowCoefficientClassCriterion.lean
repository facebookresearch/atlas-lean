/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChainComplex.ModuleCycleClassImageCriterion
public import MathlibExt.Algebra.Homology.ChainComplex.RowLayerFunctorialCoefficientClass

/-!
# A sharp coefficient criterion for reaching layer homology

The coefficient cycle comparison need not be surjective onto mapped cycles.
Nevertheless, its composite reaches mapped-layer homology exactly when every
cycle is represented by an original coefficient cycle modulo a boundary. This
criterion places no kernel-preservation or flatness hypothesis on the functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace ChainComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {R : Type v} [Ring R] (F : C ⥤ ModuleCat.{v} R) [F.Additive]
variable (Q : ChainComplex (ChainComplex C ℤ) ℕ) (k : ℕ)
variable [(rowLayerBicomplex (coefficientRowObject F Q) k).HasTotal
  (ComplexShape.down ℤ)]

/-- Original coefficient cycles map to the explicit short-complex cycles of the mapped layer.

The map is \(FZ_p(Q_k)\xrightarrow{\kappa}Z_p(FQ_k)
\xrightarrow{c'}Z(\operatorname{sc}L_k(FQ))\), using the actual native charts. -/
noncomputable def rowLayerCoefficientShortCycles (p : ℤ) :
    F.obj ((Q.X k).cycles p) ⟶
      (rowLayerTotalShortComplex (coefficientRowObject F Q) k p).cycles :=
  HomologicalComplex.cycleCoefficientComparison F (Q.X k) p ≫
    rowLayerShortComplexCycleMap (coefficientRowObject F Q) k p

/-- The coefficient class map agrees with the explicit short-complex class map under the chart.

The equality is \(e_Fh=(\kappa c')\pi\). It compares the same original
coefficient cycles with the two native presentations of mapped-layer homology. -/
@[reassoc]
theorem rowLayerCoefficientClass_homologyChart (p : ℤ) :
    rowLayerCoefficientClassMap F Q k p ≫
      (rowLayerTotalHomologyChart (coefficientRowObject F Q) k p).hom =
        rowLayerCoefficientShortCycles F Q k p ≫
          (rowLayerTotalShortComplex (coefficientRowObject F Q) k p).homologyπ := by
  dsimp only [rowLayerCoefficientClassMap, rowLayerCoefficientShortCycles]
  simpa only [Category.assoc] using congrArg
    (fun m => HomologicalComplex.cycleCoefficientComparison F (Q.X k) p ≫ m)
    (rowLayerCycleClass_homologyChart (coefficientRowObject F Q) k p)

/-- Coefficient cycles reach layer homology exactly when they represent every mapped cycle class.

The condition is \(\forall z\,\exists x:\pi(z-\kappa c'(x))=0\).
Additional mapped cycles are allowed when their classes already have original
coefficient representatives. No kernel-preservation outcome is assumed. -/
theorem rowLayerCoefficientClass_epi_iff (p : ℤ) :
    Epi (rowLayerCoefficientClassMap F Q k p) ↔
      ∀ z : (rowLayerTotalShortComplex (coefficientRowObject F Q) k p).cycles,
        ∃ x : F.obj ((Q.X k).cycles p),
          (rowLayerTotalShortComplex (coefficientRowObject F Q) k p).homologyπ
            (z - rowLayerCoefficientShortCycles F Q k p x) = 0 := by
  have h : Epi (rowLayerCoefficientClassMap F Q k p) ↔
      Epi ((rowLayerTotalShortComplex (coefficientRowObject F Q) k p).cycleClassMap
        (rowLayerCoefficientShortCycles F Q k p)) := by
    constructor
    · intro h
      letI := h
      rw [← rowLayerCoefficientClass_homologyChart]
      infer_instance
    · intro h
      letI := h
      haveI : Epi (((rowLayerTotalShortComplex (coefficientRowObject F Q) k p).
          cycleClassMap (rowLayerCoefficientShortCycles F Q k p)) ≫
        (rowLayerTotalHomologyChart (coefficientRowObject F Q) k p).inv) :=
        inferInstance
      simpa only [← rowLayerCoefficientClass_homologyChart,
        Category.assoc, Iso.hom_inv_id, Category.comp_id] using
        (inferInstance : Epi (((rowLayerTotalShortComplex
          (coefficientRowObject F Q) k p).cycleClassMap
          (rowLayerCoefficientShortCycles F Q k p)) ≫
          (rowLayerTotalHomologyChart (coefficientRowObject F Q) k p).inv))
  exact h.trans ((rowLayerTotalShortComplex (coefficientRowObject F Q) k p).
    cycleClassMap_epi_iff (rowLayerCoefficientShortCycles F Q k p))

end ChainComplex
