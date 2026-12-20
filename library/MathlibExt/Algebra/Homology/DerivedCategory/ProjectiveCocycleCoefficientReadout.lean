/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveCochainExtReadout

/-!
# Coefficient maps on cocycles in a K-projective Ext model

Native cocycle postcomposition gives the coefficient map on derived readouts. It
respects classes and homotopies; a quasi-isomorphic coefficient map reflects equality.
For a chosen augmentation, postcomposing a cocycle representative by the single-complex
coefficient map represents the Yoneda postcomposition of the original Ext class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Localization CategoryTheory.Limits
open CategoryTheory.Abelian DerivedCategory

namespace CochainComplex.HomComplex.CohomologyClass

universe u v wE wM t

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]

section Coefficients

variable {P L L' L'' : CochainComplex C ℤ} {n : ℤ}

/-- Native cocycle postcomposition gives postcomposition of the derived characteristic. -/
lemma cocycle_postcomp_derived_readout (z : Cocycle P L n) (g : L ⟶ L') :
    (mk (z.postcomp g)).toShiftedHom =
      (mk z).toShiftedHom ≫ (DerivedCategory.Q.map g)⟦n⟧' := by
  rw [toShiftedHom_mk, toShiftedHom_mk, Cocycle.equivHomShift_symm_postcomp]
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc,
    Functor.commShiftIso_hom_naturality]

variable [P.IsKProjective]
  [HasSmallLocalizedShiftedHom.{wM}
    (HomologicalComplex.quasiIso C (.up ℤ)) ℤ P L']

/-- A coefficient map sends equal cocycle classes to equal classes. -/
lemma cocycle_postcomp_class_congr (z z' : Cocycle P L n) (g : L ⟶ L')
    (h : mk z = mk z') : mk (z.postcomp g) = mk (z'.postcomp g) := by
  apply toShiftedHom_injective_of_isKProjective
  rw [cocycle_postcomp_derived_readout, cocycle_postcomp_derived_readout, h]

/-- Homotopic coefficient maps induce equal classes on every representative. -/
lemma cocycle_postcomp_class_homotopy (z : Cocycle P L n) (g h : L ⟶ L')
    (hh : Homotopy g h) : mk (z.postcomp g) = mk (z.postcomp h) := by
  apply toShiftedHom_injective_of_isKProjective
  rw [cocycle_postcomp_derived_readout, cocycle_postcomp_derived_readout,
    DerivedCategory.Q_map_eq_of_homotopy hh]

variable [HasSmallLocalizedShiftedHom.{wM}
  (HomologicalComplex.quasiIso C (.up ℤ)) ℤ P L]

/-- A quasi-isomorphic coefficient map reflects equality of cocycle classes. -/
lemma cocycle_postcomp_class_eq_iff (z z' : Cocycle P L n) (g : L ⟶ L')
    [QuasiIso g] : mk (z.postcomp g) = mk (z'.postcomp g) ↔ mk z = mk z' := by
  constructor
  · intro h
    have h' := congrArg toShiftedHom h
    rw [cocycle_postcomp_derived_readout, cocycle_postcomp_derived_readout] at h'
    apply toShiftedHom_injective_of_isKProjective
    exact (cancel_mono ((DerivedCategory.Q.map g)⟦n⟧')).mp h'
  · exact cocycle_postcomp_class_congr z z' g

variable [HasSmallLocalizedShiftedHom.{wM}
  (HomologicalComplex.quasiIso C (.up ℤ)) ℤ P L'']

/-- Composition of coefficient maps agrees with successive native cocycle postcomposition. -/
lemma cocycle_postcomp_class_comp (z : Cocycle P L n) (g : L ⟶ L') (h : L' ⟶ L'') :
    mk ((z.postcomp g).postcomp h) = mk (z.postcomp (g ≫ h)) := by
  apply toShiftedHom_injective_of_isKProjective
  rw [cocycle_postcomp_derived_readout, cocycle_postcomp_derived_readout,
    cocycle_postcomp_derived_readout, Functor.map_comp, Functor.map_comp, Category.assoc]

end Coefficients

section ExtCoefficients

variable [HasExt.{wE} C] {X Y Y' : C} {P : CochainComplex C ℤ}
  [P.IsKProjective] {n : ℕ}
  [HasSmallLocalizedShiftedHom.{wM}
    (HomologicalComplex.quasiIso C (.up ℤ)) ℤ P
    ((CochainComplex.singleFunctor C 0).obj Y)]
  [HasSmallLocalizedShiftedHom.{wM}
    (HomologicalComplex.quasiIso C (.up ℤ)) ℤ P
    ((CochainComplex.singleFunctor C 0).obj Y')]

/-- Yoneda postcomposition by a degree-zero coefficient map has the model characteristic. -/
lemma extReadout_coefficient_characteristic
    (q : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (e : Ext.{wE} X Y n) (g : Y ⟶ Y') :
    (extReadout q (e.comp (Ext.mk₀ g) (add_zero n))).toShiftedHom =
      (extReadout q e).toShiftedHom ≫
        (DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map g))⟦(n : ℤ)⟧' := by
  rw [extReadout_toShiftedHom, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀,
    extReadout_toShiftedHom]
  exact (Category.assoc _ _ _).symm

/-- Postcomposing a representative gives a representative of the original Ext coefficient map. -/
lemma extReadout_cocycle_coefficient_map
    (q : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (e : Ext.{wE} X Y n) (g : Y ⟶ Y')
    (z : Cocycle P ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ))
    (hz : mk z = extReadout q e) :
    mk (z.postcomp ((CochainComplex.singleFunctor C 0).map g)) =
      extReadout q (e.comp (Ext.mk₀ g) (add_zero n)) := by
  apply toShiftedHom_injective_of_isKProjective
  rw [cocycle_postcomp_derived_readout, hz, extReadout_coefficient_characteristic]

end ExtCoefficients

end CochainComplex.HomComplex.CohomologyClass
