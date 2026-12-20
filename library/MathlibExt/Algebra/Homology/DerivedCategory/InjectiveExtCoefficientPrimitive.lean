/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveCocycleCoefficientReadout
public import MathlibExt.Algebra.Homology.HomComplex.SignedCohomologyTargetShift
public import Lean.Elab.Tactic.Omega

/-!
# Actual primitives of coefficient images of Ext cocycles

An original cocycle has an Ext readout through a target augmentation.
An actual coefficient square transports that cocycle to a K-injective target.
The transported cocycle admits a primitive exactly when the original Ext
class is killed by that coefficient. The source complex and its augmentation
need not be K-injective or quasi-isomorphic.

The signed native target shift transports an actual primitive into every
integer shift. A nonzero original coefficient image forbids primitives in
all those shifts. The derived-category, Ext and localized-Hom size worlds
remain independent.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Localization
open CategoryTheory.Abelian

namespace CochainComplex.HomComplex.CohomologyClass

universe u v t wE wM

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasDerivedCategory.{t} C] [HasExt.{wE} C]
  {X Y Y' : C} {J J' : CochainComplex C ℤ} [J'.IsKInjective]
  [HasSmallLocalizedShiftedHom.{wM} (HomologicalComplex.quasiIso C (.up ℤ)) ℤ
    ((CochainComplex.singleFunctor C 0).obj X) J']

/-- A coefficient kills the original Ext class exactly when its model cocycle class is zero. -/
lemma injective_ext_coefficient_class_eq_zero_iff
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (j' : (CochainComplex.singleFunctor C 0).obj Y' ⟶ J') [QuasiIso j']
    (f : Y ⟶ Y') (h : J ⟶ J')
    (w : j ≫ h = (CochainComplex.singleFunctor C 0).map f ≫ j')
    (n : ℕ) (e : Ext.{wE} X Y n)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) J (n : ℤ))
    (hz : (mk z).toShiftedHom = e.hom ≫ (DerivedCategory.Q.map j)⟦(n : ℤ)⟧') :
    mk (z.postcomp h) = 0 ↔ e.comp (Ext.mk₀ f) (add_zero n) = 0 := by
  have hread := injective_ext_cocycle_coefficient_readout j j' f h w n e z hz
  have hzero :
      (mk (0 : Cocycle ((CochainComplex.singleFunctor C 0).obj X) J' (n : ℤ))).toShiftedHom =
        (0 : Ext.{wE} X Y' n).hom ≫ (DerivedCategory.Q.map j')⟦(n : ℤ)⟧' := by
    simp only [toShiftedHom_mk, map_zero, ShiftedHom.map, Functor.map_zero,
      Ext.zero_hom, zero_comp]
  simpa only [mk_zero] using
    (injective_ext_cocycle_class_eq_iff j' n (e.comp (Ext.mk₀ f) (add_zero n))
      0 (z.postcomp h) 0 hread hzero)

/-- A primitive for the actual coefficient cocycle exists exactly when its Ext image vanishes. -/
lemma injective_ext_coefficient_primitive_iff
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (j' : (CochainComplex.singleFunctor C 0).obj Y' ⟶ J') [QuasiIso j']
    (f : Y ⟶ Y') (h : J ⟶ J')
    (w : j ≫ h = (CochainComplex.singleFunctor C 0).map f ≫ j')
    (n : ℕ) (e : Ext.{wE} X Y n)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) J (n : ℤ))
    (hz : (mk z).toShiftedHom = e.hom ≫ (DerivedCategory.Q.map j)⟦(n : ℤ)⟧') :
    (∃ b : Cochain ((CochainComplex.singleFunctor C 0).obj X) J' ((n : ℤ) - 1),
      δ ((n : ℤ) - 1) (n : ℤ) b = (z.postcomp h : Cochain _ _ (n : ℤ))) ↔
        e.comp (Ext.mk₀ f) (add_zero n) = 0 := by
  rw [← injective_ext_coefficient_class_eq_zero_iff j j' f h w n e z hz,
    mk_eq_zero_iff, mem_coboundaries_iff (z.postcomp h) ((n : ℤ) - 1) (by omega)]

/-- An annihilated coefficient class has one primitive whose signed shifts work in every degree. -/
lemma exists_all_integer_signed_ext_coefficient_primitives
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (j' : (CochainComplex.singleFunctor C 0).obj Y' ⟶ J') [QuasiIso j']
    (f : Y ⟶ Y') (h : J ⟶ J')
    (w : j ≫ h = (CochainComplex.singleFunctor C 0).map f ≫ j')
    (n : ℕ) (e : Ext.{wE} X Y n)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) J (n : ℤ))
    (hz : (mk z).toShiftedHom = e.hom ≫ (DerivedCategory.Q.map j)⟦(n : ℤ)⟧')
    (hf : e.comp (Ext.mk₀ f) (add_zero n) = 0) :
    ∃ b : Cochain ((CochainComplex.singleFunctor C 0).obj X) J' ((n : ℤ) - 1),
      δ ((n : ℤ) - 1) (n : ℤ) b = (z.postcomp h : Cochain _ _ (n : ℤ)) ∧
        ∀ a : ℤ,
          δ ((n : ℤ) - 1 - a) ((n : ℤ) - a)
            (a.negOnePow • b.rightShift a ((n : ℤ) - 1 - a) (sub_add_cancel _ _)) =
              ((z.postcomp h).rightShift a ((n : ℤ) - a) (sub_add_cancel _ _) :
                Cochain ((CochainComplex.singleFunctor C 0).obj X) (J'⟦a⟧) ((n : ℤ) - a)) := by
  obtain ⟨b, hb⟩ := (injective_ext_coefficient_primitive_iff j j' f h w n e z hz).2 hf
  refine ⟨b, hb, fun a ↦ ?_⟩
  exact Cocycle.rightShift_boundary_primitive (z.postcomp h) b hb
    (sub_add_cancel _ _) (sub_add_cancel _ _)

/-- A nonzero coefficient Ext image forbids a primitive in every integer target shift. -/
lemma injective_ext_coefficient_no_shifted_primitive
    (j : (CochainComplex.singleFunctor C 0).obj Y ⟶ J)
    (j' : (CochainComplex.singleFunctor C 0).obj Y' ⟶ J') [QuasiIso j']
    (f : Y ⟶ Y') (h : J ⟶ J')
    (w : j ≫ h = (CochainComplex.singleFunctor C 0).map f ≫ j')
    (n : ℕ) (e : Ext.{wE} X Y n)
    (z : Cocycle ((CochainComplex.singleFunctor C 0).obj X) J (n : ℤ))
    (hz : (mk z).toShiftedHom = e.hom ≫ (DerivedCategory.Q.map j)⟦(n : ℤ)⟧')
    (hf : e.comp (Ext.mk₀ f) (add_zero n) ≠ 0) (a : ℤ) :
    ¬ ∃ b : Cochain ((CochainComplex.singleFunctor C 0).obj X) (J'⟦a⟧)
        ((n : ℤ) - a - 1),
      δ ((n : ℤ) - a - 1) ((n : ℤ) - a) b =
        ((z.postcomp h).rightShift a ((n : ℤ) - a) (sub_add_cancel _ _) :
          Cochain ((CochainComplex.singleFunctor C 0).obj X) (J'⟦a⟧) ((n : ℤ) - a)) := by
  intro hb
  have hs : mk ((z.postcomp h).rightShift a ((n : ℤ) - a) (sub_add_cancel _ _)) = 0 :=
    (mk_eq_zero_iff _).2
      ((mem_coboundaries_iff _ ((n : ℤ) - a - 1) (by omega)).2 hb)
  have hzero := congrArg (rightUnshiftAddHom (sub_add_cancel (n : ℤ) a)) hs
  rw [← rightShiftAddHom_mk, rightUnshift_rightShift, map_zero] at hzero
  exact hf ((injective_ext_coefficient_class_eq_zero_iff j j' f h w n e z hz).1 hzero)

end CochainComplex.HomComplex.CohomologyClass
