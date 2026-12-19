/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Ext classes in a chosen K-projective cochain model

Let P be K-projective and let q map P to the single complex of X.
The native cochain-class equivalence reads an Ext class from X to Y as a
cohomology class of HomComplex(P, single Y). The derived morphism of that
class is Q(q) followed by the original Ext morphism. A quasi-isomorphism q
makes this readout faithful; arbitrary augmentations can lose information.

The construction reuses the native localized shifted-Hom equivalences.
It does not choose a resolution or assume a comparison isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Localization CategoryTheory.Limits
open CategoryTheory.Abelian DerivedCategory

namespace CochainComplex.HomComplex.CohomologyClass

universe u v wE wM t

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasDerivedCategory.{t} C]

section NativeReadout

variable {P L : CochainComplex C ℤ} {n : ℤ}
  [HasSmallLocalizedShiftedHom.{wM}
    (HomologicalComplex.quasiIso C (.up ℤ)) ℤ P L]

/-- The native localized class and its derived readout describe the same morphism. -/
lemma equiv_toSmallShiftedHom_eq_toShiftedHom (x : CohomologyClass P L n) :
    SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ))
      DerivedCategory.Q x.toSmallShiftedHom = x.toShiftedHom := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  simp only [equiv_toSmallShiftedHom_mk, toShiftedHom_mk]

/-- Derived readout detects a cochain class when its source is K-projective. -/
lemma toShiftedHom_injective_of_isKProjective [P.IsKProjective] :
    Function.Injective (toShiftedHom (K := P) (L := L) (n := n)) := by
  intro x y h
  apply (equivOfIsKProjective (K := P) (L := L) (n := n)).injective
  apply (SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ))
    DerivedCategory.Q).injective
  simpa only [equiv_toSmallShiftedHom_eq_toShiftedHom] using h

end NativeReadout

section AugmentedModel

variable [HasExt.{wE} C]
  {X Y : C} {P : CochainComplex C ℤ} [P.IsKProjective]
  {n : ℕ}
  [HasSmallLocalizedShiftedHom.{wM}
    (HomologicalComplex.quasiIso C (.up ℤ)) ℤ P
    ((CochainComplex.singleFunctor C 0).obj Y)]

/-- Read an Ext class through the chosen cochain augmentation.
The augmentation may be arbitrary; quasi-isomorphy is used only for detection. -/
def extReadout
    (q : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (e : Ext.{wE} X Y n) :
    CohomologyClass P ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ) :=
  (equivOfIsKProjective (K := P)
    (L := (CochainComplex.singleFunctor C 0).obj Y) (n := (n : ℤ))).symm
    ((SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ))
      DerivedCategory.Q).symm (DerivedCategory.Q.map q ≫ e.hom))

/-- The readout is characterized by the original augmentation and Ext morphism. -/
lemma extReadout_toShiftedHom
    (q : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (e : Ext.{wE} X Y n) :
    (extReadout q e).toShiftedHom = DerivedCategory.Q.map q ≫ e.hom := by
  rw [← equiv_toSmallShiftedHom_eq_toShiftedHom]
  let κ := equivOfIsKProjective (K := P)
    (L := (CochainComplex.singleFunctor C 0).obj Y) (n := (n : ℤ))
  let ε := SmallShiftedHom.equiv (HomologicalComplex.quasiIso C (.up ℤ))
    DerivedCategory.Q
  change ε (κ (κ.symm (ε.symm (DerivedCategory.Q.map q ≫ e.hom)))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Equality of model classes is equality after precomposition by the augmentation. -/
lemma extReadout_eq_iff
    (q : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (e₁ e₂ : Ext.{wE} X Y n) :
    extReadout q e₁ = extReadout q e₂ ↔
      DerivedCategory.Q.map q ≫ e₁.hom = DerivedCategory.Q.map q ≫ e₂.hom := by
  constructor
  · intro h
    have h' := congrArg toShiftedHom h
    simpa only [extReadout_toShiftedHom] using h'
  · intro h
    apply toShiftedHom_injective_of_isKProjective
    simpa only [extReadout_toShiftedHom] using h

/-- A quasi-isomorphic augmentation detects the original Ext class. -/
lemma extReadout_injective
    (q : P ⟶ (CochainComplex.singleFunctor C 0).obj X) [QuasiIso q] :
    Function.Injective (extReadout (n := n) q) := by
  intro e₁ e₂ h
  have h' := (extReadout_eq_iff q e₁ e₂).mp h
  apply Ext.homEquiv.injective
  exact (cancel_epi (DerivedCategory.Q.map q)).mp h'

/-- A cochain class with the characteristic derived morphism is uniquely determined. -/
lemma existsUnique_extReadout
    (q : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (e : Ext.{wE} X Y n) :
    ∃! x : CohomologyClass P ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ),
      x.toShiftedHom = DerivedCategory.Q.map q ≫ e.hom := by
  refine ⟨extReadout q e, extReadout_toShiftedHom q e, ?_⟩
  intro x hx
  apply toShiftedHom_injective_of_isKProjective
  exact hx.trans (extReadout_toShiftedHom q e).symm

end AugmentedModel

section ModelComparison

variable [HasExt.{wE} C]
  {X Y : C} {P P' : CochainComplex C ℤ}
  [P.IsKProjective] [P'.IsKProjective] {n : ℕ}
  [HasSmallLocalizedShiftedHom.{wM}
    (HomologicalComplex.quasiIso C (.up ℤ)) ℤ P
    ((CochainComplex.singleFunctor C 0).obj Y)]
  [HasSmallLocalizedShiftedHom.{wM}
    (HomologicalComplex.quasiIso C (.up ℤ)) ℤ P'
    ((CochainComplex.singleFunctor C 0).obj Y)]

/-- A map of augmented models gives the corresponding derived readout square. -/
lemma extReadout_model_map
    (q : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (q' : P' ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (f : P' ⟶ P) (hf : f ≫ q = q') (e : Ext.{wE} X Y n) :
    (extReadout q' e).toShiftedHom =
      DerivedCategory.Q.map f ≫ (extReadout q e).toShiftedHom := by
  rw [extReadout_toShiftedHom, extReadout_toShiftedHom,
    ← Category.assoc, ← Functor.map_comp, hf]

/-- Homotopic maps of models give equal precompositions on the characteristic morphism. -/
lemma extReadout_model_homotopy
    (q : P ⟶ (CochainComplex.singleFunctor C 0).obj X)
    (f g : P' ⟶ P) (h : Homotopy f g) (e : Ext.{wE} X Y n) :
    (extReadout (f ≫ q) e).toShiftedHom =
      (extReadout (g ≫ q) e).toShiftedHom := by
  rw [extReadout_toShiftedHom, extReadout_toShiftedHom,
    Functor.map_comp, Functor.map_comp, DerivedCategory.Q_map_eq_of_homotopy h]

end ModelComparison

end CochainComplex.HomComplex.CohomologyClass
