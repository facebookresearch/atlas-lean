/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.KInjectiveRightDerived
public import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# An unbounded termwise-injective computational model

The functorial K-injective resolution has injective terms and a quasi-isomorphic
inclusion. The total-derived unit on a K-injective complex is invertible. Given a
quasi-isomorphism from an integer-indexed cochain complex to a K-injective model,
this unit identifies the total-derived object with the localization of the
termwise image of that model.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD w

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

set_option quotPrecheck false in
local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- The chosen existing K-injective resolution is a termwise-injective
quasi-isomorphic replacement, with no boundedness restriction on the input. -/
theorem _root_.CochainComplex.exists_termwiseInjective_kInjective_model
    (K : CochainComplex C ℤ) :
    ∃ (I : CochainComplex C ℤ) (q : K ⟶ I),
      (∀ n : ℤ, Injective (I.X n)) ∧ I.IsKInjective ∧ QuasiIso q := by
  refine ⟨(CochainComplex.kInjectiveResolutionFunctor C).obj K,
    (CochainComplex.kInjectiveResolutionInclusion C).app K, ?_, ?_, ?_⟩
  · intro n
    infer_instance
  · infer_instance
  · infer_instance

/-- The total-derived object at a quasi-isomorphic K-injective model
is computed from the termwise image through the canonical derived unit. -/
def totalRightDerivedObjIsoOfKInjectiveModel
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    (RF).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) := by
  letI := hq
  let H := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let α := H.totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
  let hI := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I
  letI := H.hasPointwiseRightDerivedFunctor_of_exists_kInjective_resolutions
    (CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C))
  letI hu : IsIso (α.app hI) :=
    H.isIso_rightDerivedUnit_app_of_isKInjective DerivedCategory.Qh RF α I
  let sourceIso :
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≅ H.obj hI :=
    (DerivedCategory.quotientCompQhIso D).symm.app _ ≪≫
      DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).symm.app I)
  exact (RF).mapIso (asIso (DerivedCategory.Q.map q)) ≪≫
    ((RF).mapIso ((DerivedCategory.quotientCompQhIso C).app I)).symm ≪≫
      (asIso (α.app hI)).symm ≪≫ sourceIso.symm

end CategoryTheory.Functor
