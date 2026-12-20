/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedKInjectiveModelUnit
public import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# The cochain unit for a functor preserving homology

An additive functor preserving homology sends quasi-isomorphisms of complexes
to quasi-isomorphisms. The total right derived cochain unit is consequently an
isomorphism on every complex. Its inverse has an explicit formula through any
actual K-injective model, and this formula is independent of that model.

The hypothesis is stronger than left exactness. The lowest-degree single-unit
construction only needs preservation of finite limits; the full cochain unit
here uses preservation of homology in every degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uC vC uD vD wC wD w

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

local notation "RF" =>
  (F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (.up ℤ))

/-- The full cochain-unit inverse computed through an actual K-injective
model. The mapped augmentation is invertible by native preservation of
quasi-isomorphisms for functors preserving homology. -/
def totalRightDerivedCochainUnitInverseOfKInjectiveModel
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    RF.obj (DerivedCategory.Q.obj K) ⟶
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  letI := hq
  exact (F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq).hom ≫
    inv (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map q))

@[reassoc (attr := simp)]
lemma totalRightDerivedCochainUnit_comp_inverseOfKInjectiveModel
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    F.totalRightDerivedCochainUnit.app K ≫
      F.totalRightDerivedCochainUnitInverseOfKInjectiveModel K I q hq = 𝟙 _ := by
  letI := hq
  let c := F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq
  let p := DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map q)
  calc
    _ = (F.totalRightDerivedCochainUnit.app K ≫ c.hom) ≫ inv p := by
      simp only [totalRightDerivedCochainUnitInverseOfKInjectiveModel, Category.assoc]
    _ = p ≫ inv p := by
      rw [F.totalRightDerivedObjIsoOfKInjectiveModel_cochainUnit K I q hq]
    _ = _ := by simp

@[reassoc (attr := simp)]
lemma totalRightDerivedCochainUnitInverseOfKInjectiveModel_comp_unit
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    F.totalRightDerivedCochainUnitInverseOfKInjectiveModel K I q hq ≫
      F.totalRightDerivedCochainUnit.app K = 𝟙 _ := by
  letI := hq
  let c := F.totalRightDerivedObjIsoOfKInjectiveModel K I q hq
  let p := DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map q)
  apply (cancel_mono c.hom).1
  calc
    _ = c.hom ≫ inv p ≫ (F.totalRightDerivedCochainUnit.app K ≫ c.hom) := by
      simp only [totalRightDerivedCochainUnitInverseOfKInjectiveModel, Category.assoc]
    _ = c.hom ≫ inv p ≫ p := by
      rw [F.totalRightDerivedObjIsoOfKInjectiveModel_cochainUnit K I q hq]
    _ = _ := by simp [Category.assoc]

/-- A homology-preserving functor has an invertible cochain unit on every
complex. Existence of the actual model comes from the existing project
K-injective resolution theorem. -/
instance (priority := 100) isIso_totalRightDerivedCochainUnit_app_of_preservesHomology
    (K : CochainComplex C ℤ) : IsIso (F.totalRightDerivedCochainUnit.app K) := by
  obtain ⟨I, q, hI, hq⟩ :=
    CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian K
  letI := hI
  let e : DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj K) ≅
      RF.obj (DerivedCategory.Q.obj K) :=
    { hom := F.totalRightDerivedCochainUnit.app K
      inv := F.totalRightDerivedCochainUnitInverseOfKInjectiveModel K I q hq
      hom_inv_id := F.totalRightDerivedCochainUnit_comp_inverseOfKInjectiveModel K I q hq
      inv_hom_id := F.totalRightDerivedCochainUnitInverseOfKInjectiveModel_comp_unit K I q hq }
  change IsIso e.hom
  infer_instance

/-- The full cochain unit as an earned natural isomorphism. -/
def totalRightDerivedCochainUnitIsoOfPreservesHomology :
    F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ≅ DerivedCategory.Q ⋙ RF :=
  NatIso.ofComponents (fun K => asIso (F.totalRightDerivedCochainUnit.app K)) (by
    intro K L f
    exact F.totalRightDerivedCochainUnit.naturality f)

@[simp]
lemma totalRightDerivedCochainUnitIsoOfPreservesHomology_hom :
    F.totalRightDerivedCochainUnitIsoOfPreservesHomology.hom =
      F.totalRightDerivedCochainUnit := by
  ext K
  rfl

/-- Every actual K-injective model gives the formula for the canonical inverse. -/
lemma totalRightDerivedCochainUnitIsoOfPreservesHomology_inv_app
    (K I : CochainComplex C ℤ) (q : K ⟶ I) (hq : QuasiIso q) [I.IsKInjective] :
    F.totalRightDerivedCochainUnitIsoOfPreservesHomology.inv.app K =
      F.totalRightDerivedCochainUnitInverseOfKInjectiveModel K I q hq := by
  let e := F.totalRightDerivedCochainUnitIsoOfPreservesHomology.app K
  apply (cancel_mono (F.totalRightDerivedCochainUnit.app K)).1
  calc
    _ = e.inv ≫ e.hom := by rfl
    _ = 𝟙 _ := by simp
    _ = _ := by
      rw [F.totalRightDerivedCochainUnitInverseOfKInjectiveModel_comp_unit K I q hq]

/-- The computed full inverse is independent of the actual model. -/
lemma totalRightDerivedCochainUnitInverseOfKInjectiveModel_eq
    (K I J : CochainComplex C ℤ)
    (q : K ⟶ I) (hq : QuasiIso q) (r : K ⟶ J) (hr : QuasiIso r)
    [I.IsKInjective] [J.IsKInjective] :
    F.totalRightDerivedCochainUnitInverseOfKInjectiveModel K I q hq =
      F.totalRightDerivedCochainUnitInverseOfKInjectiveModel K J r hr := by
  calc
    _ = F.totalRightDerivedCochainUnitIsoOfPreservesHomology.inv.app K :=
      (F.totalRightDerivedCochainUnitIsoOfPreservesHomology_inv_app K I q hq).symm
    _ = _ := F.totalRightDerivedCochainUnitIsoOfPreservesHomology_inv_app K J r hr

/-- Coefficient naturality of the computed full inverse for arbitrary choices
of actual models; no map between those models is required. -/
@[reassoc]
lemma totalRightDerivedCochainUnitInverseOfKInjectiveModel_naturality
    (K I L J : CochainComplex C ℤ)
    (q : K ⟶ I) (hq : QuasiIso q) (r : L ⟶ J) (hr : QuasiIso r)
    [I.IsKInjective] [J.IsKInjective] (f : K ⟶ L) :
    RF.map (DerivedCategory.Q.map f) ≫
        F.totalRightDerivedCochainUnitInverseOfKInjectiveModel L J r hr =
      F.totalRightDerivedCochainUnitInverseOfKInjectiveModel K I q hq ≫
        DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map f) := by
  have h := F.totalRightDerivedCochainUnitIsoOfPreservesHomology.inv.naturality f
  simp only [Functor.comp_map] at h
  rw [F.totalRightDerivedCochainUnitIsoOfPreservesHomology_inv_app K I q hq,
    F.totalRightDerivedCochainUnitIsoOfPreservesHomology_inv_app L J r hr] at h
  exact h

end CategoryTheory.Functor
