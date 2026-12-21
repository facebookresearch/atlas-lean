/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.Sites.FieldGeometricStalkFaithfulness
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Group.ULift
meta import Mathlib.Tactic.NormNum

/-!
# Conservative stalks distinguish a genuine negation sheaf map

At the prescribed complex point, take the skyscraper sheaf with lifted integer coefficients.
Negation sends the constant value three to minus three, so its sheaf morphism differs from
identity. Faithful common and Galois stalks preserve that distinction. The stalk isomorphism
also reflects back to the actual sheaf map. Empty covering sieves fail at the nonempty terminal
fiber, in both original and common-height point worlds.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.DerivedSections
noncomputable section
set_option autoImplicit false

namespace FieldStalkFaithfulnessTests

private abbrev X := Spec (CommRingCat.of ℂ)
private abbrev U : X.Etale := Scheme.Etale.mk (𝟙 X)
private abbrev Φ := smallEtaleGeometricPointCommon.{0, 1} (Spec.algebraMap ℂ ℂ)
private abbrev z : (fieldGeometricPoint ℂ ℂ).fiber.obj U :=
  Over.homMk (Spec.algebraMap ℂ ℂ) (by simp)
private abbrev point : Φ.fiber.obj U := ULift.up z
private abbrev Z := AddCommGrpCat.of (ULift.{1} ℤ)
private abbrev K := Φ.skyscraperSheafFunctor (A := AddCommGrpCat.{1})
private abbrev Q := K.obj Z
private def coefficientNeg : Z ≅ Z where
  hom := -𝟙 Z
  inv := -𝟙 Z
  hom_inv_id := by simp
  inv_hom_id := by simp
private abbrev negSheaf := K.mapIso coefficientNeg
private abbrev f : Q ⟶ Q := negSheaf.hom
private abbrev values : Φ.fiber.obj U → AddCommGrpCat.{1} := fun _ => Z
private abbrev projection : Q.obj.obj (op U) ⟶ Z := Pi.π values point
private abbrev diagonal : Z ⟶ Q.obj.obj (op U) := Pi.lift (fun _ => 𝟙 Z)
private abbrev S := smallEtaleCommonGeometricStalk.{0, 1} (Spec.algebraMap ℂ ℂ)
private abbrev GaloisStalk := fieldGeometricStalkGaloisFunctor.{0, 1} ℂ ℂ

private lemma projected_neg : f.hom.app (op U) ≫ projection =
    projection ≫ coefficientNeg.hom := by
  change Limits.Pi.map (fun _ : Φ.fiber.obj U => coefficientNeg.hom) ≫ Pi.π values point =
    Pi.π values point ≫ coefficientNeg.hom
  simp

private lemma diagonal_neg : diagonal ≫ f.hom.app (op U) ≫ projection =
    coefficientNeg.hom := by
  rw [projected_neg, ← Category.assoc]
  have hd : diagonal ≫ projection = 𝟙 Z :=
    Limits.Pi.lift_comp_π (f := values) (fun _ => 𝟙 Z) point
  rw [hd, Category.id_comp]

private lemma neg_not_identity : f ≠ 𝟙 Q := by
  intro h
  let I := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{1}
  have hp : I.map f = 𝟙 Q.obj := (congrArg I.map h).trans (I.map_id Q)
  have hc : f.hom.app (op U) = 𝟙 (Q.obj.obj (op U)) :=
    NatTrans.congr_app hp (op U)
  have hv := diagonal_neg.symm
  rw [hc, Category.id_comp] at hv
  have hd : diagonal ≫ projection = 𝟙 Z :=
    Limits.Pi.lift_comp_π (f := values) (fun _ => 𝟙 Z) point
  rw [hd] at hv
  have he := ConcreteCategory.congr_hom hv (ULift.up (3 : ℤ))
  have hn := congrArg ULift.down he
  change (-3 : ℤ) = 3 at hn
  norm_num at hn

example : coefficientNeg.hom (ULift.up (3 : ℤ)) = ULift.up (-3 : ℤ) := rfl
example : f ≠ 𝟙 Q := neg_not_identity

example : S.map f ≠ S.map (𝟙 Q) := by
  intro h
  exact neg_not_identity (S.map_injective h)

example : GaloisStalk.map f ≠ GaloisStalk.map (𝟙 Q) := by
  intro h
  exact neg_not_identity (GaloisStalk.map_injective h)

example : IsIso f := by
  letI : IsIso (S.map f) := inferInstance
  exact (isIso_iff_of_reflects_iso f S).mp inferInstance

example : (⊥ : Sieve U) ∉ X.smallEtaleTopology U := by
  intro h
  obtain ⟨V, g, hg, y, hy⟩ := (fieldPrescribedGeometricPoint_cover_iff ℂ ℂ (⊥ : Sieve U)).mp h z
  exact hg

example : (⊥ : Sieve U) ∉ X.smallEtaleTopology U := by
  intro h
  obtain ⟨V, g, hg, y, hy⟩ :=
    (fieldPrescribedCommonPoint_cover_iff.{0, 1} ℂ ℂ (⊥ : Sieve U)).mp h point
  exact hg

end FieldStalkFaithfulnessTests
