/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Embedding.ExtendHomotopyCofiber
import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeQuasiIso
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Embedding.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# Values of the cofiber comparison at the natural-chain boundary

The native embeddingDownNat sends degree n to −n in an integer cochain complex. An integer
three is injected into the target summand before the actual cofiber comparison; its independent
second-projection detector reads three after extension. The natural comparison is evaluated on
that same point. A separate cone map uses actual negation isomorphisms on zero-differential
integer cochains.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.homotopyCofiber

namespace MathlibExtTest.ExtendedCofiberValue

private abbrev C := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of ℤ ℤ
private abbrev K := (ChainComplex.single₀ C).obj A
private abbrev e := ComplexShape.embeddingDownNat
private def zeroMap : K ⟶ K := 0
private abbrev extendedMap := HomologicalComplex.extendMap zeroMap e
private abbrev comparison := HomologicalComplex.homotopyCofiber.extendIso zeroMap e
private abbrev targetCoordinate : (K.extend e).X 0 ≅ A :=
  K.extendXIso e (i := 0) rfl
private abbrev cofiberCoordinate := ((homotopyCofiber zeroMap).extendXIso e (i := 0) rfl)

private def rawPointMap : A ⟶ (homotopyCofiber extendedMap).X 0 :=
  targetCoordinate.inv ≫ (inr extendedMap).f 0

private def detector : ((homotopyCofiber zeroMap).extend e).X 0 ⟶ A :=
  cofiberCoordinate.hom ≫ sndX zeroMap 0

private lemma comparison_on_target :
    (inr extendedMap).f 0 ≫ comparison.hom.f 0 =
      targetCoordinate.hom ≫ (inr zeroMap).f 0 ≫ cofiberCoordinate.inv := by
  have h := congrArg (fun f => f.f (0 : ℤ)) (inr_extendIso_hom zeroMap e)
  rw [HomologicalComplex.comp_f] at h
  have hm : (HomologicalComplex.extendMap (inr zeroMap) e).f (0 : ℤ) =
      targetCoordinate.hom ≫ (inr zeroMap).f 0 ≫ cofiberCoordinate.inv :=
    HomologicalComplex.extendMap_f (inr zeroMap) e (i := 0) (i' := 0) rfl
  exact h.trans hm

private lemma rawPointMap_coordinate :
    rawPointMap ≫ comparison.hom.f 0 ≫ detector = 𝟙 A := by
  have hpoint : rawPointMap ≫ comparison.hom.f 0 ≫ detector =
      targetCoordinate.inv ≫
        ((inr extendedMap).f 0 ≫ comparison.hom.f 0) ≫
        cofiberCoordinate.hom ≫ sndX zeroMap 0 := by
    exact Eq.trans
      (Category.assoc targetCoordinate.inv ((inr extendedMap).f 0)
        (comparison.hom.f 0 ≫ detector))
      (congrArg (fun f : (K.extend e).X 0 ⟶ A => targetCoordinate.inv ≫ f)
        (Category.assoc ((inr extendedMap).f 0) (comparison.hom.f 0) detector).symm)
  have hcomparison :=
    congrArg (fun f : (K.extend e).X 0 ⟶ ((homotopyCofiber zeroMap).extend e).X 0 =>
      targetCoordinate.inv ≫ f ≫ cofiberCoordinate.hom ≫ sndX zeroMap 0) comparison_on_target
  refine Eq.trans hpoint (Eq.trans hcomparison ?_)
  have hprojection :
      cofiberCoordinate.inv ≫ cofiberCoordinate.hom ≫ sndX zeroMap 0 = sndX zeroMap 0 :=
    Iso.inv_hom_id_assoc cofiberCoordinate (sndX zeroMap 0)
  have hinr : (inr zeroMap).f 0 ≫ sndX zeroMap 0 = (𝟙 A : A ⟶ A) :=
    inrX_sndX zeroMap 0
  have hsnd :
      (inr zeroMap).f 0 ≫ cofiberCoordinate.inv ≫ cofiberCoordinate.hom ≫ sndX zeroMap 0 =
        (𝟙 A : A ⟶ A) :=
    Eq.trans
      (congrArg (fun f : (homotopyCofiber zeroMap).X 0 ⟶ A => (inr zeroMap).f 0 ≫ f)
        hprojection)
      hinr
  have hassoc :
      (targetCoordinate.hom ≫ (inr zeroMap).f 0 ≫ cofiberCoordinate.inv) ≫
          cofiberCoordinate.hom ≫ sndX zeroMap 0 =
        targetCoordinate.hom ≫ (inr zeroMap).f 0 ≫
          cofiberCoordinate.inv ≫ cofiberCoordinate.hom ≫ sndX zeroMap 0 :=
    Eq.trans
      (Category.assoc targetCoordinate.hom ((inr zeroMap).f 0 ≫ cofiberCoordinate.inv)
        (cofiberCoordinate.hom ≫ sndX zeroMap 0))
      (congrArg (fun f : A ⟶ A => targetCoordinate.hom ≫ f)
        (Category.assoc ((inr zeroMap).f 0) cofiberCoordinate.inv
          (cofiberCoordinate.hom ≫ sndX zeroMap 0)))
  have hreduce :
      (targetCoordinate.hom ≫ (inr zeroMap).f 0 ≫ cofiberCoordinate.inv) ≫
          cofiberCoordinate.hom ≫ sndX zeroMap 0 = targetCoordinate.hom :=
    Eq.trans hassoc
      (Eq.trans (congrArg (fun f : A ⟶ A => targetCoordinate.hom ≫ f) hsnd)
        (Category.comp_id targetCoordinate.hom))
  exact Eq.trans
    (congrArg (fun f : (K.extend e).X 0 ⟶ A => targetCoordinate.inv ≫ f) hreduce)
    (Iso.inv_hom_id targetCoordinate)

example : detector.hom ((comparison.hom.f 0).hom (rawPointMap.hom (3 : ℤ))) = 3 :=
  ConcreteCategory.congr_hom rawPointMap_coordinate (3 : ℤ)

example : (comparison.hom.f 0).hom (rawPointMap.hom (3 : ℤ)) ≠ 0 := by
  intro h
  have hc := ConcreteCategory.congr_hom rawPointMap_coordinate (3 : ℤ)
  change detector.hom ((comparison.hom.f 0).hom (rawPointMap.hom (3 : ℤ))) = 3 at hc
  rw [h, map_zero] at hc
  change (0 : ℤ) = (3 : ℤ) at hc
  omega

private def predecessorNat (j : ℕ) : ∃ i, (ComplexShape.down ℕ).Rel i j := ⟨j + 1, rfl⟩
private def predecessorInt (j : ℤ) : ∃ i, (ComplexShape.up ℤ).Rel i j :=
  ⟨j - 1, by change (j - 1) + 1 = j; omega⟩

private abbrev naturalComparison :=
  HomologicalComplex.homotopyCofiber.extendNatIso (C := C) e predecessorNat predecessorInt

example : detector.hom
    (((naturalComparison.hom.app (Arrow.mk zeroMap)).f 0).hom
      (rawPointMap.hom (3 : ℤ))) = 3 := by
  rw [HomologicalComplex.homotopyCofiber.extendNatIso_hom_app]
  exact ConcreteCategory.congr_hom rawPointMap_coordinate (3 : ℤ)

private def zeroDifferential : CochainComplex C ℤ where
  X _ := A
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

private def negation : zeroDifferential ≅ zeroDifferential where
  hom := -𝟙 zeroDifferential
  inv := -𝟙 zeroDifferential
  hom_inv_id := by simp
  inv_hom_id := by simp

private lemma negation_f_zero : negation.hom.f 0 = -(𝟙 A : A ⟶ A) := by
  change (-𝟙 zeroDifferential).f 0 = _
  simp only [HomologicalComplex.neg_f_apply, HomologicalComplex.id_f]
  exact (rfl : -(𝟙 A : A ⟶ A) = -(𝟙 A : A ⟶ A))

private def coneSquareHomotopy : Homotopy
    ((0 : zeroDifferential ⟶ zeroDifferential) ≫ negation.hom)
    (negation.hom ≫ (0 : zeroDifferential ⟶ zeroDifferential)) :=
  Homotopy.ofEq (by simp)

example : QuasiIso (CochainComplex.mappingCone.mapOfHomotopy coneSquareHomotopy) :=
  CochainComplex.mappingCone.quasiIso_mapOfHomotopy coneSquareHomotopy
    (by infer_instance) (by infer_instance)

private abbrev zeroArrow : zeroDifferential ⟶ zeroDifferential := 0
private abbrev coneMap := CochainComplex.mappingCone.mapOfHomotopy coneSquareHomotopy
private abbrev coneInclusion := (CochainComplex.mappingCone.inr zeroArrow).f 0
private abbrev coneDetector := (CochainComplex.mappingCone.snd zeroArrow).v 0 0 rfl

example : coneDetector.hom ((coneMap.f 0).hom (coneInclusion.hom (3 : ℤ))) = (-3 : ℤ) := by
  have h := congrArg (fun f => f.f (0 : ℤ))
    (CochainComplex.mappingCone.triangleMapOfHomotopy_comm₂ coneSquareHomotopy)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h
  have hc := congrArg (fun f => f ≫ coneDetector) h
  simp only [Category.assoc, CochainComplex.mappingCone.inr_f_snd_v, Category.comp_id] at hc
  have hv := ConcreteCategory.congr_hom hc (3 : ℤ)
  change coneDetector.hom ((coneMap.f 0).hom (coneInclusion.hom (3 : ℤ))) =
    (negation.hom.f 0).hom (3 : ℤ) at hv
  have hneg : (negation.hom.f 0).hom (3 : ℤ) = (-3 : ℤ) := by
    refine Eq.trans (congrArg (fun f : A ⟶ A => f.hom (3 : ℤ)) negation_f_zero) ?_
    change (-(LinearMap.id : ℤ →ₗ[ℤ] ℤ)) (3 : ℤ) = (-3 : ℤ)
    simp only [LinearMap.neg_apply, LinearMap.id_apply]
  exact Eq.trans hv hneg

example : (negation.hom.f 0).hom (3 : ℤ) = (-3 : ℤ) := by
  refine Eq.trans (congrArg (fun f : A ⟶ A => f.hom (3 : ℤ)) negation_f_zero) ?_
  change (-(LinearMap.id : ℤ →ₗ[ℤ] ℤ)) (3 : ℤ) = (-3 : ℤ)
  simp only [LinearMap.neg_apply, LinearMap.id_apply]

end MathlibExtTest.ExtendedCofiberValue
