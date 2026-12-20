/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua, Codex -/
module

import MathlibExt.Algebra.Homology.MappingCylinderQuasiIso
import MathlibExt.Algebra.Homology.BrutalTruncationTopCone
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Single
meta import Mathlib.Tactic.NormNum

/-!
# Integer mapping-cylinder endpoints and a nonidentity cylinder map

Multiplication by two on the integer complex concentrated in degree zero has a mapping
cylinder. The source endpoint projects with weight two and the target endpoint with weight
one, so the combined points `(2,3)` and `(3,2)` project to seven and eight.

A strict square from multiplication by two to multiplication by four has identity source
map and multiplication-by-two target map. Its cylinder map sends the first combined point
to a point whose projection is fourteen. Degree-zero coefficients use the canonical
single-complex object isomorphism. The target endpoint and projection form the actual
deformation retraction and are quasi-isomorphisms, with no desired-result hypothesis.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject

namespace MathlibExtTest.MappingCylinderClients

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev K := (ChainComplex.single₀ C).obj Z
private abbrev shape := ComplexShape.down ℕ

private abbrev phi2 : K ⟶ K := (2 : ℕ) • 𝟙 K
private abbrev phi4 : K ⟶ K := (4 : ℕ) • 𝟙 K

private lemma incoming (j : ℕ) : ∃ i, shape.Rel i j := ⟨j + 1, rfl⟩

private def degreeZeroIso : K.X 0 ≅ Z :=
  HomologicalComplex.singleObjXSelf shape 0 Z

private lemma coordinate_inverse (x : ℤ) :
    degreeZeroIso.hom.hom (degreeZeroIso.inv.hom x) = x :=
  ConcreteCategory.congr_hom degreeZeroIso.inv_hom_id x

private lemma twice_coordinate (z : K.X 0) :
    degreeZeroIso.hom.hom ((phi2.f 0).hom z) =
      2 * degreeZeroIso.hom.hom z := by
  rw [phi2, HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f,
    ModuleCat.hom_nsmul, ModuleCat.hom_id]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_nsmul]
  rw [nsmul_eq_mul]
  norm_num

private def sourcePoint (x : ℤ) : (HomologicalComplex.mappingCylinder phi2).X 0 :=
  ((mappingCylinder.source phi2).f 0).hom (degreeZeroIso.inv.hom x)

private def targetPoint (x : ℤ) : (HomologicalComplex.mappingCylinder phi2).X 0 :=
  ((mappingCylinder.target phi2).f 0).hom (degreeZeroIso.inv.hom x)

private def value2 : (HomologicalComplex.mappingCylinder phi2).X 0 →ₗ[ℤ] ℤ :=
  degreeZeroIso.hom.hom.comp ((mappingCylinder.projection phi2).f 0).hom

private def value4 : (HomologicalComplex.mappingCylinder phi4).X 0 →ₗ[ℤ] ℤ :=
  degreeZeroIso.hom.hom.comp ((mappingCylinder.projection phi4).f 0).hom

private lemma source_value (x : ℤ) : value2 (sourcePoint x) = 2 * x := by
  have h : (mappingCylinder.source phi2).f 0 ≫
      (mappingCylinder.projection phi2).f 0 = phi2.f 0 := by
    simpa only [HomologicalComplex.comp_f] using
      congrArg (fun f : K ⟶ K => f.f 0) (mappingCylinder.source_projection phi2)
  have hx := congrArg
    (fun f : K.X 0 ⟶ K.X 0 => degreeZeroIso.hom.hom (f.hom (degreeZeroIso.inv.hom x))) h
  change value2 (sourcePoint x) =
    degreeZeroIso.hom.hom ((phi2.f 0).hom (degreeZeroIso.inv.hom x)) at hx
  exact hx.trans ((twice_coordinate _).trans (congrArg (fun z : ℤ => 2 * z)
    (coordinate_inverse x)))

private lemma target_value (x : ℤ) : value2 (targetPoint x) = x := by
  have h : (mappingCylinder.target phi2).f 0 ≫
      (mappingCylinder.projection phi2).f 0 = 𝟙 (K.X 0) := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      congrArg (fun f : K ⟶ K => f.f 0) (mappingCylinder.target_projection phi2)
  have hx := congrArg
    (fun f : K.X 0 ⟶ K.X 0 => degreeZeroIso.hom.hom (f.hom (degreeZeroIso.inv.hom x))) h
  change value2 (targetPoint x) = degreeZeroIso.hom.hom (degreeZeroIso.inv.hom x) at hx
  exact hx.trans (coordinate_inverse x)

private def combinedPoint (x y : ℤ) : (HomologicalComplex.mappingCylinder phi2).X 0 :=
  sourcePoint x + targetPoint y

private lemma combined_value (x y : ℤ) : value2 (combinedPoint x y) = 2 * x + y := by
  rw [combinedPoint, map_add, source_value, target_value]

example : value2 (combinedPoint 2 3) = (7 : ℤ) := by
  rw [combined_value]
  norm_num

example : value2 (combinedPoint 3 2) = (8 : ℤ) := by
  rw [combined_value]
  norm_num

example : combinedPoint 2 3 ≠ 0 := by
  intro hzero
  have h := combined_value 2 3
  rw [hzero, map_zero] at h
  norm_num at h

private def square : Arrow.mk phi2 ⟶ Arrow.mk phi4 where
  left := 𝟙 K
  right := phi2
  w := by
    simp [phi2, phi4, Preadditive.nsmul_comp, Preadditive.comp_nsmul, smul_smul]

private abbrev cylinderMap := mappingCylinder.map phi2 phi4 incoming square

example : value4 ((cylinderMap.f 0).hom (combinedPoint 2 3)) = (14 : ℤ) := by
  have h : cylinderMap.f 0 ≫ (mappingCylinder.projection phi4).f 0 =
      (mappingCylinder.projection phi2).f 0 ≫ phi2.f 0 := by
    simpa only [cylinderMap, HomologicalComplex.comp_f, square] using
      congrArg (fun f : HomologicalComplex.mappingCylinder phi2 ⟶ K => f.f 0)
        (mappingCylinder.map_projection phi2 phi4 incoming square)
  have hx := congrArg
    (fun f : (HomologicalComplex.mappingCylinder phi2).X 0 ⟶ K.X 0 =>
      degreeZeroIso.hom.hom (f.hom (combinedPoint 2 3))) h
  change value4 ((cylinderMap.f 0).hom (combinedPoint 2 3)) =
    degreeZeroIso.hom.hom ((phi2.f 0).hom
      (((mappingCylinder.projection phi2).f 0).hom (combinedPoint 2 3))) at hx
  have hval : value4 ((cylinderMap.f 0).hom (combinedPoint 2 3)) =
      2 * value2 (combinedPoint 2 3) := hx.trans (twice_coordinate _)
  rw [combined_value] at hval
  norm_num at hval
  exact hval

example : HomotopyEquiv K (HomologicalComplex.mappingCylinder phi2) :=
  mappingCylinder.homotopyEquiv phi2 incoming

example : QuasiIso (mappingCylinder.target phi2) :=
  mappingCylinder.target_quasiIso phi2 incoming

example : QuasiIso (mappingCylinder.projection phi2) :=
  mappingCylinder.projection_quasiIso phi2 incoming

private def firstEndpoint4 :
    (HomologicalComplex.mappingCylinder phi4).X 0 ⟶ K.X 0 :=
  homotopyCofiber.sndX (mappingCylinder.arrow phi4) 0 ≫
    (biprod.fst : K ⊞ K ⟶ K).f 0

private lemma source_firstEndpoint4 :
    (mappingCylinder.source phi4).f 0 ≫ firstEndpoint4 = 𝟙 (K.X 0) := by
  simp only [firstEndpoint4, mappingCylinder.source, HomologicalComplex.comp_f,
    homotopyCofiber.inr, Category.assoc, homotopyCofiber.inrX_sndX_assoc]
  rw [← HomologicalComplex.comp_f, biprod.inl_fst, HomologicalComplex.id_f]

private lemma target_firstEndpoint4 :
    (mappingCylinder.target phi4).f 0 ≫ firstEndpoint4 = 0 := by
  simp only [firstEndpoint4, mappingCylinder.target, HomologicalComplex.comp_f,
    homotopyCofiber.inr, Category.assoc, homotopyCofiber.inrX_sndX_assoc]
  rw [← HomologicalComplex.comp_f, biprod.inr_fst, HomologicalComplex.zero_f]

private lemma mapped_source_firstEndpoint4 :
    (mappingCylinder.source phi2).f 0 ≫ cylinderMap.f 0 ≫ firstEndpoint4 =
      𝟙 (K.X 0) := by
  have hraw :
      (mappingCylinder.source phi2).f 0 ≫ cylinderMap.f 0 =
        square.left.f 0 ≫ (mappingCylinder.source phi4).f 0 :=
    congrArg (fun f : K ⟶ HomologicalComplex.mappingCylinder phi4 => f.f 0)
      (mappingCylinder.source_map phi2 phi4 incoming square)
  have hleft : square.left.f 0 = 𝟙 (K.X 0) := rfl
  have hs :
      (mappingCylinder.source phi2).f 0 ≫ cylinderMap.f 0 =
        (mappingCylinder.source phi4).f 0 :=
    hraw.trans ((congrArg (fun f => f ≫ (mappingCylinder.source phi4).f 0) hleft).trans
      (Category.id_comp _))
  rw [← Category.assoc, hs, source_firstEndpoint4]

private lemma mapped_target_firstEndpoint4 :
    (mappingCylinder.target phi2).f 0 ≫ cylinderMap.f 0 ≫ firstEndpoint4 = 0 := by
  have ht :
      (mappingCylinder.target phi2).f 0 ≫ cylinderMap.f 0 =
        phi2.f 0 ≫ (mappingCylinder.target phi4).f 0 := by
    simpa only [cylinderMap, HomologicalComplex.comp_f, square] using
      congrArg (fun f : K ⟶ HomologicalComplex.mappingCylinder phi4 => f.f 0)
        (mappingCylinder.target_map phi2 phi4 incoming square)
  rw [← Category.assoc, ht, Category.assoc, target_firstEndpoint4, comp_zero]

/-- The mapped combined cylinder point has first endpoint coordinate 2 before
the target projection. -/
example :
    degreeZeroIso.hom.hom
      (firstEndpoint4.hom ((cylinderMap.f 0).hom (combinedPoint 2 3))) = (2 : ℤ) := by
  have hs :
      (cylinderMap.f 0 ≫ firstEndpoint4).hom (sourcePoint 2) =
        degreeZeroIso.inv.hom 2 := by
    simpa only [sourcePoint, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_id, LinearMap.id_apply] using
      ConcreteCategory.congr_hom mapped_source_firstEndpoint4 (degreeZeroIso.inv.hom 2)
  have ht :
      (cylinderMap.f 0 ≫ firstEndpoint4).hom (targetPoint 3) = 0 := by
    simpa only [targetPoint, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_zero, LinearMap.zero_apply] using
      ConcreteCategory.congr_hom mapped_target_firstEndpoint4 (degreeZeroIso.inv.hom 3)
  change degreeZeroIso.hom.hom
    ((cylinderMap.f 0 ≫ firstEndpoint4).hom (sourcePoint 2 + targetPoint 3)) = 2
  rw [map_add, map_add, hs, ht, map_zero, add_zero]
  exact coordinate_inverse 2

end MathlibExtTest.MappingCylinderClients

namespace MathlibExtTest.TopCutIntegerBoundary

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ

private def term (n : ℤ) : C :=
  if n = 0 ∨ n = 1 then Z else 0

private def scalarTwo : Z ⟶ Z :=
  ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))

private lemma scalarTwo_one : scalarTwo.hom 1 = (2 : ℤ) := by
  change ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) 1 = 2
  simp

private def differential (n : ℤ) : term n ⟶ term (n + 1) :=
  if hn : n = 0 then
    eqToHom (by simp [term, hn]) ≫ scalarTwo ≫ eqToHom (by simp [term, hn])
  else 0

private lemma differential_sq (n : ℤ) :
    differential n ≫ differential (n + 1) = 0 := by
  by_cases hn : n = 0
  · subst n
    simp [differential]
  · simp [differential, hn]

private def K : CochainComplex C ℤ :=
  CochainComplex.of term differential differential_sq

private def zeroChart : K.X 0 ≅ Z := eqToIso (by simp [K, term])
private def oneChart : K.X 1 ≅ Z := eqToIso (by simp [K, term])

private lemma last_differential :
    K.d 0 1 = zeroChart.hom ≫ scalarTwo ≫ oneChart.inv := by
  have hnative : K.d 0 1 = differential 0 :=
    CochainComplex.of_d term differential 0
  have hd : differential 0 = scalarTwo := by
    change (𝟙 Z) ≫ scalarTwo ≫ (𝟙 Z) = scalarTwo
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hz : zeroChart.hom = 𝟙 Z := rfl
  have ho : oneChart.inv = 𝟙 Z := rfl
  have hchart : zeroChart.hom ≫ scalarTwo ≫ oneChart.inv = scalarTwo :=
    (congrArg (fun f => f ≫ scalarTwo ≫ oneChart.inv) hz).trans
      ((congrArg (fun f => (𝟙 Z) ≫ scalarTwo ≫ f) ho).trans
        ((Category.id_comp _).trans (Category.comp_id _)))
  exact hnative.trans (hd.trans hchart.symm)

private lemma upperZero (j : ℤ) (hj : (1 : ℤ) < j) : IsZero (K.X j) := by
  have h : ¬ (j = 0 ∨ j = 1) := by omega
  change IsZero (term j)
  rw [term, if_neg h]
  exact CategoryTheory.Limits.isZero_zero C

private abbrev lower := CochainComplex.topCutLower K 1
private abbrev top := CochainComplex.topCutSingle K 1
private abbrev connecting := CochainComplex.topCutConnecting K 1 upperZero

private def lowerZeroChart : lower.X 0 ≅ Z :=
  CochainComplex.topCutLowerXIso K 1 0 (by omega) ≪≫ zeroChart

private def shiftedTopZeroChart : (top⟦(1 : ℤ)⟧).X 0 ≅ Z :=
  top.shiftFunctorObjXIso 1 0 1 (by omega) ≪≫
    HomologicalComplex.singleObjXSelf (.up ℤ) 1 (K.X 1) ≪≫ oneChart

private def lowerUnit : lower.X 0 := lowerZeroChart.inv.hom 1

private lemma last_connecting_chart :
    connecting.f 0 ≫ shiftedTopZeroChart.hom =
      lowerZeroChart.hom ≫ scalarTwo := by
  let a := (top.shiftFunctorObjXIso 1 0 1 (by omega)).hom
  let b := (HomologicalComplex.singleObjXSelf (.up ℤ) 1 (K.X 1)).hom
  let d := (CochainComplex.topCutLowerXIso K 1 0 (by omega)).hom
  have h : connecting.f 0 ≫ a ≫ b = d ≫ K.d 0 1 :=
    CochainComplex.topCutConnecting_last_f K 1 upperZero
  have h' : (connecting.f 0 ≫ a ≫ b) ≫ oneChart.hom =
      (d ≫ K.d 0 1) ≫ oneChart.hom :=
    congrArg (fun f : lower.X 0 ⟶ K.X 1 => f ≫ oneChart.hom) h
  have hshift : shiftedTopZeroChart.hom = a ≫ b ≫ oneChart.hom := rfl
  have hlower : lowerZeroChart.hom = d ≫ zeroChart.hom := rfl
  calc
    connecting.f 0 ≫ shiftedTopZeroChart.hom =
        connecting.f 0 ≫ (a ≫ b ≫ oneChart.hom) :=
      congrArg (fun f => connecting.f 0 ≫ f) hshift
    _ = (connecting.f 0 ≫ a ≫ b) ≫ oneChart.hom :=
      (congrArg (fun f => connecting.f 0 ≫ f) (Category.assoc a b oneChart.hom).symm).trans
        (Category.assoc (connecting.f 0) (a ≫ b) oneChart.hom).symm
    _ = (d ≫ K.d 0 1) ≫ oneChart.hom := h'
    _ = (d ≫ (zeroChart.hom ≫ scalarTwo ≫ oneChart.inv)) ≫ oneChart.hom :=
      congrArg (fun f => (d ≫ f) ≫ oneChart.hom) last_differential
    _ = d ≫ zeroChart.hom ≫ scalarTwo ≫ (oneChart.inv ≫ oneChart.hom) := by
      simp only [Category.assoc]
    _ = d ≫ zeroChart.hom ≫ scalarTwo ≫ 𝟙 Z :=
      congrArg (fun f => d ≫ zeroChart.hom ≫ scalarTwo ≫ f) oneChart.inv_hom_id
    _ = d ≫ zeroChart.hom ≫ scalarTwo :=
      congrArg (fun f => d ≫ zeroChart.hom ≫ f) (Category.comp_id scalarTwo)
    _ = (d ≫ zeroChart.hom) ≫ scalarTwo := (Category.assoc _ _ _).symm
    _ = lowerZeroChart.hom ≫ scalarTwo :=
      congrArg (fun f => f ≫ scalarTwo) hlower.symm

private def boundaryValue : ℤ :=
  shiftedTopZeroChart.hom.hom (connecting.f 0 |>.hom lowerUnit)

private lemma boundary_value_two : boundaryValue = (2 : ℤ) := by
  have h := ConcreteCategory.congr_hom last_connecting_chart lowerUnit
  change boundaryValue = scalarTwo.hom (lowerZeroChart.hom.hom lowerUnit) at h
  have hu : lowerZeroChart.hom.hom lowerUnit = (1 : ℤ) :=
    ConcreteCategory.congr_hom lowerZeroChart.inv_hom_id (1 : ℤ)
  exact (h.trans (congrArg scalarTwo.hom hu)).trans scalarTwo_one

/-- The actual top-cut connecting component reads the last differential,
multiplication by two, on the chosen lower unit. -/
example : boundaryValue = (2 : ℤ) := boundary_value_two

/-- This connecting reader is nonzero and distinguishes the actual positive
boundary from its negative. -/
example : boundaryValue ≠ 0 ∧ boundaryValue ≠ (-2 : ℤ) := by
  rw [boundary_value_two]
  norm_num

/-- Replacing the connecting component by zero would fail its unit reader. -/
example : connecting.f 0 ≠ 0 := by
  intro hzero
  have h := boundary_value_two
  rw [boundaryValue, hzero, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at h
  norm_num at h

end MathlibExtTest.TopCutIntegerBoundary
