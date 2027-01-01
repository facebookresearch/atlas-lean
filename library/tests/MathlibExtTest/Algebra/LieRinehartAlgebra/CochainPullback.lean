/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.LieRinehartAlgebra.CochainPullback
import Mathlib.Algebra.LieRinehartAlgebra.Subalgebra
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Restriction of polynomial cochains to derivations that fix one coordinate. -/

open LieRinehartCohomology MvPolynomial
open scoped LieRing

noncomputable section

private abbrev P := MvPolynomial (Fin 3) ℚ
private abbrev Der := Derivation ℚ P P

private def dx : Der := pderiv 0
private def dy : Der := pderiv 1
private def dz : Der := pderiv 2

private def tangentToSlices : LieRinehartSubalgebra P Der where
  carrier := {D | D (X 2) = 0}
  zero_mem' := rfl
  add_mem' := by intro D E hD hE; change D (X 2) + E (X 2) = 0; rw [hD, hE, add_zero]
  smul_mem' := by intro a D hD; change a * D (X 2) = 0; rw [hD, mul_zero]
  lie_mem' := by
    intro D E hD hE
    change D (E (X 2)) - E (D (X 2)) = 0
    rw [hD, hE, map_zero, map_zero, sub_zero]

private abbrev inclusion := tangentToSlices.incl ℚ

private def tx : tangentToSlices := ⟨dx, pderiv_X_of_ne (by decide)⟩
private def ty : tangentToSlices := ⟨dy, pderiv_X_of_ne (by decide)⟩

-- The inclusion carries the nonzero derivation ∂X but misses ∂Z.
example : inclusion tx (X 0) = (1 : P) := by
  change dx (X 0) = 1
  simp [dx]

example : ¬ Function.Surjective inclusion := by
  intro surj
  obtain ⟨x, hx⟩ := surj dz
  have h : dz (X 2) = 0 := by
    rw [← hx]
    exact x.property
  simp [dz] at h

private def coordinateForm (i : Fin 3) : OneCochain P Der where
  toFun D := D (X i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private lemma coordinateForm_apply (i : Fin 3) (D : Der) :
    coordinateForm i D = D (X i) := rfl

-- A nonzero ambient coboundary disappears, while the anchor in the X direction survives.
example : d₀₁ ℚ (L := Der) (X 2 : P) dz = 1 := by simp [dz]

example : LinearMap.lcomp P P inclusion.toLinearMap' (d₀₁ ℚ (X 2 : P)) = 0 := by
  rw [inclusion.pullbackOne_d₀₁]
  apply LinearMap.ext
  intro x
  rw [d₀₁_apply, LinearMap.zero_apply]
  exact x.property

example : LinearMap.lcomp P P inclusion.toLinearMap' (d₀₁ ℚ (X 0 : P)) tx = 1 := by
  erw [LinearMap.lcomp_apply, d₀₁_apply]
  change dx (X 0) = 1
  simp [dx]

private def weightedDY : OneCochain P Der := (X 0 : P) • coordinateForm 1

private lemma commute_dx_dy : ⁅dx, dy⁆ = 0 := by
  apply Derivation.ext
  intro f
  change pderiv (R := ℚ) (0 : Fin 3) (pderiv 1 f) - pderiv 1 (pderiv 0 f) = 0
  exact sub_eq_zero.mpr (pderiv_comm 0 1 f)

example : d₁₂ ℚ (LinearMap.lcomp P P inclusion.toLinearMap' weightedDY) ![tx, ty] = 1 := by
  rw [← inclusion.pullbackTwo_d₁₂, LieRinehartAlgebra.Hom.pullbackTwo_apply]
  change d₁₂ ℚ weightedDY ![dx, dy] = 1
  rw [d₁₂_apply, commute_dx_dy]
  simp [weightedDY, dx, dy]

example : wedge₁₁ (LinearMap.lcomp P P inclusion.toLinearMap' (coordinateForm 0))
    (LinearMap.lcomp P P inclusion.toLinearMap' (coordinateForm 1)) ![tx, ty] = 1 := by
  rw [← inclusion.pullbackTwo_wedge₁₁, LieRinehartAlgebra.Hom.pullbackTwo_apply]
  change wedge₁₁ (coordinateForm 0) (coordinateForm 1) ![dx, dy] = 1
  simp [dx, dy]

example : LinearMap.lcomp P P (inclusion.comp LieRinehartAlgebra.Hom.id).toLinearMap' weightedDY =
    LinearMap.lcomp P P inclusion.toLinearMap' weightedDY := by
  erw [LieRinehartAlgebra.Hom.pullbackOne_comp, LieRinehartAlgebra.Hom.pullbackOne_id,
    LinearMap.comp_id]

section NestedRestriction

open LieRinehartAlgebra.Hom

private def annihilator {A L : Type*} [CommRing A] [LieRing L] [Module A L]
    [LieRingModule L A] [LieRinehartRing A L] (a : A) : LieRinehartSubalgebra A L where
  carrier := {x | ⁅x, a⁆ = 0}
  zero_mem' := zero_lie a
  add_mem' := fun {x y} hx hy ↦ by
    change ⁅x + y, a⁆ = 0
    rw [add_lie, hx, hy, add_zero]
  smul_mem' := fun c x hx ↦ by
    change ⁅c • x, a⁆ = 0
    rw [LieRinehartRing.lie_smul_eq_mul, hx, mul_zero]
  lie_mem' := fun {x y} hx hy ↦ by
    change ⁅⁅x, y⁆, a⁆ = 0
    have h := leibniz_lie x y a
    rw [hx, hy, lie_zero, lie_zero, add_zero] at h
    exact h.symm

private abbrev Q := MvPolynomial (Fin 4) ℚ
private abbrev Der4 := Derivation ℚ Q Q
private abbrev fixW : LieRinehartSubalgebra Q Der4 := annihilator (X 3 : Q)
private abbrev fixZW : LieRinehartSubalgebra Q fixW := annihilator (X 2 : Q)
private abbrev inclZW := fixZW.incl ℚ
private abbrev inclW := fixW.incl ℚ

private def inFixW (i : Fin 4) (h : 3 ≠ i) : fixW := ⟨pderiv i, pderiv_X_of_ne h⟩

private def inFixZW (i : Fin 4) (hW : 3 ≠ i) (hZ : 2 ≠ i) : fixZW :=
  ⟨inFixW i hW, pderiv_X_of_ne hZ⟩

private abbrev ux := inFixZW 0 (by decide) (by decide)
private abbrev uy := inFixZW 1 (by decide) (by decide)

-- Each inclusion misses a coordinate derivation on which the newly fixed variable changes.
example : ¬ Function.Surjective inclW := by
  intro surj
  obtain ⟨u, hu⟩ := surj (pderiv 3)
  have h : (pderiv (3 : Fin 4)) (X 3 : Q) = 0 := by
    rw [← hu]
    exact u.property
  simp at h

example : ¬ Function.Surjective inclZW := by
  intro surj
  obtain ⟨u, hu⟩ := surj (inFixW 2 (by decide))
  have h : ⁅inFixW 2 (by decide), (X 2 : Q)⁆ = 0 := by
    rw [← hu]
    exact u.property
  change (pderiv (2 : Fin 4)) (X 2 : Q) = 0 at h
  simp at h

private abbrev dX : OneCochain Q Der4 := d₀₁ ℚ (X 0 : Q)
private abbrev area : TwoCochain Q Der4 := wedge₁₁ dX (d₀₁ ℚ (X 1 : Q))

private def inclComposite : LieRinehartAlgebra.Hom (AlgHom.id ℚ Q) fixZW Der4 :=
  inclZW.comp inclW

example : LinearMap.lcomp Q Q inclComposite.toLinearMap' dX =
      LinearMap.lcomp Q Q inclZW.toLinearMap' (LinearMap.lcomp Q Q inclW.toLinearMap' dX) ∧
    LinearMap.lcomp Q Q inclComposite.toLinearMap' dX ux = 1 ∧
    LinearMap.lcomp Q Q inclZW.toLinearMap' (LinearMap.lcomp Q Q inclW.toLinearMap' dX) ux = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · erw [inclComposite, pullbackOne_comp, LinearMap.comp_apply]
  · erw [LinearMap.lcomp_apply, d₀₁_apply]
    exact pderiv_X_self 0
  · erw [LinearMap.lcomp_apply, LinearMap.lcomp_apply, d₀₁_apply]
    exact pderiv_X_self 0

private lemma area_on_coordinates : area ![pderiv 0, pderiv 1] = 1 := by
  rw [wedge₁₁_apply, d₀₁_apply, d₀₁_apply, d₀₁_apply, d₀₁_apply]
  change pderiv (0 : Fin 4) (X 0 : Q) * pderiv 1 (X 1 : Q) -
    pderiv 1 (X 0 : Q) * pderiv 0 (X 1 : Q) = 1
  simp

example : inclComposite.pullbackTwo area = inclZW.pullbackTwo (inclW.pullbackTwo area) ∧
    inclComposite.pullbackTwo area ![ux, uy] = 1 ∧
    inclZW.pullbackTwo (inclW.pullbackTwo area) ![ux, uy] = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inclComposite, pullbackTwo_comp, LinearMap.comp_apply]
  · rw [pullbackTwo_apply]
    exact area_on_coordinates
  · rw [pullbackTwo_apply, pullbackTwo_apply]
    exact area_on_coordinates

private abbrev idDer4 : LieRinehartAlgebra.Hom (AlgHom.id ℚ Q) Der4 Der4 :=
  LieRinehartAlgebra.Hom.id

example : idDer4.pullbackTwo area = area ∧
    idDer4.pullbackTwo area ![pderiv 0, pderiv 1] = 1 := by
  rw [pullbackTwo_id, LinearMap.id_apply]
  exact ⟨rfl, area_on_coordinates⟩

end NestedRestriction
