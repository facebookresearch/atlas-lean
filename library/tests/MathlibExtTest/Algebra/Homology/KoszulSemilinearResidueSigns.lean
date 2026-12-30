/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.KoszulComplex.Semilinear
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Residue scalars and a signed semilinear Koszul map

Reduction from ℤ to ZMod 3 and exchange of the two basis vectors define a compatible
semilinear map from the first-coordinate Koszul complex to the second-coordinate
one. The decomposable wedge e₀ ∧ e₁ has image determinant −1, while its mapped
Koszul boundary has first coordinate 1. The scalar map kills 3 and preserves 1.
-/

noncomputable section

open CategoryTheory Matrix

namespace MathlibExtTest.KoszulSemilinearResidueSigns

private abbrev F := ZMod 3
private abbrev M := Fin 2 → ℤ
private abbrev N := Fin 2 → F
private abbrev φ : ℤ →ₐ[ℤ] F := Algebra.ofId ℤ F
private abbrev x : M →ₗ[ℤ] ℤ := LinearMap.proj 0
private abbrev y : N →ₗ[F] F := LinearMap.proj 1

private def swapResidue : M →ₛₗ[φ.toRingHom] N where
  toFun v := ![φ (v 1), φ (v 0)]
  map_add' := by
    intro v w
    funext i
    fin_cases i <;> simp
  map_smul' := by
    intro r v
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, map_mul]

private lemma compatible (v : M) : y (swapResidue v) = φ (x v) := rfl

private abbrev e₀ : M := ![1, 0]
private abbrev e₁ : M := ![0, 1]

private lemma swapResidue_e₀ : swapResidue e₀ = (![0, 1] : N) := by
  funext i
  fin_cases i
  · change φ (0 : ℤ) = (0 : F)
    exact map_zero φ
  · change φ (1 : ℤ) = (1 : F)
    exact map_one φ

private lemma swapResidue_e₁ : swapResidue e₁ = (![1, 0] : N) := by
  funext i
  fin_cases i
  · change φ (1 : ℤ) = (1 : F)
    exact map_one φ
  · change φ (0 : ℤ) = (0 : F)
    exact map_zero φ

private abbrev wedge : ⋀[ℤ]^2 M := exteriorPower.ιMulti ℤ 2 ![e₀, e₁]
private abbrev imageWedge : ⋀[F]^2 N :=
  ((KoszulComplex.semilinearMap ℤ φ x y swapResidue compatible).f 2).hom wedge

private def determinantRead : (⋀[F]^2 N) →ₗ[F] F :=
  exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating (R := F))

private def firstRead : (⋀[F]^1 N) →ₗ[F] F :=
  (LinearMap.proj 0).comp (exteriorPower.oneEquiv F N).toLinearMap

private lemma image_decomposable :
    imageWedge = exteriorPower.ιMulti F 2
      ![swapResidue e₀, swapResidue e₁] := by
  rw [imageWedge, wedge, KoszulComplex.semilinearMap_f_ιMulti]
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma determinant_read : determinantRead imageWedge = (-1 : F) := by
  rw [image_decomposable]
  rw [determinantRead, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det ![swapResidue e₀, swapResidue e₁] = (-1 : F)
  rw [swapResidue_e₀, swapResidue_e₁]
  calc
    _ = (0 : F) * 0 - 1 * 1 := Matrix.det_fin_two_of (0 : F) 1 1 0
    _ = -1 := by simp

private lemma image_nonzero : imageWedge ≠ 0 := by
  intro h
  have hr := determinant_read
  rw [h, map_zero] at hr
  exact (by decide : (0 : F) ≠ -1) hr

private lemma image_not_positive : determinantRead imageWedge ≠ (1 : F) := by
  rw [determinant_read]
  decide

private lemma target_boundary_read :
    firstRead (KoszulComplex.differential F N y 1 imageWedge) = (1 : F) := by
  rw [image_decomposable, swapResidue_e₀, swapResidue_e₁,
    KoszulComplex.differential_apply_ιMulti]
  simp [Fin.sum_univ_two, firstRead, exteriorPower.oneEquiv_ιMulti, y]

private lemma original_boundary_square :
    ((KoszulComplex.semilinearMap ℤ φ x y swapResidue compatible).f 1).hom
        (KoszulComplex.differential ℤ M x 1 wedge) =
      KoszulComplex.differential F N y 1 imageWedge := by
  change
    (((KoszulComplex.semilinearMap ℤ φ x y swapResidue compatible).f 1).hom
      (KoszulComplex.differential ℤ M x 1 wedge) : ⋀[F]^1 N) =
      KoszulComplex.differential F N y 1 imageWedge
  have hImage :
      imageWedge = ExteriorAlgebra.powMapₛₗ 2 φ.toRingHom swapResidue wedge :=
    KoszulComplex.semilinearMap_f_apply ℤ φ x y swapResidue compatible 2 wedge
  rw [KoszulComplex.semilinearMap_f_apply ℤ φ x y swapResidue compatible 1, hImage]
  exact DFunLike.congr_fun
    (KoszulComplex.differential_semilinear φ.toRingHom x y swapResidue compatible 1) wedge

/-- The scalar homomorphism has nonzero kernel and preserves the unit. -/
example : φ (3 : ℤ) = 0 ∧ (3 : ℤ) ≠ 0 ∧ φ (1 : ℤ) = 1 := by
  refine ⟨?_, by norm_num, map_one φ⟩
  calc
    φ (3 : ℤ) = (3 : F) := map_ofNat φ 3
    _ = 0 := ZMod.natCast_self 3

/-- The actual chain-map component sends the decomposable wedge to the wedge of its images. -/
example : imageWedge = exteriorPower.ιMulti F 2
    ![swapResidue e₀, swapResidue e₁] := image_decomposable

/-- The basis exchange contributes a negative sign, detected on a nonzero image. -/
example : determinantRead imageWedge = (-1 : F) ∧
    imageWedge ≠ 0 ∧ determinantRead imageWedge ≠ (1 : F) :=
  ⟨determinant_read, image_nonzero, image_not_positive⟩

/-- The target Koszul boundary of this same wedge has nonzero first coordinate. -/
example : firstRead (KoszulComplex.differential F N y 1 imageWedge) = (1 : F) :=
  target_boundary_read

/-- The original source boundary has the same coordinate after the semilinear chain map. -/
example : firstRead
    (((KoszulComplex.semilinearMap ℤ φ x y swapResidue compatible).f 1).hom
      (KoszulComplex.differential ℤ M x 1 wedge)) = (1 : F) := by
  rw [original_boundary_square]
  exact target_boundary_read

end MathlibExtTest.KoszulSemilinearResidueSigns
