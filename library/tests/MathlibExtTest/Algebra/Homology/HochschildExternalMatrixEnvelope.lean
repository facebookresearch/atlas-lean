/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.EnvelopingCoefficientAction
public import MathlibExt.Algebra.Homology.Hochschild.Matrix.Coefficients
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic

/-!
# A noncommutative external matrix-enveloping action

For the integer Hochschild algebra, matrix coefficients are symmetric and the native
zero-class comparison identifies their degree-zero homology with the original matrices.
The external coefficient ring is the noncommutative two-by-two integer matrix ring.
Its enveloping action is actual left and right multiplication, with a nonzero matrix-unit
readout. Reversing two left coefficient factors changes that readout.
-/

noncomputable section

open CategoryTheory
open ModuleCat.Algebra.Hochschild
open scoped TensorProduct BigOperators

namespace MathlibExtTest.HochschildExternalMatrixEnvelope

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

private def integerUnop : ℤᵐᵒᵖ →+* ℤ where
  toFun := MulOpposite.unop
  map_one' := rfl
  map_mul' x y := mul_comm y.unop x.unop
  map_zero' := rfl
  map_add' x y := rfl

local instance groundRightModule : Module ℤᵐᵒᵖ Mat := Module.compHom Mat integerUnop

local instance (priority := 1100) groundRightSMul : SMul ℤᵐᵒᵖ Mat :=
  groundRightModule.toDistribMulAction.toMulAction.toSMul

private lemma groundRight_smul (z : ℤᵐᵒᵖ) (X : Mat) : z • X = integerUnop z • X := rfl

local instance groundCommute : SMulCommClass ℤ ℤᵐᵒᵖ Mat where
  smul_comm n z X :=
    Eq.trans (congrArg (fun Y : Mat => n • Y) (groundRight_smul z X))
      (Eq.trans (smul_comm n (integerUnop z) X) (groundRight_smul z (n • X)).symm)

local instance groundRightTower : IsScalarTower ℤ ℤᵐᵒᵖ Mat where
  smul_assoc := fun (n : ℤ) (z : ℤᵐᵒᵖ) (X : Mat) => by
    have hunop : integerUnop (n • z) = n * integerUnop z :=
      Eq.trans (map_zsmul integerUnop n z) (Int.zsmul_eq_mul n (integerUnop z))
    have hground : integerUnop (n • z) • X = n • (integerUnop z • X) :=
      Eq.trans (congrArg (fun r : ℤ => r • X) hunop) (mul_zsmul X n (integerUnop z))
    exact Eq.trans (groundRight_smul (n • z) X)
      (Eq.trans hground (congrArg (fun Y : Mat => n • Y) (groundRight_smul z X).symm))

local instance matrixLeftModule : Module Mat Mat := Semiring.toModule
local instance matrixRightModule : Module Matᵐᵒᵖ Mat := Semiring.toOppositeModule

local instance matrixCommute : SMulCommClass Mat Matᵐᵒᵖ Mat where
  smul_comm B C X := by
    change B * (X * C.unop) = (B * X) * C.unop
    exact (mul_assoc B X C.unop).symm

local instance matrixLeftGroundCommute : SMulCommClass Mat ℤ Mat where
  smul_comm B n X := by
    change B * (n • X) = n • (B * X)
    exact Matrix.mul_smul B n X

local instance matrixRightGroundCommute : SMulCommClass Matᵐᵒᵖ ℤ Mat where
  smul_comm C n X := by
    change (n • X) * C.unop = n • (X * C.unop)
    exact Matrix.smul_mul n X C.unop

local instance matrixLeftRightGroundCommute : SMulCommClass Mat ℤᵐᵒᵖ Mat where
  smul_comm B z X :=
    Eq.trans (congrArg (fun Y : Mat => B • Y) (groundRight_smul z X))
      (Eq.trans (Matrix.mul_smul B (integerUnop z) X) (groundRight_smul z (B • X)).symm)

local instance matrixRightRightGroundCommute : SMulCommClass Matᵐᵒᵖ ℤᵐᵒᵖ Mat where
  smul_comm C z X :=
    Eq.trans (congrArg (fun Y : Mat => C • Y) (groundRight_smul z X))
      (Eq.trans (Matrix.smul_mul (integerUnop z) X C.unop) (groundRight_smul z (C • X)).symm)

local instance matrixLeftTower : IsScalarTower ℤ Mat Mat where
  smul_assoc n B X := by
    change (n • B) * X = n • (B * X)
    exact Matrix.smul_mul n B X

local instance matrixRightTower : IsScalarTower ℤ Matᵐᵒᵖ Mat where
  smul_assoc n C X := by
    change X * (n • C.unop) = n • (X * C.unop)
    exact Matrix.mul_smul X n C.unop

private lemma symmetric (n : ℤ) (X : Mat) : n • X = MulOpposite.op n • X :=
  (groundRight_smul (MulOpposite.op n) X).symm

private abbrev H₀ := homology ℤ ℤ Mat 0
private def readout : H₀ ≃ₗ[ℤ] Mat := homologyZeroSymmetricEquiv ℤ ℤ Mat symmetric
private def matrixClass (X : Mat) : H₀ := zeroClassMap ℤ ℤ Mat X

private lemma readout_class (X : Mat) : readout (matrixClass X) = X :=
  homologyZeroSymmetricEquiv_zeroClassMap ℤ ℤ Mat symmetric X

local instance leftHomologyModule : Module Mat H₀ :=
  leftCoefficientHomologyModule (k := ℤ) (A := ℤ) (M := Mat) (S := Mat) 0

local instance rightHomologyModule : Module Matᵐᵒᵖ H₀ :=
  rightCoefficientHomologyModule (k := ℤ) (A := ℤ) (M := Mat) (S := Mat) 0

local instance envelopingHomologyModule : Module (Mat ⊗[ℤ] Matᵐᵒᵖ) H₀ :=
  envelopingCoefficientHomologyModule (k := ℤ) (A := ℤ) (M := Mat) (S := Mat) 0

private lemma left_class (B X : Mat) : B • matrixClass X = matrixClass (B * X) := by
  have h := coefficientHomologyModule_zeroClassMap
    (Algebra.lsmul ℤ ℤ Mat : Mat →ₐ[ℤ] Module.End ℤ Mat).toRingHom
    (coefficientLeftRepresentation_left (k := ℤ) (A := ℤ) (M := Mat) (S := Mat))
    (coefficientLeftRepresentation_right (k := ℤ) (A := ℤ) (M := Mat) (S := Mat)) B X
  exact h

private lemma envelope_class (B C X : Mat) :
    (B ⊗ₜ[ℤ] MulOpposite.op C) • matrixClass X = matrixClass (B * X * C) := by
  have h := envelopingCoefficientHomology_zeroClassMap
    (k := ℤ) (A := ℤ) (M := Mat) (S := Mat) B (MulOpposite.op C) X
  have hmul : B • (MulOpposite.op C • X) = B * X * C := by
    change B * (X * C) = B * X * C
    exact (mul_assoc B X C).symm
  exact Eq.trans h (congrArg (fun Y : Mat => matrixClass Y) hmul)

private abbrev E₁₁ : Mat := Matrix.single 0 0 1
private abbrev E₁₂ : Mat := Matrix.single 0 1 1
private abbrev E₂₁ : Mat := Matrix.single 1 0 1
private abbrev E₂₂ : Mat := Matrix.single 1 1 1

private lemma unit_product_readout :
    readout ((E₁₂ ⊗ₜ[ℤ] MulOpposite.op E₂₁) • matrixClass E₂₂) = E₁₁ := by
  rw [envelope_class, readout_class]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [E₁₁, E₁₂, E₂₁, E₂₂, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]

/-- An actual enveloping tensor acts nontrivially on the original matrix homology class. -/
example : ((E₁₂ ⊗ₜ[ℤ] MulOpposite.op E₂₁) • matrixClass E₂₂) ≠ 0 := by
  intro h
  have hr := unit_product_readout
  rw [h, map_zero] at hr
  have h₀₀ := congrArg (fun X : Mat => X 0 0) hr
  norm_num [E₁₁, Matrix.single] at h₀₀

/-- Reversing two noncommutative external factors changes the original coefficient readout. -/
example : readout (E₁₂ • (E₂₁ • matrixClass E₁₁)) = E₁₁ ∧
    readout (E₂₁ • (E₁₂ • matrixClass E₁₁)) = 0 := by
  constructor
  · rw [left_class, left_class, readout_class]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E₁₁, E₁₂, E₂₁, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]
  · rw [left_class, left_class, readout_class]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E₁₁, E₁₂, E₂₁, Matrix.mul_apply, Matrix.single, Fin.sum_univ_two]

end MathlibExtTest.HochschildExternalMatrixEnvelope
