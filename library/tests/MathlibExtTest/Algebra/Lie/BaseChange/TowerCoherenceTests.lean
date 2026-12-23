/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua, Codex
-/

module

import MathlibExt.Algebra.Lie.BaseChange.Tower
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic

/-!
# Scalar tower tests for Lie algebras

The tower Z → Z/18 → Z/9 → Z/3 gives distinct coefficient actions. These tests
use ordered integral matrix units, a negative scalar, and a sign equivalence.
-/

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.ScalarTowerCoherence

private abbrev S := ZMod 18
private abbrev T := ZMod 9
private abbrev U := ZMod 3

private def reduceST : S →+* T := ZMod.castHom (by decide : 9 ∣ 18) T
private def reduceSU : S →+* U := ZMod.castHom (by decide : 3 ∣ 18) U
private def reduceTU : T →+* U := ZMod.castHom (by decide : 3 ∣ 9) U

private instance : Algebra S T := reduceST.toAlgebra
private instance : Algebra S U := reduceSU.toAlgebra
private instance : Algebra T U := reduceTU.toAlgebra

private instance : IsScalarTower ℤ S T :=
  IsScalarTower.of_algebraMap_eq (fun z => by
    change (z : T) = reduceST (z : S)
    exact (map_intCast reduceST z).symm)

private instance : IsScalarTower ℤ S U :=
  IsScalarTower.of_algebraMap_eq (fun z => by
    change (z : U) = reduceSU (z : S)
    exact (map_intCast reduceSU z).symm)

private instance : IsScalarTower ℤ T U :=
  IsScalarTower.of_algebraMap_eq (fun z => by
    change (z : U) = reduceTU (z : T)
    exact (map_intCast reduceTU z).symm)

private instance : IsScalarTower S T U :=
  IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)

private theorem coeffTwo : (5 : S) • (4 : T) = (2 : T) := by decide

private theorem coeffThreefold : ((7 : S) • (5 : T)) • (2 : U) = (1 : U) := by decide

/-! ## Ordered matrix brackets after scalar cancellation -/

section Lie

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev M := Matrix (Fin 2) (Fin 2) ℤ
private def e01 : M := Matrix.single 0 1 1
private def e10 : M := Matrix.single 1 0 1
private def diagonalDifference : M := Matrix.single 0 0 1 - Matrix.single 1 1 1

private theorem matrixBracket : ⁅e01, e10⁆ = diagonalDifference := by
  decide

/-- The two stages multiply the coefficients through the quotient Z/18 → Z/9. -/
example :
    LieEquiv.cancelBaseChange ℤ S T M ((4 : T) ⊗ₜ[S] ((5 : S) ⊗ₜ[ℤ] e01)) =
      (2 : T) ⊗ₜ[ℤ] e01 := by
  rw [LieEquiv.cancelBaseChange_tmul, coeffTwo]

/-- Inverse cancellation inserts the unit in Z/18 and retains the coefficient in Z/9. -/
example :
    (LieEquiv.cancelBaseChange ℤ S T M).symm ((2 : T) ⊗ₜ[ℤ] e10) =
      (2 : T) ⊗ₜ[S] ((1 : S) ⊗ₜ[ℤ] e10) :=
  LieEquiv.cancelBaseChange_symm_tmul ℤ S T M 2 e10

/-- The ordered commutator gives the diagonal difference with coefficient seven. -/
example :
    LieEquiv.cancelBaseChange ℤ S T M
        ⁅(4 : T) ⊗ₜ[S] ((5 : S) ⊗ₜ[ℤ] e01), (2 : T) ⊗ₜ[S] ((4 : S) ⊗ₜ[ℤ] e10)⁆ =
      (7 : T) ⊗ₜ[ℤ] diagonalDifference := by
  rw [LieEquiv.map_lie, LieEquiv.cancelBaseChange_tmul, LieEquiv.cancelBaseChange_tmul,
    LieAlgebra.ExtendScalars.bracket_tmul, matrixBracket]
  have h : ((5 : S) • (4 : T)) * ((4 : S) • (2 : T)) = (7 : T) := by decide
  rw [h]

/-- The cancellation of three successive Lie extensions keeps the nonidentity coefficient. -/
example :
    LieEquiv.cancelBaseChange ℤ T U M
        (LieHom.baseChange T U (LieEquiv.cancelBaseChange ℤ S T M).toLieHom
          ((2 : U) ⊗ₜ[T] ((5 : T) ⊗ₜ[S] ((7 : S) ⊗ₜ[ℤ] e10)))) =
      (1 : U) ⊗ₜ[ℤ] e10 := by
  simp only [LieHom.baseChange_tmul, LieEquiv.coe_coe, LieEquiv.cancelBaseChange_tmul,
    coeffThreefold]

/-- The direct linear lift after cancellation gives the signed coefficient eight. -/
example :
    ((Algebra.linearMap ℤ T).liftBaseChange T)
        (TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ S T T ℤ
          ((4 : T) ⊗ₜ[S] ((5 : S) ⊗ₜ[ℤ] (-5 : ℤ)))) =
      (8 : T) := by
  rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, coeffTwo,
    LinearMap.liftBaseChange_tmul]
  change (2 : T) * ((-5 : ℤ) : T) = (8 : T)
  decide

/-- The general Lie lift coherence evaluates on a negative integer. -/
example (f : ℤ →ₗ⁅ℤ⁆ T) :
    LieHom.liftBaseChange ℤ T f
        (LieEquiv.cancelBaseChange ℤ S T ℤ ((4 : T) ⊗ₜ[S] ((5 : S) ⊗ₜ[ℤ] (-5 : ℤ)))) =
      LieHom.liftBaseChange S T (LieHom.liftBaseChange ℤ S f)
        ((4 : T) ⊗ₜ[S] ((5 : S) ⊗ₜ[ℤ] (-5 : ℤ))) := by
  have h := DFunLike.congr_fun (LieHom.liftBaseChange_cancelBaseChange ℤ S T f)
    ((4 : T) ⊗ₜ[S] ((5 : S) ⊗ₜ[ℤ] (-5 : ℤ)))
  simpa only [LieHom.comp_apply, LieEquiv.coe_coe] using h


private def quotientLie : ℤ →ₗ⁅ℤ⁆ T := (Algebra.ofId ℤ T).toLieHom

/-- Iterated Lie extension gives the concrete value eight on the signed input. -/
example :
    LieHom.liftBaseChange S T (LieHom.liftBaseChange ℤ S quotientLie)
        ((4 : T) ⊗ₜ[S] ((5 : S) ⊗ₜ[ℤ] (-5 : ℤ))) =
      (8 : T) := by
  calc
    _ = (4 : T) • ((5 : S) • quotientLie (-5)) := by
      simp only [LieHom.liftBaseChange_tmul]
    _ = (8 : T) := by
      change (4 : T) * (reduceST (5 : S) * ((-5 : ℤ) : T)) = (8 : T)
      decide

/-- The commutator used by the tower test is nonzero over the original scalar ring. -/
example : ⁅e01, e10⁆ ≠ (0 : M) := by
  rw [matrixBracket]
  decide


private def signEquiv : ℤ ≃ₗ⁅ℤ⁆ ℤ :=
  { (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ) with
    map_lie' := by
      intro x y
      simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
      change (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ) 0 = 0
      exact map_zero (LinearEquiv.neg ℤ : ℤ ≃ₗ[ℤ] ℤ) }

/-- An actual nonidentity Lie equivalence changes the sign after two scalar extensions. -/
example :
    LieEquiv.cancelBaseChange ℤ S T ℤ
        (LieEquiv.baseChange S T (LieEquiv.baseChange ℤ S signEquiv)
          ((4 : T) ⊗ₜ[S] ((5 : S) ⊗ₜ[ℤ] (3 : ℤ)))) =
      (2 : T) ⊗ₜ[ℤ] (-3 : ℤ) := by
  simp only [LieEquiv.baseChange_tmul, LieEquiv.cancelBaseChange_tmul, coeffTwo] <;> rfl

end Lie

end MathlibExtTest.ScalarTowerCoherence
