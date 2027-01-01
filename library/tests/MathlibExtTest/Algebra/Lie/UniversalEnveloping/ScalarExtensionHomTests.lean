/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Lie.UniversalEnveloping.ScalarExtensionHom
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.ZMod.Basic

/-!
# Ordered matrix products under successive enveloping scalar extension

The tower `ℤ → ZMod 12 → ZMod 6` acts on the enveloping algebra of the Lie algebra
of two-by-two matrices over `ZMod 6`. After the tower comparison and the
enveloping lift, the two orders of the off-diagonal generators have entries
four and zero in the same matrix coordinate.
-/

noncomputable section

open scoped TensorProduct

namespace MathlibExtTest.UniversalEnvelopingScalarExtensionHom

open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev S := ZMod 12
private abbrev T := ZMod 6

private def quotient : S →+* T := ZMod.castHom (by decide : 6 ∣ 12) T

private instance : Algebra S T := quotient.toAlgebra

private instance : IsScalarTower ℤ S T :=
  IsScalarTower.of_algebraMap_eq (fun z => by
    change (z : T) = quotient (z : S)
    exact (map_intCast quotient z).symm)

private abbrev M := Matrix (Fin 2) (Fin 2) T
private abbrev U := UniversalEnvelopingAlgebra ℤ M
private instance : Module ℤ U := Algebra.toModule

private abbrev Iterated := T ⊗[S] (S ⊗[ℤ] U)
private abbrev Direct := T ⊗[ℤ] U

private abbrev comparison : Iterated ≃ₐ[T] Direct :=
  Algebra.TensorProduct.cancelBaseChangeSemiring ℤ S T U

private abbrev iterated : Iterated →ₐ[T] M :=
  AlgHom.liftEquiv S T (S ⊗[ℤ] U) M
    (baseChangeAlgHomEquiv ℤ S M M (LieHom.id : M →ₗ⁅ℤ⁆ M))

private abbrev direct : Direct →ₐ[T] M :=
  baseChangeAlgHomEquiv ℤ T M M (LieHom.id : M →ₗ⁅ℤ⁆ M)

private lemma iterated_eq_direct (x : Iterated) : iterated x = direct (comparison x) := by
  have h : iterated.comp comparison.symm.toAlgHom = direct :=
    baseChangeAlgHomEquiv_tower ℤ S M M T (LieHom.id : M →ₗ⁅ℤ⁆ M)
  have hx := AlgHom.congr_fun h (comparison x)
  simpa only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply] using hx

private def matrix01 : M := Matrix.single 0 1 1
private def matrix10 : M := Matrix.single 1 0 1

private def orderedWord (a b : M) : Iterated :=
  (2 : T) ⊗ₜ[S] ((5 : S) ⊗ₜ[ℤ] (ι ℤ a * ι ℤ b))

private lemma iterated_orderedWord (a b : M) :
    iterated (orderedWord a b) = (4 : T) • (a * b) := by
  have hscalar : (5 : S) • (2 : T) = (4 : T) := by
    change quotient (5 : S) * (2 : T) = 4
    have hq : quotient (5 : S) = (5 : T) := map_natCast quotient 5
    exact (congrArg (fun t : T => t * (2 : T)) hq).trans (by decide)
  have hchart : comparison (orderedWord a b) =
      ((4 : T) ⊗ₜ[ℤ] ι ℤ a) * ((1 : T) ⊗ₜ[ℤ] ι ℤ b) := by
    simp only [comparison, orderedWord, Algebra.TensorProduct.cancelBaseChangeSemiring_tmul,
      hscalar, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  rw [iterated_eq_direct, hchart, map_mul]
  simp only [direct, baseChangeAlgHomEquiv_tmul_ι, LieHom.id_apply, one_smul, Matrix.smul_mul]

example :
    iterated (orderedWord matrix01 matrix10) 0 0 = 4 ∧
      iterated (orderedWord matrix10 matrix01) 0 0 = 0 := by
  constructor
  · simp only [iterated_orderedWord, matrix01, matrix10, Matrix.single_mul_single_same, mul_one,
      Matrix.smul_apply, Matrix.single_apply_same, smul_eq_mul]
  · have hcell : Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : T) 0 0 = 0 :=
      Matrix.single_apply_of_row_ne (by decide : (1 : Fin 2) ≠ 0) 1 0 1
    simp only [iterated_orderedWord, matrix01, matrix10, Matrix.single_mul_single_same, mul_one,
      Matrix.smul_apply, hcell, smul_zero]

end MathlibExtTest.UniversalEnvelopingScalarExtensionHom
