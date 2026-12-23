/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Successive scalar extension of associative algebras

The native linear tensor-tower comparison preserves the unit and multiplication
of scalar-extended algebras with an associative semiring right factor.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace Algebra.TensorProduct

universe u v w z

variable (R : Type u) [CommSemiring R] (S : Type v) [CommSemiring S]
  (T : Type w) [CommSemiring T] [Algebra R S] [Algebra S T] [Algebra R T]
  [IsScalarTower R S T] (A : Type z) [Semiring A] [Algebra R A]

/-- Successive scalar extension of an associative algebra agrees with direct scalar extension. -/
def cancelBaseChangeSemiring : T ⊗[S] (S ⊗[R] A) ≃ₐ[T] T ⊗[R] A :=
  (AlgEquiv.ofLinearEquiv
    (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T A).symm
    (by simp only [Algebra.TensorProduct.one_def,
      _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul])
    (LinearMap.map_mul_of_map_mul_tmul
      (f := (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T A).symm.toLinearMap)
      (fun t t' a a' => by
        simp only [LinearEquiv.coe_toLinearMap,
          _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]))).symm

/-- The coefficient of the inner scalar extension acts on the outer coefficient. -/
@[simp]
theorem cancelBaseChangeSemiring_tmul (t : T) (s : S) (a : A) :
    cancelBaseChangeSemiring R S T A (t ⊗ₜ[S] (s ⊗ₜ[R] a)) = (s • t) ⊗ₜ[R] a := by
  change _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T A
    (t ⊗ₜ[S] (s ⊗ₜ[R] a)) = _
  exact _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul R S T t a s

/-- The inverse comparison inserts the intermediate scalar unit. -/
@[simp]
theorem cancelBaseChangeSemiring_symm_tmul (t : T) (a : A) :
    (cancelBaseChangeSemiring R S T A).symm (t ⊗ₜ[R] a) = t ⊗ₜ[S] ((1 : S) ⊗ₜ[R] a) := by
  change (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T A).symm (t ⊗ₜ[R] a) = _
  exact _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul R S T t a

end Algebra.TensorProduct
