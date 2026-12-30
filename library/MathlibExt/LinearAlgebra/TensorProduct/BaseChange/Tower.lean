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

public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Coherence of tensor cancellation along scalar towers

The native linear equivalence for scalar-tower cancellation compares two successive
extensions with direct extension. For a compatible tower R → S → T → U, the two
ways to cancel two intermediate rings give the same U-linear map. The coefficient
on a threefold pure tensor is the scalar action s • (t • u).

The universal linear lift also respects cancellation. Lifting an R-linear map
first to S and then to T agrees with cancelling and lifting directly to T.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace TensorProduct.AlgebraTensorModule

universe u v w z m

variable (R : Type u) [CommSemiring R] (S : Type v) [CommSemiring S]
  (T : Type w) [CommSemiring T] (U : Type z) [CommSemiring U]
  [Algebra R S] [Algebra R T] [Algebra R U] [Algebra S T] [Algebra S U] [Algebra T U]
  [IsScalarTower R S T] [IsScalarTower R S U] [IsScalarTower R T U] [IsScalarTower S T U]
  (M : Type m) [AddCommMonoid M] [Module R M]

/-- Coherence of the two cancellation maps for three successive scalar extensions.

For compatible commutative semiring algebras R → S → T → U and an R-module M, cancelling S before
T agrees with cancelling T before S on U ⊗[T] (T ⊗[S] (S ⊗[R] M)). Cancelling S first at T uses
the U-scalar extension of that T-linear map. On a pure tensor u ⊗ (t ⊗ (s ⊗ x)), the equality
is governed by (s • t) • u = s • (t • u). -/
theorem cancelBaseChange_assoc :
    (cancelBaseChange R T U U M).toLinearMap.comp
        ((cancelBaseChange R S T T M).toLinearMap.baseChange U) =
      (cancelBaseChange R S U U M).toLinearMap.comp
        (cancelBaseChange S T U U (S ⊗[R] M)).toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro u q
  induction q using TensorProduct.inductionOn with
  | tmul t y =>
      induction y using TensorProduct.inductionOn with
      | tmul s x =>
          simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap,
            cancelBaseChange_tmul, smul_assoc]
      | add y z hy hz =>
          simp only [TensorProduct.tmul_add, map_add, hy, hz]
  | add q p hq hp =>
      simp only [TensorProduct.tmul_add, map_add, hq, hp]

end TensorProduct.AlgebraTensorModule

namespace LinearMap

universe u v w m n

variable (R : Type u) [CommSemiring R] (S : Type v) [CommSemiring S]
  (T : Type w) [CommSemiring T] [Algebra R S] [Algebra R T] [Algebra S T]
  [IsScalarTower R S T]
  {M : Type m} [AddCommMonoid M] [Module R M]
  {N : Type n} [AddCommMonoid N] [Module R N] [Module S N] [Module T N]
  [IsScalarTower R S N] [IsScalarTower R T N] [IsScalarTower S T N]

/-- Direct linear extension agrees with the iterated lift after tensor cancellation.

Let R → S → T be a compatible tower of commutative semirings, let M be an R-module, and
let the actions of R, S and T on N satisfy the scalar tower laws. For f : M →ₗ[R] N,
lifting f directly to T and composing with cancellation agrees with lifting f first to S
and then to T. Both maps take t ⊗ (s ⊗ x) to t • (s • f x). -/
theorem liftBaseChange_cancelBaseChange (f : M →ₗ[R] N) :
    (f.liftBaseChange T).comp
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T M).toLinearMap =
      (f.liftBaseChange S).liftBaseChange T := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro t w
  induction w using TensorProduct.inductionOn with
  | tmul s x =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearMap.liftBaseChange_tmul]
      rw [Algebra.smul_def, mul_comm, mul_smul, IsScalarTower.algebraMap_smul T s]
  | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add, hx, hy]

end LinearMap
