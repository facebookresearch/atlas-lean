/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua, Avocado
-/
module

public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Tensor powers and leading-unit tensors

For a module M over a commutative semiring R, the canonical linear equivalence from its first
tensor power to R⊗M sends the pure tensor indexed by x:Fin(1)→M to 1⊗x(0). It is natural in
linear coefficient maps. Its inverse sends r⊗m to the one-factor pure tensor with value r•m.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped TensorProduct

universe u v w

namespace TensorPower

variable {R : Type u} [CommSemiring R]

/-- For a commutative semiring `R` and an `R`-module `M`, the canonical `R`-linear equivalence
`TensorPower R 1 M ≃ₗ[R] R ⊗[R] M` sends `PiTensorProduct.tprod R x` to `1 ⊗ₜ[R] x 0`. -/
def leadingUnitEquiv (M : Type v) [AddCommMonoid M] [Module R M] :
    TensorPower R 1 M ≃ₗ[R] R ⊗[R] M :=
  (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => M) 0) ≪≫ₗ
    (TensorProduct.lid R M).symm

@[simp]
theorem leadingUnitEquiv_tprod (M : Type v) [AddCommMonoid M] [Module R M]
    (x : Fin 1 → M) :
    leadingUnitEquiv (R := R) M (PiTensorProduct.tprod R x) =
      (1 : R) ⊗ₜ[R] x 0 := by
  simp [leadingUnitEquiv]

/-- For an `R`-linear map `f : M →ₗ[R] N`, the first-power comparison satisfies
`e_N ∘ (⨂ f) = (id_R ⊗ f) ∘ e_M`, where `e_M` and `e_N` are the leading-unit equivalences. -/
theorem leadingUnitEquiv_naturality
    {M : Type v} {N : Type w} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) :
    (leadingUnitEquiv (R := R) N).toLinearMap.comp
        (PiTensorProduct.map (fun _ : Fin 1 => f)) =
      (TensorProduct.map (LinearMap.id : R →ₗ[R] R) f).comp
        (leadingUnitEquiv (R := R) M).toLinearMap := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    PiTensorProduct.map_tprod]
  change leadingUnitEquiv (R := R) N (PiTensorProduct.tprod R (fun i => f (x i))) =
    TensorProduct.map (LinearMap.id : R →ₗ[R] R) f
      (leadingUnitEquiv (R := R) M (PiTensorProduct.tprod R x))
  calc
    _ = (1 : R) ⊗ₜ[R] f (x 0) := leadingUnitEquiv_tprod N (fun i => f (x i))
    _ = TensorProduct.map (LinearMap.id : R →ₗ[R] R) f ((1 : R) ⊗ₜ[R] x 0) := by
      rw [TensorProduct.map_tmul, LinearMap.id_apply]
    _ = _ := congrArg (TensorProduct.map (LinearMap.id : R →ₗ[R] R) f)
      (leadingUnitEquiv_tprod M x).symm
end TensorPower
