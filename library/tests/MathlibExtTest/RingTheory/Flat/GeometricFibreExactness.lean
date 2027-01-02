/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Flat.GeometricFibreExactness
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Tests for `MathlibExt.RingTheory.Flat.GeometricFibreExactness`. -/

open TensorProduct

namespace GeometricFibreExactnessTest

universe u

/-- An endomorphism of a flat module which is bijective on all geometric fibres is bijective. The
module need not be finitely generated. -/
example {A M : Type u} [CommRing A] [IsNoetherianRing A] [AddCommGroup M] [Module A M]
    [Module.Flat A M] (d : M →ₗ[A] M)
    (h : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra A Ω],
      Function.Bijective (d.lTensor Ω)) : Function.Bijective d := by
  have key := Module.Flat.injective_and_exact_of_isAlgClosed d (0 : M →ₗ[A] PUnit.{u + 1})
    (by simp) fun Ω _ _ _ => ⟨(h Ω).1, by
      rw [LinearMap.lTensor_zero]
      exact fun x => ⟨fun _ => (h Ω).2 x, fun _ => rfl⟩⟩
  exact ⟨key.1, fun x => (key.2 x).1 rfl⟩

/-- Multiplication by two on the integers is injective but not surjective, and it is not injective
on the geometric fibre in characteristic two: all characteristics have to be tested. -/
example : Function.Injective (LinearMap.lsmul ℤ ℤ 2) ∧
    ¬ Function.Surjective (LinearMap.lsmul ℤ ℤ 2) ∧
    ¬ Function.Injective ((LinearMap.lsmul ℤ ℤ 2).lTensor (AlgebraicClosure (ZMod 2))) := by
  refine ⟨fun x y h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa using h
  · obtain ⟨x, hx⟩ := h 1
    simp only [LinearMap.lsmul_apply, smul_eq_mul] at hx
    omega
  · have h2 : (2 : AlgebraicClosure (ZMod 2)) = 0 := by
      have h3 : algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) 2 = 2 := map_ofNat _ 2
      rw [← h3, show (2 : ZMod 2) = 0 from rfl, map_zero]
    have h3 : (1 : AlgebraicClosure (ZMod 2)) ⊗ₜ[ℤ] (1 : ℤ) = 0 := by
      apply h
      rw [LinearMap.lTensor_tmul, map_zero, LinearMap.lsmul_apply, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul']
      have : (2 : ℤ) • (1 : AlgebraicClosure (ZMod 2)) = 0 := by
        rw [zsmul_eq_mul, mul_one]
        exact_mod_cast h2
      rw [this, TensorProduct.zero_tmul]
    have h4 := congrArg (TensorProduct.rid ℤ (AlgebraicClosure (ZMod 2))) h3
    rw [TensorProduct.rid_tmul, one_smul, map_zero] at h4
    exact one_ne_zero h4

end GeometricFibreExactnessTest
