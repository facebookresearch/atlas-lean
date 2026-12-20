/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Convolution inverse of a coalgebra map into a Hopf algebra

For a coalgebra map `γ : C → A` into a Hopf algebra, `S ∘ γ` is a two-sided convolution inverse of `γ`,
where `S` is the antipode.

## Main declarations

* `HopfAlgebra.convMul_antipode_comp_coalgHom`
-/

@[expose] public section

open HopfAlgebra Coalgebra LinearMap WithConv

namespace HopfAlgebra

/-- For a coalgebra map `γ` into a Hopf algebra, `γ * (S ∘ γ) = 1` and `(S ∘ γ) * γ = 1` in the
convolution algebra. -/
theorem convMul_antipode_comp_coalgHom {R A C : Type*} [CommSemiring R] [Semiring A]
    [HopfAlgebra R A]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (γ : C →ₗc[R] A) :
    toConv (γ.toLinearMap) * toConv ((antipode R).comp γ.toLinearMap) = 1 ∧
    toConv ((antipode R).comp γ.toLinearMap) * toConv (γ.toLinearMap) = 1 := by
  constructor
  · have hopf : (toConv (LinearMap.id (R := R) (M := A)) *
        toConv ((antipode R : A →ₗ[R] A)) : WithConv (A →ₗ[R] A)) = 1 := by
      ext a
      simp only [convMul_apply, convOne_apply]
      exact mul_antipode_lTensor_comul_apply a
    have h := LinearMap.convMul_comp_coalgHom_distrib
      (toConv (LinearMap.id (R := R) (M := A)) : WithConv (A →ₗ[R] A))
      (toConv ((antipode R : A →ₗ[R] A)) : WithConv (A →ₗ[R] A))
      γ
    rw [hopf, LinearMap.id_comp] at h
    have lhs_eq : (1 : WithConv (A →ₗ[R] A)).ofConv.comp (γ : C →ₗc[R] A).toLinearMap =
                  (1 : WithConv (C →ₗ[R] A)).ofConv := by
      ext c
      simp only [comp_apply, convOne_apply]
      congr 1
      exact CoalgHomClass.counit_comp_apply γ c
    rw [lhs_eq] at h
    exact (ofConv_injective h).symm
  · have hopf : (toConv ((antipode R : A →ₗ[R] A)) *
        toConv (LinearMap.id (R := R) (M := A)) : WithConv (A →ₗ[R] A)) = 1 := by
      ext a
      simp only [convMul_apply, convOne_apply]
      exact mul_antipode_rTensor_comul_apply a
    have h := LinearMap.convMul_comp_coalgHom_distrib
      (toConv ((antipode R : A →ₗ[R] A)) : WithConv (A →ₗ[R] A))
      (toConv (LinearMap.id (R := R) (M := A)) : WithConv (A →ₗ[R] A))
      γ
    rw [hopf, LinearMap.id_comp] at h
    have lhs_eq : (1 : WithConv (A →ₗ[R] A)).ofConv.comp (γ : C →ₗc[R] A).toLinearMap =
                  (1 : WithConv (C →ₗ[R] A)).ofConv := by
      ext c
      simp only [comp_apply, convOne_apply]
      congr 1
      exact CoalgHomClass.counit_comp_apply γ c
    rw [lhs_eq] at h
    exact (ofConv_injective h).symm

end HopfAlgebra
