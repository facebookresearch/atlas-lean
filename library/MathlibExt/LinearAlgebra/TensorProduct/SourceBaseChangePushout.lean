/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.LinearAlgebra.TensorProduct.SourceBaseChangeSemilinear
public import Mathlib.RingTheory.IsTensorProduct

/-!
# Source base change through the actual tensor-ring pushout

The stock pushout tensor cancellation is linear for the original whole
source-ring action. Its scalar-extension unit remains literal. This
identifies the source-constructed scalar extension with base change over
the full source ring, without defining its action through a target module.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace TensorProduct
universe r a b c m n
variable (R : Type r) (A : Type a) (B : Type b) (M : Type m)
variable [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
variable [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
variable (C : Type c) [CommRing C] [Algebra R C] [Algebra A C] [Algebra B C]
variable [IsScalarTower R A C] [IsScalarTower R B C] [Algebra.IsPushout R B A C]
variable (N : Type n) [AddCommGroup N] [Module B N]
variable (eRing : C ≃+* (A ⊗[R] B)) (eModule : (B ⊗[R] M) ≃ₗ[B] N)

/-- Stock source tensor cancellation is linear for the actual original full-ring action. -/
def sourceBaseChangePushoutEquiv
    (hleft : eRing.toRingHom.comp (algebraMap A C) = Algebra.TensorProduct.includeLeftRingHom)
    (hright : eRing.toRingHom.comp (algebraMap B C) = Algebra.TensorProduct.includeRight.toRingHom) :
    letI := sourceBaseChangeTargetModule R A B M C N eRing eModule
    (C ⊗[A] M) ≃ₗ[C] N := by
  letI := sourceBaseChangeTargetModule R A B M C N eRing eModule
  let E := Algebra.IsPushout.cancelBaseChange R B A C M
  let α := algebraMap A C
  let β := algebraMap B C
  let γ : M →ₛₗ[α] (C ⊗[A] M) :=
    { toFun := fun m => (1 : C) ⊗ₜ[A] m
      map_add' := fun x y => TensorProduct.tmul_add 1 x y
      map_smul' := fun a m => by
        change (1 : C) ⊗ₜ[A] (a • m) = (algebraMap A C a) • ((1 : C) ⊗ₜ[A] m)
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', _root_.Algebra.smul_def, smul_eq_mul] }
  let ρb : N ≃ₗ[B] (C ⊗[A] M) := eModule.symm.trans E.symm
  let ρ : N →ₛₗ[β] (C ⊗[A] M) :=
    { toFun := ρb
      map_add' := ρb.map_add
      map_smul' := fun b n => by
        rw [ρb.map_smul]
        exact (algebraMap_smul C b (ρb n)).symm }
  have hφ (a : A) (b : B) : eRing.symm (a ⊗ₜ[R] b) = α a * β b := by
    apply eRing.injective
    rw [eRing.apply_symm_apply, map_mul]
    have ha : eRing (algebraMap A C a) = a ⊗ₜ[R] (1 : B) :=
      congrArg (fun f : A →+* (A ⊗[R] B) => f a) hleft
    have hb : eRing (algebraMap B C b) = (1 : A) ⊗ₜ[R] b :=
      congrArg (fun f : B →+* (A ⊗[R] B) => f b) hright
    change a ⊗ₜ[R] b = eRing (algebraMap A C a) * eRing (algebraMap B C b)
    rw [ha, hb, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hunit (m : M) : ρ (eModule ((1 : B) ⊗ₜ[R] m)) = γ m := by
    change E.symm (eModule.symm (eModule (1 ⊗ₜ[R] m))) = (1 : C) ⊗ₜ[A] m
    rw [eModule.symm_apply_apply, Algebra.IsPushout.cancelBaseChange_symm_tmul, map_one]
  let ρc : N →ₗ[C] (C ⊗[A] M) :=
    sourceBaseChangeTargetSemilinear R A B M C N eRing eModule C (C ⊗[A] M)
      α β (RingHom.id C) γ ρ hφ hunit
  have hbij : Function.Bijective ρc := ρb.bijective
  exact (LinearEquiv.ofBijective ρc hbij).symm

/-- The source pushout comparison takes the original full-ring tensor unit to its actual scalar-extension unit. -/
theorem sourceBaseChangePushoutEquiv_one_tmul
    (hleft : eRing.toRingHom.comp (algebraMap A C) = Algebra.TensorProduct.includeLeftRingHom)
    (hright : eRing.toRingHom.comp (algebraMap B C) = Algebra.TensorProduct.includeRight.toRingHom)
    (m : M) :
    letI := sourceBaseChangeTargetModule R A B M C N eRing eModule
    sourceBaseChangePushoutEquiv R A B M C N eRing eModule hleft hright ((1 : C) ⊗ₜ[A] m) =
      eModule ((1 : B) ⊗ₜ[R] m) := by
  let := sourceBaseChangeTargetModule R A B M C N eRing eModule
  apply (sourceBaseChangePushoutEquiv R A B M C N eRing eModule hleft hright).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change (1 : C) ⊗ₜ[A] m =
    (Algebra.IsPushout.cancelBaseChange R B A C M).symm (eModule.symm (eModule (1 ⊗ₜ[R] m)))
  rw [eModule.symm_apply_apply, Algebra.IsPushout.cancelBaseChange_symm_tmul, map_one]

end TensorProduct
