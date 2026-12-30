/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Module.TransferInstance

/-!
# The source tensor-ring action on an actual scalar extension

An original module over A, after extension from R to B, carries the
source-earned A ⊗[R] B action. The construction uses the original two
coefficient actions and tensor symmetry. Its B restriction remains the
original scalar-extension action, and both tensor coordinates are literal.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace TensorProduct
universe r a b m
variable (R : Type r) (A : Type a) (B : Type b) (M : Type m)
variable [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
variable [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]

/-- The original A action on the unchanged B scalar-extension carrier. -/
@[instance_reducible]
def sourceRightModule : Module A (B ⊗[R] M) :=
  (TensorProduct.comm R B M).toAddEquiv.module A

/-- The source action retains its literal original right tensor coordinate. -/
theorem sourceRightModule_smul_tmul (a : A) (b : B) (m : M) :
    letI := sourceRightModule R A B M
    a • (b ⊗ₜ[R] m) = b ⊗ₜ[R] (a • m) := by
  let := sourceRightModule R A B M
  change (TensorProduct.comm R B M).symm
    (a • (TensorProduct.comm R B M) (b ⊗ₜ[R] m)) = _
  simp only [TensorProduct.comm_tmul, TensorProduct.smul_tmul', TensorProduct.comm_symm]

/-- The original R action and source A action have the original scalar tower. -/
theorem sourceRightModule_isScalarTower :
    letI := sourceRightModule R A B M
    IsScalarTower R A (B ⊗[R] M) :=
  LinearEquiv.isScalarTower A (TensorProduct.comm R B M)

/-- The source A action commutes with the original B scalar-extension action. -/
theorem sourceRightModule_smulCommClass :
    letI := sourceRightModule R A B M
    SMulCommClass A B (B ⊗[R] M) := by
  let := sourceRightModule R A B M
  constructor
  intro a b t
  induction t with
  | tmul b' m =>
    simp only [TensorProduct.smul_tmul', sourceRightModule_smul_tmul]
  | add x y hx hy => simp only [smul_add, hx, hy]

/-- The source-earned tensor-ring action on the same scalar-extension carrier. -/
@[instance_reducible]
def sourceBaseChangeModule : Module (A ⊗[R] B) (B ⊗[R] M) := by
  letI := sourceRightModule R A B M
  letI := sourceRightModule_isScalarTower R A B M
  letI := sourceRightModule_smulCommClass R A B M
  exact TensorProduct.Algebra.module

/-- Both original source coordinates act literally on a scalar-extension tensor. -/
theorem sourceBaseChangeModule_smul_tmul (a : A) (b b' : B) (m : M) :
    letI := sourceBaseChangeModule R A B M
    (a ⊗ₜ[R] b) • (b' ⊗ₜ[R] m) = (b * b') ⊗ₜ[R] (a • m) := by
  let := sourceRightModule R A B M
  let := sourceRightModule_isScalarTower R A B M
  let := sourceRightModule_smulCommClass R A B M
  let := sourceBaseChangeModule R A B M
  change a • (b • (b' ⊗ₜ[R] m)) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, sourceRightModule_smul_tmul]

/-- Restriction along the original right coordinate is exactly the original B action. -/
theorem sourceBaseChangeModule_right (b : B) (t : B ⊗[R] M) :
    letI := sourceBaseChangeModule R A B M
    (1 ⊗ₜ[R] b : A ⊗[R] B) • t = b • t := by
  let := sourceRightModule R A B M
  let := sourceRightModule_isScalarTower R A B M
  let := sourceRightModule_smulCommClass R A B M
  let := sourceBaseChangeModule R A B M
  change (1 : A) • (b • t) = _
  exact one_smul A (b • t)

section OriginalTarget
universe c n
variable (C : Type c) [CommRing C] (N : Type n) [AddCommGroup N] [Module B N]
variable (eRing : C ≃+* (A ⊗[R] B)) (eModule : (B ⊗[R] M) ≃ₗ[B] N)

/-- The actual source maps give the same original target carrier its full-ring action. -/
@[instance_reducible]
def sourceBaseChangeTargetModule : Module C N := by
  letI := sourceBaseChangeModule R A B M
  letI : Module C (B ⊗[R] M) := Module.compHom (B ⊗[R] M) eRing.toRingHom
  exact eModule.symm.toAddEquiv.module C

/-- Full-ring multiplication is the literal original source-equivalence multiplication. -/
theorem sourceBaseChangeTargetModule_smul (c : C) (n : N) :
    letI := sourceBaseChangeModule R A B M
    letI := sourceBaseChangeTargetModule R A B M C N eRing eModule
    c • n = eModule (eRing c • eModule.symm n) := rfl

/-- Restriction along the actual target coordinate keeps the original target action. -/
theorem sourceBaseChangeTargetModule_targetScalar
    (σ : B →+* C)
    (hσ : eRing.toRingHom.comp σ = Algebra.TensorProduct.includeRight.toRingHom)
    (b : B) (n : N) :
    letI := sourceBaseChangeTargetModule R A B M C N eRing eModule
    σ b • n = b • n := by
  let := sourceBaseChangeModule R A B M
  let := sourceBaseChangeTargetModule R A B M C N eRing eModule
  rw [sourceBaseChangeTargetModule_smul]
  have hs : eRing (σ b) = (1 ⊗ₜ[R] b : A ⊗[R] B) := congrArg (fun f : B →+* (A ⊗[R] B) => f b) hσ
  rw [hs, sourceBaseChangeModule_right, eModule.map_smul, eModule.apply_symm_apply]

/-- The literal source-section coordinate acts on the original scalar-extension unit. -/
theorem sourceBaseChangeTargetModule_sourceUnit
    (τ : A →+* C)
    (hτ : eRing.toRingHom.comp τ = Algebra.TensorProduct.includeLeftRingHom)
    (a : A) (m : M) :
    letI := sourceBaseChangeTargetModule R A B M C N eRing eModule
    τ a • eModule (1 ⊗ₜ[R] m) = eModule (1 ⊗ₜ[R] (a • m)) := by
  let := sourceBaseChangeModule R A B M
  let := sourceBaseChangeTargetModule R A B M C N eRing eModule
  rw [sourceBaseChangeTargetModule_smul, eModule.symm_apply_apply]
  have ht : eRing (τ a) = (a ⊗ₜ[R] 1 : A ⊗[R] B) := congrArg (fun f : A →+* (A ⊗[R] B) => f a) hτ
  rw [ht, sourceBaseChangeModule_smul_tmul, mul_one]

/-- The actual source map is linear for the full source ring with its constructed action. -/
def sourceBaseChangeTargetEquiv :
    letI := sourceBaseChangeModule R A B M
    letI : Module C (B ⊗[R] M) := Module.compHom (B ⊗[R] M) eRing.toRingHom
    letI := sourceBaseChangeTargetModule R A B M C N eRing eModule
    (B ⊗[R] M) ≃ₗ[C] N := by
  letI := sourceBaseChangeModule R A B M
  letI : Module C (B ⊗[R] M) := Module.compHom (B ⊗[R] M) eRing.toRingHom
  letI := sourceBaseChangeTargetModule R A B M C N eRing eModule
  exact (eModule.symm.toAddEquiv.linearEquiv C).symm

end OriginalTarget

end TensorProduct
