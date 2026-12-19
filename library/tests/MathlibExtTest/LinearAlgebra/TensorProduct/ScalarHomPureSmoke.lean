/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.LinearAlgebra.TensorProduct.SurjectiveScalarHom
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Pure values of the three quotient-scalar Hom comparisons

Integer-linear and ZMod 3-linear multiplication by two have the same
underlying function. The input and output comparisons are tested on actual
pure tensors, and the combined comparison has a nonzero multiplication image.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped TensorProduct

namespace ScalarHomPureSmoke

private abbrev S := ZMod 3

private theorem quotient_surjective : Function.Surjective (algebraMap ℤ S) :=
  ZMod.intCast_surjective

private def twiceR : S →ₗ[ℤ] S := (2 : S) • LinearMap.id
private def twiceS : S →ₗ[S] S := (2 : S) • LinearMap.id

example :
    TensorProduct.rTensorHomScalarInputEquiv
        (R := ℤ) (S := S) (M := S) (J := S) (U := S) quotient_surjective
          (twiceR ⊗ₜ[ℤ] (2 : S)) = twiceS ⊗ₜ[S] (2 : S) := by
  have hf :
      LinearMap.extendScalarsOfSurjectiveEquiv
          (R := ℤ) (S := S) (M := S) (N := S) quotient_surjective twiceR =
        twiceS := by
    rfl
  simp [TensorProduct.rTensorHomScalarInputEquiv, TensorProduct.congr_tmul,
    TensorProduct.equivOfCompatibleSMul, hf]

private def outputS : S →ₗ[S] S ⊗[S] S :=
  (TensorProduct.mk S S S (1 : S)).comp twiceS

example :
    TensorProduct.rTensorHomScalarOutputEquiv
        (R := ℤ) (S := S) (M := S) (J := S) (U := S)
          quotient_surjective outputS (2 : S) = (1 : S) ⊗ₜ[ℤ] (1 : S) := by
  norm_num [TensorProduct.rTensorHomScalarOutputEquiv, outputS, twiceS,
    TensorProduct.equivOfCompatibleSMul, LinearEquiv.arrowCongr,
    LinearMap.extendScalarsOfSurjectiveEquiv, smul_eq_mul]
  change (1 : S) ⊗ₜ[ℤ] (4 : S) = (1 : S) ⊗ₜ[ℤ] (1 : S)
  exact congrArg (fun x : S => (1 : S) ⊗ₜ[ℤ] x) (by decide : (4 : S) = (1 : S))

example :
    Algebra.TensorProduct.lmul' (S := S) ℤ
        (TensorProduct.rTensorHomEquivOfSurjectiveScalars
          (R := ℤ) (S := S) (M := S) (J := S) (U := S) quotient_surjective
            (twiceR ⊗ₜ[ℤ] (2 : S)) (2 : S)) = 2 := by
  rw [TensorProduct.rTensorHomEquivOfSurjectiveScalars_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul]
  norm_num [twiceR, smul_apply, LinearMap.id_apply, smul_eq_mul]
  change (8 : S) = (2 : S)
  decide

end ScalarHomPureSmoke
