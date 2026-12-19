/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/
module

public import MathlibExt.LinearAlgebra.TensorProduct.HomFiniteFactorScalar
public import MathlibExt.LinearAlgebra.TensorProduct.PiFiniteFactorScalar
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Finite-factor comparisons over quotient scalars

The scalar map is the actual quotient from integers to ZMod 3. Its rank-one
module is finite projective over ZMod 3, while it is a nonzero torsion integer
module. Multiplication on the tensor product detects the nonzero outputs.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped TensorProduct

namespace ScalarQuotientFiniteFactorSmoke

private abbrev S := ZMod 3

private theorem quotient_surjective : Function.Surjective (algebraMap ℤ S) :=
  ZMod.intCast_surjective

private def twice : S →ₗ[ℤ] S := (2 : S) • LinearMap.id

private def homImage : S →ₗ[ℤ] S ⊗[ℤ] S :=
  TensorProduct.homTensorFiniteFactorEquivOfSurjectiveScalars
    (R := ℤ) (S := S) (P := S) (N := S) (U := S) quotient_surjective
      (twice ⊗ₜ[ℤ] (2 : S))

private theorem homImage_value :
    Algebra.TensorProduct.lmul' (S := S) ℤ (homImage (2 : S)) = 2 := by
  have hvalue : homImage (2 : S) = twice (2 : S) ⊗ₜ[ℤ] (2 : S) :=
    TensorProduct.homTensorFiniteFactorEquivOfSurjectiveScalars_tmul
      (R := ℤ) (S := S) (P := S) (N := S) (U := S)
        quotient_surjective twice (2 : S) (2 : S)
  calc
    Algebra.TensorProduct.lmul' (S := S) ℤ (homImage (2 : S)) =
        Algebra.TensorProduct.lmul' (S := S) ℤ
          (twice (2 : S) ⊗ₜ[ℤ] (2 : S)) :=
      congrArg (Algebra.TensorProduct.lmul' (S := S) ℤ) hvalue
    _ = twice (2 : S) * (2 : S) :=
      Algebra.TensorProduct.lmul'_apply_tmul _ _
    _ = 2 := by
      change ((2 : S) * (2 : S)) * (2 : S) = (2 : S)
      decide

example : Algebra.TensorProduct.lmul' (S := S) ℤ (homImage (2 : S)) = 2 :=
  homImage_value

example : homImage (2 : S) ≠ 0 := by
  intro h
  have hz : (2 : S) = 0 := by
    calc
      (2 : S) = Algebra.TensorProduct.lmul' (S := S) ℤ (homImage (2 : S)) :=
        homImage_value.symm
      _ = 0 := by rw [h, map_zero]
  exact (by decide : (2 : S) ≠ 0) hz

private def values : Fin 2 → S := ![1, 2]

example :
    Algebra.TensorProduct.lmul' (S := S) ℤ
        (TensorProduct.piRightFiniteFactorOfSurjectiveScalars
          (R := ℤ) (S := S) (U := S) (fun _ : Fin 2 => S)
            quotient_surjective ((2 : S) ⊗ₜ[ℤ] values) 0) = 2 ∧
      Algebra.TensorProduct.lmul' (S := S) ℤ
        (TensorProduct.piRightFiniteFactorOfSurjectiveScalars
          (R := ℤ) (S := S) (U := S) (fun _ : Fin 2 => S)
            quotient_surjective ((2 : S) ⊗ₜ[ℤ] values) 1) = 1 := by
  constructor
  · rw [TensorProduct.piRightFiniteFactorOfSurjectiveScalars_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul]
    change (2 : S) * (1 : S) = (2 : S)
    decide
  · rw [TensorProduct.piRightFiniteFactorOfSurjectiveScalars_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul]
    change (2 : S) * (2 : S) = (1 : S)
    decide

end ScalarQuotientFiniteFactorSmoke
