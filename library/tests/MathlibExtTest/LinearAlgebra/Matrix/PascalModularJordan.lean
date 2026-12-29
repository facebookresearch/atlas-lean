/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.PascalModularJordan
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace Matrix.PascalChainTests

open Polynomial MathlibExt.LinearAlgebra.Matrix.JordanNormalFormWanted

private abbrev Mat (R : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) R

-- Over the integers the third basis vector is X²−X, not X²+X.
example : fallingFactorialMatrix ℤ 3 = !![1, 0, 0; 0, 1, -1; 0, 0, 1] ∧
    (fallingFactorialMatrix ℤ 3)⁻¹ * (upperPascal ℤ 3 - 1) * fallingFactorialMatrix ℤ 3 =
      !![0, 1, 0; 0, 0, 2; 0, 0, 0] := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [fallingFactorialMatrix, descPochhammer_succ_right, mul_sub, coeff_sub, coeff_mul_X,
        Polynomial.coeff_one, Polynomial.coeff_X]
  · rw [(upperPascal_sub_one_integral_similarity 3).2]; decide

-- Two full binary blocks and the one-dimensional remainder.
example : ∃ (U : (Mat (ZMod 2) 5)ˣ) (e : ((Fin 2 × Fin 2) ⊕ Fin 1) ≃ Fin 5),
    ((U⁻¹).val * upperPascal (ZMod 2) 5 * U.val).submatrix e e =
      fromBlocks (blockDiagonal fun _ : Fin 2 => jordanBlock 2 (1 : ZMod 2)) 0 0
        (jordanBlock 1 1) := upperPascal_modular_jordan (ZMod 2) 2 2 1 (by decide)

private def binaryBasis : Mat (ZMod 2) 5 :=
  !![1, 0, 0, 0, 0; 0, 1, 1, 0, 0; 0, 0, 1, 1, 1; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]
private def binaryBlocks : Mat (ZMod 2) 5 :=
  !![1, 1, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 1, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

example : upperPascal (ZMod 2) 5 * binaryBasis = binaryBasis * binaryBlocks := by decide

-- Over 𝔽₃ scaling X(X−1) by 1/2 gives a single *normalized* length-three block.
private def ternaryBasis : Mat (ZMod 3) 3 := !![1, 0, 0; 0, 1, 1; 0, 0, 2]

example : IsUnit ternaryBasis ∧ upperPascal (ZMod 3) 3 * ternaryBasis =
    ternaryBasis * jordanBlock 3 1 := by
  refine ⟨(isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_), by decide⟩
  rw [det_fin_three]; decide

end Matrix.PascalChainTests
