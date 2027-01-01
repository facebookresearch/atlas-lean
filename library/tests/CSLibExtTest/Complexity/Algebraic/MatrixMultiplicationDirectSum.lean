/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.MatrixMultiplicationDirectSum

/-!
# Tests for direct sums of matrix multiplication tensors over the rationals

Check an empty family, a zero inner dimension and the coefficients of two unequal blocks.
-/

open Cslib.Complexity.Algebraic.AsymptoticSpectrum
open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

example : matrixMultiplicationDirectSum ℚ ![] ![] ![] = diagonalTensor ℚ 0 := rfl

example :
    let T := matrixMultiplicationDirectSum ℚ ![2] ![0] ![3]
    T.leftDim = 0 ∧ T.middleDim = 0 ∧ T.rightDim = 6 :=
  ⟨rfl, rfl, rfl⟩

private noncomputable def sample : Fin 7 → Fin 4 → Fin 3 → ℚ :=
  let T := matrixMultiplicationDirectSum ℚ ![1, 2] ![1, 3] ![1, 1]
  trilinearTensorCoefficients ℚ _ _ _ T.value

-- The first coordinate of each factor belongs to the scalar block.
example : sample 0 0 0 = 1 := by
  unfold sample
  erw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl

example : sample 0 3 2 = 0 := by
  unfold sample
  erw [LinearEquiv.apply_symm_apply]
  rfl

-- In the ⟨2, 3, 1⟩ block, the last left coordinate (1, 2) pairs with (2, 0) and
-- (0, 1), but not (1, 0) and (0, 1).
example : sample 6 3 2 = 1 := by
  unfold sample
  erw [LinearEquiv.apply_symm_apply]
  change trilinearTensorCoefficients ℚ _ _ _
    (matrixMultiplicationDirectSum ℚ ![2] ![3] ![1]).value (5 : Fin 6) (2 : Fin 3) (1 : Fin 2) = 1
  erw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl

example : sample 6 2 2 = 0 := by
  unfold sample
  erw [LinearEquiv.apply_symm_apply]
  change trilinearTensorCoefficients ℚ _ _ _
    (matrixMultiplicationDirectSum ℚ ![2] ![3] ![1]).value (5 : Fin 6) (1 : Fin 3) (1 : Fin 2) = 0
  erw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rfl
