/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PPML.HomomorphicSquareMatrixProduct

/-!
# Tests for the packed square matrix product

Check row-major diagonal offsets, exact plaintext evaluation, gate counts, and the depth
change between dimension one and larger dimensions.
-/

@[expose] public section

namespace Cslib.Crypto.PPML.HomomorphicSquareMatrixProduct

open Matrix.PermutedHadamardProduct

private theorem sigma_offsets : diagonalOffsets (sigmaIndex (d := 3)) = {0, 1, 2, 7, 8} := by
  decide +kernel
private theorem phi_offsets : diagonalOffsets (phiIndex (2 : Fin 3)) = {2, 8} := by decide +kernel
private theorem psi_offsets : diagonalOffsets (psiIndex (2 : Fin 3)) = {6} := by decide +kernel
private theorem tau_offsets : diagonalOffsets (tauIndex (d := 3)) = {0, 3, 6} := by decide +kernel
private theorem singleton_offsets : diagonalOffsets (sigmaIndex (d := 1)) = {0} ∧
    diagonalOffsets (tauIndex (d := 1)) = {0} ∧ diagonalOffsets (phiIndex (0 : Fin 1)) = {0} := by
  decide +kernel
private theorem zero_column_shift : diagonalOffsets (phiIndex (0 : Fin 3)) = {0} := by
  decide +kernel

open scoped Fin.NatCast

-- An exact plaintext interpreter witnesses the gate laws without assuming any cryptosystem.
private def plain (d : ℕ) [NeZero d] : PackedOps d (Fin (d * d) → ℤ) where
  rotate a v s := v (s + (a : Fin _))
  mask m v s := if m s then v s else 0
  sum t f s := ∑ i ∈ t, f i s
  mul x y s := x s * y s

private theorem plain_decodes (d : ℕ) [NeZero d] : (plain d).Decodes id := by
  constructor <;> intros <;> rfl

private theorem packed_three :
    (plain 3).product (rowMajor !![1, 2, 3; 4, 5, 6; 7, 8, 9])
        (rowMajor !![9, 8, 7; 6, 5, 4; 3, 2, 1]) =
      rowMajor !![30, 24, 18; 84, 69, 54; 138, 114, 90] := by
  decide +kernel
private theorem depth_one : (depthGates 1).product (0, 0) (0, 0) = (1, 1) := by decide +kernel
private theorem depth_three : (depthGates 3).product (0, 0) (0, 0) = (2, 1) := by decide +kernel

private theorem cost_one : (productSchedule (d := 1)).gateCount = 5 := by decide +kernel
private theorem cost_two : (productSchedule (d := 2)).gateCount = 22 := by decide +kernel
private theorem cost_three : (productSchedule (d := 3)).gateCount = 39 := by decide +kernel

-- A redundant rotation of the whole output has a cost even though it rotates by zero.
private theorem extra_rotate : (Schedule.rotate 0 (productSchedule (d := 3))).gateCount = 40 := by
  decide +kernel

-- One additional multiplication of the computed product by the second input also costs one.
private theorem extra_mul :
    (Schedule.mul (productSchedule (d := 3)) .right).gateCount = 40 := by decide +kernel

-- The left wire is read twice, but the rotation producing it is paid for only once.
private theorem share_cost :
    (Schedule.share (.rotate 0 .left) .right (.mul .left .left) : Schedule 3).gateCount = 2 ∧
    (Schedule.mul (.rotate 0 .left) (.rotate 0 .left) : Schedule 3).gateCount = 3 := by
  decide +kernel

end Cslib.Crypto.PPML.HomomorphicSquareMatrixProduct
