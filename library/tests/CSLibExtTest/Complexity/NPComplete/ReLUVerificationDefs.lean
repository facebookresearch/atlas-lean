/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ReLUVerificationDefs

namespace MetaMathlibExt.Complexity.NPComplete.ReLUVerification

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.MachineLearning.TransformerRecognizer

private theorem accepts_encoding (i : ReLUVerificationInstance) :
    reluVerificationDec (bitEncode i) = true ↔ WellFormed i ∧ ReLUVerificationFeasible i := by
  simp [reluVerificationDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : ReLUVerificationInstance) (h : ¬ WellFormed i) :
    reluVerificationDec (bitEncode i) = false := by
  simp [reluVerificationDec, bitDecode_bitEncode, h]

/-- A weight row of the wrong width makes the instance malformed. -/
example : ¬ WellFormed (1, [], ([[1, 2]], [0]), ([], []), ([], [])) := by
  simp [WellFormed, LayersWellFormed, LayerWellFormed]

/-- A malformed instance is rejected. -/
example : reluVerificationDec (bitEncode ((1, [], ([[1, 2]], [0]), ([], []), ([], [])) :
    ReLUVerificationInstance)) = false :=
  rejects_malformed _ (by simp [WellFormed, LayersWellFormed, LayerWellFormed])

/-- One input, one hidden ReLU unit and an identity output layer, with the input constraint
`x ≤ -1` and the output constraint `f(x) ≤ 0`, is well formed. -/
example : WellFormed (1, [([[1]], [0])], ([[1]], [0]), ([[1]], [-1]), ([[1]], [0])) := by
  simp [WellFormed, LayersWellFormed, LayerWellFormed, SystemWellFormed, network]

/-- That instance is accepted: the input `x = -1` gives `f(x) = max (-1) 0 = 0 ≤ 0`. -/
example : reluVerificationDec (bitEncode ((1, [([[1]], [0])], ([[1]], [0]), ([[1]], [-1]),
    ([[1]], [0])) : ReLUVerificationInstance)) = true := by
  refine (accepts_encoding _).2 ⟨by simp [WellFormed, LayersWellFormed, LayerWellFormed,
    SystemWellFormed, network], fun _ => -1, ?_, ?_⟩
  · rw [Pi.le_def]
    intro i
    fin_cases i
    simp [matrixOf, vectorOf, Matrix.mulVec, dotProduct]
  · rw [Pi.le_def]
    intro i
    fin_cases i
    simp [matrixOf, vectorOf, network, ReLUNet.eval, Matrix.mulVec, dotProduct]

/-- With the output bound `f(x) ≤ -1` the same network gives a well-formed no-instance: the
hidden ReLU unit makes `f(x) = max x 0 ≥ 0`. -/
example : reluVerificationDec (bitEncode ((1, [([[1]], [0])], ([[1]], [0]), ([[1]], [-1]),
    ([[1]], [-1])) : ReLUVerificationInstance)) = false := by
  have hwf : WellFormed (1, [([[1]], [0])], ([[1]], [0]), ([[1]], [-1]), ([[1]], [-1])) := by
    simp [WellFormed, LayersWellFormed, LayerWellFormed, SystemWellFormed, network]
  have hnf : ¬ ReLUVerificationFeasible
      (1, [([[1]], [0])], ([[1]], [0]), ([[1]], [-1]), ([[1]], [-1])) := by
    rintro ⟨x, -, hout⟩
    rw [Pi.le_def] at hout
    have h := hout 0
    simp [matrixOf, vectorOf, network, ReLUNet.eval, Matrix.mulVec, dotProduct] at h
    exact absurd h (not_le.mpr (lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0)
      (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))))
  simp [reluVerificationDec, bitDecode_bitEncode, hwf, hnf]

/-- A network with no hidden layer is the affine map `f(x) = 2x + 1`; with `x ≤ 0` and
`f(x) ≤ 1` the instance is accepted, at `x = 0`. -/
example : reluVerificationDec (bitEncode ((1, [], ([[2]], [1]), ([[1]], [0]),
    ([[1]], [1])) : ReLUVerificationInstance)) = true := by
  refine (accepts_encoding _).2 ⟨by simp [WellFormed, LayersWellFormed, LayerWellFormed,
    SystemWellFormed, network], fun _ => 0, ?_, ?_⟩
  · rw [Pi.le_def]
    intro i
    fin_cases i
    simp [matrixOf, vectorOf, Matrix.mulVec, dotProduct]
  · rw [Pi.le_def]
    intro i
    fin_cases i
    simp [matrixOf, vectorOf, network, ReLUNet.eval, Matrix.mulVec, dotProduct]
    decide

end MetaMathlibExt.Complexity.NPComplete.ReLUVerification
