/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TetravexDefs
import Mathlib.Tactic.IntervalCases

/-! # Boundary cases for Tetravex -/

namespace MetaMathlibExt.Complexity.NPComplete.Tetravex

open MetaMathlibExt.BitstringEncoding

-- No positions need filling on a square of side zero.
example : tetravexDec (bitEncode ((0, []) : TetravexInstance)) = true := by
  simp only [tetravexDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨rfl, fun _ _ => 0, by simp⟩

-- There are no matching constraints on the outside edges.
example : tetravexDec (bitEncode ((1, [(2, 3, 5, 7)]) : TetravexInstance)) = true := by
  simp only [tetravexDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨rfl, fun _ _ => 0, ?_, ?_, ?_, ?_⟩ <;> simp

-- Four equal tiles still need four distinct list positions.
example : TetravexFeasible (2, List.replicate 4 (1, 2, 1, 2)) := by
  refine ⟨fun x y => x + 2 * y, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_replicate]; omega
  · dsimp only; omega
  · intro x y hx hy
    dsimp only at hx hy ⊢
    obtain rfl : x = 0 := by omega
    interval_cases y <;> rfl
  · intro x y hx hy
    dsimp only at hx hy ⊢
    obtain rfl : y = 0 := by omega
    interval_cases x <;> rfl

example : tetravexDec (bitEncode ((1, []) : TetravexInstance)) = false := by
  simp [tetravexDec, WellFormed]

example : tetravexDec [true] = false := rfl

end MetaMathlibExt.Complexity.NPComplete.Tetravex
