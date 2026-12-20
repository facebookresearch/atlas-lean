/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.Sudoku

/-! # SUDOKU: membership, malformed instances and the smallest blank grid -/

open MetaMathlibExt BitstringEncoding Complexity.NPComplete.Sudoku

example : sudokuDec ∈ Cslib.Complexity.NP := sudoku_mem_NP

example : sudokuDec [] = false := by
  have h : bitDecode (α := SudokuInstance) [] = none := rfl
  simp [sudokuDec, h]

example : sudokuDec (bitEncode ((0, []) : SudokuInstance)) = false := by
  simp [sudokuDec, bitDecode_bitEncode, WellFormed]

example : sudokuDec (bitEncode ((1, [[0]]) : SudokuInstance)) = true := by
  simp only [sudokuDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [WellFormed], [[1]], ?_⟩
  simp [Nat.lt_one_iff, List.range_succ]

#print axioms sudoku_mem_NP
