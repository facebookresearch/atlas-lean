/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SudokuHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Boundary cases of the SAT reduction to SUDOKU

The same reduction accepts an empty conjunction, rejects an empty clause, and rejects an
incomplete encoding.
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.Sudoku

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    sudokuDec (f (encodeCNF [])) = true ∧ sudokuDec (f (encodeCNF [[]])) = false ∧
    sudokuDec (f [true]) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_sudoku
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    simp at hv
  · rw [← h]
    exact satDec_of_decodeCNF_eq_none (by decide)
