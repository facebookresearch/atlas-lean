/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.Sudoku
import CSLibExt.Complexity.NPComplete.SudokuHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # SUDOKU is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.Sudoku

/-- **SUDOKU is NP-complete.** The decision problem over bitstrings belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: Takayuki Yato and Takahiro Seta, "Complexity and completeness of finding another
solution and its application to puzzles" (2003). -/
public theorem sudoku_npComplete :
    Cslib.Complexity.NPComplete sudokuDec :=
  Cslib.Complexity.NPComplete.mk sudoku_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_sudoku)

end MetaMathlibExt.Complexity.NPComplete.Sudoku
