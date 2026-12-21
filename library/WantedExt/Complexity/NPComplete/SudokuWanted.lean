/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SUDOKU is NP-complete

Source:
T. Yato and T. Seta, "Complexity and completeness of finding another solution and its
application to puzzles" (2003).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.Sudoku

/-!
# Hardness of SUDOKU

The membership theorem `sudoku_mem_NP` and the decision problem are in
`CSLibExt.Complexity.NPComplete.Sudoku`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.Sudoku

/-- **SAT reduces to SUDOKU.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: T. Yato and T. Seta, "Complexity and completeness of
finding another solution and its application to puzzles" (2003). -/
public theorem_wanted satDec_polyManyOneRed_sudoku :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec sudokuDec

end MetaMathlibExt.Complexity.NPComplete.Sudoku
