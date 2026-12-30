/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinesweeperDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinesweeperHardness
import CSLibExt.Complexity.NPComplete.MinesweeperMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINESWEEPER CONSISTENCY is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.Minesweeper

/-- **MINESWEEPER CONSISTENCY is NP-complete.** The decision problem on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Richard Kaye, "Minesweeper is NP-complete" (2000). -/
public theorem minesweeper_npComplete : Cslib.Complexity.NPComplete minesweeperDec :=
  Cslib.Complexity.NPComplete.mk minesweeper_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minesweeper)

end MetaMathlibExt.Complexity.NPComplete.Minesweeper
