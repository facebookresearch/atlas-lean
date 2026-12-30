/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.TetravexDefs
import CSLibExt.Complexity.NPComplete.Tetravex
import CSLibExt.Complexity.NPComplete.TetravexMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TETRAVEX is NP-complete

This module proves `tetravex_npComplete`: TETRAVEX is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Tetravex

/-- **TETRAVEX is NP-complete.** The TETRAVEX decision problem lies in NP, and every decision
problem $L$ in NP has a polynomial-time many-one reduction to it.

Source: Derived here from the repository page
`graph/roadmap/TheoryOfComputation/np-completeness/strings-and-puzzles/`
`tiling-solitaire-and-other-combinatorial-puzzles/tetravex/tetravex-np-complete.md`,
which credits [Y. Takenaga and T. Walsh, *Tetravex is NP-complete*
(pp. 171–174)][takenaga2006tetravex] (not read; unverified). -/
public theorem tetravex_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete tetravexDec :=
  ⟨tetravex_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_tetravex⟩

end MetaMathlibExt.Complexity.NPComplete.Tetravex
