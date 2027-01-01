/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzleDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzleHardness
import CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzle

/-!
# EDGE-MATCHING PUZZLE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.EdgeMatchingPuzzle

/-- **EDGE-MATCHING PUZZLE is NP-complete.** The decision problem EDGE-MATCHING PUZZLE on bitstrings
belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: E. D. Demaine and M. L. Demaine, "Jigsaw puzzles, edge matching, and polyomino packing:
connections and complexity", Graphs and Combinatorics 23 (2007), suppl. 1, 195-208,
doi:10.1007/s00373-007-0713-4 (Theorem 3). -/
public theorem edgeMatchingPuzzle_npComplete : Cslib.Complexity.NPComplete edgeMatchingPuzzleDec :=
  Cslib.Complexity.NPComplete.mk edgeMatchingPuzzle_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_edgeMatchingPuzzle)

end MetaMathlibExt.Complexity.NPComplete.EdgeMatchingPuzzle
