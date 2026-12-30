/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PathPuzzleDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PathPuzzleHardness
import CSLibExt.Complexity.NPComplete.PathPuzzleMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PATH PUZZLE with complete row and column information is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathPuzzle

/-- **PATH PUZZLE with complete row and column information is NP-complete.** The decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction
to it.

Source: J. Bosboom, E. D. Demaine, M. L. Demaine, A. Hesterberg, R. Kimball and J. Kopinsky, "Path
puzzles: discrete tomography with a path constraint is hard", Graphs and Combinatorics 36 (2020),
251-267, doi:10.1007/s00373-019-02092-5. -/
public theorem pathPuzzle_npComplete : Cslib.Complexity.NPComplete pathPuzzleDec :=
  Cslib.Complexity.NPComplete.mk pathPuzzle_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_pathPuzzle)

end MetaMathlibExt.Complexity.NPComplete.PathPuzzle
