/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzle
import CSLibExt.Complexity.NPComplete.TantrixRotationPuzzleMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TANTRIX ROTATION PUZZLE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle

/-- **TANTRIX ROTATION PUZZLE is NP-complete.** The decision problem on bitstrings belongs to NP,
and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. Holzer and W. Holzer, "Tantrix rotation puzzles are intractable", Discrete Applied
Mathematics 144 (2004), 345-358, doi:10.1016/j.dam.2003.11.011. D. Baumeister and J. Rothe, "The
three-color and two-color Tantrix rotation puzzle problems are NP-complete via parsimonious
reductions", Information and Computation 207 (2009), 1119-1139, doi:10.1016/j.ic.2009.03.001
(arXiv:0711.1827), Section 2.2 (the formal definition of the problem, following Holzer and Holzer).
-/
public theorem tantrixRotationPuzzle_npComplete :
    Cslib.Complexity.NPComplete tantrixRotationPuzzleDec :=
  Cslib.Complexity.NPComplete.mk tantrixRotationPuzzle_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_tantrixRotationPuzzle)

end MetaMathlibExt.Complexity.NPComplete.TantrixRotationPuzzle
