/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzleDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzleHardness
import CSLibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzleMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# 1 × n EDGE-MATCHING PUZZLE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzle

/-- **1 × n EDGE-MATCHING PUZZLE is NP-complete.** The decision problem on bitstrings, in which the
`n` tiles may be rotated but not reflected, belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: J. Bosboom, E. D. Demaine, M. L. Demaine, A. Hesterberg, P. Manurangsi, and A. Yodpinyanee,
"Even 1 × n edge-matching and jigsaw puzzles are really hard", Journal of Information Processing 25
(2017), 682-694, doi:10.2197/ipsjjip.25.682 (arXiv:1701.00146), Definition 3 ($h \times w$
Edge-Matching Puzzle) and Theorem 1 (gap hardness of 1 × n placement, whose yes side is a complete
assembly). M. Ebbesen, P. Fischer, and C. Witt, "Edge-matching problems with rotations", in
*Fundamentals of Computation Theory (FCT 2011)*, Lecture Notes in Computer Science 6914 (2011),
114-125, doi:10.1007/978-3-642-22953-4_10 (NP-hardness for a $1 \times n$ target, as cited by
Bosboom et al.). -/
public theorem oneByNEdgeMatchingPuzzle_npComplete :
    Cslib.Complexity.NPComplete oneByNEdgeMatchingPuzzleDec :=
  Cslib.Complexity.NPComplete.mk oneByNEdgeMatchingPuzzle_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_oneByNEdgeMatchingPuzzle)

end MetaMathlibExt.Complexity.NPComplete.OneByNEdgeMatchingPuzzle
