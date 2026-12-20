/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BUILDING PUZZLE (SKYSCRAPERS) is NP-complete

Source:
C. Iwamoto and Y. Matsui, "Computational complexity of building puzzles", IEICE Transactions
on Fundamentals of Electronics, Communications and Computer Sciences E99-A(6) (2016),
1145-1148, doi:10.1587/transfun.E99.A.1145;
problem statement as summarized in K. Haraguchi and R. Tanaka, "The building puzzle is still
hard even in the single lined version", Journal of Information Processing 25 (2017), 730-734,
doi:10.2197/ipsjjip.25.730.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BuildingPuzzle
public import CSLibExt.Computability.CookLevin

/-!
# Hardness of BUILDING PUZZLE (SKYSCRAPERS)

The decision problem and `buildingPuzzle_mem_NP` are in
`CSLibExt.Complexity.NPComplete.BuildingPuzzle`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BuildingPuzzle

/-- **SAT reduces to BUILDING PUZZLE (SKYSCRAPERS).** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Iwamoto and Matsui (2016); statement as in Haraguchi and
Tanaka (2017). -/
public theorem_wanted satDec_polyManyOneRed_buildingPuzzle :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec buildingPuzzleDec

end MetaMathlibExt.Complexity.NPComplete.BuildingPuzzle
