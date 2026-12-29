/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.PackingSquaresIntoSquareDefs
import CSLibExt.Complexity.NPComplete.PackingSquaresIntoSquareHardness
import CSLibExt.Complexity.NPComplete.PackingSquaresIntoSquareMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PACKING SQUARES INTO A SQUARE is NP-complete

This module proves `packingSquaresIntoSquare_npComplete`: PACKING SQUARES INTO A SQUARE is
NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PackingSquaresIntoSquare

/-- **PACKING SQUARES INTO A SQUARE is NP-complete.** The decision problem PACKING SQUARES INTO A
SQUARE belongs to NP, and every decision problem $L$ in NP has a polynomial-time many-one
reduction to it.

Source: Derived here from the repository page
[PACKING SQUARES INTO A SQUARE is NP-complete](https://github.com/facebookresearch/atlas-lean/blob/4186b1c6eb1f9c2f7ff508b2ddc8a51e647ab0c9/graph/roadmap/TheoryOfComputation/np-completeness/strings-and-puzzles/tiling-solitaire-and-other-combinatorial-puzzles/tilings-packings-and-puzzles/tiling-and-packing/packing-squares-into-square-np-complete.md),
which credits [J. Y.-T. Leung, T. W. Tam, C. S. Wong, G. H. Young and F. Y. L. Chin, *Packing
squares into a square*][leung1990packing] (not read; unverified). -/
public theorem packingSquaresIntoSquare_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete packingSquaresIntoSquareDec :=
  ⟨packingSquaresIntoSquare_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_packingSquaresIntoSquare⟩

end MetaMathlibExt.Complexity.NPComplete.PackingSquaresIntoSquare
