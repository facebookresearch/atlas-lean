/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFourDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFourHardness
import CSLibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFourMemNP

/-!
# GRAPH COLORING on planar graphs of maximum degree at most 4 is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFour

/-- **GRAPH COLORING on planar graphs of maximum degree at most 4 is NP-complete.** The graph
must be planar with every vertex of degree at most four, and the input color bound `K` satisfies
`1 ≤ K ≤ n` for `n` vertices. The decision problem on bitstrings belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC NUMBER),
p. 191. M. R. Garey, D. S. Johnson and L. Stockmeyer, "Some simplified NP-complete graph
problems", Theoretical Computer Science 1(3) (1976), 237-267, doi:10.1016/0304-3975(76)90059-1. -/
public theorem chromaticNumberPlanarMaxDegreeFour_npComplete :
    Cslib.Complexity.NPComplete chromaticNumberPlanarMaxDegreeFourDec :=
  Cslib.Complexity.NPComplete.mk chromaticNumberPlanarMaxDegreeFour_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_chromaticNumberPlanarMaxDegreeFour)

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberPlanarMaxDegreeFour
