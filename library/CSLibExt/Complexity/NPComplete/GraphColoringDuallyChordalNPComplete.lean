/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphColoringDuallyChordalDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.GraphColoringDuallyChordalMemNP
import CSLibExt.Complexity.NPComplete.GraphColoringDuallyChordalSatDecPolyManyOneRedGraphColoringDuallyChordal

/-!
# GRAPH COLORING ON DUALLY CHORDAL GRAPHS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringDuallyChordal

/-- **GRAPH COLORING ON DUALLY CHORDAL GRAPHS is NP-complete.** The graph must be dually
chordal, and the input color bound `K` satisfies `1 ≤ K ≤ n` for `n` vertices. The decision
problem on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time
many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (CHROMATIC NUMBER)
(the parent problem). A. Leitert, "3-Colourability of dually chordal graphs in linear time",
arXiv:1206.0233 (2012), Theorem 1 (4-COLOURABILITY is NP-complete for dually chordal graphs). A.
Brandstädt, V. D. Chepoi and F. F. Dragan, "The algorithmic use of hypertree structure and
maximum neighbourhood orderings", Discrete Applied Mathematics 82(1-3) (1998), 43-77,
doi:10.1016/S0166-218X(97)00125-X (dually chordal graphs are recognized in linear time). ISGCI,
*Information System on Graph Classes and their Inclusions*, class gc_185 (dually chordal),
problem Colourability: NP-complete. -/
public theorem graphColoringDuallyChordal_npComplete :
    Cslib.Complexity.NPComplete graphColoringDuallyChordalDec :=
  Cslib.Complexity.NPComplete.mk graphColoringDuallyChordal_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_graphColoringDuallyChordal)

end MetaMathlibExt.Complexity.NPComplete.GraphColoringDuallyChordal
