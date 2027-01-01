/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CircularArcColoringDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CircularArcColoring
import CSLibExt.Complexity.NPComplete.CircularArcColoringHardness

/-!
# CIRCULAR-ARC GRAPH COLORING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CircularArcColoring

/-- **CIRCULAR-ARC GRAPH COLORING is NP-complete.** The decision problem on bitstrings belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY. M. R. Garey, D. S.
Johnson, G. L. Miller and C. H. Papadimitriou, "The complexity of coloring circular arcs and
chords", SIAM Journal on Algebraic and Discrete Methods 1(2) (1980), 216-227, doi:10.1137/0601025.
-/
public theorem circularArcColoring_npComplete :
    Cslib.Complexity.NPComplete circularArcColoringDec :=
  Cslib.Complexity.NPComplete.mk circularArcColoring_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_circularArcColoring)

end MetaMathlibExt.Complexity.NPComplete.CircularArcColoring
