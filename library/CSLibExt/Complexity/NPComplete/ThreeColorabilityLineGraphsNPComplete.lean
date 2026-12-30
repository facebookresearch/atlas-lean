/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityLineGraphsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.ThreeColorabilityLineGraphsHardness
import CSLibExt.Complexity.NPComplete.ThreeColorabilityLineGraphsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# 3-COLORABILITY OF LINE GRAPHS is NP-complete

## Sources

- I. Holyer, "The NP-completeness of edge-coloring", SIAM Journal on Computing 10(4) (1981),
  718-720, doi:10.1137/0210055 (deciding whether a cubic graph has chromatic index 3 is
  NP-complete; a proper 3-edge-coloring of a graph $H$ is a proper 3-coloring of its line
  graph).
- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (the parent
  problem), and [OPEN5] CHROMATIC INDEX.
- ISGCI, *Information System on Graph Classes and their Inclusions*, class "line" (gc_249),
  problem 3-Colourability: NP-complete, with the reference to Holyer (1981).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs

/-- **3-COLORABILITY OF LINE GRAPHS is NP-complete.** The input graph is the line graph of a
finite simple graph. The decision problem belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it. -/
public theorem threeColorabilityLineGraphs_npComplete :
    Cslib.Complexity.NPComplete threeColorabilityLineGraphsDec :=
  Cslib.Complexity.NPComplete.mk threeColorabilityLineGraphs_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_threeColorabilityLineGraphs)

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityLineGraphs
