/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.WeightedRadiusZeroOneDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.WeightedRadiusZeroOneHardness
import CSLibExt.Complexity.NPComplete.WeightedRadiusZeroOneMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# WEIGHTED RADIUS WITH LENGTHS 0 AND 1 is NP-complete for K = 1
-/

namespace MetaMathlibExt.Complexity.NPComplete.WeightedRadiusZeroOne

/-- **WEIGHTED RADIUS WITH LENGTHS 0 AND 1 is NP-complete for K = 1.** The decision problem
WEIGHTED RADIUS WITH LENGTHS 0 AND 1, with the bound `K = 1`, belongs to NP, and every decision
problem in NP has a polynomial-time many-one reduction to it.

Given a simple graph on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without
repeated edges (in either orientation) or loops, and a list $C$ of edge lengths, each $0$ or $1$,
with one length per edge, decide whether the lengths can be assigned to the edges, one to each, so
that some vertex is within weighted distance $1$ of every vertex.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT65] WEIGHTED DIAMETER (p. 205), comment
(credited there to Perl and Zaks, 1978); Y. Perl and S. Zaks, "On the complexity of edge labelings
for trees", Theoretical Computer Science 19 (1982), 1-16, doi:10.1016/0304-3975(82)90011-1. -/
public theorem weightedRadiusZeroOne_npComplete :
    Cslib.Complexity.NPComplete weightedRadiusZeroOneDec :=
  Cslib.Complexity.NPComplete.mk weightedRadiusZeroOne_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_weightedRadiusZeroOne)

end MetaMathlibExt.Complexity.NPComplete.WeightedRadiusZeroOne
