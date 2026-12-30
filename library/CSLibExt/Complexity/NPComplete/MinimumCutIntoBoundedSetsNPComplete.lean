/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumCutIntoBoundedSetsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumCutIntoBoundedSets
import CSLibExt.Complexity.NPComplete.MinimumCutIntoBoundedSetsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM CUT INTO BOUNDED SETS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumCutIntoBoundedSets

/-- **MINIMUM CUT INTO BOUNDED SETS is NP-complete.** The following problem belongs to NP, and every
decision problem in NP reduces to it by a polynomial-time many-one reduction: given a graph
`G = (V, E)` with positive edge weights, vertices `s` and `t`, and positive integers `B ≤ |V|` and
`K`, can `V` be split into a set containing `s` and a set containing `t`, each with at most `B`
vertices, so that the edges between them have total weight at most `K`?

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND17] MINIMUM CUT INTO BOUNDED SETS. M. R. Garey,
D. S. Johnson, and L. Stockmeyer, "Some simplified NP-complete graph problems", Theoretical Computer
Science 1 (1976), 237-267, doi:10.1016/0304-3975(76)90059-1. -/
public theorem minimumCutIntoBoundedSets_npComplete :
    Cslib.Complexity.NPComplete minimumCutIntoBoundedSetsDec :=
  Cslib.Complexity.NPComplete.mk minimumCutIntoBoundedSets_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumCutIntoBoundedSets)

end MetaMathlibExt.Complexity.NPComplete.MinimumCutIntoBoundedSets
