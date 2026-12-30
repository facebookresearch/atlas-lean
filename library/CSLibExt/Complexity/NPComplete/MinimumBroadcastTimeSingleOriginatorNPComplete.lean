/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginatorDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginator
import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginatorMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM BROADCAST TIME WITH A SINGLE ORIGINATOR is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginator

/-- **MINIMUM BROADCAST TIME WITH A SINGLE ORIGINATOR is NP-complete.** The decision problem
MINIMUM BROADCAST TIME WITH A SINGLE ORIGINATOR belongs to NP, and every decision problem in NP has
a polynomial-time many-one reduction to it.

Given a simple graph on $\{0, \dots, n - 1\}$, given by a vertex count $n$ and an edge list without
repeated edges (in either orientation) or loops, one originator vertex $v_0$ and a positive integer
$K$, decide whether information held by $v_0$ can reach every vertex in $K$ rounds, where in each
round every informed vertex may pass it along one edge to an uninformed neighbor and no vertex is
informed twice in a round.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [ND49] MINIMUM BROADCAST TIME, p. 219, comment; P.
J. Slater, E. J. Cockayne and S. T. Hedetniemi, "Information dissemination in trees", SIAM Journal
on Computing 10 (1981), 692-701, doi:10.1137/0210052. -/
public theorem minimumBroadcastTimeSingleOriginator_npComplete :
    Cslib.Complexity.NPComplete minimumBroadcastTimeSingleOriginatorDec :=
  Cslib.Complexity.NPComplete.mk minimumBroadcastTimeSingleOriginator_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_minimumBroadcastTimeSingleOriginator)

end MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeSingleOriginator
