/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedKDefs
import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK
import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedKMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# MINIMUM BROADCAST TIME FOR FIXED K is NP-complete for every fixed K ≥ 4

This module proves `minimumBroadcastTimeFixedK_npComplete`: for every fixed `K ≥ 4`, MINIMUM
BROADCAST TIME FOR FIXED K is NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK

/-- **MINIMUM BROADCAST TIME FOR FIXED K is NP-complete for every fixed $K \ge 4$.** For every
natural number $K \ge 4$, the decision problem MINIMUM BROADCAST TIME FOR FIXED K belongs to NP,
and every decision problem $L$ in NP has a polynomial-time many-one reduction to it.

Source: derived here from the repository page `minimum-broadcast-time-fixed-k-np-complete.md` in
`graph/roadmap/TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/`
(subfolder `minimum-broadcast-time/`), which credits
[M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness* (problem [ND49] MINIMUM BROADCAST TIME, p. 219)][garey1979computers]
(not read; unverified). -/
public theorem minimumBroadcastTimeFixedK_npComplete (K : ℕ) (hK : 4 ≤ K) :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete (minimumBroadcastTimeFixedKDec K) :=
  ⟨minimumBroadcastTimeFixedK_mem_NP K hK,
    Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      (satDec_polyManyOneRed_minimumBroadcastTimeFixedK K hK)⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTimeFixedK
