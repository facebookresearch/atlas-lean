/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingSatDecPolyManyOneRedMaximumInducedMatching
import CSLibExt.Complexity.NPComplete.MaximumInducedMatchingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-! # MAXIMUM INDUCED MATCHING is NP-complete -/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching

/-- **MAXIMUM INDUCED MATCHING is NP-complete.** The decision problem over bitstrings belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Source: Larry J. Stockmeyer and Vijay V. Vazirani, "NP-completeness of some generalizations of
the maximum matching problem", Information Processing Letters 15 (1982), 14-19; Kathie Cameron,
"Induced matchings", Discrete Applied Mathematics 24 (1989), 97-102 (NP-completeness for
bipartite graphs, polynomial for chordal graphs). -/
public theorem maximumInducedMatching_npComplete :
    Cslib.Complexity.NPComplete maximumInducedMatchingDec :=
  Cslib.Complexity.NPComplete.mk maximumInducedMatching_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_maximumInducedMatching)

end MetaMathlibExt.Complexity.NPComplete.MaximumInducedMatching
