/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OptimalDeleteFreePlanningDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.OptimalDeleteFreePlanningHardness
import CSLibExt.Complexity.NPComplete.OptimalDeleteFreePlanningMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# OPTIMAL DELETE-FREE PLANNING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.OptimalDeleteFreePlanning

/-- **OPTIMAL DELETE-FREE PLANNING is NP-complete.** The decision problem on bitstrings, with the
bound on the number of actions included in the input, belongs to NP, and every decision problem in
NP has a polynomial-time many-one reduction to it.

Source: T. Bylander, The computational complexity of propositional STRIPS planning, Artificial
Intelligence 69 (1994), 165–204. J. Hoffmann and B. Nebel, The FF planning system: fast plan
generation through heuristic search, Journal of Artificial Intelligence Research 14 (2001), 253–302.
-/
public theorem optimalDeleteFreePlanning_npComplete :
    Cslib.Complexity.NPComplete optimalDeleteFreePlanningDec :=
  Cslib.Complexity.NPComplete.mk optimalDeleteFreePlanning_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_optimalDeleteFreePlanning)

end MetaMathlibExt.Complexity.NPComplete.OptimalDeleteFreePlanning
