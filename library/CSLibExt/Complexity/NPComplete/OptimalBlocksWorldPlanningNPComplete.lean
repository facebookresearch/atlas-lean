/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.OptimalBlocksWorldPlanningDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.OptimalBlocksWorldPlanningHardness
import CSLibExt.Complexity.NPComplete.OptimalBlocksWorldPlanningOptimalBlocksWorldPlanningMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# OPTIMAL BLOCKS-WORLD PLANNING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.OptimalBlocksWorldPlanning

/-- **OPTIMAL BLOCKS-WORLD PLANNING is NP-complete.** The decision problem on bitstrings, with
completely specified initial and goal states and a bound on the number of moves, belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: N. Gupta and D. S. Nau, "On the complexity of blocks-world planning", Artificial
Intelligence 56 (1992), 223-254, doi:10.1016/0004-3702(92)90028-V (Section 1: the Elementary Blocks
World; Section 5: PBW PLAN, the special case with a completely specified goal state; Section 7,
results 2 and 5: deciding whether there is a plan of length `L` or less is NP-complete, also when
the goal state is completely specified). -/
public theorem optimalBlocksWorldPlanning_npComplete :
    Cslib.Complexity.NPComplete optimalBlocksWorldPlanningDec :=
  Cslib.Complexity.NPComplete.mk optimalBlocksWorldPlanning_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_optimalBlocksWorldPlanning)

end MetaMathlibExt.Complexity.NPComplete.OptimalBlocksWorldPlanning
