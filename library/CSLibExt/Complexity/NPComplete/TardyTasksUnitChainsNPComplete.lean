/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TardyTasksUnitChainsDefs
import CSLibExt.Complexity.NPComplete.TardyTasksUnitChainsHardness
import CSLibExt.Complexity.NPComplete.TardyTasksUnitChainsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Minimizing the number of tardy unit tasks with chain precedence constraints is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains

/-- The decision problem of bounding the number of tardy unit tasks on one machine with
precedence constraints given by chains belongs to NP. Every decision problem in NP reduces to it
by a polynomial-time many-one reduction.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS2] SEQUENCING TO MINIMIZE TARDY TASKS
(comment: remains NP-complete even if all task lengths are 1 and `<` consists only of chains,
credited to Lenstra 1977).
J. K. Lenstra and A. H. G. Rinnooy Kan, "Complexity results for scheduling chains on a single
machine", European Journal of Operational Research 4 (1980), 270-275,
doi:10.1016/0377-2217(80)90111-3, Theorem 1 (`1|chains, pⱼ = 1|∑ Uⱼ`). -/
public theorem tardyTasksUnitChains_npComplete :
    Cslib.Complexity.NPComplete tardyTasksUnitChainsDec :=
  Cslib.Complexity.NPComplete.mk tardyTasksUnitChains_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_tardyTasksUnitChains)

end MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains
