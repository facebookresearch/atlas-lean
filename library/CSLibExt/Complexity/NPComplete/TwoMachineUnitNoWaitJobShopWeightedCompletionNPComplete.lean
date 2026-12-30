/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletionMemNP
import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletionSatDecPolyManyOneRedTwoMachineUnitNoWaitJobShopWeightedCompletion
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletion

/-- **TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED COMPLETION TIME is NP-complete.** The
decision problem TWO-MACHINE UNIT-TIME NO-WAIT JOB SHOP, TOTAL WEIGHTED COMPLETION TIME belongs to
NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

In the three-field notation this is `J2|p_ij=1;no-wait|∑ w_iC_i`. An instance gives a bound `K` and
jobs, each with the machine of its first operation, its number of operations and a weight. The
operations of a job take unit time, alternate between the two machines and run without waiting. The
question is whether some feasible schedule has total weighted completion time at most `K`. Numbers
are written in binary, and bitstrings that decode to no well-formed instance are no-instances.

Source: V. G. Timkovsky, "Is a unit-time job shop not easier than identical parallel machines?",
Discrete Applied Mathematics 85 (1998), 149-162, doi:10.1016/S0166-218X(98)00032-8. P. Brucker and
S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück, class table "Job-shop
problems with nowait" (`J2|p_ij=1;no-wait|∑ w_iC_i`: minimal NP-hard, in the ordinary sense,
Timkovsky (1998)). -/
public theorem twoMachineUnitNoWaitJobShopWeightedCompletion_npComplete :
    Cslib.Complexity.NPComplete twoMachineUnitNoWaitJobShopWeightedCompletionDec :=
  Cslib.Complexity.NPComplete.mk twoMachineUnitNoWaitJobShopWeightedCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoMachineUnitNoWaitJobShopWeightedCompletion)

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopWeightedCompletion
