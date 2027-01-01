/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletionHardness
import CSLibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-MACHINE UNIT-TIME FLOW SHOP WITH CHAINS, WEIGHTED COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion

/-- **TWO-MACHINE UNIT-TIME FLOW SHOP WITH CHAINS, WEIGHTED COMPLETION TIME is NP-complete.** The
decision problem TWO-MACHINE UNIT-TIME FLOW SHOP WITH CHAINS, WEIGHTED COMPLETION TIME belongs to
NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

In the three-field notation this is `F2|p_ij=1;chains|∑ w_i C_i`. An instance gives jobs with
weights, each with a unit-time operation on the first of two machines and then one on the second,
precedence constraints forming chains, and a bound `K`. The question is whether some feasible
schedule has total weighted completion time at most `K`. Numbers are written in binary, and
bitstrings that decode to no well-formed instance are no-instances.

Source: V. S. Tanaev, Y. N. Sotskov and V. A. Strusevich, *Scheduling Theory. Multi-Stage Systems*,
Mathematics and its Applications 285, Kluwer Academic Publishers, Dordrecht (1994),
doi:10.1007/978-94-011-1192-8. P. Brucker and S. Knust, *Complexity results for scheduling
problems*, online classification, class `f_nop` (flow-shop problems without preemption), Universität
Osnabrück (last update 2006). -/
public theorem unitFlowShopChainsWeightedCompletion_npComplete :
    Cslib.Complexity.NPComplete unitFlowShopChainsWeightedCompletionDec :=
  Cslib.Complexity.NPComplete.mk unitFlowShopChainsWeightedCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unitFlowShopChainsWeightedCompletion)

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopChainsWeightedCompletion
