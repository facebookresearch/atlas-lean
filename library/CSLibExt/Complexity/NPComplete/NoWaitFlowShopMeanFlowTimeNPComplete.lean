/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTimeHardness
import CSLibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTimeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NO-WAIT FLOW-SHOP MEAN FLOW TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTime

/-- **NO-WAIT FLOW-SHOP MEAN FLOW TIME is NP-complete.** The decision problem on bitstrings
belongs to NP, and every decision problem in NP reduces to it by a polynomial-time many-one
reduction.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS16] NO-WAIT FLOW-SHOP SCHEDULING, p. 242
(comment: with a bound `K` on the sum of the completion times in place of the deadline, the
problem is NP-complete in the strong sense for `m` arbitrary).

Source: J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling
problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X. -/
public theorem noWaitFlowShopMeanFlowTime_npComplete :
    Cslib.Complexity.NPComplete noWaitFlowShopMeanFlowTimeDec :=
  Cslib.Complexity.NPComplete.mk noWaitFlowShopMeanFlowTime_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_noWaitFlowShopMeanFlowTime)

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTime
