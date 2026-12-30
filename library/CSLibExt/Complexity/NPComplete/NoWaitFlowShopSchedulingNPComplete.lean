/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.NoWaitFlowShopSchedulingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.NoWaitFlowShopSchedulingHardness
import CSLibExt.Complexity.NPComplete.NoWaitFlowShopSchedulingMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NO-WAIT FLOW-SHOP SCHEDULING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling

/-- **NO-WAIT FLOW-SHOP SCHEDULING is NP-complete.** The decision problem on bitstrings belongs
to NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS16] NO-WAIT FLOW-SHOP SCHEDULING (with the
definitions of [SS1], [SS14] and [SS15]).

Source: J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling
problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X.

Source: C. H. Papadimitriou and P. C. Kanellakis, "Flowshop scheduling with limited temporary
storage", Journal of the ACM 27 (1980), 533-549, doi:10.1145/322203.322213 (already for `m = 4`
processors). -/
public theorem noWaitFlowShopScheduling_npComplete :
    Cslib.Complexity.NPComplete noWaitFlowShopSchedulingDec :=
  Cslib.Complexity.NPComplete.mk noWaitFlowShopScheduling_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_noWaitFlowShopScheduling)

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopScheduling
