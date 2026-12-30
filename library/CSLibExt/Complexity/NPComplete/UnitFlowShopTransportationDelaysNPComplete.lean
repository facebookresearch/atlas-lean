/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysHardness
import CSLibExt.Complexity.NPComplete.UnitFlowShopTransportationDelaysMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-MACHINE UNIT-TIME FLOW SHOP WITH TRANSPORTATION DELAYS, MAKESPAN is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays

/-- **TWO-MACHINE UNIT-TIME FLOW SHOP WITH TRANSPORTATION DELAYS, MAKESPAN is NP-complete.** The
decision problem TWO-MACHINE UNIT-TIME FLOW SHOP WITH TRANSPORTATION DELAYS, MAKESPAN belongs to NP,
and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

In the three-field notation this is `F2|p_ij=1;t_i|C_max`. An instance gives a delay for each job
and a bound `K`. Each job has a unit-time operation on the first of two machines and then one on the
second, which starts no earlier than the job's delay after the completion of the first. The question
is whether some feasible schedule has makespan at most `K`. Numbers are written in binary, and
bitstrings that decode to no well-formed instance are no-instances.

Source: W. Yu, H. Hoogeveen and J. K. Lenstra, "Minimizing makespan in a two-machine flow shop with
delays and unit-time operations is NP-hard", Journal of Scheduling 7 (2004), 333-348,
doi:10.1023/B:JOSH.0000036858.59787.c2. W. Yu, *The two-machine flow shop problem with delays and
the one-machine total tardiness problem*, PhD thesis, Technische Universiteit Eindhoven (1996). -/
public theorem unitFlowShopTransportationDelays_npComplete :
    Cslib.Complexity.NPComplete unitFlowShopTransportationDelaysDec :=
  Cslib.Complexity.NPComplete.mk unitFlowShopTransportationDelays_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unitFlowShopTransportationDelays)

end MetaMathlibExt.Complexity.NPComplete.UnitFlowShopTransportationDelays
