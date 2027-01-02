/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysHardness
import CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysUnitOpenShopTransportationDelaysMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-MACHINE UNIT-TIME OPEN SHOP WITH TRANSPORTATION DELAYS, MAKESPAN is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelays

/-- **TWO-MACHINE UNIT-TIME OPEN SHOP WITH TRANSPORTATION DELAYS, MAKESPAN is NP-complete.** The
decision problem TWO-MACHINE UNIT-TIME OPEN SHOP WITH TRANSPORTATION DELAYS, MAKESPAN belongs to NP,
and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

In the three-field notation this is `O2|p_ij=1;t_i|C_max`. An instance gives a delay for each job
and a bound `K`. Each job has one unit-time operation on each of two machines, in either order, and
the one processed second starts no earlier than the job's delay after the completion of the other.
The question is whether some feasible schedule has makespan at most `K`. Numbers are written in
binary, and bitstrings that decode to no well-formed instance are no-instances.

Source: W. Yu, *The two-machine flow shop problem with delays and the one-machine total tardiness
problem*, PhD thesis, Technische Universiteit Eindhoven (1996), Section 3.8, Theorem 2. W. Yu, H.
Hoogeveen and J. K. Lenstra, "Minimizing makespan in a two-machine flow shop with delays and
unit-time operations is NP-hard", Journal of Scheduling 7 (2004), 333-348,
doi:10.1023/B:JOSH.0000036858.59787.c2. -/
public theorem unitOpenShopTransportationDelays_npComplete :
    Cslib.Complexity.NPComplete unitOpenShopTransportationDelaysDec :=
  Cslib.Complexity.NPComplete.mk unitOpenShopTransportationDelays_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unitOpenShopTransportationDelays)

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelays
