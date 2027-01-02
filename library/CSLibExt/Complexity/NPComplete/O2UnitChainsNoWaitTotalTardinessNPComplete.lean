/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardinessHardness
import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-MACHINE UNIT-TIME NO-WAIT OPEN SHOP WITH CHAINS, MINIMIZING TOTAL TARDINESS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardiness

/-- **TWO-MACHINE UNIT-TIME NO-WAIT OPEN SHOP WITH CHAINS, MINIMIZING TOTAL TARDINESS is
NP-complete.** The decision problem TWO-MACHINE UNIT-TIME NO-WAIT OPEN SHOP WITH CHAINS, MINIMIZING
TOTAL TARDINESS belongs to NP, and every decision problem in NP reduces to it by a polynomial-time
many-one reduction.

In the three-field notation this is `O2|p_ij=1;chains;no-wait|ΣT_i`. An instance gives jobs with due
dates, each with one unit-time operation on each of two machines, in either order and without
waiting between them, precedence constraints forming chains, and a bound `K`. The question is
whether some feasible schedule has total tardiness at most `K`. Numbers are written in binary, and
bitstrings that decode to no well-formed instance are no-instances.

Source: V. G. Timkovsky, "Identical parallel machines vs. unit-time shops and preemptions vs. chains
in scheduling complexity", European Journal of Operational Research 149(2) (2003), 355-376,
doi:10.1016/S0377-2217(02)00767-1; recorded as strongly NP-hard (a minimal NP-hard problem) in P.
Brucker and S. Knust, *Complexity results for scheduling problems*, class "Open-shop problems with
nowait" (University of Osnabrück), problem `O2|p_ij=1;chains;no-wait|ΣT_i`, credited to Timkovsky
(2003). -/
public theorem o2UnitChainsNoWaitTotalTardiness_npComplete :
    Cslib.Complexity.NPComplete o2UnitChainsNoWaitTotalTardinessDec :=
  Cslib.Complexity.NPComplete.mk o2UnitChainsNoWaitTotalTardiness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_o2UnitChainsNoWaitTotalTardiness)

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardiness
