/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespanDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespanHardness
import CSLibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespanMemNP

/-!
# SINGLE-MACHINE UNIT JOBS WITH CHAINS AND TIME LAGS, MAKESPAN is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespan

/-- **SINGLE-MACHINE UNIT JOBS WITH CHAINS AND TIME LAGS, MAKESPAN is NP-complete.** The decision
problem on bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: W. Yu, H. Hoogeveen and J. K. Lenstra, "Minimizing makespan in a two-machine flow shop with
delays and unit-time operations is NP-hard", Journal of Scheduling 7 (2004), 333-348,
doi:10.1023/B:JOSH.0000036858.59787.c2, Theorem 24; W. Yu, *The two-machine flow shop problem with
delays and the one-machine total tardiness problem*, PhD thesis, Technische Universiteit Eindhoven
(1996); P. Brucker and S. Knust, *Complexity results for scheduling problems*,
http://www2.informatik.uni-osnabrueck.de/knust/class/ (single machine problems with non-negative
time-lags: `1|chains(lᵢⱼ); pᵢ = 1|C_max`). -/
public theorem chainsTimeLagsUnitMakespan_npComplete :
    Cslib.Complexity.NPComplete chainsTimeLagsUnitMakespanDec :=
  Cslib.Complexity.NPComplete.mk chainsTimeLagsUnitMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_chainsTimeLagsUnitMakespan)

end MetaMathlibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespan
