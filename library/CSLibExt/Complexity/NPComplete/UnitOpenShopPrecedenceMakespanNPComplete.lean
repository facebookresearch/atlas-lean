/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespanHardness
import CSLibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# UNIT-TIME OPEN SHOP WITH PRECEDENCE, MAKESPAN is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespan

/-- **UNIT-TIME OPEN SHOP WITH PRECEDENCE, MAKESPAN is NP-complete.** The decision problem UNIT-TIME
OPEN SHOP WITH PRECEDENCE, MAKESPAN belongs to NP, and every decision problem in NP reduces to it by
a polynomial-time many-one reduction.

In the three-field notation this is `O|p_ij=1;prec|C_max`. An instance gives a number `m ≥ 1` of
machines, jobs, each with one unit-time operation on every machine, in any order, acyclic precedence
constraints on the jobs, and a bound `K`. The question is whether some feasible schedule has
makespan at most `K`. Numbers are written in binary, and bitstrings that decode to no well-formed
instance are no-instances.

Source: P. Brucker and S. Knust, *Complexity results for scheduling problems*, classification tables
(class "Open-shop problems without preemption", minimal NP-hard entry `O | p_ij = 1; prec | C_max`,
NP-hard in the strong sense, credited to Timkovsky (2003)). V. G. Timkovsky, "Identical parallel
machines vs. unit-time shops and preemptions vs. chains in scheduling complexity", European Journal
of Operational Research 149(2) (2003), 355-376, doi:10.1016/S0377-2217(02)00767-1. -/
public theorem unitOpenShopPrecedenceMakespan_npComplete :
    Cslib.Complexity.NPComplete unitOpenShopPrecedenceMakespanDec :=
  Cslib.Complexity.NPComplete.mk unitOpenShopPrecedenceMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_unitOpenShopPrecedenceMakespan)

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopPrecedenceMakespan
