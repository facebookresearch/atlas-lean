/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletionHardness
import CSLibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletionO3UnitChainsWeightedCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# THREE-MACHINE UNIT-TIME OPEN SHOP WITH CHAINS, WEIGHTED COMPLETION TIME is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion

/-- **THREE-MACHINE UNIT-TIME OPEN SHOP WITH CHAINS, WEIGHTED COMPLETION TIME is NP-complete.** The
decision problem THREE-MACHINE UNIT-TIME OPEN SHOP WITH CHAINS, WEIGHTED COMPLETION TIME belongs to
NP, and every decision problem in NP reduces to it by a polynomial-time many-one reduction.

In the three-field notation this is `O3|p_ij=1;chains|Σw_iC_i`. An instance gives jobs with weights,
each with one unit-time operation on each of three machines, in any order, precedence constraints
forming chains, and a bound `K`. The question is whether some feasible schedule has total weighted
completion time at most `K`. Numbers are written in binary, and bitstrings that decode to no
well-formed instance are no-instances.

Source: P. Brucker and S. Knust, *Complexity results for scheduling problems*, class `o_nop` (open
shop problems without preemption), entry `O3|p_ij=1;chains|Σw_iC_i` (minimal NP-hard in the strong
sense, citing Timkovsky 2003). V. G. Timkovsky, "Identical parallel machines vs. unit-time shops and
preemptions vs. chains in scheduling complexity", European Journal of Operational Research 149
(2003), 355-376, doi:10.1016/S0377-2217(02)00767-1 (abstract only; the full text was not available).
-/
public theorem o3UnitChainsWeightedCompletion_npComplete :
    Cslib.Complexity.NPComplete o3UnitChainsWeightedCompletionDec :=
  Cslib.Complexity.NPComplete.mk o3UnitChainsWeightedCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_o3UnitChainsWeightedCompletion)

end MetaMathlibExt.Complexity.NPComplete.O3UnitChainsWeightedCompletion
