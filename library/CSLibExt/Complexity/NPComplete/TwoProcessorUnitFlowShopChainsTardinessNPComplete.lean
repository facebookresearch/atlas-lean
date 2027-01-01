/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL TARDINESS WITH CHAINS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardiness

/-- **TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL TARDINESS WITH CHAINS is NP-complete.** The decision
problem TWO-PROCESSOR UNIT-TIME FLOW-SHOP TOTAL TARDINESS WITH CHAINS belongs to NP, and every
decision problem in NP reduces to it by a polynomial-time many-one reduction.

In the three-field notation this is `F2|pᵢⱼ = 1; chains|∑ Tᵢ`. An instance gives jobs with due
dates, each with a unit-time operation on the first of two machines and then one on the second,
precedence constraints forming chains, and a bound `K`. The question is whether some feasible
schedule has total tardiness at most `K`. Numbers are written in binary, and bitstrings that decode
to no well-formed instance are no-instances.

Source: P. Brucker and S. Knust, "Complexity results for single-machine problems with positive
finish-start time-lags", Computing 63 (1999), 299-316, doi:10.1007/s006070050036
(`F2|pᵢⱼ = 1, chains|∑ Tⱼ` is NP-hard in the strong sense). P. Brucker and S. Knust, *Complexity
results for scheduling problems*, Universität Osnabrück, table "Flow-shop problems without
preemption" (`F2|pᵢⱼ = 1; chains|∑ Tᵢ`, minimal NP-hard, credited to Brucker and Knust 1999). -/
public theorem twoProcessorUnitFlowShopChainsTardiness_npComplete :
    Cslib.Complexity.NPComplete twoProcessorUnitFlowShopChainsTardinessDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorUnitFlowShopChainsTardiness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorUnitFlowShopChainsTardiness)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitFlowShopChainsTardiness
