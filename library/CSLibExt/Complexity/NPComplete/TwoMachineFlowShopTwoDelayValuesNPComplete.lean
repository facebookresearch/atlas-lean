/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValuesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValuesSatDecPolyManyOneRedTwoMachineFlowShopTwoDelayValues
import CSLibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValuesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-MACHINE FLOW SHOP WITH TWO DELAY VALUES is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues

/-- **TWO-MACHINE FLOW SHOP WITH TWO DELAY VALUES is NP-complete.** The decision problem on
bitstrings belongs to NP, and every decision problem in NP reduces to it by a polynomial-time
many-one reduction.

Source: W. Yu, *The two-machine flow shop problem with delays and the one-machine total
tardiness problem*, PhD thesis, Technische Universiteit Eindhoven (1996), Chapter 2, Theorem 1.

Source: P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität
Osnabrück (online tables), class "Flow-shop problems with transportation delays" (records the
problem `F2|tⱼ ∈ {T₁, T₂}|Cmax` as minimal NP-hard, citing Yu (1996)). -/
public theorem twoMachineFlowShopTwoDelayValues_npComplete :
    Cslib.Complexity.NPComplete twoMachineFlowShopTwoDelayValuesDec :=
  Cslib.Complexity.NPComplete.mk twoMachineFlowShopTwoDelayValues_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoMachineFlowShopTwoDelayValues)

end MetaMathlibExt.Complexity.NPComplete.TwoMachineFlowShopTwoDelayValues
