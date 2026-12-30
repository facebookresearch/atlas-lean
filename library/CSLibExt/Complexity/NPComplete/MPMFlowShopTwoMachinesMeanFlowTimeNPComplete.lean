/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTimeSatDecPolyManyOneRedMpmFlowShopTwoMachinesMeanFlowTime
import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTimeMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-MACHINE MULTI-PURPOSE MACHINE FLOW SHOP, MEAN FLOW TIME is NP-complete

## References

- M. R. Garey, D. S. Johnson and R. Sethi, "The complexity of flowshop and jobshop scheduling",
  Mathematics of Operations Research 1 (1976), 117-129, doi:10.1287/moor.1.2.117 (the two-machine
  flow shop `F2||∑ Cᵢ`, of which this problem is a generalization).
- P. Brucker, *Scheduling Algorithms*, 4th ed., Springer (2004), Chapter 10 (the MPM flow shop
  model).
- P. Brucker and S. Knust, *Complexity results for scheduling problems* (shop problems with
  multipurpose machines: `FMPM2||∑ Cᵢ`, minimal NP-hard in the strong sense, Garey et al. (1976)).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTime

/-- The decision problem TWO-MACHINE MULTI-PURPOSE MACHINE FLOW SHOP, MEAN FLOW TIME belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it. -/
public theorem mpmFlowShopTwoMachinesMeanFlowTime_npComplete :
    Cslib.Complexity.NPComplete mpmFlowShopTwoMachinesMeanFlowTimeDec :=
  Cslib.Complexity.NPComplete.mk mpmFlowShopTwoMachinesMeanFlowTime_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_mpmFlowShopTwoMachinesMeanFlowTime)

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesMeanFlowTime
