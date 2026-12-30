/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespanMemNP
import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespanSatDecPolyManyOneRedSingleServerTwoMachinesUnitSetupMakespan
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Makespan on two machines with one server and unit setup times is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespan

/-- The decision problem of bounding the makespan on two machines with a shared setup server and
unit setup times belongs to NP. Every decision problem in NP reduces to it by a polynomial-time
many-one reduction.

Source:
S. A. Kravchenko and F. Werner, "Parallel machine scheduling problems with a single server",
Mathematical and Computer Modelling 26 (1997), 1-11, doi:10.1016/S0895-7177(97)00236-7.
N. G. Hall, C. N. Potts and C. Sriskandarajah, "Parallel machine scheduling with a common
server", Discrete Applied Mathematics 102 (2000), 223-243, doi:10.1016/S0166-218X(99)00206-1.
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
class "Parallel machine problems with a single server" (`P2;S1|s_i=1|C_max`, NP-hard and maximal
pseudo-polynomially solvable, citing Hall et al. 2000 and Kravchenko and Werner 1997). -/
public theorem singleServerTwoMachinesUnitSetupMakespan_npComplete :
    Cslib.Complexity.NPComplete singleServerTwoMachinesUnitSetupMakespanDec :=
  Cslib.Complexity.NPComplete.mk singleServerTwoMachinesUnitSetupMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_singleServerTwoMachinesUnitSetupMakespan)

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespan
