/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletionMemNP
import CSLibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletionSatDecPolyManyOneRedSingleServerUnitSetupTotalCompletion
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Total completion time on parallel machines with one server and unit setup times is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion

/-- The decision problem of bounding total completion time with a shared setup server, unit
setup times and the number of parallel machines given as input belongs to NP. Every decision
problem in NP reduces to it by a polynomial-time many-one reduction.

Source:
P. Brucker, C. Dhaenens-Flipo, S. Knust, S. A. Kravchenko and F. Werner, "Complexity results for
parallel machine problems with a single server", Journal of Scheduling 5 (2002), 429-457,
doi:10.1002/jos.120.
N. G. Hall, C. N. Potts and C. Sriskandarajah, "Parallel machine scheduling with a common
server", Discrete Applied Mathematics 102 (2000), 223-243, doi:10.1016/S0166-218X(99)00206-1
(the model).
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
class "Parallel machine problems with a single server" (`P;S1|s_i=1|ΣC_i`, minimal NP-hard in
the strong sense, citing Brucker et al. 2002). -/
public theorem singleServerUnitSetupTotalCompletion_npComplete :
    Cslib.Complexity.NPComplete singleServerUnitSetupTotalCompletionDec :=
  Cslib.Complexity.NPComplete.mk singleServerUnitSetupTotalCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_singleServerUnitSetupTotalCompletion)

end MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion
