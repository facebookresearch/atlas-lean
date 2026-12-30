/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletionHardness
import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Total completion time on two machines with one server and equal setup times is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletion

/-- The decision problem of bounding total completion time on two machines with a shared setup
server and equal setup times belongs to NP. Every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

Source:
N. G. Hall, C. N. Potts and C. Sriskandarajah, "Parallel machine scheduling with a common
server", Discrete Applied Mathematics 102 (2000), 223-243, doi:10.1016/S0166-218X(99)00206-1.
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
class "Parallel machine problems with a single server" (`P2;S1|s_i=s|ΣC_i`, minimal NP-hard in
the strong sense, citing Hall et al. 2000). -/
public theorem singleServerTwoMachinesEqualSetupTotalCompletion_npComplete :
    Cslib.Complexity.NPComplete singleServerTwoMachinesEqualSetupTotalCompletionDec :=
  Cslib.Complexity.NPComplete.mk singleServerTwoMachinesEqualSetupTotalCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_singleServerTwoMachinesEqualSetupTotalCompletion)

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupTotalCompletion
