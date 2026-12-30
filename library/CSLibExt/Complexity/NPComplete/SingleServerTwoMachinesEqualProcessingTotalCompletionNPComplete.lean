/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletionHardness
import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Total completion time on two machines with one server and equal processing times is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletion

/-- The decision problem of bounding total completion time on two machines with a shared setup
server and equal processing times belongs to NP. Every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

Source:
P. Brucker, C. Dhaenens-Flipo, S. Knust, S. A. Kravchenko and F. Werner, "Complexity results for
parallel machine problems with a single server", Journal of Scheduling 5 (2002), 429-457,
doi:10.1002/jos.120.
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
class "Parallel machine problems with a single server" (`P2;S1|p_i=p|ΣC_i`, minimal NP-hard,
citing Brucker et al. 2002). -/
public theorem singleServerTwoMachinesEqualProcessingTotalCompletion_npComplete :
    Cslib.Complexity.NPComplete singleServerTwoMachinesEqualProcessingTotalCompletionDec :=
  Cslib.Complexity.NPComplete.mk singleServerTwoMachinesEqualProcessingTotalCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_singleServerTwoMachinesEqualProcessingTotalCompletion)

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletion
