/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletionHardness
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO DEDICATED PROCESSORS WITH UNIT TIMES AND CHAINS, TOTAL COMPLETION TIME is NP-complete

## References

- J. A. Hoogeveen, S. L. van de Velde and B. Veltman, "Complexity of scheduling multiprocessor
  tasks with prespecified processor allocations", Discrete Applied Mathematics 55 (1994), 259-272,
  doi:10.1016/0166-218X(94)90012-4, Theorem 3.6.
- P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
  class "Multiprocessor task problems with dedicated processors" (`P2|chains;p_i=1;fix_i|ΣC_i`,
  minimal NP-hard in the strong sense).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletion

/-- The decision problem TWO DEDICATED PROCESSORS WITH UNIT TIMES AND CHAINS, TOTAL COMPLETION
TIME belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction to
it. -/
public theorem twoProcessorUnitDedicatedChainsTotalCompletion_npComplete :
    Cslib.Complexity.NPComplete twoProcessorUnitDedicatedChainsTotalCompletionDec :=
  Cslib.Complexity.NPComplete.mk twoProcessorUnitDedicatedChainsTotalCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoProcessorUnitDedicatedChainsTotalCompletion)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletion
