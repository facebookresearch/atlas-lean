/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletionHardness
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: two-machine unit-time open shops with multiprocessor tasks and chains
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletion

/-- Bounding total weighted completion time in a two-machine open shop with chains of unit-time
multiprocessor tasks is NP-complete. -/
public theorem multiprocessorTaskOpenShopChainsWeightedCompletion_npComplete :
    Cslib.Complexity.NPComplete multiprocessorTaskOpenShopChainsWeightedCompletionDec :=
  Cslib.Complexity.NPComplete.mk multiprocessorTaskOpenShopChainsWeightedCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multiprocessorTaskOpenShopChainsWeightedCompletion)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletion
