/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletionHardness
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# NP-completeness: two-machine open shops with multiprocessor tasks
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion

/-- Bounding total completion time in a two-machine open shop with multiprocessor tasks is
NP-complete. -/
public theorem multiprocessorTaskOpenShopTwoMachinesTotalCompletion_npComplete :
    Cslib.Complexity.NPComplete multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec :=
  Cslib.Complexity.NPComplete.mk multiprocessorTaskOpenShopTwoMachinesTotalCompletion_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multiprocessorTaskOpenShopTwoMachinesTotalCompletion)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion
