/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespanHardness
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespanMultiprocessorTaskOpenShopPrecedenceMakespanMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `OMPT|prec;p_ij=1|C_max` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespan

/-- The unit-time multiprocessor-task open shop with precedence constraints and a makespan bound
is NP-complete. -/
public theorem multiprocessorTaskOpenShopPrecedenceMakespan_npComplete :
    Cslib.Complexity.NPComplete multiprocessorTaskOpenShopPrecedenceMakespanDec :=
  Cslib.Complexity.NPComplete.mk multiprocessorTaskOpenShopPrecedenceMakespan_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multiprocessorTaskOpenShopPrecedenceMakespan)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopPrecedenceMakespan
