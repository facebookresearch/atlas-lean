/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLatenessHardness
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLatenessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `OMPT|tree;p_ij=1|L_max` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLateness

/-- The unit-time multiprocessor-task open shop with tree precedence and a bound on maximum
lateness is NP-complete. -/
public theorem multiprocessorTaskOpenShopTreeLateness_npComplete :
    Cslib.Complexity.NPComplete multiprocessorTaskOpenShopTreeLatenessDec :=
  Cslib.Complexity.NPComplete.mk multiprocessorTaskOpenShopTreeLateness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multiprocessorTaskOpenShopTreeLateness)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLateness
