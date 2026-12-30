/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoMachineChainTardiness.Hardness
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# `OMPT2|chains;p_ij=1|ΣT_i` is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

/-- The two-machine unit-time multiprocessor-task open shop with chain precedence and a bound on
total tardiness is NP-complete. -/
public theorem multiprocessorTaskOpenShopChainsTardiness_npComplete :
    Cslib.Complexity.NPComplete multiprocessorTaskOpenShopChainsTardinessDec :=
  Cslib.Complexity.NPComplete.mk multiprocessorTaskOpenShopChainsTardiness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_multiprocessorTaskOpenShopChainsTardiness)

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness
