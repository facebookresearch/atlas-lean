/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletionHardness
import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletionMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for the hardness of the two-processor MPT open shop with total completion time

The reduction from SAT makes `OMPT2||ΣC_i` NP-hard, and NP-complete with its membership in NP.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion

open Cslib.Complexity
open MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion

-- Every language in NP reduces to the open-shop problem.
example : NPHard multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec :=
  .of_polyManyOneRed CookLevin.Hardness.satDec_npHard
    satDec_polyManyOneRed_multiprocessorTaskOpenShopTwoMachinesTotalCompletion

-- Hardness and membership in NP concern the same decision problem.
example : NPComplete multiprocessorTaskOpenShopTwoMachinesTotalCompletionDec :=
  .mk multiprocessorTaskOpenShopTwoMachinesTotalCompletion_mem_NP
    (.of_polyManyOneRed CookLevin.Hardness.satDec_npHard
      satDec_polyManyOneRed_multiprocessorTaskOpenShopTwoMachinesTotalCompletion)

end CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskOpenShopTwoMachinesTotalCompletion
