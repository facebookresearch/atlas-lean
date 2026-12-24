/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletionNPComplete

/-!
# Tests for `multipurposeParallelTwoMachinesChainsTotalCompletion_npComplete`

The theorem gives NP-completeness in both of the library's forms, and NP-hardness.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace MultipurposeParallelTwoMachinesChainsTotalCompletionNPComplete

open MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelTwoMachinesChainsTotalCompletion

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
    multipurposeParallelTwoMachinesChainsTotalCompletionDec :=
  multipurposeParallelTwoMachinesChainsTotalCompletion_npComplete

example : Cslib.Complexity.NPComplete multipurposeParallelTwoMachinesChainsTotalCompletionDec :=
  multipurposeParallelTwoMachinesChainsTotalCompletion_npComplete

example : Cslib.Complexity.NPHard multipurposeParallelTwoMachinesChainsTotalCompletionDec :=
  multipurposeParallelTwoMachinesChainsTotalCompletion_npComplete.2

end MultipurposeParallelTwoMachinesChainsTotalCompletionNPComplete
end CSLibExtTest.Complexity.NPComplete
