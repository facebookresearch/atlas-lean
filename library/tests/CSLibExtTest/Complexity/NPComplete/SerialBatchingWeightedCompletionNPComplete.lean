/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SerialBatchingWeightedCompletionNPComplete

/-!
# Tests for SERIAL BATCHING, WEIGHTED COMPLETION TIME is NP-complete
-/

namespace CSLibExtTest.Complexity.NPComplete.SerialBatchingWeightedCompletionNPComplete

open MetaMathlibExt.Complexity.NPComplete.SerialBatchingWeightedCompletion

-- The statement in the form of the canonical NP-completeness definition.
example : Cslib.Complexity.NPComplete serialBatchingWeightedCompletionDec :=
  serialBatchingWeightedCompletion_npComplete

-- Membership in NP alone.
example : serialBatchingWeightedCompletionDec ∈ Cslib.Complexity.NP :=
  serialBatchingWeightedCompletion_npComplete.1

-- NP-hardness alone: every decision problem in NP reduces to the problem.
example : Cslib.Complexity.NPHard serialBatchingWeightedCompletionDec :=
  serialBatchingWeightedCompletion_npComplete.2

end CSLibExtTest.Complexity.NPComplete.SerialBatchingWeightedCompletionNPComplete
