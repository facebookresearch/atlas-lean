/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ThreePartitionNPComplete

/-!
# 3-PARTITION is NP-complete: tests
-/

namespace CSLibExtTest.Complexity.NPComplete.ThreePartitionNPComplete

open MetaMathlibExt.Complexity.NPComplete.ThreePartition

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete threePartitionDec :=
  threePartition_npComplete

-- The same statement with the complexity library's NP-completeness predicate.
example : Cslib.Complexity.NPComplete threePartitionDec :=
  threePartition_npComplete

example : Cslib.Complexity.NPHard threePartitionDec :=
  threePartition_npComplete.2

end CSLibExtTest.Complexity.NPComplete.ThreePartitionNPComplete
