/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwoNPComplete
import CSLibExt.Computability.Complexity.Defs

/-!
# PARTITION INTO TWO PERFECT MATCHINGS is NP-complete: tests

The theorem in the form of `KeyTheorems.Mahaney`, the same statement in the form of
`Cslib.Complexity.NPComplete`, and NP-hardness as its second half.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwoNPComplete

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo

example : MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete
    partitionIntoPerfectMatchingsTwoDec :=
  partitionIntoPerfectMatchingsTwo_npComplete

example : Cslib.Complexity.NPComplete partitionIntoPerfectMatchingsTwoDec :=
  partitionIntoPerfectMatchingsTwo_npComplete

example : Cslib.Complexity.NPHard partitionIntoPerfectMatchingsTwoDec :=
  partitionIntoPerfectMatchingsTwo_npComplete.2

end CSLibExtTest.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwoNPComplete
