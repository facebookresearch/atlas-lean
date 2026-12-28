/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.StrideThreeRootGapPlacement

/-!
# Tests for short-gap contributions to a paired root test

## References

* [S. P. Vadhan, *Pseudorandomness* (§2.1, Lemma 2.4, p. 14)][vadhan2012pseudorandomness]
-/

namespace StrideThreeRootGapPlacementTest
open MathlibExt.Combinatorics.StrideThreeRootGapPlacement

example : score 5 {0,1} {0,1}=3 ∧ score 5 {0,1} {0,1,2}=4 := by decide

end StrideThreeRootGapPlacementTest
