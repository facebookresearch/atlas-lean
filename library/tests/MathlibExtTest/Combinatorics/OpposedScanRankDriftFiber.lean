/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OpposedScanRankDriftFiber
import Mathlib.Tactic

/-!
# Opposite first-hit comparisons under rank-dependent drift (tests)

## References

* [S. P. Vadhan, *Pseudorandomness* (§2.3.3, p. 30)][vadhan2012pseudorandomness]
-/

namespace OpposedScanRankDriftFiberTest
open MathlibExt.Combinatorics.OpposedScanRankDriftFiber

example : delta (fun i : ℕ ↦ if i%2=0 then (1:ℝ) else -1) 3 id 1=3 := by
  norm_num [delta,Finset.sum_range_succ]

end OpposedScanRankDriftFiberTest
