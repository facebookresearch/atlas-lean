/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CyclicWitnessGapRootCompletion
import Mathlib.Tactic

/-!
# Completing circular priority witness incidences (tests)

## References

* [S. P. Vadhan, *Pseudorandomness* (§2.3.3, pp. 29–30)][vadhan2012pseudorandomness]
-/

namespace CyclicWitnessGapRootCompletionTest
open MathlibExt.Probability.CyclicWitnessGapRootCompletion

example : gaps 3 (fun _ _ ↦ 0) (fun i j k ↦ if (i,j,k)=(0,1,3) then 1 else 0) 0 3=(0,1) := by
  norm_num [gaps,Finset.sum_range_succ]

end CyclicWitnessGapRootCompletionTest
