/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ParallelBucketFirstReadProfiles
import Mathlib.Tactic

/-! # Reconstructing two hidden lookup orders from simultaneous discoveries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static bucket lookups, pp. 66–67. Vadhan discusses static hash buckets. The parallel discovery calendar and its exact multiplicity of ordered scan pairs are proved here. -/

namespace ParallelBucketFirstReadProfilesTest
open MathlibExt.Combinatorics.ParallelBucketFirstReadProfiles
example : ways [2,1,0] 0 0=6 ∧ ways [0,2] 0 0=0 := by decide
end ParallelBucketFirstReadProfilesTest
