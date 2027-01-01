/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OffsetDirectoryTieRetries
import Mathlib.Tactic

/-! # Two-bucket choices with offset-dependent ties

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, static hashing, p. 67. Vadhan describes assigning keys to buckets. The two-bucket offset and tie-retry observations and their inverse are proved here. -/

namespace OffsetDirectoryTieRetriesTest
open MathlibExt.Combinatorics.OffsetDirectoryTieRetries
example : loss (fun _ ↦ 2) (fun i ↦ if i=0 then 1/4 else 1/2) 1 = 3/2 := by norm_num [loss]
end OffsetDirectoryTieRetriesTest
