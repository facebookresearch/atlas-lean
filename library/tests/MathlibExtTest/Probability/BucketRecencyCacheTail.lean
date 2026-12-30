/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BucketRecencyCacheTail
import Mathlib.Tactic

/-! # Eviction tails in finite hash buckets

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2–3.5.3, Definition 3.21, p. 64 and static dictionary example, pp. 66–67. Vadhan describes collision avoidance for a static dictionary. This moving recency window and its exact counts require a uniform full hash table rather than pairwise independence alone. -/

open MathlibExt.Probability.BucketRecencyCacheTail Finset
namespace BucketRecencyCacheTailTest
-- Between two target accesses the same colliding competitor appears three times. It
-- occupies just one more-recent position, so this alone cannot evict a two-slot target.
example : (rivals (fun _ : Fin 3 ↦ false) 0 [1,1,1]).card=1 ∧
    (rivals (fun _ : Fin 3 ↦ false) 0 [1,2,1]).card=2 := by decide +kernel
end BucketRecencyCacheTailTest
