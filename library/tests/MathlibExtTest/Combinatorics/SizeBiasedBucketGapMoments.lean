/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SizeBiasedBucketGapMoments
import Mathlib.Tactic

/-! # Signed load gaps from key and address probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.3, hash table addresses, pp. 66–67; §3.6, frequency moments, p. 76. Vadhan studies dictionary hashing and frequency moments. The size-biased load comparison and triangular inverse are proved here. -/

open MathlibExt.Combinatorics.SizeBiasedBucketGapMoments
namespace SizeBiasedBucketGapMomentsTest
example : gap (fun _ : Fin 1 ↦ (3:ℝ)) (fun _ ↦ 1) 1=0 := by norm_num [gap]
end SizeBiasedBucketGapMomentsTest
