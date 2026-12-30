/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SelfReversalPricePartition
import Mathlib.Tactic

/-! # Weighted self-reversal bills

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a fraction of differing sites. The inverse problem for self-reversal of unknown words with positive site prices is derived here. -/

namespace SelfReversalPricePartitionTest
open MathlibExt.InformationTheory.SelfReversalPricePartition

example : bill (fun i ↦ i%3) (fun i ↦ (i:ℝ)+1) 0 3=4 := by norm_num [bill]

end SelfReversalPricePartitionTest
