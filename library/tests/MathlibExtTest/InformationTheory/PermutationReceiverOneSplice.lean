/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PermutationReceiverOneSplice
import Mathlib.Tactic

/-! # A bijective receiver between cyclic permutation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance as a fraction of differing coordinates. Here counts are used and a receiver must itself use each symbol once. -/

namespace PermutationReceiverOneSpliceTest
open MathlibExt.InformationTheory.PermutationReceiverOneSplice

example : splice 5 2 5=2 ∧ splice 5 2 4=5 ∧ splice 5 2 1=1 := by decide

end PermutationReceiverOneSpliceTest
