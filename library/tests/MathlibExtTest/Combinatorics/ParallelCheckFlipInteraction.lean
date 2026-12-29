/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ParallelCheckFlipInteraction
import Mathlib.Tactic

/-! # Interaction of simultaneous parity-check updates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.5(3), pp. 161–162. Vadhan asks for an expander-code decoder and suggests parallel flips. The exact weighted syndrome potential correction here holds without any expansion or decoding assumption. -/

open MathlibExt.Combinatorics.ParallelCheckFlipInteraction Finset
namespace ParallelCheckFlipInteractionTest
-- Two coordinates touch a single failed check. Either separate flip fixes it, while
-- flipping both at once leaves its parity unchanged and gains nothing.
example : gains (fun _ : Unit ↦ (univ : Finset Bool)) (fun _ ↦ true) (fun _ ↦ 1) univ=(0,2) := by
  norm_num [gains,afterBatch,Fintype.sum_bool]
end ParallelCheckFlipInteractionTest
