/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ResetRingOrderMultiplicity
import Mathlib.Tactic

/-! # Two simultaneous restart-inflow limits on a hidden ring

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336, §2.4.2, Definition 2.50
and Lemma 2.51, p. 37. Vadhan studies probability transport on regular walks. Counting insertion
histories of hidden cyclic orders with two restart-inflow limits is local. -/

namespace ResetRingOrderMultiplicityTest
open MathlibExt.Probability.ResetRingOrderMultiplicity

example : let h := fun i : ℕ ↦ if i = 2 then 1 else 0
    predecessor 3 h 0 = 2 ∧ predecessor 3 h 1 = 3 := by
  norm_num [predecessor,Equiv.swap_apply_def]

end ResetRingOrderMultiplicityTest
