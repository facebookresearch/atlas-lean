/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ReversedSwapTripleCredit
import Mathlib.Tactic

/-! # Recovering two- and three-witness credit under hidden scan reversal

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.3, first satisfied clause, p. 30. Vadhan assigns satisfying inputs to their earliest satisfied clause. This sparse order perturbation audit with a hidden reversal rate is derived here. -/

namespace ReversedSwapTripleCreditTest
open MathlibExt.Probability.ReversedSwapTripleCredit

example : transfer 1 (fun _ : Bool ↦ 2) (1/2) ∅-transfer 1 (fun _ : Bool ↦ 2) (1/2) {true}=2 := by
  norm_num [transfer,Fintype.sum_bool]

end ReversedSwapTripleCreditTest
