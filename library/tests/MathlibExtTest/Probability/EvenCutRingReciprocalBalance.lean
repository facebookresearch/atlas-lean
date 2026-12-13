/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.EvenCutRingReciprocalBalance
import Mathlib.Tactic

/-! # Reciprocal balance behind local cut energies

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.4, pp. 31–32. Vadhan evaluates the expectation of a random cut. Incident squared-weight exposures here arise from removing a vertex before the variance measurement. -/

namespace EvenCutRingReciprocalBalanceTest
open MathlibExt.Probability.EvenCutRingReciprocalBalance

example : imbalance (fun _ : Unit ↦ 1) (fun _ ↦ 2) = 1/4 := by
  norm_num [imbalance]

end EvenCutRingReciprocalBalanceTest
