/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.InterstagePermutationResetGauge
import Mathlib.Tactic

/-! # Relabel and reset interventions between two unobserved stages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transitions, p. 36. Vadhan represents walk transitions by matrices. Controlled relabeling between two unknown stages and the added reset are derived here. -/

namespace InterstagePermutationResetGaugeTest
open MathlibExt.Probability.InterstagePermutationResetGauge Matrix

example : through (1 : Matrix Bool Bool ℝ) 1 (!·) false true = 1 ∧
    through (1 : Matrix Bool Bool ℝ) 1 (fun _ ↦ false) false true = 0 := by
  have single (f : Bool → Bool) : through (1 : Matrix Bool Bool ℝ) 1 f =
      (fun i j ↦ if f i = j then 1 else 0) := by
    let R : Matrix Bool Bool ℝ := fun i j ↦ if f i = j then 1 else 0
    change 1 * R * 1 = R
    rw [Matrix.one_mul,Matrix.mul_one]
  rw [single,single]; norm_num

end InterstagePermutationResetGaugeTest
