/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedArmContrastDesign
import Mathlib.Tactic

/-! # Variance and pairing for randomized two-arm contrasts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, bounded oracle sampling, p. 24; §3.5.4, pairwise-independent variance, pp. 68–69. Vadhan expands variances of sampled scores. The opposite-arm pairing design and its ordering rule are proved here. -/

open MathlibExt.Probability.PairedArmContrastDesign
namespace PairedArmContrastDesignTest
-- A positive sign reads treatment from the first subject and control from the second.
example : contrast (fun _ : Unit ↦ 8) (fun _ ↦ 3) (fun _ ↦ 5) (fun _ ↦ 2)
    (Equiv.refl Unit) (fun _ ↦ 1)=6 := by norm_num [contrast]
end PairedArmContrastDesignTest
