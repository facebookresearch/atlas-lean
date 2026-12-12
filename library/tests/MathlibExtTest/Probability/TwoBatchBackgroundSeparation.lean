/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TwoBatchBackgroundSeparation
import Mathlib.Tactic

/-! # Blind background separation from repeated count measurements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent oracle samples, p. 24; §2.2.3, repetition, pp. 22–23. Vadhan uses independent samples and repetitions. Polynomial feasibility and uniqueness criteria for two batch sizes with a common additive background are proved here; no stochastic experiment is formalized. -/

open MathlibExt.Probability.TwoBatchBackgroundSeparation
namespace TwoBatchBackgroundSeparationTest
-- A deterministic unit contribution is a normalized count law.
example : Law (Polynomial.X : Polynomial ℝ) := by
  constructor; · intro k; rw [Polynomial.coeff_X]; split_ifs <;> norm_num
  simp
end TwoBatchBackgroundSeparationTest
