/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LatentPanelQuarticSwitch
import Mathlib.Tactic

/-! # Extremal reliability laws for a four-vote threshold

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3), §2.2.3, Theorem 2.21, p. 22. Vadhan
discusses independent repetitions and gives a concentration bound. The shared latent reliability,
its two-moment constraint, and the sharp optimizer are local. -/

namespace LatentPanelQuarticSwitchTest
open MathlibExt.Probability.LatentPanelQuarticSwitch

example : ∃ a b z : ℝ, 0 ≤ a ∧ a < (1/2 : ℝ) ∧ (1/2 : ℝ) < b ∧
    b ≤ 1 ∧ 0 < z ∧ z < 1 ∧ (1-z)*a+z*b=1/2 ∧ (1-z)*a^2+z*b^2=3/8 ∧
    a=0 ∧ 2/3≤b := by
  simpa only [show ¬ ((3/8:ℝ) < 2*(1/2)/3) by norm_num, ite_false] using
    (sites (m := 1/2) (s := 3/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

end LatentPanelQuarticSwitchTest
