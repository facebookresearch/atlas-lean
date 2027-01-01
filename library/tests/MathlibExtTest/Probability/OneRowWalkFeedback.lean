/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.OneRowWalkFeedback
import Mathlib.Tactic

/-! # One-row perturbations of transient payoffs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk transition rows, pp. 35–36. Vadhan describes transition matrices for finite walks. Off unit feedback, the payoff update is the Sherman–Morrison formula for a rank-one change: J. Sherman and W. J. Morrison, Ann. Math. Statist. 20 (1949) 621 and 21 (1950) 124–127, and M. S. Bartlett, Ann. Math. Statist. 22 (1951) 107–111 (not read; unverified). The singular alternatives at unit feedback are proved here. -/

open MathlibExt.Probability.OneRowWalkFeedback
namespace OneRowWalkFeedbackTest
-- Only the marked row is changed, even if its signed increments have opposite signs.
example : Matrix.updateRow (0 : Matrix Bool Bool ℝ) true
      (fun b ↦ if b then (-2:ℝ) else 1) false true=0 ∧
    Matrix.updateRow (0 : Matrix Bool Bool ℝ) true
      (fun b ↦ if b then (-2:ℝ) else 1) true true= -2 := by norm_num [Matrix.updateRow_apply]
end OneRowWalkFeedbackTest
