/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AbsorbingWalkPayoffResidual
import Mathlib.Tactic

/-! # Residual certificates for absorbed walk payoffs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, finite walk rows and hitting times, pp. 35–36. Vadhan defines graph-walk probabilities and hitting times. Here the killed transition block, reward for exits and a supplied barrier give a posteriori error bounds for a proposed payoff. -/

open MathlibExt.Probability.AbsorbingWalkPayoffResidual
namespace AbsorbingWalkPayoffResidualTest
-- The surviving half of the mass continues, the rest exits and earns one.
-- The chance of receiving the reward before a two-step deadline is three quarters.
example : value (fun _ _ : Unit ↦ 1/2) (fun _ ↦ 1/2) (fun _ ↦ 0) 2 ()=3/4 := by
  norm_num [value]
end AbsorbingWalkPayoffResidualTest
