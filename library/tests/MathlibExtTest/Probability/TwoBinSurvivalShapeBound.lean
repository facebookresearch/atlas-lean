/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.TwoBinSurvivalShapeBound
import Mathlib.Tactic

/-! # A reversible survival clock diagnosed by its first two bins

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.2, walk avoidance and restricted transition matrices, pp. 93–97. Vadhan studies walks remaining in a set by restricted transition matrices. This two-bin diagnostic and its quantitative error bound are proved here. -/

open MathlibExt.Probability.TwoBinSurvivalShapeBound
namespace TwoBinSurvivalShapeBoundTest
-- Constant half survival gives one quarter survival after two steps.
example : live (fun _ _ : Unit ↦ (1/2:ℝ)) 2 ()=1/4 := by norm_num [live]
end TwoBinSurvivalShapeBoundTest
