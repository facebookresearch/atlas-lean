/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.StickySeedRunSwapMeter
import Mathlib.Tactic

/-! # Calibrating an unmarked reused seed by order contrasts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2, independent repetition, p. 19. Vadhan amplifies one-sided tests by independent repetition. The sticky common seed, disjoint classes and composition-matched inverse are derived here. -/

namespace StickySeedRunSwapMeterTest
open MathlibExt.Probability.StickySeedRunSwapMeter

example : contrast (1/2) 1 (1/3) (1/4) 0=1/48 ∧ contrast (1/2) 1 (1/3) (1/4) 1=1/72 := by
  norm_num [contrast]

end StickySeedRunSwapMeterTest
