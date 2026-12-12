/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomTiePanelDensityInverse
import Mathlib.Tactic

/-! # Blind panel wins with randomized ties

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent samples, p. 24; §6.1.2, finite masses, pp. 171–174. Vadhan studies independent samples and finite source masses. This tie-resolved panel experiment and inversion on a joint breakpoint grid are proved here. -/

open MathlibExt.Probability.RandomTiePanelDensityInverse
namespace RandomTiePanelDensityInverseTest
example : win (1/4) (3/4) 1=1/2 := by norm_num [win,Finset.sum_range_succ]
end RandomTiePanelDensityInverseTest
