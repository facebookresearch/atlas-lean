/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnlabelledShockTieInvolution
import Mathlib.Tactic

/-! # Tie-only races in a common shock environment

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, pp. 22–23. Vadhan repeats independent randomized decisions. Here repeated ticks also have a common shock; winner identities and stopping times are suppressed. -/

namespace UnlabelledShockTieInvolutionTest
open MathlibExt.Probability.UnlabelledShockTieInvolution

example : odds (1/3) 1 2 = odds (1/3) (1/4) (1/8) := by norm_num [odds]

end UnlabelledShockTieInvolutionTest
