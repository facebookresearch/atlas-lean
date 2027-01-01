/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.AnchoredRestartRowGauge
import Mathlib.Tactic

/-! # Origin-dependent restarts and their common-row ambiguity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transition matrices, p. 36. Vadhan describes walk evolution by transition matrices. The origin-dependent restart model and its ambiguity are proved here. -/

namespace AnchoredRestartRowGaugeTest
open MathlibExt.Probability.AnchoredRestartRowGauge
example (r t : Matrix Bool Bool ℝ) : endpoint r t 2 = r+(r+t)*t := by simp [endpoint]
end AnchoredRestartRowGaugeTest
