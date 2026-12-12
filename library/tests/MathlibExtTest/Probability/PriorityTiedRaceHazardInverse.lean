/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PriorityTiedRaceHazardInverse
import Mathlib.Tactic

/-! # Discrete competing clocks with unreported ties

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, independent binary trials, pp. 22–23; §2.3.1, sampling, p. 24. Vadhan uses independent repetitions and samples. The censored tie model and its identified hazard intervals are proved here. -/

open MathlibExt.Probability.PriorityTiedRaceHazardInverse
namespace PriorityTiedRaceHazardInverseTest
-- Two independent fair clocks within this bin, with a fair split conditional on a tie, credit each
-- cause three eighths.
example : credit (1/2) (1/2) (1/2)=(3/8,3/8) := by norm_num [credit]
end PriorityTiedRaceHazardInverseTest
