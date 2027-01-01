/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.DependenceRobustReporterBlend
import Mathlib.Tactic

/-! # Robust blending of two calibrated binary reporters

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.2.3, randomized decisions and repetition, pp. 22–23; §3.5.4, sampling second moments, pp. 68–69. Vadhan discusses independent decision repetitions and second moments. The uncertain-dependence model and the exact optimal calibrated blend are proved here. -/

open MathlibExt.Probability.DependenceRobustReporterBlend
namespace DependenceRobustReporterBlendTest
-- Nested marginals forbid a positive report from only the rarer reporter.
example : cells (1/4) (3/4) (1/4) true false = 0 := by norm_num [cells]
end DependenceRobustReporterBlendTest
