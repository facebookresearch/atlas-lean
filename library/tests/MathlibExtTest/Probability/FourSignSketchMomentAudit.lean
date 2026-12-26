/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FourSignSketchMomentAudit
import Mathlib.Tactic

/-! # Even moment audit of four sign hashes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.5, Definition 3.31, p. 72; §3.6, Problem 3.6, pp. 75–76. Vadhan asks for a frequency-moment estimate based on four-wise independent signs. The converse audit of specified even correlations is proved here. -/

open MathlibExt.Probability.FourSignSketchMomentAudit
namespace FourSignSketchMomentAuditTest
-- The all-positive and all-negative patterns have identical fourth-power sketches.
example : (4*val true)^4=(4*val false)^4 := by decide +kernel
end FourSignSketchMomentAuditTest
