/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BalancedOrientationReportOrbits
import Mathlib.Tactic

/-! # Balanced words with unknown orientation and polarity

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definitions 5.1–5.2, pp. 132–133. Vadhan defines fixed-length words and aligned Hamming distance. The orientation-polarity report classification is proved here. -/

open MathlibExt.InformationTheory.BalancedOrientationReportOrbits
namespace BalancedOrientationReportOrbitsTest
-- Opposite halves produce two distinct reports, regardless of which one is reported first.
example : (reports ({true} : Finset Bool) {false}).card=2 := by decide +kernel
end BalancedOrientationReportOrbitsTest
