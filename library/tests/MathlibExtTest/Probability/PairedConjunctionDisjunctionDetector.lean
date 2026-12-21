/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.PairedConjunctionDisjunctionDetector
import Mathlib.Tactic

/-! # Calibrating one detector with paired AND and OR reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, independent finite draws, pp. 24–25; §3.5, pairwise tests, pp. 64, 68–69. Vadhan analyzes independent draws and pair statistics. The mixed logical probes and unknown common detector inverse are proved here. -/

namespace PairedConjunctionDisjunctionDetectorTest
open MathlibExt.Probability.PairedConjunctionDisjunctionDetector
example : readout (1/4) (1/2) (1/3) (3/4) = (3/8,2/3) := by norm_num [readout]
end PairedConjunctionDisjunctionDetectorTest
