/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FourProbeErasureGapDesign
import Mathlib.Tactic

/-! # Four interior probes with an unreported reading

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.3.1, Computational Problem 2.23, p. 24. Vadhan poses uniform oracle averaging. The erased-probe spacing problem for the continuous tent-area envelope is solved here. -/

namespace FourProbeErasureGapDesignTest
open MathlibExt.Probability.FourProbeErasureGapDesign

example : (bounds 1 0 2 0 1).2.1=6 := by norm_num [bounds]

end FourProbeErasureGapDesignTest
