/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PuncturedCleanWindowSpectrum
import Mathlib.Tactic

/-! # Incomplete local counts of error-free windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, Definition 5.2, p. 133. Vadhan defines relative distance as a fraction of differing sites. The spatial clean-window completion criterion is derived here. -/

namespace PuncturedCleanWindowSpectrumTest
open MathlibExt.InformationTheory.PuncturedCleanWindowSpectrum

example : scan 0 1 0 0 [0,2] = (14,11,8,6,4,2) := by decide

end PuncturedCleanWindowSpectrumTest
