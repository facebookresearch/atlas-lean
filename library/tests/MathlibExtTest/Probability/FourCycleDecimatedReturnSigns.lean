/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FourCycleDecimatedReturnSigns
import Mathlib.Tactic

/-! # Decimated return data for a four-residue walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, walk transitions, p. 36; §2.4.3, spectral modes, pp. 38–39. Vadhan represents walks by transition matrices and studies spectral modes. This five-lag inverse for a directed circulant walk is derived here. -/

namespace FourCycleDecimatedReturnSignsTest
open MathlibExt.Probability.FourCycleDecimatedReturnSigns

example : (evenReads (1/2) (1/4) (1/4)).1=1/4 := by norm_num [evenReads]

end FourCycleDecimatedReturnSignsTest
