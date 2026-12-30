/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CrossedAffineProductReadings
import Mathlib.Tactic

/-! # Oriented products of two affine address maps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Construction 3.23, affine hashing, p. 65. Vadhan uses one random affine map to hash keys. The four readings for two deterministic maps and the reciprocal scaling characterization are proved here. -/

namespace CrossedAffineProductReadingsTest
open MathlibExt.Combinatorics.CrossedAffineProductReadings
example : reads (2:ℚ) 1 2 3 4=reads 2 2 4 (3/2) 2 := by norm_num [reads]
end CrossedAffineProductReadingsTest
