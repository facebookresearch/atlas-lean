/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ThirdColumnNearestBalance
import Mathlib.Tactic

/-! # Least edits to a proposed third bit column

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5, pairwise independence and random bits, pp. 62–65. Vadhan constructs pairwise-independent random bits. The constrained nearest-column repair and its median interval are proved here. -/

namespace ThirdColumnNearestBalanceTest
open MathlibExt.InformationTheory.BlockShuffleHammingSpectrum (mismatch)
example : (mismatch ({0,1} : Finset (Fin 4)) {1,2,3} : ℤ)=3 := by decide
end ThirdColumnNearestBalanceTest
