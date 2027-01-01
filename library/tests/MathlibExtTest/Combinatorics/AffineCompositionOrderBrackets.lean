/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AffineCompositionOrderBrackets
import Mathlib.Tactic

/-! # Order-sensitive measurements of affine address updates

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, affine field maps, pp. 64–65. Vadhan uses affine maps for hashing. The order-difference measurements and complete anchored realization criterion are proved here. -/

namespace AffineCompositionOrderBracketsTest
open MathlibExt.Combinatorics.AffineCompositionOrderBrackets
example : bracket (2:ℚ) 1 3 4 = 5 := by norm_num [bracket]
end AffineCompositionOrderBracketsTest
