/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.AffineAddressTriangleProducts
import Mathlib.Tactic

/-! # Three product readings from an affine address map

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.2, Construction 3.23 and Proposition 3.24, pp. 64–65. Vadhan recovers affine coefficients from two named outputs. The product-only measurements and the exact ambiguity are proved here. -/

namespace AffineAddressTriangleProductsTest
open MathlibExt.Combinatorics.AffineAddressTriangleProducts
-- The keys 0, 1 and 3/4 with the addresses 2, 6 and 5: only a common change of sign is left open.
example (u v : ℚ) (first : u*v = 12) (second : u*AffineMap.lineMap u v (3/4 : ℚ) = 10)
    (third : v*AffineMap.lineMap u v (3/4 : ℚ) = 30) : (u = 2 ∧ v = 6) ∨ (u = -2 ∧ v = -6) := by
  have five : AffineMap.lineMap (2 : ℚ) 6 (3/4 : ℚ) = (5 : ℚ) := by
    norm_num [AffineMap.lineMap_apply_ring]
  refine ((identify (3/4 : ℚ) (by norm_num) (by norm_num)).1 u v 2 6).mp ?_
  change (u*v,u*AffineMap.lineMap u v (3/4 : ℚ),v*AffineMap.lineMap u v (3/4 : ℚ)) =
    ((2 : ℚ)*6,2*AffineMap.lineMap (2 : ℚ) 6 (3/4 : ℚ),6*AffineMap.lineMap (2 : ℚ) 6 (3/4 : ℚ))
  rw [first,second,third,five]; norm_num
end AffineAddressTriangleProductsTest
