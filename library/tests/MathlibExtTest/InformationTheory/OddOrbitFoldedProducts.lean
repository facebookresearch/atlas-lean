/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OddOrbitFoldedProducts
import Mathlib.Tactic

/-! # Odd-orbit rigidity of folded product measurements

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.2.4, Construction 5.23, folded evaluations, pp. 147–148. Vadhan groups consecutive multiplicative evaluations. The product-only readout and its orbit-parity obstruction are derived here. -/

namespace OddOrbitFoldedProductsTest
open MathlibExt.InformationTheory.OddOrbitFoldedProducts
example : readout (-1) 3 (Polynomial.X+1 : Polynomial ℚ)=
    readout (-1) 3 (Polynomial.X-1 : Polynomial ℚ) := by norm_num [readout]
-- The multiplier 1 has odd order; the obstruction uses the other multiplier -1.
example (x : ℚ) : readout (-1) x (Polynomial.X^1+1 : Polynomial ℚ)=
    readout (-1) x (Polynomial.X^1-1 : Polynomial ℚ) :=
  ((rigid 0 0 (1:ℚ) one_ne_zero 0 0 (by simp) (by simp) (by simp) {1} (by simp)).2 (-1) 1
    one_pos (by simp) two_ne_zero).2.2 x
end OddOrbitFoldedProductsTest
