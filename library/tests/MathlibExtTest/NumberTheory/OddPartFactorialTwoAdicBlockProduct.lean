/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OddPartFactorialTwoAdicBlockProduct

/-!
# Tests for the odd part of a dyadic factorial as a product of odd blocks
-/

open MetaMathlibExt

-- The general form also covers `e = 0`, outside the source's range: `od(1!) = 1`.
example : oddPart (Nat.factorial (2 ^ 0)) = 1 := by
  simpa using oddPart_factorial_two_pow_eq_prod_oddProductBlock 0

-- At `e = 3`: `od(8!) = h(2)^2 h(3) = 3^2 * (5 * 7) = 315`.
example : oddPart (Nat.factorial (2 ^ 3)) = 315 := by
  rw [oddPart_factorial_eq_prod_h 3 (by decide)]
  decide

-- An independent check of the same value: `8! = 2^7 * 315` with `315` odd.
example : oddPart (Nat.factorial (2 ^ 3)) = 315 := by
  rw [show Nat.factorial (2 ^ 3) = 2 ^ 7 * 315 by decide]
  exact Nat.ordCompl_pow_mul_of_not_dvd 7 Nat.prime_two (by decide)
