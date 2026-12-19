/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.MinusculePolynomialEvalOne
import Mathlib.Tactic.NormNum

/-!
# Minuscule polynomials at one checks

1. The formula's value at $n = 3$ is $(3 - 1)\, 2^3 = 16$, which is the value at one of the explicit
   polynomial $N_3(x) = 8x + 8x^2$; the same holds at $n = 2$ with $N_2(x) = 2x$.
2. The theorem gives $N_3(1) = 16$.
3. At $n = 1$ the exponent $2n - 3 = -1$ is negative, and the theorem gives $N_1(1) = 0$.
-/

open MetaMathlibExt Polynomial

namespace MathlibExtTest.Combinatorics.Enumerative.MinusculePolynomialEvalOne

-- 1. The formula agrees with the explicit polynomials.
example : (minusculePolynomialA 3).eval 1 = ((3 : ℕ) - 1 : ℚ) * 2 ^ ((2 * (3 : ℕ) : ℤ) - 3) := by
  rw [minusculePolynomialA_three]
  norm_num

example : (minusculePolynomialA 2).eval 1 = ((2 : ℕ) - 1 : ℚ) * 2 ^ ((2 * (2 : ℕ) : ℤ) - 3) := by
  rw [minusculePolynomialA_two]
  norm_num

-- 2. The theorem at `n = 3`.
example : (minusculePolynomialA 3).eval 1 = 16 := by
  rw [minusculePolynomialA_eval_one 3 (by norm_num)]
  norm_num

-- 3. The theorem at `n = 1`, where the exponent is negative.
example : (minusculePolynomialA 1).eval 1 = 0 := by
  rw [minusculePolynomialA_eval_one 1 le_rfl]
  norm_num

end MathlibExtTest.Combinatorics.Enumerative.MinusculePolynomialEvalOne
