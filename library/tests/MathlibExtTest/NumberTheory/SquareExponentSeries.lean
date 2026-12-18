/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareExponentSeries

-- In binary this is the real number whose 1-digits are in the positive square positions.
example (q : ℚ) : (∑' j : ℕ, (1 : ℝ) / 2 ^ ((j + 1) ^ 2)) ≠ (q : ℝ) := by
  simpa using (irrational_tsum_inv_pow_square (b := 2) (by decide)).ne_rat q
