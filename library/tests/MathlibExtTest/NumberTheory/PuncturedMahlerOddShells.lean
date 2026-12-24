/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PuncturedMahlerOddShells

open MetaMathlibExt

example (x : ℤ_[3]) (h : ‖(x : ℚ_[3]) + 1‖ = (3 : ℝ) ^ (-3 : ℤ)) :
    ‖∑' r : ℕ,
       (3 : ℚ_[3]) ^ (r / 2) / (3 : ℚ_[3]) ^ r * Ring.choose (x : ℚ_[3]) (3 ^ r - 1)‖ = 9 := by
  have E := ((odd_shell_norms_for_the_punctured_mahler_expansion_at_minus_one 3).2.2.1 1 x h).1
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, Nat.reducePow] at E
  convert E using 1
