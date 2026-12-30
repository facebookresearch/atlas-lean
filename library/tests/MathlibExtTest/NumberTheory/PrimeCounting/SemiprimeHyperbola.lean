/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeCounting.SemiprimeHyperbola

open MetaMathlibExt Real

-- At the second prime square the subtraction is one, from the pair (3,2).
example : almostPrimeCounting 2 9 + 1 =
    ∑ p ∈ Nat.primesLE 3, Nat.primeCounting ⌊exp (log 9 - log p)⌋₊ := by
  have h := semiprime_hyperbola (log 9)
  have h3 : exp (log 9 / 2) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _
      (by norm_num : (2 : ℝ) ≠ 0), exp_log (by norm_num)]
  norm_num [h3, exp_log (by norm_num : (0 : ℝ) < 9)] at h
  exact h
