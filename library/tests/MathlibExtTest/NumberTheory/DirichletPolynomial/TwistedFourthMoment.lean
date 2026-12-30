/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.DirichletPolynomial.TwistedFourthMoment

open MetaMathlibExt.DirichletPolynomial

example {N : ℕ} {C U : ℝ} {c : ℕ → ℂ} (hn : 1 ≤ N) (hC : 0 ≤ C)
    (hc : Controlled N 0 C c) (hU : (N : ℝ) ^ 4 ≤ U) :
    (∫ t in U / 2..U, ‖value N c t‖ ^ 8) ≤ 5 * C ^ 4 * U * (1 + Real.log U) ^ 65 := by
  simpa using even_moment_of_length_le (m := 4) hn (by decide) hU
    ((pow_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) 4).trans hU) le_rfl hC hc

example {N : ℕ} {C U V : ℝ} {c : ℕ → ℂ} (hn : 1 ≤ N) (hC : 0 ≤ C)
    (hc : Controlled N 0 C c) (hV : (N : ℝ) ^ 3 ≤ V) (hU : 0 ≤ U) (hUV : U ≤ V) :
    (∫ t in U / 2..U, ‖value N c t‖ ^ 6) ≤
      5 * C ^ 3 * V * (1 + Real.log V) ^ 17 := by
  simpa using even_moment_of_length_le (m := 3) hn (by decide) hV hU hUV hC hc
