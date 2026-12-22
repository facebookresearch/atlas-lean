/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exponential sequences are not polynomially bounded

`2 ^ n` is not bounded by `C (L n + 1) ^ d` for any natural numbers `C`, `L` and `d`. Several
growth arguments (free subgroups, lacunary products, kernels of maps onto `ℤ`) produce `2 ^ n`
distinct elements in a word ball of radius `O(n)` and conclude with this bound.
-/

public section

open Filter

namespace MathlibExt.GroupTheory.PolynomialGrowth

/-- An exponential sequence is not bounded by a polynomial: there are no `C L d : ℕ` with
`2 ^ n ≤ C (L n + 1) ^ d` for every `n`. -/
theorem not_two_pow_le (C L d : ℕ) : ¬ ∀ n : ℕ, 2 ^ n ≤ C * (L * n + 1) ^ d := by
  intro h
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
  set K : ℝ := C * (L + 1) ^ d * 2 ^ d
  have hK : 0 < K + 1 := by positivity
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ d / 2 ^ n < 1 / (K + 1) :=
    hlim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨n, hn⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.2
  have h1 : (2 : ℝ) ^ n ≤ C * (L * n + 1) ^ d := by exact_mod_cast h n
  have h2 : (L * n + 1 : ℝ) ≤ (L + 1) * 2 * n := by nlinarith
  have h3 : (C : ℝ) * (L * n + 1) ^ d ≤ K * (n : ℝ) ^ d := by
    calc (C : ℝ) * (L * n + 1) ^ d ≤ C * ((L + 1) * 2 * n) ^ d := by gcongr
      _ = K * (n : ℝ) ^ d := by simp only [K]; rw [mul_pow, mul_pow]; ring
  have h4 : (2 : ℝ) ^ n ≤ K * (n : ℝ) ^ d := h1.trans h3
  have h5 := hn.1
  rw [div_lt_div_iff₀ (by positivity) hK, one_mul] at h5
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n, pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) d]

end MathlibExt.GroupTheory.PolynomialGrowth
