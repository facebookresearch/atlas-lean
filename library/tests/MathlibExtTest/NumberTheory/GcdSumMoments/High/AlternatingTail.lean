/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GcdSumMoments.High.AlternatingTail

open MetaMathlibExt Finset
open Complex (I)

-- Test equality in the height condition at every positive integer cutoff.
example : ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → ∀ t : ℝ, 4 * t = M →
    (2 ^ (1 - (1 / 2 : ℝ)) - 1) * ‖riemannZeta (1 / 2 + t * I)‖ ≤
      C + ‖∑ n ∈ Ico 1 M, LSeries.term (fun m => (-1 : ℂ) ^ m) (1 / 2 + t * I) n‖ := by
  obtain ⟨C, _, h⟩ := exists_alternating_zeta_truncation
  refine ⟨C, fun M hm t ht => ?_⟩
  have hm' : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    h (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by linarith : 0 < t) ht.le

-- At cutoff one the sum is empty, giving a uniform bound at small positive heights.
example : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
    (2 ^ (1 - (1 / 2 : ℝ)) - 1) * ‖riemannZeta (1 / 2 + t * I)‖ ≤ C := by
  obtain ⟨C, hc, h⟩ := exists_alternating_zeta_truncation
  refine ⟨C, hc, fun t ht ht' => ?_⟩
  simpa using h (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) ht
    (M := 1) (by push_cast; linarith)
