/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Series.LambertSigmaTwoAdic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open MetaMathlibExt

private noncomputable def dyadicDisk (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    {z : ℂ // ‖z‖ < 1} :=
  ⟨q ^ 2 ^ n, by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by positivity)⟩

private theorem norm_zero_lt_one : ‖(0 : ℂ)‖ < 1 := by simp

-- At q = 0 the identity evaluates the entire double sum to zero.
example :
    (∑' x : ℕ × ℕ, (2 : ℂ) ^ (2 * x.1 + x.2) *
      (lambertG (dyadicDisk 0 norm_zero_lt_one (x.1 + x.2)) -
        4 * lambertG (dyadicDisk 0 norm_zero_lt_one (x.1 + x.2 + 1)))) = 0 := by
  unfold dyadicDisk
  rw [← lambert_sigma_eq_tsum_twoAdic 0 norm_zero_lt_one]
  simp [lambertF, lambertFSummand]

private theorem norm_half_lt_one : ‖(1 / 2 : ℂ)‖ < 1 := by
  norm_num [norm_div, Complex.norm_ofNat]

-- Exercise the exact weights and the two successive powers at a nonzero interior point.
example : lambertF ⟨1 / 2, norm_half_lt_one⟩ =
    ∑' x : ℕ × ℕ, (2 : ℂ) ^ (2 * x.1 + x.2) *
      (lambertG (dyadicDisk (1 / 2) norm_half_lt_one (x.1 + x.2)) -
        4 * lambertG (dyadicDisk (1 / 2) norm_half_lt_one (x.1 + x.2 + 1))) :=
  lambert_sigma_eq_tsum_twoAdic (1 / 2) norm_half_lt_one
