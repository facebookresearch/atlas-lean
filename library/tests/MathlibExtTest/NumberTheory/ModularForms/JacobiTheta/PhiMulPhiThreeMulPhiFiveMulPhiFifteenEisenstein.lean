/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.JacobiTheta.PhiMulPhiThreeMulPhiFiveMulPhiFifteenEisenstein

open MetaMathlibExt

local notation "𝔣" x:max => QPochhammer.qPochhammerInfRaw x x
local notation "φ" x:max => ramanujanThetaRaw x x
local notation "𝐏" x:max =>
  (1 - 24 * tsum fun m : ℕ => ((m + 1 : ℕ) : ℂ) * x ^ (m + 1) / (1 - x ^ (m + 1)))

example (q : ℂ) (hq : ‖q‖ < 1) :
    φ q * φ (q ^ 3) * φ (q ^ 5) * φ (q ^ 15) =
      -(1 / 48) * (𝐏 q - 2 * 𝐏 (q ^ 2) + 3 * 𝐏 (q ^ 3) + 4 * 𝐏 (q ^ 4) - 5 * 𝐏 (q ^ 5)
          - 6 * 𝐏 (q ^ 6) + 10 * 𝐏 (q ^ 10) + 12 * 𝐏 (q ^ 12) - 15 * 𝐏 (q ^ 15)
          - 20 * 𝐏 (q ^ 20) + 30 * 𝐏 (q ^ 30) - 60 * 𝐏 (q ^ 60))
        + 3 / 2 * q * 𝔣 q * 𝔣 (q ^ 3) * 𝔣 (q ^ 5) * 𝔣 (q ^ 15)
        + q ^ 2 * 𝔣 (q ^ 2) * 𝔣 (q ^ 6) * 𝔣 (q ^ 10) * 𝔣 (q ^ 30)
        + 6 * q ^ 4 * 𝔣 (q ^ 4) * 𝔣 (q ^ 12) * 𝔣 (q ^ 20) * 𝔣 (q ^ 60) :=
  phi_mul_phi_three_mul_phi_five_mul_phi_fifteen_eisenstein q hq

-- The argument by modular forms uses a nonzero nome; the statement includes zero too.
example : φ (0 : ℂ) * φ (0 : ℂ) * φ (0 : ℂ) * φ (0 : ℂ) = 1 := by
  have h := phi_mul_phi_three_mul_phi_five_mul_phi_fifteen_eisenstein 0 (by simp)
  norm_num [zero_pow (Nat.succ_ne_zero _)] at h
  exact h
