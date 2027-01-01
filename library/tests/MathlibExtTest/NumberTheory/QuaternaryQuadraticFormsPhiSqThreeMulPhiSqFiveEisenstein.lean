/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuaternaryQuadraticFormsPhiSqThreeMulPhiSqFiveEisenstein
import Mathlib.Tactic.NormNum

/-! # Tests for the level-60 theta product -/

open MetaMathlibExt

/-- `f_k = (x;x)_∞` at `x = q^k`. -/
local notation "𝔣" x:max => QPochhammer.qPochhammerInfRaw x x
/-- Ramanujan's `φ(x) = f(x,x) = ∑_{n ∈ ℤ} x^{n²}`. -/
local notation "φ" x:max => ramanujanThetaRaw x x
/-- The weight-two Eisenstein series `P(x) = 1 - 24 ∑_{m ≥ 1} m x^m / (1 - x^m)`. -/
local notation "𝐏" x:max =>
  (1 - 24 * tsum fun m : ℕ => ((m + 1 : ℕ) : ℂ) * x ^ (m + 1) / (1 - x ^ (m + 1)))

private noncomputable def q : ℂ := ((1 / 2 : ℝ) : ℂ)

example :
    (φ (q ^ 3)) ^ 2 * (φ (q ^ 5)) ^ 2 =
      -(1 / 36) * (𝐏 q - 2 * 𝐏 (q ^ 2) - 3 * 𝐏 (q ^ 3) + 4 * 𝐏 (q ^ 4) + 5 * 𝐏 (q ^ 5)
          + 6 * 𝐏 (q ^ 6) - 10 * 𝐏 (q ^ 10) - 12 * 𝐏 (q ^ 12) - 15 * 𝐏 (q ^ 15)
          + 20 * 𝐏 (q ^ 20) + 30 * 𝐏 (q ^ 30) - 60 * 𝐏 (q ^ 60))
        - 2 / 3 * (5 * q * 𝔣 q * 𝔣 (q ^ 3) * 𝔣 (q ^ 5) * 𝔣 (q ^ 15)
          + 14 * q ^ 2 * 𝔣 (q ^ 2) * 𝔣 (q ^ 6) * 𝔣 (q ^ 10) * 𝔣 (q ^ 30)
          + 20 * q ^ 4 * 𝔣 (q ^ 4) * 𝔣 (q ^ 12) * 𝔣 (q ^ 20) * 𝔣 (q ^ 60)
          - 4 * q * 𝔣 (q ^ 3) * 𝔣 (q ^ 5) * 𝔣 (q ^ 6) * 𝔣 (q ^ 10)
          - 8 * q ^ 2 * 𝔣 (q ^ 6) * 𝔣 (q ^ 10) * 𝔣 (q ^ 12) * 𝔣 (q ^ 20))
    := by
  apply phi_sq_three_mul_phi_sq_five_eisenstein
  norm_num [q, Complex.norm_real]

example : (φ (0 : ℂ)) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
  have h := phi_sq_three_mul_phi_sq_five_eisenstein 0 (by norm_num)
  norm_num [zero_pow (Nat.succ_ne_zero _)] at h
  exact h
