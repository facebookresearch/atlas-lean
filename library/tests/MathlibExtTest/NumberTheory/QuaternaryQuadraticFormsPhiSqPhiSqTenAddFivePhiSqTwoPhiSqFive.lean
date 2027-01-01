/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuaternaryQuadraticFormsPhiSqPhiSqTenAddFivePhiSqTwoPhiSqFive
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # Concrete instances of the quaternary theta identity -/

open MetaMathlibExt

local notation "𝔣" x:max => QPochhammer.qPochhammerInfRaw x x
local notation "φ" x:max => ramanujanThetaRaw x x
local notation "ψ" x:max => ramanujanThetaRaw x (x ^ 3)
local notation "𝐏" x:max =>
  (1 - 24 * tsum fun m : ℕ => ((m + 1 : ℕ) : ℂ) * x ^ (m + 1) / (1 - x ^ (m + 1)))

example :
    let q : ℂ := 1 / 2
    (φ q) ^ 2 * (φ (q ^ 10)) ^ 2 + 5 * (φ (q ^ 2)) ^ 2 * (φ (q ^ 5)) ^ 2 =
      (φ (q ^ 2)) ^ 4 + 5 * (φ (q ^ 10)) ^ 4 + 4 * q * (ψ (q ^ 2)) ^ 4
        + 20 * q ^ 5 * (ψ (q ^ 10)) ^ 4 + 16 * q ^ 2 * (𝔣 (q ^ 4)) ^ 2 * (𝔣 (q ^ 20)) ^ 2
        - 16 * q ^ 3 * ((𝔣 (q ^ 4)) ^ 5 * 𝔣 (q ^ 10) * (𝔣 (q ^ 40)) ^ 2
          / (𝔣 (q ^ 2) * (𝔣 (q ^ 8)) ^ 2 * 𝔣 (q ^ 20)))
 := by
  dsimp only
  apply phi_sq_phi_sq_ten_add_five_phi_sq_two_phi_sq_five
  norm_num [norm_div]

example :
    let q : ℂ := -1 / 2
    (φ q) ^ 2 * (φ (q ^ 10)) ^ 2 + 5 * (φ (q ^ 2)) ^ 2 * (φ (q ^ 5)) ^ 2 =
      (φ (q ^ 2)) ^ 4 + 5 * (φ (q ^ 10)) ^ 4 + 4 * q * (ψ (q ^ 2)) ^ 4
        + 20 * q ^ 5 * (ψ (q ^ 10)) ^ 4 + 16 * q ^ 2 * (𝔣 (q ^ 4)) ^ 2 * (𝔣 (q ^ 20)) ^ 2
        - 16 * q ^ 3 * ((𝔣 (q ^ 4)) ^ 5 * 𝔣 (q ^ 10) * (𝔣 (q ^ 40)) ^ 2
          / (𝔣 (q ^ 2) * (𝔣 (q ^ 8)) ^ 2 * 𝔣 (q ^ 20)))
 := by
  dsimp only
  apply phi_sq_phi_sq_ten_add_five_phi_sq_two_phi_sq_five
  norm_num [norm_div]

-- The generating function of the four-square counts converges on the unit disk.
example (q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => (SumSquares.representationNumber 4 n : ℂ) * q ^ n :=
  (hasSum_representationNumber_four_mul_pow q hq).summable

-- Its sum is given by Ramanujan's Eisenstein series.
example (q : ℂ) (hq : ‖q‖ < 1) :
    ∑' n : ℕ, (SumSquares.representationNumber 4 n : ℂ) * q ^ n = (4 * 𝐏 (q ^ 4) - 𝐏 q) / 3 :=
  (hasSum_representationNumber_four_mul_pow q hq).tsum_eq.trans
    (ramanujanThetaRaw_self_pow_four_eq_eisenstein q hq)

-- The Eisenstein formula recovers the Eisenstein series at q from its value at q^4.
example (q : ℂ) (hq : ‖q‖ < 1) : 𝐏 q = 4 * 𝐏 (q ^ 4) - 3 * (φ q) ^ 4 := by
  linear_combination 3 * ramanujanThetaRaw_self_pow_four_eq_eisenstein q hq

-- At q = 1/2 the theta function satisfies the Eisenstein formula.
example : (φ (1 / 2 : ℂ)) ^ 4 = (4 * 𝐏 ((1 / 2 : ℂ) ^ 4) - 𝐏 (1 / 2 : ℂ)) / 3 :=
  ramanujanThetaRaw_self_pow_four_eq_eisenstein _ (by norm_num [norm_div])
