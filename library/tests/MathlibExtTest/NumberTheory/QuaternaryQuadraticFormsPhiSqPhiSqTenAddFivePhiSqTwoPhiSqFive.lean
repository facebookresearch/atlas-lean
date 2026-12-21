/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuaternaryQuadraticFormsPhiSqPhiSqTenAddFivePhiSqTwoPhiSqFive
import Mathlib.Tactic.NormNum

/-! # Concrete instances of the quaternary theta identity -/

open MetaMathlibExt

local notation "𝔣" x:max => QPochhammer.qPochhammerInfRaw x x
local notation "φ" x:max => ramanujanThetaRaw x x
local notation "ψ" x:max => ramanujanThetaRaw x (x ^ 3)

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
