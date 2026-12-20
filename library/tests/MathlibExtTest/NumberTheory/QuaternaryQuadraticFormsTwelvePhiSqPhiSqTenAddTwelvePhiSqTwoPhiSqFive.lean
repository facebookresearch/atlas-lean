/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuaternaryQuadraticFormsTwelvePhiSqPhiSqTenAddTwelvePhiSqTwoPhiSqFive
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Tests for the sum of two quaternary theta products

The two nonzero points test the eta-product correction and the fourth-power
terms with both signs of the theta argument.
-/

open MetaMathlibExt

local notation "φ" x:max => ramanujanThetaRaw x x
local notation "𝔣" x:max => QPochhammer.qPochhammerInfRaw x x

-- Isolate both eta-product terms at a positive point of the unit disk.
example :
    32 * (1 / 2 : ℂ) * (𝔣 ((1 / 2 : ℂ) ^ 2)) ^ 2 * (𝔣 ((1 / 2 : ℂ) ^ 10)) ^ 2 +
      64 * (1 / 2 : ℂ) ^ 2 * (𝔣 ((1 / 2 : ℂ) ^ 4)) ^ 2 * (𝔣 ((1 / 2 : ℂ) ^ 20)) ^ 2 =
    12 * (φ (1 / 2 : ℂ)) ^ 2 * (φ ((1 / 2 : ℂ) ^ 10)) ^ 2 +
      12 * (φ ((1 / 2 : ℂ) ^ 2)) ^ 2 * (φ ((1 / 2 : ℂ) ^ 5)) ^ 2 -
      (φ (1 / 2 : ℂ)) ^ 4 - 5 * (φ ((1 / 2 : ℂ) ^ 5)) ^ 4 -
      4 * (φ ((1 / 2 : ℂ) ^ 2)) ^ 4 - 20 * (φ ((1 / 2 : ℂ) ^ 10)) ^ 4 +
      (φ (-(1 / 2 : ℂ))) ^ 4 + 5 * (φ (-((1 / 2 : ℂ) ^ 5))) ^ 4 := by
  have h := twelve_phi_sq_phi_sq_ten_add_twelve_phi_sq_two_phi_sq_five (1 / 2)
    (by norm_num [norm_div])
  linear_combination -h

-- At a negative point, the linear eta correction changes sign.
example :
    12 * (φ (-(1 / 2 : ℂ))) ^ 2 * (φ ((1 / 2 : ℂ) ^ 10)) ^ 2 +
      12 * (φ ((1 / 2 : ℂ) ^ 2)) ^ 2 * (φ (-((1 / 2 : ℂ) ^ 5))) ^ 2 =
    (φ (-(1 / 2 : ℂ))) ^ 4 + 5 * (φ (-((1 / 2 : ℂ) ^ 5))) ^ 4 +
      4 * (φ ((1 / 2 : ℂ) ^ 2)) ^ 4 + 20 * (φ ((1 / 2 : ℂ) ^ 10)) ^ 4 -
      (φ (1 / 2 : ℂ)) ^ 4 - 5 * (φ ((1 / 2 : ℂ) ^ 5)) ^ 4 -
      32 * (1 / 2 : ℂ) * (𝔣 ((1 / 2 : ℂ) ^ 2)) ^ 2 * (𝔣 ((1 / 2 : ℂ) ^ 10)) ^ 2 +
      64 * (1 / 2 : ℂ) ^ 2 * (𝔣 ((1 / 2 : ℂ) ^ 4)) ^ 2 * (𝔣 ((1 / 2 : ℂ) ^ 20)) ^ 2 := by
  have h := twelve_phi_sq_phi_sq_ten_add_twelve_phi_sq_two_phi_sq_five (-(1 / 2))
    (by norm_num [norm_div])
  simpa only [(by decide : Even 2).neg_pow, (by decide : Even 4).neg_pow,
    (by decide : Even 10).neg_pow, (by decide : Even 20).neg_pow,
    (by decide : Odd 5).neg_pow, neg_neg, mul_neg, neg_mul, sub_eq_add_neg] using h
