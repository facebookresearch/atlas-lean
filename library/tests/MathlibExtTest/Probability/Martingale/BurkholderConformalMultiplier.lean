/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.BurkholderConformalMultiplier

/-! Tests for `MathlibExt.Probability.Martingale.BurkholderConformalMultiplier`. -/

set_option autoImplicit false

namespace MathlibExtTest.BurkholderConformalMultiplier

open MathlibExt.Probability.Martingale.BurkholderConformal ComplexConjugate

/-- With no steps the multiplier vanishes. -/
example (h : ℝ) (ξ : ℂ) : bjMult h 0 ξ = 0 := by simp [bjMult]

/-- The multiplier is dominated by `1/2` uniformly, e.g. at `N = 7`. -/
example (h : ℝ) (ξ : ℂ) : ‖bjMult h 7 ξ‖ ≤ 1 / 2 := norm_bjMult_le h 7 ξ

/-- At `ξ = 1` the limit `conj ξ/(2ξ)` is exactly `1/2`: the factor one half is confirmed. -/
example {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ h : ℝ, h ≠ 0 → |h| ≤ δ → ∀ N : ℕ,
    ‖bjMult h N 1 - 1 / 2‖ ≤ ε + Real.exp (-8 * (N * h ^ 2 * ‖(1 : ℂ)‖ ^ 2)) / 2 := by
  simpa using bjMult_close (ξ := 1) one_ne_zero hε

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_symD_sq_div_two_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_symD_sq_div_two_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_bjMult_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_bjMult_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.bjMult_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.bjMult_eq

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_bjRatio_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_bjRatio_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.mul_abs_le_abs_sin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.mul_abs_le_abs_sin

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.one_sub_symA_sq_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.one_sub_symA_sq_ge

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.symA_sq_pow_le_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.symA_sq_pow_le_exp

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.tendsto_bjRatio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.tendsto_bjRatio

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.bjMult_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.bjMult_close

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.integral_pathAvg_walkPt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.integral_pathAvg_walkPt

end MathlibExtTest.BurkholderConformalMultiplier
