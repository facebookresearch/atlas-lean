/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.BurkholderConformalLimit

/-! Tests for `MathlibExt.Probability.Martingale.BurkholderConformalLimit`. -/

set_option autoImplicit false

namespace MathlibExtTest.BurkholderConformalLimit

open MathlibExt.Probability.Martingale.BurkholderConformal

/-- At `p = 3`, the stopped walk started at `(1, 0)` with the sharp transform constant
`|κ|² = 4/3` has `E|Y|³ ≤ 8 E|X|³ + 1/100` once `h` is small, at time `T = 1`. -/
example : ∃ δ > 0, ∀ (S : ConfScheme) (h : ℝ), |h| ≤ δ →
    (∀ σ, (S.stopped h 10 (1, 0) σ).2 = true →
      ‖S.α σ‖ + ‖S.β σ‖ + ‖S.γ σ‖ ≤ 10 ∧ ‖S.κ σ‖ * ‖S.α σ‖ ≤ 10 ∧ 3 * ‖S.κ σ‖ ^ 2 ≤ 4) →
    ∀ N : ℕ, N * h ^ 2 = 1 →
      pathAvg N (fun σ => ‖(S.stopped h 10 (1, 0) σ).1.2‖ ^ (3 : ℝ)) ≤
        8 * pathAvg N (fun σ => ‖(S.stopped h 10 (1, 0) σ).1.1‖ ^ (3 : ℝ)) + 1 / 100 := by
  obtain ⟨δ, hδ, H⟩ := pathAvg_rpow_stopped_le (p := 3) (by norm_num) (R := 10) (by norm_num) 1
    (ε := 1 / 100) (by norm_num)
  refine ⟨δ, hδ, fun S h hh hA N hT => ?_⟩
  have := H S 1 h hh (by norm_num) (fun σ hσ => by
    obtain ⟨h1, h2, h3⟩ := hA σ hσ
    exact ⟨h1, h2, by norm_num; linarith⟩) N hT
  norm_num at this ⊢
  exact this

/-- The majorization at `p = 2`: `|y|² - |x|² ≤ α₂ Φ(|x|, |y|)`. -/
example (x y : ℂ) : ‖y‖ ^ (2 : ℝ) - 1 * ‖x‖ ^ (2 : ℝ) ≤
    MathlibExt.Probability.Martingale.BurkholderBellman.burkholderα 2 * radU 2 x y := by
  have := rpow_sub_le_radU (le_refl (2 : ℝ)) x y
  norm_num at this ⊢
  exact this

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.norm_le_smoothNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.norm_le_smoothNorm

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.smoothNorm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.smoothNorm_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.abs_smoothNorm_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.abs_smoothNorm_sub

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.continuous_bjΦ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.continuous_bjΦ

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.bjΦ_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.bjΦ_unif

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.smoothU_close' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.smoothU_close

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.stopped_inBall_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.stopped_inBall_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_stopped_radU_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_stopped_radU_le

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.burkholderα_pos'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.burkholderα_pos'

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.rpow_sub_le_radU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.rpow_sub_le_radU

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.radU_zero_right_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.radU_zero_right_nonpos

/--
info: 'MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_rpow_stopped_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Probability.Martingale.BurkholderConformal.pathAvg_rpow_stopped_le

end MathlibExtTest.BurkholderConformalLimit
